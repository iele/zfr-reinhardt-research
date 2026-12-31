import CofinalFixCountableOrd
import CountableOrdBCP

/-!
# End-to-End First-Order `ZF` Refutation of Infinite-Exception Tail-Cutoff Predicate
# Preservation (`TailPredCountableOrd.lean`, `LW-59`)

Formalizes **Theorem 17.1A** directly in `[ZF V]` — and lifted across all first-order models
`m : ModelsZFAxioms V` of `ZF` (zero `AC`/`DC`/`KM`, zero `sorry`, zero custom axioms,
`-DwarningAsError=true`, `leanchecker --fresh` verified):

1. **`TailPredRankBerkeleyCountableOrd δ`**:
   For every countable ordinal set `A ∈ [Ord]^ω` with limit supremum
   (`∀ x ∈ A, ∃ y ∈ A, x ∈ y`), and every `ClosedLimit τ` with `δ ∈ τ` and `A ∈ vRank τ`,
   there exist `q : V_τ ≺ V_τ` (`crit(q) < δ`) and an arbitrary `(A, τ, q)`-dependent cutoff
   `γ₀ ∈ un A` such that `∀ y ∈ vRank τ, γ₀ ⊆ y → (y ∈ A ↔ app q y ∈ A)`.
   *(Permits infinitely / uncountably many exceptions below `γ₀`, with **zero** upper bound on
   `app q γ₀`!)*
2. **`PredRankBerkeleyCountableOrd.toTailPred`**:
   Immediate weakening implication taking `γ₀ = ∅`.
3. **`runSet_tail_fixed` & `TailPredRankBerkeleyCountableOrd.evenOdd_tail_fix`**:
   Domain-side predecessor pullback (`∃ u, α_m = succ u` implies `γ₀ ⊆ u`) locks every run above
   `γ₀`; alternating even runs `M · (2k + 1)` (pinning `q(M) = M` via `muBlock_strict_mono_left`)
   with odd runs `M · (2k + 2) + β_k` forces tail fixity `∀ k ≥ N₀, q(β_k) = β_k`.
4. **`Bk.no_tailPredRankBerkeleyCountableOrd` &
   `Bk.ModelsZFAxioms.no_tailPredRankBerkeleyCountableOrd`**:
   Unconditional refutation across every first-order model of `ZF`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## Section 1: Definition & Immediate Weakening Implication -/

/-- **Infinite-Exception Tail-Cutoff Predicate-Preserving Rank-Berkeley on `[Ord]^ω`:**
Requires `y ∈ A ↔ app q y ∈ A` only on a final tail `γ₀ ⊆ y` for some `(A, τ, q)`-dependent
cutoff `γ₀ ∈ un A` (arbitrary infinite/uncountable exceptions below `γ₀`, zero bound on `q(γ₀)`). -/
def TailPredRankBerkeleyCountableOrd (δ : V) : Prop :=
  Ord δ ∧ ∀ A, IsCountableOrdSet A → (∀ x, x ∈ A → ∃ y, y ∈ A ∧ x ∈ y) →
    ∀ τ, ClosedLimit τ → δ ∈ τ → A ∈ vRank τ →
      ∃ q γ₀, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
        γ₀ ∈ un A ∧ (∀ y, y ∈ vRank τ → γ₀ ⊆ y → (y ∈ A ↔ app q y ∈ A))

/-- `PredRankBerkeleyCountableOrd δ → TailPredRankBerkeleyCountableOrd δ` (taking `γ₀ = ∅`). -/
theorem PredRankBerkeleyCountableOrd.toTailPred {δ : V}
    (pr : PredRankBerkeleyCountableOrd δ) : TailPredRankBerkeleyCountableOrd δ := by
  refine ⟨pr.1, fun A hA hlim τ cτ hδτ hAM => ?_⟩
  obtain ⟨q, eq, hcrit, hpred⟩ := pr.2 A hA τ cτ hδτ hAM
  obtain ⟨f, hfun, _, _⟩ := hA.2
  have haA : app f ∅ ∈ A := hfun.app empty_mem_omega
  obtain ⟨b, hbA, hab⟩ := hlim (app f ∅) haA
  have h0b : (∅ : V) ∈ b :=
    ord_empty.mem_of_subset_ne (hA.1 b hbA) (fun _ u => (not_mem_empty _ u).elim)
      (neEmpty_of_mem hab).symm
  have h0un : (∅ : V) ∈ un A := mem_un.mpr ⟨b, hbA, h0b⟩
  exact ⟨q, ∅, eq, hcrit, h0un, fun y hy _ => hpred y hy⟩

/-! ## Section 2: Ordinal Addition Left-Monotonicity & Parity Helpers -/

/-- Weak left-monotonicity of ordinal addition: `a ⊆ b → ordAdd a c ⊆ ordAdd b c`. -/
theorem ordAdd_le_left_arg {a b c : V}
    (oa : Ord a) (ob : Ord b) (oc : Ord c) (hab : a ⊆ b) :
    ordAdd a c ⊆ ordAdd b c := by
  have d1 : T₁ (fun y => succ (ordAdd a y)) := by definable
  have d2 : T₁ (fun y => succ (ordAdd b y)) := by definable
  have hmain : ∀ w, w ∈ succ c → ordAdd a w ⊆ ordAdd b w := by
    refine oc.succ.induction (fun w => ordAdd a w ⊆ ordAdd b w) (by definable) ?_
    intro w hw ih z hz
    have ow : Ord w := oc.succ.mem hw
    rw [ordAdd_eq ow, mem_bin, mem_un] at hz
    rw [ordAdd_eq ow, mem_bin, mem_un]
    rcases hz with hza | ⟨v, hv, hzv⟩
    · exact .inl (hab z hza)
    · obtain ⟨y, hy, rfl⟩ := (mem_repl d1).mp hv
      refine .inr ⟨succ (ordAdd b y), (mem_repl d2).mpr ⟨y, hy, rfl⟩, ?_⟩
      rcases mem_succ.mp hzv with h | rfl
      · exact mem_succ.mpr (.inl (ih y hy z h))
      · rcases ((ord_ordAdd oa (ow.mem hy)).subset_iff (ord_ordAdd ob (ow.mem hy))).mp (ih y hy)
          with hlt | heq
        · exact mem_succ.mpr (.inl hlt)
        · rw [heq]; exact self_mem_succ _
  exact hmain c (self_mem_succ c)

/-- Strict left-monotonicity of `muBlock`: `M₁ ∈ M₂ → M₁ · (n + 1) ∈ M₂ · (n + 1)`. -/
theorem muBlock_strict_mono_left {M₁ M₂ : V}
    (oM₁ : Ord M₁) (oM₂ : Ord M₂) (hM : M₁ ∈ M₂) :
    ∀ n, n ∈ omega V → app (muBlock M₁) n ∈ app (muBlock M₂) n := by
  have oB₁ : ∀ n, n ∈ omega V → Ord (app (muBlock M₁) n) := by
    refine omega_induction (fun n => Ord (app (muBlock M₁) n)) (by definable) ?_ ?_
    · rw [muBlock_zero]; exact oM₁
    · intro n hn ih; rw [muBlock_succ hn]; exact ord_ordAdd ih oM₁
  have oB₂ : ∀ n, n ∈ omega V → Ord (app (muBlock M₂) n) := by
    refine omega_induction (fun n => Ord (app (muBlock M₂) n)) (by definable) ?_ ?_
    · rw [muBlock_zero]; exact oM₂
    · intro n hn ih; rw [muBlock_succ hn]; exact ord_ordAdd ih oM₂
  refine omega_induction (fun n => app (muBlock M₁) n ∈ app (muBlock M₂) n) (by definable) ?_ ?_
  · rw [muBlock_zero, muBlock_zero]; exact hM
  · intro n hn ih
    rw [muBlock_succ hn, muBlock_succ hn]
    have h1 : ordAdd (app (muBlock M₁) n) M₁ ∈ ordAdd (app (muBlock M₁) n) M₂ :=
      ordAdd_strict_mono oM₂ hM
    have h2 : ordAdd (app (muBlock M₁) n) M₂ ⊆ ordAdd (app (muBlock M₂) n) M₂ :=
      ordAdd_le_left_arg (oB₁ n hn) (oB₂ n hn) oM₂ ((oB₂ n hn).mem_subset ih)
    exact h2 _ h1

/-- Parity pair recursion on `ω`:
`parity (2k) = op k ∅`, `parity (2k + 1) = op k (succ ∅)`. -/
def parityStep (p : V) : V :=
  ifSet (pairSnd p = ∅)
    (op (pairFst p) (succ ∅))
    (op (succ (pairFst p)) ∅)

theorem parityStep_df : T₁ (parityStep (V := V)) := by
  unfold parityStep; definable

def parity (V : Type) [ZF V] : V :=
  omegaRec (op ∅ ∅) parityStep

theorem parity_zero : app (parity V) ∅ = op ∅ ∅ :=
  omegaRec_zero (fun {_ _} dp => parityStep_df dp)

theorem parity_succ {n : V} (hn : n ∈ omega V) :
    app (parity V) (succ n) = parityStep (app (parity V) n) :=
  omegaRec_succ (fun {_ _} dp => parityStep_df dp) hn

theorem parity_shape : ∀ m, m ∈ omega V →
    ∃ k, k ∈ omega V ∧ (app (parity V) m = op k ∅ ∨ app (parity V) m = op k (succ ∅)) := by
  refine omega_induction
    (fun m => ∃ k, k ∈ omega V ∧ (app (parity V) m = op k ∅ ∨ app (parity V) m = op k (succ ∅)))
    (by definable) ?_ ?_
  · exact ⟨∅, empty_mem_omega, .inl parity_zero⟩
  · intro m hm ih
    obtain ⟨k, hk, h | h⟩ := ih
    · refine ⟨k, hk, .inr ?_⟩
      rw [parity_succ hm, h]; unfold parityStep; rw [pairSnd_op, pairFst_op, ifSet_pos rfl]
    · refine ⟨succ k, succ_mem_omega hk, .inl ?_⟩
      rw [parity_succ hm, h]; unfold parityStep
      have hne : succ (∅ : V) ≠ ∅ := neEmpty_of_mem (self_mem_succ ∅)
      rw [pairSnd_op, pairFst_op, ifSet_neg hne]

/-- Doubling function `twoMul k = 2k` on `ω`. -/
def twoMul (V : Type) [ZF V] : V :=
  omegaRec ∅ (fun x => succ (succ x))

theorem twoMul_zero : app (twoMul V) ∅ = ∅ :=
  omegaRec_zero (by definable)

theorem twoMul_succ {k : V} (hk : k ∈ omega V) :
    app (twoMul V) (succ k) = succ (succ (app (twoMul V) k)) :=
  omegaRec_succ (by definable) hk

theorem twoMul_mem_omega : ∀ k, k ∈ omega V → app (twoMul V) k ∈ omega V := by
  refine omega_induction (fun k => app (twoMul V) k ∈ omega V) (by definable) ?_ ?_
  · rw [twoMul_zero]; exact empty_mem_omega
  · intro k hk ih; rw [twoMul_succ hk]; exact succ_mem_omega (succ_mem_omega ih)

theorem le_twoMul : ∀ k, k ∈ omega V → k ⊆ app (twoMul V) k := by
  refine omega_induction (fun k => k ⊆ app (twoMul V) k) (by definable) ?_ ?_
  · rw [twoMul_zero]; exact fun _ u => u
  · intro k hk ih w hw
    rw [twoMul_succ hk]
    rcases mem_succ.mp hw with hlt | rfl
    · exact mem_succ.mpr (.inl (mem_succ.mpr (.inl (ih w hlt))))
    · have hk_le : w ∈ succ (app (twoMul V) w) := by
        have o1 := ord_of_mem_omega hk
        have o2 := ord_of_mem_omega (twoMul_mem_omega (V := V) w hk)
        rcases (o1.subset_iff o2).mp ih with hlt | heq
        · exact mem_succ.mpr (.inl hlt)
        · rw [← heq]; exact self_mem_succ w
      exact mem_succ.mpr (.inl hk_le)

theorem parity_twoMul : ∀ k, k ∈ omega V →
    app (parity V) (app (twoMul V) k) = op k ∅ ∧
    app (parity V) (succ (app (twoMul V) k)) = op k (succ ∅) := by
  refine omega_induction
    (fun k => app (parity V) (app (twoMul V) k) = op k ∅ ∧
      app (parity V) (succ (app (twoMul V) k)) = op k (succ ∅))
    (by definable) ?_ ?_
  · constructor
    · rw [twoMul_zero, parity_zero]
    · rw [twoMul_zero, parity_succ empty_mem_omega, parity_zero]
      unfold parityStep; rw [pairSnd_op, pairFst_op, ifSet_pos rfl]
  · intro k hk ih
    have h2k := twoMul_mem_omega k hk
    have hne : succ (∅ : V) ≠ ∅ := neEmpty_of_mem (self_mem_succ ∅)
    have hE : app (parity V) (app (twoMul V) (succ k)) = op (succ k) ∅ := by
      rw [twoMul_succ hk, parity_succ (succ_mem_omega h2k), ih.2]
      unfold parityStep; rw [pairSnd_op, pairFst_op, ifSet_neg hne]
    refine ⟨hE, ?_⟩
    rw [parity_succ (twoMul_mem_omega (succ k) (succ_mem_omega hk)), hE]
    unfold parityStep; rw [pairSnd_op, pairFst_op, ifSet_pos rfl]

/-! ## Section 3: Master Tail-Cutoff Pointwise-Fixing Lemma (`runSet_tail_fixed`) -/

/-- Limit-supremum property of `runSet α` (`∀ x ∈ runSet α, ∃ y ∈ runSet α, x ∈ y`). -/
theorem runSet_limit_sup {μ : V} {α : V → V} (dα : T₁ α)
    (oμ : Ord μ) (h0μ : ∅ ∈ μ) (hlimμ : ∀ u, u ∈ μ → succ u ∈ μ)
    (hα_ord : ∀ m, m ∈ omega V → Ord (α m))
    (hα_lo : ∀ m, m ∈ omega V → app (muBlock μ) m ⊆ α m)
    (hα_hi : ∀ m, m ∈ omega V → α m ∈ app (muBlock μ) (succ m)) :
    ∀ x, x ∈ runSet α → ∃ y, y ∈ runSet α ∧ x ∈ y := by
  obtain ⟨_, hB_lim, _, _⟩ := muBlock_props oμ h0μ hlimμ
  have hadd_hi : ∀ m, m ∈ omega V → ∀ k, k ∈ omega V → ordAdd (α m) k ∈ app (muBlock μ) (succ m) := by
    intro m hm
    refine omega_induction (fun k => ordAdd (α m) k ∈ app (muBlock μ) (succ m)) (by definable) ?_ ?_
    · rw [ordAdd_zero]; exact hα_hi m hm
    · intro k hk ih
      rw [ordAdd_succ (hα_ord m hm) (ord_of_mem_omega hk)]
      exact hB_lim (succ m) (succ_mem_omega hm) _ ih
  intro x hx
  obtain ⟨m, i, hm, him, rfl⟩ := (mem_runSet_iff dα).mp hx
  have hi_ω : i ∈ omega V := ord_omega.mem_trans (succ_mem_omega hm) him
  have hsm := succ_mem_omega hm
  refine ⟨α (succ m), (mem_runSet_iff dα).mpr ⟨succ m, ∅, hsm,
    ord_empty.mem_of_subset_ne (ord_of_mem_omega hsm).succ
      (fun _ u => (not_mem_empty _ u).elim) (neEmpty_of_mem (self_mem_succ _)).symm,
    (ordAdd_zero _).symm⟩, ?_⟩
  exact hα_lo (succ m) hsm _ (hadd_hi m hm i hi_ω)

/-- **Theorem 17.1A-1 (`runSet_tail_fixed`):**
Even with arbitrary (infinitely/uncountably many) exceptions below `γ₀ ∈ un (runSet α)`
and ZERO upper bound on `app q γ₀`, there exists `N₀ ∈ omega V` such that
`q` fixes every `α m` with `N₀ ⊆ m`. -/
theorem runSet_tail_fixed {τ q μ γ₀ : V} {α : V → V}
    (cτ : ClosedLimit τ) (dα : T₁ α)
    (oμ : Ord μ) (h0μ : ∅ ∈ μ) (hlimμ : ∀ u, u ∈ μ → succ u ∈ μ)
    (hα_ord : ∀ m, m ∈ omega V → Ord (α m))
    (hα_lo : ∀ m, m ∈ omega V → app (muBlock μ) m ⊆ α m)
    (hα_hi : ∀ m, m ∈ omega V → α m ∈ app (muBlock μ) (succ m))
    (hrun_mem : runSet α ∈ vRank τ)
    (eq : Elementary (vRank τ) q)
    (hγ₀ : γ₀ ∈ un (runSet α))
    (hpred : ∀ y, y ∈ vRank τ → γ₀ ⊆ y → (y ∈ runSet α ↔ app q y ∈ runSet α)) :
    ∃ N₀, N₀ ∈ omega V ∧ ∀ m, m ∈ omega V → N₀ ⊆ m → app q (α m) = α m := by
  have hM := trans_vRank cτ.ord
  obtain ⟨hB_ord, hB_lim, _, hB_le⟩ := muBlock_props oμ h0μ hlimμ
  have hadd_hi : ∀ m, m ∈ omega V → ∀ k, k ∈ omega V → ordAdd (α m) k ∈ app (muBlock μ) (succ m) := by
    intro m hm
    refine omega_induction (fun k => ordAdd (α m) k ∈ app (muBlock μ) (succ m)) (by definable) ?_ ?_
    · rw [ordAdd_zero]; exact hα_hi m hm
    · intro k hk ih
      rw [ordAdd_succ (hα_ord m hm) (ord_of_mem_omega hk)]
      exact hB_lim (succ m) (succ_mem_omega hm) _ ih
  have hα_mem_run : ∀ m, m ∈ omega V → α m ∈ runSet α := fun m hm =>
    (mem_runSet_iff dα).mpr ⟨m, ∅, hm,
      ord_empty.mem_of_subset_ne (ord_of_mem_omega hm).succ
        (fun _ u => (not_mem_empty _ u).elim) (neEmpty_of_mem (self_mem_succ m)).symm,
      (ordAdd_zero (α m)).symm⟩
  have hadd_in_M : ∀ m, m ∈ omega V → ∀ k, k ∈ omega V → ordAdd (α m) k ∈ vRank τ := by
    intro m hm
    refine omega_induction (fun k => ordAdd (α m) k ∈ vRank τ) (by definable) ?_ ?_
    · rw [ordAdd_zero]; exact hM _ hrun_mem _ (hα_mem_run m hm)
    · intro k hk ih
      rw [ordAdd_succ (hα_ord m hm) (ord_of_mem_omega hk)]
      exact cτ.succ_mem ih
  have hq_add_k : ∀ x, Ord x → x ∈ vRank τ → ∀ k, k ∈ omega V →
      app q (ordAdd x k) = ordAdd (app q x) k := by
    intro x ox hxM
    have oqx : Ord (app q x) := (eq.preserves_MP1 (MP.Ord_mp cτ) hxM).mp ox
    have hx_add_M : ∀ k, k ∈ omega V → ordAdd x k ∈ vRank τ := by
      refine omega_induction (fun k => ordAdd x k ∈ vRank τ) (by definable) ?_ ?_
      · rw [ordAdd_zero]; exact hxM
      · intro k hk ih; rw [ordAdd_succ ox (ord_of_mem_omega hk)]; exact cτ.succ_mem ih
    refine omega_induction (fun k => app q (ordAdd x k) = ordAdd (app q x) k) (by definable) ?_ ?_
    · rw [ordAdd_zero, ordAdd_zero]
    · intro k hk ih
      rw [ordAdd_succ ox (ord_of_mem_omega hk),
        eq.preserves_MT1 (MT.succ_mt cτ) (hx_add_M k hk),
        ih, ordAdd_succ oqx (ord_of_mem_omega hk)]
  have hnot_pred : ∀ m, m ∈ omega V → ∀ u, α m = succ u → u ∉ runSet α := by
    intro m hm u hsu hu_run
    obtain ⟨r, i, hr, hir, hu_eq⟩ := (mem_runSet_iff dα).mp hu_run
    have hi_ω : i ∈ omega V := ord_omega.mem_trans (succ_mem_omega hr) hir
    rcases (ord_of_mem_omega hr).trichotomy (ord_of_mem_omega hm) with hrm | rfl | hmr
    · have hsr_le : succ r = m ∨ succ r ∈ m := by
        have hsub : succ r ⊆ m := fun w hw => by
          rcases mem_succ.mp hw with h | rfl
          · exact (ord_of_mem_omega hm).mem_trans hrm h
          · exact hrm
        rcases ((ord_of_mem_omega (succ_mem_omega hr)).subset_iff (ord_of_mem_omega hm)).mp hsub
          with hlt | heq
        · exact .inr hlt
        · exact .inl heq
      have h1 : succ u ∈ app (muBlock μ) (succ r) :=
        hB_lim (succ r) (succ_mem_omega hr) u (hu_eq ▸ hadd_hi r hr i hi_ω)
      have h2 : α m ∈ α m := hα_lo m hm _
        (hB_le (succ r) m (succ_mem_omega hr) hm hsr_le _ (hsu ▸ h1))
      exact mem_not_self _ h2
    · have h1 : α r ⊆ u := hu_eq ▸ ordAdd_le_left (ord_of_mem_omega hi_ω)
      have h2 : u ∈ α r := hsu ▸ self_mem_succ u
      exact mem_not_self _ (h1 u h2)
    · have hsm_le : succ m = r ∨ succ m ∈ r := by
        have hsub : succ m ⊆ r := fun w hw => by
          rcases mem_succ.mp hw with h | rfl
          · exact (ord_of_mem_omega hr).mem_trans hmr h
          · exact hmr
        rcases ((ord_of_mem_omega (succ_mem_omega hm)).subset_iff (ord_of_mem_omega hr)).mp hsub
          with hlt | heq
        · exact .inr hlt
        · exact .inl heq
      have h1 : α m ∈ u := by
        rw [hu_eq]
        exact ordAdd_le_left (ord_of_mem_omega hi_ω) _
          (hα_lo r hr _ (hB_le (succ m) r (succ_mem_omega hm) hr hsm_le _ (hα_hi m hm)))
      exact mem_asymm h1 (hsu ▸ self_mem_succ u)
  have hnot_end : ∀ m, m ∈ omega V → ordAdd (α m) (succ m) ∉ runSet α := by
    intro m hm hend
    obtain ⟨r, i, hr, hir, heq⟩ := (mem_runSet_iff dα).mp hend
    have hi_ω : i ∈ omega V := ord_omega.mem_trans (succ_mem_omega hr) hir
    rcases (ord_of_mem_omega hr).trichotomy (ord_of_mem_omega hm) with hrm | hrm_eq | hmr
    · have hsr_le : succ r = m ∨ succ r ∈ m := by
        have hsub : succ r ⊆ m := fun w hw => by
          rcases mem_succ.mp hw with h | rfl
          · exact (ord_of_mem_omega hm).mem_trans hrm h
          · exact hrm
        rcases ((ord_of_mem_omega (succ_mem_omega hr)).subset_iff (ord_of_mem_omega hm)).mp hsub
          with hlt | heq'
        · exact .inr hlt
        · exact .inl heq'
      have h1 : ordAdd (α r) i ∈ ordAdd (α m) (succ m) :=
        ordAdd_le_left (ord_of_mem_omega (succ_mem_omega hm)) _
          (hα_lo m hm _ (hB_le (succ r) m (succ_mem_omega hr) hm hsr_le _ (hadd_hi r hr i hi_ω)))
      rw [← heq] at h1
      exact mem_not_self _ h1
    · rw [hrm_eq] at heq hir
      have hsm_i := ordAdd_left_cancel (ord_of_mem_omega (succ_mem_omega hm))
        (ord_of_mem_omega hi_ω) heq
      exact mem_not_self _ (hsm_i ▸ hir)
    · have hsm_le : succ m = r ∨ succ m ∈ r := by
        have hsub : succ m ⊆ r := fun w hw => by
          rcases mem_succ.mp hw with h | rfl
          · exact (ord_of_mem_omega hr).mem_trans hmr h
          · exact hmr
        rcases ((ord_of_mem_omega (succ_mem_omega hm)).subset_iff (ord_of_mem_omega hr)).mp hsub
          with hlt | heq'
        · exact .inr hlt
        · exact .inl heq'
      have h1 : ordAdd (α m) (succ m) ∈ ordAdd (α r) i :=
        ordAdd_le_left (ord_of_mem_omega hi_ω) _
          (hα_lo r hr _ (hB_le (succ m) r (succ_mem_omega hm) hr hsm_le _
            (hadd_hi m hm (succ m) (succ_mem_omega hm))))
      rw [heq] at h1
      exact mem_not_self _ h1
  obtain ⟨z0, hz0_run, hγ0_z0⟩ := mem_un.mp hγ₀
  obtain ⟨r0, i0, hr0, hi0, hz0_eq⟩ := (mem_runSet_iff dα).mp hz0_run
  have hi0_ω : i0 ∈ omega V := ord_omega.mem_trans (succ_mem_omega hr0) hi0
  have hγ0_Br0 : γ₀ ∈ app (muBlock μ) (succ r0) :=
    (hB_ord (succ r0) (succ_mem_omega hr0)).mem_trans (hz0_eq ▸ hadd_hi r0 hr0 i0 hi0_ω) hγ0_z0
  let N₀ := succ r0
  have hN₀_ω : N₀ ∈ omega V := succ_mem_omega hr0
  have dIsSucc : MP1 (vRank τ) (fun x => ∃ u, u ∈ vRank τ ∧ x = succ u) := fun {_ x} dx =>
    MP.ex (p := fun i u => x i = succ u) (.eq dx.old (MT.succ_mt cτ .last))
  refine ⟨N₀, hN₀_ω, fun m hm hN₀m => ?_⟩
  have hN₀_le : N₀ = m ∨ N₀ ∈ m := by
    rcases ((ord_of_mem_omega hN₀_ω).subset_iff (ord_of_mem_omega hm)).mp hN₀m with hlt | heq
    · exact .inr hlt
    · exact .inl heq
  have hγ0_αm : γ₀ ∈ α m :=
    hα_lo m hm _ (hB_le N₀ m hN₀_ω hm hN₀_le _ hγ0_Br0)
  have hγ0_sub_αm : γ₀ ⊆ α m := (hα_ord m hm).mem_subset hγ0_αm
  have hαM : α m ∈ vRank τ := hM _ hrun_mem _ (hα_mem_run m hm)
  have hqα_run : app q (α m) ∈ runSet α := (hpred _ hαM hγ0_sub_αm).mp (hα_mem_run m hm)
  obtain ⟨m', i', hm', hi'm', hqeq⟩ := (mem_runSet_iff dα).mp hqα_run
  have hi'_ω : i' ∈ omega V := ord_omega.mem_trans (succ_mem_omega hm') hi'm'
  have hi'0 : i' = ∅ := by
    rcases omega_zero_or_succ hi'_ω with rfl | ⟨j', hj', rfl⟩
    · rfl
    · exfalso
      have hjm_run : ordAdd (α m') j' ∈ runSet α := by
        have hj'm' : j' ∈ succ m' :=
          (ord_of_mem_omega (succ_mem_omega hm')).mem_trans hi'm' (self_mem_succ j')
        exact (mem_runSet_iff dα).mpr ⟨m', j', hm', hj'm', rfl⟩
      have hjmM : ordAdd (α m') j' ∈ vRank τ := hM _ hrun_mem _ hjm_run
      have hqsucc : app q (α m) = succ (ordAdd (α m') j') := by
        rw [hqeq, ordAdd_succ (hα_ord m' hm') (ord_of_mem_omega hj')]
      obtain ⟨u, huM, hαu⟩ :=
        (eq.preserves_MP1 (p := fun x => ∃ u, u ∈ vRank τ ∧ x = succ u) (fun {_ _} dx => dIsSucc dx) hαM).mpr
          ⟨ordAdd (α m') j', hjmM, hqsucc⟩
      have hu_ord : Ord u := (hα_ord m hm).mem (hαu ▸ self_mem_succ u)
      have hqu_ord : Ord (app q u) := (eq.preserves_MP1 (MP.Ord_mp cτ) huM).mp hu_ord
      have hjm_ord : Ord (ordAdd (α m') j') := ord_ordAdd (hα_ord m' hm') (ord_of_mem_omega hj')
      have hsq : succ (app q u) = succ (ordAdd (α m') j') := by
        rw [← eq.preserves_MT1 (MT.succ_mt cτ) huM, ← hαu, hqsucc]
      have hqu_eq : app q u = ordAdd (α m') j' := succ_inj_ord hqu_ord hjm_ord hsq
      have hγ0_sub_u : γ₀ ⊆ u := by
        have h1 : γ₀ ∈ succ u := hαu ▸ hγ0_αm
        rcases mem_succ.mp h1 with hlt | heq
        · exact hu_ord.mem_subset hlt
        · rw [heq]; exact fun _ w => w
      have hu_run : u ∈ runSet α := (hpred u huM hγ0_sub_u).mpr (hqu_eq ▸ hjm_run)
      exact hnot_pred m hm u hαu hu_run
  have hqα_eq : app q (α m) = α m' := by rw [hqeq, hi'0, ordAdd_zero]
  have hm_eq : m' = m := by
    rcases (ord_of_mem_omega hm').trichotomy (ord_of_mem_omega hm) with hlt | heq | hgt
    · exfalso
      have hsm'_m : succ m' ∈ succ m := by
        have hsub : succ m' ⊆ m := fun w hw => by
          rcases mem_succ.mp hw with h | rfl
          · exact (ord_of_mem_omega hm).mem_trans hlt h
          · exact hlt
        rcases ((ord_of_mem_omega (succ_mem_omega hm')).subset_iff (ord_of_mem_omega hm)).mp hsub
          with h1 | h2
        · exact mem_succ.mpr (.inl h1)
        · rw [h2]; exact self_mem_succ m
      have hmem1 : ordAdd (α m) (succ m') ∈ runSet α :=
        (mem_runSet_iff dα).mpr ⟨m, succ m', hm, hsm'_m, rfl⟩
      have hγ0_sub_add : γ₀ ⊆ ordAdd (α m) (succ m') :=
        fun w hw => ordAdd_le_left (ord_of_mem_omega (succ_mem_omega hm')) w (hγ0_sub_αm w hw)
      have hmem2 : app q (ordAdd (α m) (succ m')) ∈ runSet α :=
        (hpred _ (hadd_in_M m hm (succ m') (succ_mem_omega hm')) hγ0_sub_add).mp hmem1
      rw [hq_add_k (α m) (hα_ord m hm) hαM (succ m') (succ_mem_omega hm'), hqα_eq] at hmem2
      exact hnot_end m' hm' hmem2
    · exact heq
    · exfalso
      have hsm_m' : succ m ∈ succ m' := by
        have hsub : succ m ⊆ m' := fun w hw => by
          rcases mem_succ.mp hw with h | rfl
          · exact (ord_of_mem_omega hm').mem_trans hgt h
          · exact hgt
        rcases ((ord_of_mem_omega (succ_mem_omega hm)).subset_iff (ord_of_mem_omega hm')).mp hsub
          with h1 | h2
        · exact mem_succ.mpr (.inl h1)
        · rw [h2]; exact self_mem_succ m'
      have hmem2 : ordAdd (α m') (succ m) ∈ runSet α :=
        (mem_runSet_iff dα).mpr ⟨m', succ m, hm', hsm_m', rfl⟩
      have hγ0_sub_add : γ₀ ⊆ ordAdd (α m) (succ m) :=
        fun w hw => ordAdd_le_left (ord_of_mem_omega (succ_mem_omega hm)) w (hγ0_sub_αm w hw)
      have hmem1 : app q (ordAdd (α m) (succ m)) ∈ runSet α := by
        rw [hq_add_k (α m) (hα_ord m hm) hαM (succ m) (succ_mem_omega hm), hqα_eq]
        exact hmem2
      exact hnot_end m hm ((hpred _ (hadd_in_M m hm (succ m) (succ_mem_omega hm)) hγ0_sub_add).mpr hmem1)
  rw [hqα_eq, hm_eq]

/-! ## Section 4: Even/Odd Tail-Cutoff Encoding & Pointwise Unwinding -/

def evenOddAlpha (M : V) (β : V → V) (m : V) : V :=
  ifSet (pairSnd (app (parity V) m) = ∅)
    (app (muBlock M) m)
    (ordAdd (app (muBlock M) m) (β (pairFst (app (parity V) m))))

theorem evenOddAlpha_df {M : V} {β : V → V} (dβ : T₁ β) : T₁ (evenOddAlpha M β) := by
  intro Γ m dm
  unfold evenOddAlpha
  have dp := app_df (.par (parity V)) dm
  have dB := app_df (.par (muBlock M)) dm
  exact ifSet_df (.eq (pairSnd_df dp) (.par ∅)) dB (ordAdd_df dB (dβ (pairFst_df dp)))

theorem evenOddAlpha_props {M : V} {β : V → V}
    (oM : Ord M) (h0M : ∅ ∈ M) (hlimM : ∀ u, u ∈ M → succ u ∈ M)
    (hβ_ord : ∀ k, k ∈ omega V → Ord (β k))
    (hβ_M : ∀ k, k ∈ omega V → β k ∈ M) :
    (∀ m, m ∈ omega V → Ord (evenOddAlpha M β m)) ∧
    (∀ m, m ∈ omega V → app (muBlock M) m ⊆ evenOddAlpha M β m) ∧
    (∀ m, m ∈ omega V → evenOddAlpha M β m ∈ app (muBlock M) (succ m)) ∧
    (∀ k, k ∈ omega V → evenOddAlpha M β (app (twoMul V) k) = app (muBlock M) (app (twoMul V) k)) ∧
    (∀ k, k ∈ omega V → evenOddAlpha M β (succ (app (twoMul V) k)) =
      ordAdd (app (muBlock M) (succ (app (twoMul V) k))) (β k)) := by
  obtain ⟨hB_ord, _, _, _⟩ := muBlock_props oM h0M hlimM
  have hord : ∀ m, m ∈ omega V → Ord (evenOddAlpha M β m) := by
    intro m hm
    obtain ⟨k, hk, h | h⟩ := parity_shape m hm
    · unfold evenOddAlpha; rw [h, pairSnd_op, ifSet_pos rfl]; exact hB_ord m hm
    · unfold evenOddAlpha
      have hne : succ (∅ : V) ≠ ∅ := neEmpty_of_mem (self_mem_succ ∅)
      rw [h, pairSnd_op, pairFst_op, ifSet_neg hne]; exact ord_ordAdd (hB_ord m hm) (hβ_ord k hk)
  have hlo : ∀ m, m ∈ omega V → app (muBlock M) m ⊆ evenOddAlpha M β m := by
    intro m hm
    obtain ⟨k, hk, h | h⟩ := parity_shape m hm
    · unfold evenOddAlpha; rw [h, pairSnd_op, ifSet_pos rfl]; exact fun _ u => u
    · unfold evenOddAlpha
      have hne : succ (∅ : V) ≠ ∅ := neEmpty_of_mem (self_mem_succ ∅)
      rw [h, pairSnd_op, pairFst_op, ifSet_neg hne]; exact ordAdd_le_left (hβ_ord k hk)
  have hhi : ∀ m, m ∈ omega V → evenOddAlpha M β m ∈ app (muBlock M) (succ m) := by
    intro m hm
    obtain ⟨k, hk, h | h⟩ := parity_shape m hm
    · unfold evenOddAlpha; rw [h, pairSnd_op, ifSet_pos rfl, muBlock_succ hm]
      have h1 := ordAdd_strict_mono (a := app (muBlock M) m) oM h0M
      rwa [ordAdd_zero] at h1
    · unfold evenOddAlpha
      have hne : succ (∅ : V) ≠ ∅ := neEmpty_of_mem (self_mem_succ ∅)
      rw [h, pairSnd_op, pairFst_op, ifSet_neg hne, muBlock_succ hm]
      exact ordAdd_strict_mono oM (hβ_M k hk)
  have hev : ∀ k, k ∈ omega V →
      evenOddAlpha M β (app (twoMul V) k) = app (muBlock M) (app (twoMul V) k) := by
    intro k hk
    unfold evenOddAlpha
    rw [(parity_twoMul k hk).1, pairSnd_op, ifSet_pos rfl]
  have hodd : ∀ k, k ∈ omega V →
      evenOddAlpha M β (succ (app (twoMul V) k)) =
        ordAdd (app (muBlock M) (succ (app (twoMul V) k))) (β k) := by
    intro k hk
    have hne : succ (∅ : V) ≠ ∅ := neEmpty_of_mem (self_mem_succ ∅)
    unfold evenOddAlpha
    rw [(parity_twoMul k hk).2, pairSnd_op, pairFst_op, ifSet_neg hne]
  exact ⟨hord, hlo, hhi, hev, hodd⟩

/-- Invoking `TailPredRankBerkeleyCountableOrd δ` on `runSet (evenOddAlpha M β)` inside `ClosedLimit τ`
pins `app q M = M` and forces eventual fixity `∀ k ∈ ω, N₀ ⊆ k → app q (β k) = β k`. -/
theorem TailPredRankBerkeleyCountableOrd.evenOdd_tail_fix {δ τ M : V} {β : V → V}
    (pr : TailPredRankBerkeleyCountableOrd δ)
    (cτ : ClosedLimit τ) (hδτ : δ ∈ τ)
    (dβ : T₁ β)
    (oM : Ord M) (h0M : ∅ ∈ M) (hlimM : ∀ u, u ∈ M → succ u ∈ M)
    (hβ_ord : ∀ k, k ∈ omega V → Ord (β k))
    (hβ_M : ∀ k, k ∈ omega V → β k ∈ M)
    (hrunM : runSet (evenOddAlpha M β) ∈ vRank τ) :
    ∃ q N₀, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      N₀ ∈ omega V ∧ app q M = M ∧
      (∀ k, k ∈ omega V → N₀ ⊆ k → app q (β k) = β k) := by
  let α := evenOddAlpha M β
  have dα : T₁ α := evenOddAlpha_df dβ
  obtain ⟨hα_ord, hα_lo, hα_hi, hα_ev, hα_odd⟩ := evenOddAlpha_props oM h0M hlimM hβ_ord hβ_M
  obtain ⟨hB_ord, _, _, _⟩ := muBlock_props oM h0M hlimM
  have hcount : IsCountableOrdSet (runSet α) :=
    runSet_countable dα oM h0M hlimM hα_ord hα_lo hα_hi
  have hlim_sup := runSet_limit_sup dα oM h0M hlimM hα_ord hα_lo hα_hi
  obtain ⟨q, γ₀, eq, hcrit, hγ₀, hpred⟩ := pr.2 (runSet α) hcount hlim_sup τ cτ hδτ hrunM
  obtain ⟨N₀, hN₀, htail⟩ :=
    runSet_tail_fixed cτ dα oM h0M hlimM hα_ord hα_lo hα_hi hrunM eq hγ₀ hpred
  have hM_tr := trans_vRank cτ.ord
  have hB_in_τ : ∀ n, n ∈ omega V → app (muBlock M) n ∈ τ := by
    intro n hn
    have hαn_run : α n ∈ runSet α := (mem_runSet_iff dα).mpr ⟨n, ∅, hn,
      ord_empty.mem_of_subset_ne (ord_of_mem_omega hn).succ
        (fun _ u => (not_mem_empty _ u).elim) (neEmpty_of_mem (self_mem_succ n)).symm,
      (ordAdd_zero (α n)).symm⟩
    have hαn_τ : α n ∈ τ := (cτ.ord_mem_iff (hα_ord n hn)).mp (hM_tr _ hrunM _ hαn_run)
    exact cτ.ord.subset_mem (hB_ord n hn) hαn_τ (hα_lo n hn)
  have hM_τ : M ∈ τ := by
    have h0 := hB_in_τ ∅ empty_mem_omega
    rwa [muBlock_zero] at h0
  have hM_vR : M ∈ vRank τ := ord_mem_vRank cτ.ord hM_τ
  have oqM : Ord (app q M) := (eq.preserves_MP1 (MP.Ord_mp cτ) hM_vR).mp oM
  have hqB_map : ∀ n, n ∈ omega V → app q (app (muBlock M) n) = app (muBlock (app q M)) n := by
    refine omega_induction
      (fun n => app q (app (muBlock M) n) = app (muBlock (app q M)) n)
      (by definable) ?_ ?_
    · rw [muBlock_zero, muBlock_zero]
    · intro n hn ih
      rw [muBlock_succ hn,
        eq.ordAdd_map cτ (hB_ord n hn) oM (ord_mem_vRank cτ.ord (hB_in_τ n hn)) hM_vR,
        ih, muBlock_succ hn]
  have hm₀_ω : app (twoMul V) N₀ ∈ omega V := twoMul_mem_omega N₀ hN₀
  have hfix_ev0 : app (muBlock (app q M)) (app (twoMul V) N₀) =
      app (muBlock M) (app (twoMul V) N₀) := by
    rw [← hqB_map _ hm₀_ω, ← hα_ev N₀ hN₀]
    exact htail (app (twoMul V) N₀) hm₀_ω (le_twoMul N₀ hN₀)
  have hfixM : app q M = M := by
    rcases oqM.trichotomy oM with hlt | heq | hgt
    · have h1 := muBlock_strict_mono_left oqM oM hlt (app (twoMul V) N₀) hm₀_ω
      rw [hfix_ev0] at h1
      exact (mem_not_self _ h1).elim
    · exact heq
    · have h1 := muBlock_strict_mono_left oM oqM hgt (app (twoMul V) N₀) hm₀_ω
      rw [hfix_ev0] at h1
      exact (mem_not_self _ h1).elim
  have hfixB : ∀ n, n ∈ omega V → app q (app (muBlock M) n) = app (muBlock M) n := by
    intro n hn; rw [hqB_map n hn, hfixM]
  refine ⟨q, N₀, eq, hcrit, hN₀, hfixM, fun k hk hN₀k => ?_⟩
  have h2k_ω : app (twoMul V) k ∈ omega V := twoMul_mem_omega k hk
  have hm₁_ω : succ (app (twoMul V) k) ∈ omega V := succ_mem_omega h2k_ω
  have hN₀_m₁ : N₀ ⊆ succ (app (twoMul V) k) := fun w hw =>
    mem_succ.mpr (.inl (le_twoMul k hk w (hN₀k w hw)))
  have hodd_fix := htail (succ (app (twoMul V) k)) hm₁_ω hN₀_m₁
  have hβk_vR : β k ∈ vRank τ := ord_mem_vRank cτ.ord (cτ.ord.mem_trans hM_τ (hβ_M k hk))
  have oqβk : Ord (app q (β k)) := (eq.preserves_MP1 (MP.Ord_mp cτ) hβk_vR).mp (hβ_ord k hk)
  change app q (evenOddAlpha M β (succ (app (twoMul V) k))) =
    evenOddAlpha M β (succ (app (twoMul V) k)) at hodd_fix
  rw [hα_odd k hk,
    eq.ordAdd_map cτ (hB_ord _ hm₁_ω) (hβ_ord k hk)
      (ord_mem_vRank cτ.ord (hB_in_τ _ hm₁_ω)) hβk_vR,
    hfixB _ hm₁_ω] at hodd_fix
  exact ordAdd_left_cancel oqβk (hβ_ord k hk) hodd_fix

/-! ## Section 5: Call #1 (`two_maps`), Call #2 (`localWitness`), & Main Refutations -/

theorem TailPredRankBerkeleyCountableOrd.two_maps {δ : V}
    (pr : TailPredRankBerkeleyCountableOrd δ) :
    ∃ h d e : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ Landing h d ∧ Landing h e ∧
      app d h ∈ app e h ∧ (∀ x, x ∈ δ → app d x = app e x) := by
  have od : Ord δ := pr.1
  let H := recGraph δ (fun x y => x ∈ y) (nextTest δ (F_land δ))
  have dfF : T₂ (F_land δ) := F_land_df δ
  have dH : T₁ (app H) := by definable
  have hH_rec : ∀ i, i ∈ δ → app H i = nextTest δ (F_land δ) i H := fun i hi =>
    (mem_wfOn δ).rec_eq (by definable) (nextTest_def δ dfF) (nextTest_local od dfF) hi
  have hH_spec : ∀ i, i ∈ δ → Ord (app H i) ∧ Thin (app H i) ∧ δ ∈ app H i ∧
      ∀ x, x ∈ i → ∀ z, z ∈ funcs δ δ → Ord (F_land δ (app H x) z) → F_land δ (app H x) z ∈ app H i := by
    intro i hi
    rw [hH_rec i hi]
    let B := fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)
    have db : T₁ B := by unfold B; definable
    obtain ⟨o, t, cover⟩ := past_spec (fun _ ha => exists_thin_above ha) (bin (up δ δ) (un (repl i B)))
    refine ⟨o, t, cover _ od (mem_bin.mpr (.inl (mem_up.mpr (.inl rfl)))), ?_⟩
    intro x hx z hz ofv
    have dz : T₁ (F_land δ (app H x)) := by definable
    exact cover _ ofv (mem_bin.mpr (.inr (mem_un.mpr
      ⟨B x, (mem_repl db).mpr ⟨x, hx, rfl⟩, (mem_repl dz).mpr ⟨z, hz, rfl⟩⟩)))
  let θ := aboveSet (repl δ (app H))
  have oθ : Ord θ := ord_aboveSet _
  have hH_in_θ : ∀ i, i ∈ δ → app H i ∈ θ := fun i hi =>
    mem_aboveSet (hH_spec i hi).1 ((mem_repl dH).mpr ⟨i, hi, rfl⟩)
  let M_lim := ordAdd (succ δ) (omega V)
  have oM_lim : Ord M_lim := ord_ordAdd od.succ ord_omega
  have hδ_Mlim : δ ∈ M_lim := ordAdd_le_left ord_omega δ (self_mem_succ δ)
  have h0_Mlim : (∅ : V) ∈ M_lim :=
    ord_empty.mem_of_subset_ne oM_lim (fun _ u => (not_mem_empty _ u).elim)
      (neEmpty_of_mem hδ_Mlim).symm
  have hlim_Mlim : ∀ u, u ∈ M_lim → succ u ∈ M_lim :=
    ordAdd_limit_right od.succ ord_omega empty_mem_omega (fun _ u => succ_mem_omega u)
  let α1 := evenOddAlpha M_lim (fun _ => δ)
  have dconst : T₁ (fun _ : V => δ) := by definable
  have dα1 : T₁ α1 := evenOddAlpha_df dconst
  obtain ⟨hα1_ord, hα1_lo, hα1_hi, _, _⟩ :=
    evenOddAlpha_props oM_lim h0_Mlim hlim_Mlim (fun _ _ => od) (fun _ _ => hδ_Mlim)
  have hA1_cnt : IsCountableOrdSet (runSet α1) :=
    runSet_countable dα1 oM_lim h0_Mlim hlim_Mlim hα1_ord hα1_lo hα1_hi
  let topOrd := bin (succ θ) (succ (aboveSet (runSet α1)))
  have otop : Ord topOrd := ord_bin oθ.succ (ord_aboveSet (runSet α1)).succ
  obtain ⟨ζ, cζ, htopζ, hextra⟩ := exists_closedLimit_above otop
    (extraLand δ) (extraLand_df δ) (fun β _ => ord_extraLand δ β)
  have hM := trans_vRank cζ.ord
  have hθζ : θ ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ θ)))
  have hθM : θ ∈ vRank ζ := ord_mem_vRank cζ.ord hθζ
  have habv1ζ : aboveSet (runSet α1) ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (self_mem_succ _)))
  have hA1_sub : runSet α1 ⊆ aboveSet (runSet α1) :=
    fun y hy => mem_aboveSet (hA1_cnt.1 y hy) hy
  have hA1_M : runSet α1 ∈ vRank ζ := cζ.sub_mem (ord_mem_vRank cζ.ord habv1ζ) hA1_sub
  have hδζ : δ ∈ ζ := by
    have hα0_run : α1 ∅ ∈ runSet α1 := (mem_runSet_iff dα1).mpr ⟨∅, ∅, empty_mem_omega,
      self_mem_succ ∅, (ordAdd_zero _).symm⟩
    have hα0_ζ : α1 ∅ ∈ ζ := cζ.ord.mem_trans habv1ζ (hA1_sub _ hα0_run)
    have hMlim_sub : M_lim ⊆ α1 ∅ := by
      have h0 := hα1_lo ∅ empty_mem_omega
      rwa [muBlock_zero] at h0
    exact cζ.ord.mem_trans (cζ.ord.subset_mem oM_lim hα0_ζ hMlim_sub) hδ_Mlim
  have hδM : δ ∈ vRank ζ := ord_mem_vRank cζ.ord hδζ
  have hHM : H ∈ vRank ζ := by
    have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
      (by definable) (nextTest_def δ dfF)
    have hfun : IsFun H δ θ := by
      refine ⟨?_, hH_in_θ⟩
      apply ext; intro z; unfold H recGraph
      rw [mem_graph drv, mem_graph (by definable)]
      exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph drv hx]
    exact hM _ (cζ.funcs_mem hδM hθM) _ (mem_funcs.mpr hfun)
  have hH_op : ∀ x y, op x y ∈ H ↔ x ∈ δ ∧ y = app H x := by
    have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
      (by definable) (nextTest_def δ dfF)
    intro x y; unfold H recGraph; rw [mem_graph drv]
    constructor
    · rintro ⟨u, hu, heq⟩; obtain ⟨rfl, rfl⟩ := op_inj heq
      exact ⟨hu, (app_graph drv hu).symm⟩
    · rintro ⟨hx, rfl⟩; exact ⟨x, hx, by rw [app_graph drv hx]⟩
  have hH_is : IsTestSeqO (vRank ζ) δ H := by
    refine ⟨fun w hw => ?_, fun i hi => ?_⟩
    · have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
        (by definable) (nextTest_def δ dfF)
      obtain ⟨x, hx, rfl⟩ := (mem_graph drv).mp hw
      exact ⟨x, hx, _, (op_parts hM (hM _ hHM _ hw)).2, rfl⟩
    · have hiH := hH_spec i hi
      have hHiM : app H i ∈ vRank ζ := hM _ hθM _ (hH_in_θ i hi)
      let Bi := bin (up δ δ) (un (repl i (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z))))
      have hBi_sub : Bi ⊆ app H i := by
        intro u hu
        rcases mem_bin.mp hu with h1 | h2
        · rcases mem_up.mp h1 with rfl | rfl <;> exact hiH.2.2.1
        · obtain ⟨S, hS, huS⟩ := mem_un.mp h2
          have db : T₁ (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)) := by definable
          obtain ⟨x, hx, rfl⟩ := (mem_repl db).mp hS
          have dz : T₁ (F_land δ (app H x)) := by definable
          obtain ⟨z, hz, rfl⟩ := (mem_repl dz).mp huS
          exact hiH.2.2.2 x hx z hz (ord_F_land δ (app H x) z)
      have hBiM : Bi ∈ vRank ζ := cζ.sub_mem hHiM hBi_sub
      refine ⟨app H i, hHiM, (hH_op i _).mpr ⟨hi, rfl⟩,
        fun h' _ hh' => ((hH_op i h').mp hh').2, hiH.1, Bi, hBiM, fun u _ => ?_, hH_rec i hi⟩
      unfold Bi; rw [mem_bin, mem_up, mem_un]
      have db : T₁ (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)) := by definable
      constructor
      · rintro ((rfl | rfl) | ⟨S, hS, huS⟩)
        · exact .inl rfl
        · exact .inl rfl
        · obtain ⟨x, hx, rfl⟩ := (mem_repl db).mp hS
          have dz : T₁ (F_land δ (app H x)) := by definable
          obtain ⟨z, hz, rfl⟩ := (mem_repl dz).mp huS
          have hxδ := od.mem_trans hi hx
          have hfl := IsFLandO_iff_eq cζ (k := F_land δ (app H x) z) hextra (hH_spec x hxδ).1
            (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)
          exact .inr ⟨x, hx, z, hz, hfl.2.mpr rfl⟩
      · rintro (rfl | ⟨x, hx, z, hz, hfl⟩)
        · exact .inl (.inl rfl)
        · have hxδ := od.mem_trans hi hx
          have heq := (IsFLandO_iff_eq cζ (k := u) hextra (hH_spec x hxδ).1
            (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)).2.mp hfl
          subst heq
          have dz : T₁ (F_land δ (app H x)) := by definable
          exact .inr ⟨_, (mem_repl db).mpr ⟨x, hx, rfl⟩, (mem_repl dz).mpr ⟨z, hz, rfl⟩⟩
  have hH_uniq : ∀ g, g ∈ vRank ζ → IsTestSeqO (vRank ζ) δ g → g = H := by
    intro g hgM ⟨hg_dom, hg_step⟩
    have hval : ∀ i, i ∈ δ → app g i = app H i := by
      refine od.induction (fun i => app g i = app H i) (by definable) ?_
      intro i hi ih
      obtain ⟨h, hhM, hoph, huniq, _, B, hBM, hBspec, hpast⟩ := hg_step i hi
      have hgi_eq : app g i = h := by
        unfold app
        exact desc_eq (x := h) hoph fun w hw => huniq w (op_parts hM (hM _ hgM _ hw)).2 hw
      let Bi := bin (up δ δ) (un (repl i (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z))))
      have hBi_eq : B = Bi := by
        apply ext; intro u
        have db : T₁ (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)) := by definable
        have hBi_mem : u ∈ Bi ↔ u = δ ∨ ∃ x, x ∈ i ∧ ∃ z, z ∈ funcs δ δ ∧ u = F_land δ (app H x) z := by
          unfold Bi; rw [mem_bin, mem_up, mem_un]
          constructor
          · rintro ((rfl | rfl) | ⟨S, hS, huS⟩)
            · exact .inl rfl
            · exact .inl rfl
            · obtain ⟨x, hx, rfl⟩ := (mem_repl db).mp hS
              have dz : T₁ (F_land δ (app H x)) := by definable
              obtain ⟨z, hz, rfl⟩ := (mem_repl dz).mp huS
              exact .inr ⟨x, hx, z, hz, rfl⟩
          · rintro (rfl | ⟨x, hx, z, hz, rfl⟩)
            · exact .inl (.inl rfl)
            · have dz : T₁ (F_land δ (app H x)) := by definable
              exact .inr ⟨_, (mem_repl db).mpr ⟨x, hx, rfl⟩, (mem_repl dz).mpr ⟨z, hz, rfl⟩⟩
        constructor
        · intro huB
          have huM : u ∈ vRank ζ := hM _ hBM _ huB
          rcases (hBspec u huM).mp huB with heq | ⟨x, hx, z, hz, hfl⟩
          · exact hBi_mem.mpr (.inl heq)
          · rw [ih x hx] at hfl
            have hxδ := od.mem_trans hi hx
            have heq := (IsFLandO_iff_eq cζ (k := u) hextra (hH_spec x hxδ).1
              (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)).2.mp hfl
            exact hBi_mem.mpr (.inr ⟨x, hx, z, hz, heq⟩)
        · intro huBi
          rcases hBi_mem.mp huBi with heq | ⟨x, hx, z, hz, rfl⟩
          · rw [heq]; exact (hBspec δ hδM).mpr (.inl rfl)
          · have hxδ := od.mem_trans hi hx
            have hfl := IsFLandO_iff_eq cζ (k := F_land δ (app H x) z) hextra (hH_spec x hxδ).1
              (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)
            exact (hBspec _ hfl.1).mpr (.inr ⟨x, hx, z, hz, by rw [ih x hx]; exact hfl.2.mpr rfl⟩)
      rw [hgi_eq, hpast, hBi_eq, hH_rec i hi]
      rfl
    apply ext; intro w
    constructor
    · intro hw
      obtain ⟨i, hi, h, hhM, rfl⟩ := hg_dom w hw
      obtain ⟨h0, _, hoph0, huniq0, _⟩ := hg_step i hi
      have heq1 : h = h0 := huniq0 h hhM hw
      have heq2 : app g i = h0 := desc_eq (x := h0) hoph0
        fun u hu => huniq0 u (op_parts hM (hM _ hgM _ hu)).2 hu
      rw [heq1, ← heq2, hval i hi]
      exact (hH_op i _).mpr ⟨hi, rfl⟩
    · intro hw
      obtain ⟨i, hi, heq⟩ := (mem_graph (@defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
        (by definable) (nextTest_def δ dfF))).mp hw
      have hw' : w = op i (app H i) := by
        rw [heq]; congr 1
        exact (app_graph (@defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
          (by definable) (nextTest_def δ dfF)) hi).symm
      rw [hw', ← hval i hi]
      obtain ⟨h0, _, hoph0, huniq0, _⟩ := hg_step i hi
      have heq2 : app g i = h0 := desc_eq (x := h0) hoph0
        fun u hu => huniq0 u (op_parts hM (hM _ hgM _ hu)).2 hu
      rwa [heq2]
  obtain ⟨j, N₀, ej, ⟨c, cp, hcδ⟩, hN₀, _, htail⟩ :=
    pr.evenOdd_tail_fix cζ hδζ dconst oM_lim h0_Mlim hlim_Mlim (fun _ _ => od) (fun _ _ => hδ_Mlim) hA1_M
  have hfixδ : app j δ = δ := htail N₀ hN₀ (fun _ u => u)
  have hfixH : app j H = H := by
    have h1 := (ej.preserves_MP2 (MP.IsTestSeqO_mp cζ) hδM hHM).mp hH_is
    rw [hfixδ] at h1
    exact hH_uniq (app j H) (ej.1.app hHM) h1
  have actδ := ej.action_of_closedLimit cζ hδM hfixδ
  have hcc : c ∈ app j c := (actδ.increasing od hcδ).resolve_left (Ne.symm cp.2.1)
  obtain ⟨oh, th, dh, _⟩ := hH_spec c hcδ
  have hhM : app H c ∈ vRank ζ := hM _ hθM _ (hH_in_θ c hcδ)
  have pj : Landing (app H c) j := ej.landing_of_closedLimit cζ oh hhM th
  have bad : app j (app H c) ≠ F_land δ (app H c) (graph δ (app j)) := by
    intro heq
    have hev : app H (app j c) = F_land δ (app H c) (graph δ (app j)) := by
      have h1 := ej.preserves_MT2 (MT.app_mt cζ) hHM (hM _ hδM _ hcδ)
      rw [hfixH] at h1
      exact h1.symm.trans heq
    have hz : graph δ (app j) ∈ funcs δ δ :=
      mem_funcs.mpr (isFun_graph (by definable) actδ.ord)
    have all := hH_spec (app j c) (actδ.ord c hcδ)
    have ofv : Ord (F_land δ (app H c) (graph δ (app j))) := hev ▸ all.1
    have hlt := all.2.2.2 c hcc (graph δ (app j)) hz ofv
    rw [← hev] at hlt
    exact mem_not_self _ hlt
  let h := app H c
  have wit : ∃ i : V, Landing h i ∧ graph δ (app i) = graph δ (app j) ∧ app i h ≠ app j h := by
    apply Classical.byContradiction
    intro hn
    apply bad
    symm
    unfold F_land
    apply desc_eq ⟨j, pj, rfl, rfl⟩
    rintro k ⟨i, pi, eq, rfl⟩
    exact Classical.byContradiction fun ne => hn ⟨i, pi, eq, ne⟩
  obtain ⟨i, pi, eq, ne⟩ := wit
  have matchOn : ∀ x, x ∈ δ → app i x = app j x := by
    intro x hx
    have di : T₁ (app i) := by definable
    have dj : T₁ (app j) := by definable
    rw [← app_graph di hx, eq, app_graph dj hx]
  rcases pi.ord.trichotomy pj.ord with lt | same | gt
  · exact ⟨h, i, j, oh, th, dh, pi, pj, lt, matchOn⟩
  · exact (ne same).elim
  · exact ⟨h, j, i, oh, th, dh, pj, pi, gt, fun x hx => (matchOn x hx).symm⟩

theorem TailPredRankBerkeleyCountableOrd.localWitness {δ h s : V}
    (pr : TailPredRankBerkeleyCountableOrd δ)
    (oh : Ord h) (th : Thin h) (dh : δ ∈ h) (ls : ListAt h s)
    (each : ∀ n, n ∈ omega V → app s n ∈ KW h h) :
    row h s ∈ δ ∧ ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
      LocalGood h t ∧ Pass h s t ∧ app t (row h s) ≠ row h s := by
  have od : Ord δ := pr.1
  obtain ⟨h', oh', th', hh'⟩ := exists_thin_above oh
  have hbound : IsFun (kRank h h) (KW h h) h' := th.bound oh th' oh' hh'
  have hrk_mem : ∀ n, n ∈ omega V → app (kRank h h) (app s n) ∈ h' := fun n hn =>
    hbound.app (each n hn)
  let seqFn : V → V := fun n =>
    ifSet (n = ∅) h (app (kRank h h) (app s (gPred1 n)))
  have dseqFn : T₁ seqFn := by unfold seqFn gPred1; definable
  have hseq0 : seqFn ∅ = h := by unfold seqFn; rw [ifSet_pos rfl]
  have hseqS : ∀ k, k ∈ omega V → seqFn (succ k) = app (kRank h h) (app s k) := by
    intro k hk
    have hne : succ k ≠ ∅ := neEmpty_of_mem (self_mem_succ k)
    unfold seqFn; rw [ifSet_neg hne, gPred1_succ hk]
  have hseq_mem : ∀ n, n ∈ omega V → seqFn n ∈ h' := by
    refine omega_induction (fun n => seqFn n ∈ h') (by definable) ?_ ?_
    · rw [hseq0]; exact hh'
    · intro k hk _; rw [hseqS k hk]; exact hrk_mem k hk
  let fSeq := graph (omega V) seqFn
  have hfSeq_app0 : app fSeq ∅ = h := by rw [app_graph dseqFn empty_mem_omega, hseq0]
  have hfSeq_appS : ∀ k, k ∈ omega V → app fSeq (succ k) = app (kRank h h) (app s k) := by
    intro k hk; rw [app_graph dseqFn (succ_mem_omega hk), hseqS k hk]
  have hfSeq_mem : ∀ n, n ∈ omega V → app fSeq n ∈ h' := by
    intro n hn; rw [app_graph dseqFn hn]; exact hseq_mem n hn
  have hfSeq_ord : ∀ n, n ∈ omega V → Ord (app fSeq n) :=
    fun n hn => oh'.mem (hfSeq_mem n hn)
  let β := betaVal h' fSeq
  have dβ : T₁ β := betaVal_df h' fSeq
  have hβ_ord : ∀ k, k ∈ omega V → Ord (β k) := ord_betaVal oh' hfSeq_ord
  let B := repl (omega V) β
  let M_lim := ordAdd (succ (bin (aboveSet B) h')) (omega V)
  have oM_lim : Ord M_lim := ord_ordAdd (ord_bin (ord_aboveSet B) oh').succ ord_omega
  have hβ_in_Mlim : ∀ k, k ∈ omega V → β k ∈ M_lim := fun k hk =>
    ordAdd_le_left ord_omega _ (mem_succ.mpr (.inl (mem_bin.mpr (.inl
      (mem_aboveSet (hβ_ord k hk) ((mem_repl dβ).mpr ⟨k, hk, rfl⟩))))))
  have hh'_Mlim : h' ∈ M_lim :=
    ordAdd_le_left ord_omega h'
      ((ord_bin (ord_aboveSet B) oh').succ.subset_mem oh' (self_mem_succ _)
        (fun _ w => mem_bin.mpr (.inr w)))
  have h0_Mlim : (∅ : V) ∈ M_lim :=
    ord_empty.mem_of_subset_ne oM_lim (fun _ u => (not_mem_empty _ u).elim)
      (neEmpty_of_mem hh'_Mlim).symm
  have hlim_Mlim : ∀ u, u ∈ M_lim → succ u ∈ M_lim :=
    ordAdd_limit_right (ord_bin (ord_aboveSet B) oh').succ ord_omega
      empty_mem_omega (fun _ u => succ_mem_omega u)
  let α2 := evenOddAlpha M_lim β
  have dα2 : T₁ α2 := evenOddAlpha_df dβ
  obtain ⟨hα2_ord, hα2_lo, hα2_hi, _, _⟩ :=
    evenOddAlpha_props oM_lim h0_Mlim hlim_Mlim hβ_ord hβ_in_Mlim
  have hA2_cnt : IsCountableOrdSet (runSet α2) :=
    runSet_countable dα2 oM_lim h0_Mlim hlim_Mlim hα2_ord hα2_lo hα2_hi
  let topOrd := bin (succ (aboveSet (runSet α2))) (succ (succ h'))
  have otop : Ord topOrd := ord_bin (ord_aboveSet (runSet α2)).succ oh'.succ.succ
  obtain ⟨ζ, cζ, htopζ, _⟩ := exists_closedLimit_above otop
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have habv2ζ : aboveSet (runSet α2) ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ _)))
  have hsh'ζ : succ h' ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (self_mem_succ _)))
  have hh'ζ : h' ∈ ζ := cζ.ord.mem_trans hsh'ζ (self_mem_succ h')
  have hhζ : h ∈ ζ := cζ.ord.mem_trans hh'ζ hh'
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans hhζ dh
  have hh'M : h' ∈ vRank ζ := ord_mem_vRank cζ.ord hh'ζ
  have hhM : h ∈ vRank ζ := ord_mem_vRank cζ.ord hhζ
  have hA2_sub : runSet α2 ⊆ aboveSet (runSet α2) :=
    fun y hy => mem_aboveSet (hA2_cnt.1 y hy) hy
  have hA2_M : runSet α2 ∈ vRank ζ := cζ.sub_mem (ord_mem_vRank cζ.ord habv2ζ) hA2_sub
  have hMlim_ζ : M_lim ∈ ζ := by
    have hα0_run : α2 ∅ ∈ runSet α2 := (mem_runSet_iff dα2).mpr ⟨∅, ∅, empty_mem_omega,
      self_mem_succ ∅, (ordAdd_zero _).symm⟩
    have hα0_ζ : α2 ∅ ∈ ζ := cζ.ord.mem_trans habv2ζ (hA2_sub _ hα0_run)
    have hsub : M_lim ⊆ α2 ∅ := by
      have h0 := hα2_lo ∅ empty_mem_omega
      rwa [muBlock_zero] at h0
    exact cζ.ord.subset_mem oM_lim hα0_ζ hsub
  have hβ_in_ζ : ∀ k, k ∈ omega V → β k ∈ ζ :=
    fun k hk => cζ.ord.mem_trans hMlim_ζ (hβ_in_Mlim k hk)
  have hfSeq_in_ζ : ∀ n, n ∈ omega V → app fSeq n ∈ ζ :=
    fun n hn => cζ.ord.mem_trans hh'ζ (hfSeq_mem n hn)
  obtain ⟨j, N₀, ej, ⟨c, cp, hcδ⟩, hN₀, _, htail⟩ :=
    pr.evenOdd_tail_fix cζ hδζ dβ oM_lim h0_Mlim hlim_Mlim hβ_ord hβ_in_Mlim hA2_M
  have hfixN₀ : app j (β N₀) = β N₀ := htail N₀ hN₀ (fun _ u => u)
  obtain ⟨hfixh', hfix_at_0⟩ :=
    betaVal_fixed_downward cζ ej oh' hh'ζ hfSeq_ord hfSeq_in_ζ hβ_in_ζ N₀ hN₀ hfixN₀
  have hfixh : app j h = h := by
    have h0 := hfix_at_0 ∅ empty_mem_omega (fun _ u => (not_mem_empty _ u).elim)
    rwa [hfSeq_app0] at h0
  have hfix_rk : ∀ k, k ∈ omega V →
      app j (app (kRank h h) (app s k)) = app (kRank h h) (app s k) := by
    intro k hk
    let n := bin (succ k) N₀
    have hn : n ∈ omega V := mem_bin_ord ord_omega (succ_mem_omega hk) hN₀
    have hN₀n : N₀ ⊆ n := fun _ u => mem_bin.mpr (.inr u)
    have hskn : succ k ⊆ n := fun _ u => mem_bin.mpr (.inl u)
    have hfix_n : app j (β n) = β n := htail n hn hN₀n
    have h1 := (betaVal_fixed_downward cζ ej oh' hh'ζ hfSeq_ord hfSeq_in_ζ hβ_in_ζ n hn hfix_n).2
      (succ k) (succ_mem_omega hk) hskn
    rwa [hfSeq_appS k hk] at h1
  have hfix_sh' : app j (succ h') = succ h' := by
    rw [ej.preserves_MT1 (MT.succ_mt cζ) hh'M, hfixh']
  have act' := ej.action_of_closedLimit cζ (cζ.succ_mem hh'M) hfix_sh'
  have tst := act'.tests oh'.succ (agree_refl _ _) (mem_succ.mpr (.inl hh')) hfixh
  have hfix_s : app j s = s := by
    apply tst.2 s ls
    intro k hk
    exact tst.fixed oh (th.kwf oh) (each k hk) (mem_succ.mpr (.inl (hrk_mem k hk))) (hfix_rk k hk)
  have hfix_sh : app j (succ h) = succ h := by
    rw [ej.preserves_MT1 (MT.succ_mt cζ) hhM, hfixh]
  have m : LowerMap (succ h) (localRecord (succ h)) j :=
    ej.lowerMap_of_closedLimit cζ oh.succ (cζ.succ_mem hhM) hfix_sh
  let f := graph (arena (succ h)) (app j)
  have d : T₁ (app j) := by definable
  have r : Agree (succ h) j f := fun _ hi => app_graph d hi
  have ht : f ∈ funcs (arena (succ h)) (arena (succ h)) :=
    mem_funcs.mpr (isFun_graph d m.closed)
  have hh := self_mem_succ h
  have live := (m.good oh.succ hh hfixh r).toRowGood oh
  have pass := m.passing oh.succ hh hfixh r (th.kwf oh) ls each hfix_s
  have hch := oh.mem_trans dh hcδ
  have moved : app f c ≠ c := by
    rw [r c (arena_ord oh.succ (oh.succ.mem_trans hh hch))]
    exact cp.2.1
  obtain ⟨mem, le⟩ := row_min oh ls (mem_rowMoves.mpr ⟨hch, f, ht, live, pass, moved⟩)
  obtain ⟨hr, w⟩ := mem_rowMoves.mp mem
  exact ⟨od.subset_mem (oh.mem hr) hcδ le, w⟩

theorem no_tailPredRankBerkeleyCountableOrd :
    ¬ ∃ δ : V, TailPredRankBerkeleyCountableOrd δ := by
  rintro ⟨δ, pr⟩
  obtain ⟨h, d, e, oh, th, dh, md, me, kl, agree⟩ := pr.two_maps
  obtain ⟨b, s, w⟩ := build_series md me kl
  obtain ⟨xd, t, ht, g, pass, moved⟩ := pr.localWitness oh th dh w.list w.each
  have xh := oh.mem_trans dh xd
  have keep := w.fixes_move md me kl ht g pass xh
  rw [agree _ xd] at keep
  have val := (me.2.2.2.2.2 t ht g).2.2 _ xh
  have l := g.low _ xh
  have step := l.2.resolve_left (Ne.symm moved)
  have strict := me.2.2.2.1 _ xh _ l.1 step
  rw [val, keep] at strict
  exact mem_not_self _ strict

end

/-- First-order `ZF` theorem: in every model `m : ModelsZFAxioms V` of the first-order axioms of
`ZF` (including nonstandard models, zero `AC`/`DC`/`KM`), no ordinal satisfies
`TailPredRankBerkeleyCountableOrd δ`. -/
theorem ModelsZFAxioms.no_tailPredRankBerkeleyCountableOrd {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, TailPredRankBerkeleyCountableOrd δ := by
  letI := m.modelsZF.interface
  exact Bk.no_tailPredRankBerkeleyCountableOrd

end Bk

#print axioms Bk.PredRankBerkeleyCountableOrd.toTailPred
#print axioms Bk.muBlock_strict_mono_left
#print axioms Bk.runSet_tail_fixed
#print axioms Bk.no_tailPredRankBerkeleyCountableOrd
#print axioms Bk.ModelsZFAxioms.no_tailPredRankBerkeleyCountableOrd
