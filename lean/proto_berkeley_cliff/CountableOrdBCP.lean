import OrdOmegaProtoBerkeley

/-!
# Route T1 Theorem B2: Pure First-Order `ZF` Refutation of Bounded-Critical-Point
# Rank Embeddings on Countable Sets of Ordinals (`[Ord]^ω`)

Formalizes **Theorem B2(1)–(2)** directly in `[ZF V]` and lifted to every first-order
model `m : ModelsZFAxioms V` of `ZF` (zero `AC`/`DC`/`KM`, zero `sorry`, zero custom axioms,
`-DwarningAsError=true`, `leanchecker --fresh` verified):

1. **`IsCountableOrdSet X`**: Every element of `X` is an ordinal and there exists a bijection
   `f : ω ↔ X` (literally `X ∈ [Ord]^ω`, countably infinite sets of ordinals).
2. **`BoundedCritCountableOrd δ`**: For every `X ∈ [Ord]^ω` and every `ClosedLimit τ` with
   `δ ∈ τ` and `X ∈ vRank τ`, there is `q : V_τ ≺ V_τ` with `crit(q) < δ` and `q(X) = X`.
   (Refuting this `ClosedLimit`-restricted form is strictly stronger than refuting the
   all-limit-ordinal form.)
3. **`PredRankBerkeleyCountableOrd δ`**: Strictly weaker atomic predicate-preserving form:
   for every `A ∈ [Ord]^ω` and every `ClosedLimit τ` with `δ ∈ τ` and `A ∈ vRank τ`, there
   is `q : V_τ ≺ V_τ` with `crit(q) < δ` and `∀ y ∈ V_τ, y ∈ A ↔ q(y) ∈ A`.
   - Note: `BoundedCritCountableOrd δ → PredRankBerkeleyCountableOrd δ` directly via
     elementarity of `q` on `V_τ` (and full `(V_τ, ∈, A) ≺ (V_τ, ∈, A)` elementarity
     likewise forces `q(A) = A` by extensionality in `V_τ`).
   - Using an explicit consecutive-run encoding `runSet α = {α_m + i : m ∈ ω, i ≤ m} ∈ [Ord]^ω`
     (via a triangular enumeration `tri : ω ↔ {(m, i) : i ≤ m}`), any elementary
     `q : V_τ ≺ V_τ` preserving `y ∈ runSet α ↔ q(y) ∈ runSet α` is forced to fix every
     `α_m` pointwise (`runSet_pointwise_fixed`), driving both Call #1 (`two_maps`) and
     Call #2 (`localWitness`) to an unconditional contradiction in pure `ZF`.

Main lifted theorems:
- `Bk.no_boundedCritCountableOrd` & `Bk.ModelsZFAxioms.no_boundedCritCountableOrd`
- `Bk.no_predRankBerkeleyCountableOrd` & `Bk.ModelsZFAxioms.no_predRankBerkeleyCountableOrd`
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## Section 1: Core Definitions (`Bij`, `IsCountableOrdSet`, `BoundedCritCountableOrd`, `PredRankBerkeleyCountableOrd`) -/

/-- `f` is a bijection from `a` onto `b` (`IsFun f a b`, injective on `a`, surjective onto `b`). -/
def Bij (f a b : V) : Prop :=
  IsFun f a b ∧
  (∀ x y, x ∈ a → y ∈ a → app f x = app f y → x = y) ∧
  (∀ y, y ∈ b → ∃ x, x ∈ a ∧ app f x = y)

/-- `X` is a countably infinite set of ordinals (`X ∈ [Ord]^ω`): every element of `X` is an
ordinal, and `X` is in bijection with `omega V`. -/
def IsCountableOrdSet (X : V) : Prop :=
  (∀ y, y ∈ X → Ord y) ∧ ∃ f, Bij f (omega V) X

/-- **Bounded-Critical-Point Rank Embeddings on `[Ord]^ω` (`BCP_rank([Ord]^ω)`):**
Restricted to `ClosedLimit τ` (strictly weaker as a hypothesis than all limit ordinals `τ`,
so its refutation in pure `ZF` is strictly stronger). -/
def BoundedCritCountableOrd (δ : V) : Prop :=
  Ord δ ∧ ∀ X, IsCountableOrdSet X → ∀ τ, ClosedLimit τ → δ ∈ τ → X ∈ vRank τ →
    ∃ q, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧ app q X = X

/-- **Predicate-Preserving Rank-Berkeley on `[Ord]^ω` (`rBC_pred([Ord]^ω)`):**
Only requires atomic predicate preservation `∀ y ∈ V_τ, y ∈ A ↔ q(y) ∈ A` (strictly weaker
than both `app q A = A` and full `(V_τ, ∈, A) ≺ (V_τ, ∈, A)` elementarity). -/
def PredRankBerkeleyCountableOrd (δ : V) : Prop :=
  Ord δ ∧ ∀ A, IsCountableOrdSet A → ∀ τ, ClosedLimit τ → δ ∈ τ → A ∈ vRank τ →
    ∃ q, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      (∀ y, y ∈ vRank τ → (y ∈ A ↔ app q y ∈ A))

/-- Every order-type-`ω` set of ordinals is a countably infinite set of ordinals (`[Ord]^ω`). -/
theorem OrderTypeOmega.isCountableOrdSet {A : V} (h : OrderTypeOmega A) :
    IsCountableOrdSet A := by
  obtain ⟨f, hfun, hord, hmono, honto⟩ := h
  refine ⟨fun y hy => ?_, f, hfun, fun m n hm hn heq => ?_, honto⟩
  · obtain ⟨n, hn, rfl⟩ := honto y hy
    exact hord n hn
  · rcases (ord_of_mem_omega hm).trichotomy (ord_of_mem_omega hn) with hlt | rfl | hgt
    · have h1 := hmono m n hm hn hlt
      rw [heq] at h1
      exact (mem_not_self _ h1).elim
    · rfl
    · have h1 := hmono n m hn hm hgt
      rw [heq] at h1
      exact (mem_not_self _ h1).elim

/-- `BoundedCritCountableOrd δ` directly implies `PredRankBerkeleyCountableOrd δ`. -/
theorem BoundedCritCountableOrd.toPredRankBerkeley {δ : V} (hb : BoundedCritCountableOrd δ) :
    PredRankBerkeleyCountableOrd δ := by
  refine ⟨hb.1, fun A hA τ cτ hδτ hAM => ?_⟩
  obtain ⟨q, eq, hcrit, hqA⟩ := hb.2 A hA τ cτ hδτ hAM
  refine ⟨q, eq, hcrit, fun y hy => ?_⟩
  have hpres := (eq.fragment (trans_vRank cτ.ord)).preserves hy hAM
  rwa [hqA] at hpres

/-- In transitive `vRank τ`, full predicate-extensionality `∀ y ∈ V_τ, y ∈ q(A) ↔ y ∈ A`
(as yielded by `(V_τ, ∈, A) ≺ (V_τ, ∈, A)` applied to `∀ y, y ∈ x ↔ y ∈ A`) forces
`app q A = A`. -/
theorem Elementary.app_eq_of_pred_ext {τ A q : V} (cτ : ClosedLimit τ)
    (eq : Elementary (vRank τ) q) (hAM : A ∈ vRank τ)
    (hext : ∀ y, y ∈ vRank τ → (y ∈ app q A ↔ y ∈ A)) :
    app q A = A := by
  have hM := trans_vRank cτ.ord
  have hqAM : app q A ∈ vRank τ := eq.1.app hAM
  apply ext; intro y
  constructor
  · intro hy; exact (hext y (hM _ hqAM _ hy)).mp hy
  · intro hy; exact (hext y (hM _ hAM _ hy)).mpr hy

/-! ## Section 2: Limit-Ordinal Arithmetic & Triangular Consecutive-Run Encoding -/

/-- Adding a nonzero limit ordinal on the right produces a limit ordinal. -/
theorem ordAdd_limit_right {a b : V} (oa : Ord a) (ob : Ord b)
    (hb0 : ∅ ∈ b) (hblim : ∀ u, u ∈ b → succ u ∈ b) :
    ∀ z, z ∈ ordAdd a b → succ z ∈ ordAdd a b := by
  have oab : Ord (ordAdd a b) := ord_ordAdd oa ob
  have d : T₁ (fun y => succ (ordAdd a y)) := by definable
  intro z hz
  rw [ordAdd_eq ob, mem_bin, mem_un] at hz
  rcases hz with hza | ⟨w, hw, hzw⟩
  · have hsub : succ z ⊆ a := fun u hu => by
      rcases mem_succ.mp hu with h | rfl
      · exact oa.mem_trans hza h
      · exact hza
    have hlt : succ z ∈ succ a := by
      rcases ((oa.mem hza).succ.subset_iff oa).mp hsub with h | heq
      · exact mem_succ.mpr (.inl h)
      · rw [heq]; exact self_mem_succ a
    have h1 : succ a ∈ ordAdd a b := by
      have h := ordAdd_strict_mono (a := a) ob (hblim ∅ hb0)
      rwa [ordAdd_succ oa ord_empty, ordAdd_zero] at h
    exact oab.mem_trans h1 hlt
  · obtain ⟨y, hy, rfl⟩ := (mem_repl d).mp hw
    have oy : Ord y := ob.mem hy
    have hsub : succ z ⊆ succ (ordAdd a y) := fun u hu => by
      rcases mem_succ.mp hu with h | rfl
      · exact (ord_ordAdd oa oy).succ.mem_trans hzw h
      · exact hzw
    have hlt : succ z ∈ succ (succ (ordAdd a y)) := by
      rcases (((ord_ordAdd oa oy).succ.mem hzw).succ.subset_iff (ord_ordAdd oa oy).succ).mp hsub
        with h | heq
      · exact mem_succ.mpr (.inl h)
      · rw [heq]; exact self_mem_succ _
    have h2 : succ (succ (ordAdd a y)) ∈ ordAdd a b := by
      have h := ordAdd_strict_mono (a := a) ob (hblim _ (hblim y hy))
      rwa [ordAdd_succ oa oy.succ, ordAdd_succ oa oy] at h
    exact oab.mem_trans h2 hlt

/-- Projections of a Kuratowski ordered pair `op x y`. -/
def pairFst (p : V) : V := desc (fun x => ∃ y, p = op x y)
def pairSnd (p : V) : V := desc (fun y => ∃ x, p = op x y)

theorem pairFst_df {Γ : Ctx V} {p : Γ.I → V} (dp : DT Γ p) :
    DT Γ (fun i => pairFst (p i)) := by
  unfold pairFst; definable

theorem pairSnd_df {Γ : Ctx V} {p : Γ.I → V} (dp : DT Γ p) :
    DT Γ (fun i => pairSnd (p i)) := by
  unfold pairSnd; definable

theorem pairFst_op (x y : V) : pairFst (op x y) = x := by
  unfold pairFst
  exact desc_eq ⟨y, rfl⟩ fun u ⟨v, heq⟩ => (op_inj heq).1.symm

theorem pairSnd_op (x y : V) : pairSnd (op x y) = y := by
  unfold pairSnd
  exact desc_eq ⟨x, rfl⟩ fun v ⟨u, heq⟩ => (op_inj heq).2.symm

/-- Step function for the triangular enumeration `0 ↦ (0,0), 1 ↦ (1,0), 2 ↦ (1,1), 3 ↦ (2,0), …`
of `{(m, i) : m ∈ ω, i ∈ succ m}`. -/
def triStep (p : V) : V :=
  ifSet (pairSnd p = pairFst p)
    (op (succ (pairFst p)) ∅)
    (op (pairFst p) (succ (pairSnd p)))

theorem triStep_df {Γ : Ctx V} {p : Γ.I → V} (dp : DT Γ p) :
    DT Γ (fun i => triStep (p i)) := by
  unfold triStep; definable

/-- Triangular enumeration `tri : ω → {(m, i) : m ∈ ω, i ∈ succ m}`. -/
def tri (V : Type) [ZF V] : V := omegaRec (op ∅ ∅) triStep

theorem tri_zero : app (tri V) ∅ = op ∅ ∅ :=
  omegaRec_zero (fun {_ _} dp => triStep_df dp)

theorem tri_succ {n : V} (hn : n ∈ omega V) :
    app (tri V) (succ n) = triStep (app (tri V) n) :=
  omegaRec_succ (fun {_ _} dp => triStep_df dp) hn

theorem tri_shape : ∀ n, n ∈ omega V →
    ∃ m i, m ∈ omega V ∧ i ∈ succ m ∧ app (tri V) n = op m i := by
  refine omega_induction
    (fun n => ∃ m i, m ∈ omega V ∧ i ∈ succ m ∧ app (tri V) n = op m i)
    (by definable) ?_ ?_
  · exact ⟨∅, ∅, empty_mem_omega, self_mem_succ ∅, tri_zero⟩
  · intro n hn ⟨m, i, hm, him, htri⟩
    rw [tri_succ hn, htri]
    unfold triStep
    rw [pairFst_op, pairSnd_op]
    by_cases h : i = m
    · rw [ifSet_pos h]
      exact ⟨succ m, ∅, succ_mem_omega hm,
        ord_empty.mem_of_subset_ne (ord_of_mem_omega hm).succ.succ
          (fun _ u => (not_mem_empty _ u).elim) (neEmpty_of_mem (self_mem_succ _)).symm, rfl⟩
    · rw [ifSet_neg h]
      have him' : i ∈ m := (mem_succ.mp him).resolve_right h
      have hsub : succ i ⊆ m := fun u hu => by
        rcases mem_succ.mp hu with h' | rfl
        · exact (ord_of_mem_omega hm).mem_trans him' h'
        · exact him'
      have hsi : succ i ∈ succ m := by
        rcases (((ord_of_mem_omega hm).mem him').succ.subset_iff (ord_of_mem_omega hm)).mp hsub
          with hlt | heq
        · exact mem_succ.mpr (.inl hlt)
        · rw [heq]; exact self_mem_succ m
      exact ⟨m, succ i, hm, hsi, rfl⟩

theorem tri_surj : ∀ m, m ∈ omega V → ∀ i, i ∈ succ m →
    ∃ n, n ∈ omega V ∧ app (tri V) n = op m i := by
  refine omega_induction
    (fun m => ∀ i, i ∈ succ m → ∃ n, n ∈ omega V ∧ app (tri V) n = op m i)
    (by definable) ?_ ?_
  · intro i hi
    have hi0 : i = ∅ := (mem_succ.mp hi).resolve_left (not_mem_empty i)
    subst hi0
    exact ⟨∅, empty_mem_omega, tri_zero⟩
  · intro m hm ih
    obtain ⟨n0, hn0, htri0⟩ := ih m (self_mem_succ m)
    have hstart : app (tri V) (succ n0) = op (succ m) ∅ := by
      rw [tri_succ hn0, htri0]; unfold triStep; rw [pairFst_op, pairSnd_op, ifSet_pos rfl]
    intro i hi
    have hi_ω : i ∈ omega V := ord_omega.mem_trans (succ_mem_omega (succ_mem_omega hm)) hi
    refine omega_induction
      (fun k => k ∈ succ (succ m) → ∃ n, n ∈ omega V ∧ app (tri V) n = op (succ m) k)
      (by definable) ?_ ?_ i hi_ω hi
    · intro _; exact ⟨succ n0, succ_mem_omega hn0, hstart⟩
    · intro k hk ihk hsk
      have hk_sm : k ∈ succ m := by
        rcases mem_succ.mp hsk with hlt | heq
        · exact (ord_of_mem_omega (succ_mem_omega hm)).mem_trans hlt (self_mem_succ k)
        · have heq' := succ_inj_ord (ord_of_mem_omega hk) (ord_of_mem_omega hm) heq
          exact heq'.symm ▸ self_mem_succ m
      have hk_ne : k ≠ succ m := fun h => mem_not_self _ (h ▸ hk_sm)
      obtain ⟨n, hn, htrin⟩ := ihk (mem_succ.mpr (.inl hk_sm))
      refine ⟨succ n, succ_mem_omega hn, ?_⟩
      rw [tri_succ hn, htrin]; unfold triStep; rw [pairFst_op, pairSnd_op, ifSet_neg hk_ne]

/-- Consecutive-run element enumeration `n ↦ α(m) + i` for `(m, i) = tri(n)`. -/
def runElem (α : V → V) (n : V) : V :=
  ordAdd (α (pairFst (app (tri V) n))) (pairSnd (app (tri V) n))

/-- Consecutive-run countable ordinal set `⋃_{m ∈ ω} {α(m) + i : i ≤ m}`. -/
def runSet (α : V → V) : V :=
  repl (omega V) (runElem α)

theorem runElem_df {α : V → V} (dα : T₁ α) : T₁ (runElem α) := by
  intro Γ n dn
  unfold runElem
  exact ordAdd_df (dα (pairFst_df (app_df (.par (tri V)) dn)))
    (pairSnd_df (app_df (.par (tri V)) dn))

theorem mem_runSet_iff {α : V → V} (dα : T₁ α) {y : V} :
    y ∈ runSet α ↔ ∃ m i, m ∈ omega V ∧ i ∈ succ m ∧ y = ordAdd (α m) i := by
  unfold runSet
  rw [mem_repl (runElem_df dα)]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨m, i, hm, him, htri⟩ := tri_shape n hn
    refine ⟨m, i, hm, him, ?_⟩
    unfold runElem; rw [htri, pairFst_op, pairSnd_op]
  · rintro ⟨m, i, hm, him, rfl⟩
    obtain ⟨n, hn, htri⟩ := tri_surj m hm i him
    refine ⟨n, hn, ?_⟩
    unfold runElem; rw [htri, pairFst_op, pairSnd_op]

/-! ## Section 3: Master Block-Separation & Pointwise-Fixing Lemma -/

/-- Block offsets `μ · (n + 1)` defined via `omegaRec μ (· + μ)`. -/
def muBlock (μ : V) : V := omegaRec μ (fun x => ordAdd x μ)

theorem muBlock_zero (μ : V) : app (muBlock μ) ∅ = μ :=
  omegaRec_zero (by definable)

theorem muBlock_succ {μ n : V} (hn : n ∈ omega V) :
    app (muBlock μ) (succ n) = ordAdd (app (muBlock μ) n) μ :=
  omegaRec_succ (by definable) hn

theorem muBlock_props {μ : V} (oμ : Ord μ) (h0μ : ∅ ∈ μ)
    (hlimμ : ∀ u, u ∈ μ → succ u ∈ μ) :
    (∀ n, n ∈ omega V → Ord (app (muBlock μ) n)) ∧
    (∀ n, n ∈ omega V → ∀ z, z ∈ app (muBlock μ) n → succ z ∈ app (muBlock μ) n) ∧
    (∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n → app (muBlock μ) m ∈ app (muBlock μ) n) ∧
    (∀ m n, m ∈ omega V → n ∈ omega V → (m = n ∨ m ∈ n) → app (muBlock μ) m ⊆ app (muBlock μ) n) := by
  have hord : ∀ n, n ∈ omega V → Ord (app (muBlock μ) n) := by
    refine omega_induction (fun n => Ord (app (muBlock μ) n)) (by definable) ?_ ?_
    · rw [muBlock_zero]; exact oμ
    · intro n hn ih; rw [muBlock_succ hn]; exact ord_ordAdd ih oμ
  have hlim : ∀ n, n ∈ omega V → ∀ z, z ∈ app (muBlock μ) n → succ z ∈ app (muBlock μ) n := by
    refine omega_induction
      (fun n => ∀ z, z ∈ app (muBlock μ) n → succ z ∈ app (muBlock μ) n)
      (by definable) ?_ ?_
    · rw [muBlock_zero]; exact hlimμ
    · intro n hn _ z hz
      rw [muBlock_succ hn] at hz ⊢
      exact ordAdd_limit_right (hord n hn) oμ h0μ hlimμ z hz
  have hstep : ∀ n, n ∈ omega V → app (muBlock μ) n ∈ app (muBlock μ) (succ n) := by
    intro n hn
    rw [muBlock_succ hn]
    have h1 := ordAdd_strict_mono (a := app (muBlock μ) n) oμ h0μ
    rwa [ordAdd_zero] at h1
  have hmono : ∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n → app (muBlock μ) m ∈ app (muBlock μ) n := by
    intro m n hm hn
    refine omega_induction (fun k => m ∈ k → app (muBlock μ) m ∈ app (muBlock μ) k) (by definable)
      (fun h0 => (not_mem_empty m h0).elim) ?_ n hn
    intro k hk ih hmk
    rcases mem_succ.mp hmk with hlt | rfl
    · exact (hord (succ k) (succ_mem_omega hk)).mem_trans (hstep k hk) (ih hlt)
    · exact hstep m hm
  have hle : ∀ m n, m ∈ omega V → n ∈ omega V → (m = n ∨ m ∈ n) → app (muBlock μ) m ⊆ app (muBlock μ) n := by
    intro m n hm hn hmn
    rcases hmn with rfl | hlt
    · exact fun _ u => u
    · exact (hord n hn).mem_subset (hmono m n hm hn hlt)
  exact ⟨hord, hlim, hmono, hle⟩

theorem runSet_countable {μ : V} {α : V → V} (dα : T₁ α)
    (oμ : Ord μ) (h0μ : ∅ ∈ μ) (hlimμ : ∀ u, u ∈ μ → succ u ∈ μ)
    (hα_ord : ∀ m, m ∈ omega V → Ord (α m))
    (hα_lo : ∀ m, m ∈ omega V → app (muBlock μ) m ⊆ α m)
    (hα_hi : ∀ m, m ∈ omega V → α m ∈ app (muBlock μ) (succ m)) :
    IsCountableOrdSet (runSet α) := by
  obtain ⟨hB_ord, hB_lim, _, _⟩ := muBlock_props oμ h0μ hlimμ
  have hadd_hi : ∀ m, m ∈ omega V → ∀ k, k ∈ omega V → ordAdd (α m) k ∈ app (muBlock μ) (succ m) := by
    intro m hm
    refine omega_induction (fun k => ordAdd (α m) k ∈ app (muBlock μ) (succ m)) (by definable) ?_ ?_
    · rw [ordAdd_zero]; exact hα_hi m hm
    · intro k hk ih
      rw [ordAdd_succ (hα_ord m hm) (ord_of_mem_omega hk)]
      exact hB_lim (succ m) (succ_mem_omega hm) _ ih
  have hre_ord : ∀ n, n ∈ omega V → Ord (runElem α n) := by
    intro n hn
    obtain ⟨m, i, hm, him, htri⟩ := tri_shape n hn
    unfold runElem; rw [htri, pairFst_op, pairSnd_op]
    exact ord_ordAdd (hα_ord m hm) (ord_of_mem_omega (ord_omega.mem_trans (succ_mem_omega hm) him))
  have hre_step : ∀ n, n ∈ omega V → runElem α n ∈ runElem α (succ n) := by
    intro n hn
    obtain ⟨m, i, hm, him, htri⟩ := tri_shape n hn
    have hi_ω : i ∈ omega V := ord_omega.mem_trans (succ_mem_omega hm) him
    unfold runElem
    rw [tri_succ hn, htri, pairFst_op, pairSnd_op]
    unfold triStep; rw [pairFst_op, pairSnd_op]
    by_cases h : i = m
    · rw [ifSet_pos h, pairFst_op, pairSnd_op, ordAdd_zero, h]
      exact hα_lo (succ m) (succ_mem_omega hm) _ (hadd_hi m hm m hm)
    · rw [ifSet_neg h, pairFst_op, pairSnd_op]
      exact ordAdd_strict_mono (ord_of_mem_omega hi_ω).succ (self_mem_succ i)
  have hre_mono : ∀ n1 n2, n1 ∈ omega V → n2 ∈ omega V → n1 ∈ n2 → runElem α n1 ∈ runElem α n2 := by
    intro n1 n2 hn1 hn2
    refine omega_induction (fun k => n1 ∈ k → runElem α n1 ∈ runElem α k) (by definable)
      (fun h0 => (not_mem_empty n1 h0).elim) ?_ n2 hn2
    intro k hk ih hn1k
    rcases mem_succ.mp hn1k with hlt | rfl
    · exact (hre_ord (succ k) (succ_mem_omega hk)).mem_trans (hre_step k hk) (ih hlt)
    · exact hre_step n1 hn1
  have dr : T₁ (runElem α) := runElem_df dα
  let f := graph (omega V) (runElem α)
  have hot : OrderTypeOmega (runSet α) := by
    refine ⟨f, isFun_graph dr (fun n hn => (mem_repl dr).mpr ⟨n, hn, rfl⟩),
      fun n hn => by rw [app_graph dr hn]; exact hre_ord n hn,
      fun n1 n2 hn1 hn2 hlt => by rw [app_graph dr hn1, app_graph dr hn2]; exact hre_mono n1 n2 hn1 hn2 hlt,
      fun y hy => ?_⟩
    obtain ⟨n, hn, rfl⟩ := (mem_repl dr).mp hy
    exact ⟨n, hn, app_graph dr hn⟩
  exact hot.isCountableOrdSet

/-- **Master Pointwise-Fixing Lemma for Atomic Predicate Preservation:**
Any elementary `q : V_τ ≺ V_τ` (`ClosedLimit τ`) satisfying only the weak atomic condition
`∀ y ∈ V_τ, y ∈ runSet α ↔ q(y) ∈ runSet α` MUST fix every `α m` (`m ∈ ω`) pointwise! -/
theorem runSet_pointwise_fixed {τ q μ : V} {α : V → V}
    (cτ : ClosedLimit τ) (dα : T₁ α)
    (oμ : Ord μ) (h0μ : ∅ ∈ μ) (hlimμ : ∀ u, u ∈ μ → succ u ∈ μ)
    (hα_ord : ∀ m, m ∈ omega V → Ord (α m))
    (hα_lo : ∀ m, m ∈ omega V → app (muBlock μ) m ⊆ α m)
    (hα_hi : ∀ m, m ∈ omega V → α m ∈ app (muBlock μ) (succ m))
    (hrun_mem : runSet α ∈ vRank τ)
    (eq : Elementary (vRank τ) q)
    (hpred : ∀ y, y ∈ vRank τ → (y ∈ runSet α ↔ app q y ∈ runSet α)) :
    ∀ m, m ∈ omega V → app q (α m) = α m := by
  have hM := trans_vRank cτ.ord
  obtain ⟨hB_ord, hB_lim, hB_mono, hB_le⟩ := muBlock_props oμ h0μ hlimμ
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
  have dIsSucc : MP1 (vRank τ) (fun x => ∃ u, u ∈ vRank τ ∧ x = succ u) := fun {_ x} dx =>
    MP.ex (p := fun i u => x i = succ u) (.eq dx.old (MT.succ_mt cτ .last))
  intro m hm
  have hαM : α m ∈ vRank τ := hM _ hrun_mem _ (hα_mem_run m hm)
  have hqα_run : app q (α m) ∈ runSet α := (hpred _ hαM).mp (hα_mem_run m hm)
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
      have hu_run : u ∈ runSet α := (hpred u huM).mpr (hqu_eq ▸ hjm_run)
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
      have hmem2 : app q (ordAdd (α m) (succ m')) ∈ runSet α :=
        (hpred _ (hadd_in_M m hm (succ m') (succ_mem_omega hm'))).mp hmem1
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
      have hmem1 : app q (ordAdd (α m) (succ m)) ∈ runSet α := by
        rw [hq_add_k (α m) (hα_ord m hm) hαM (succ m) (succ_mem_omega hm), hqα_eq]
        exact hmem2
      exact hnot_end m hm ((hpred _ (hadd_in_M m hm (succ m) (succ_mem_omega hm))).mpr hmem1)
  rw [hqα_eq, hm_eq]

/-! ## Section 4: Call #1 (`PredRankBerkeleyCountableOrd.two_maps`) -/

theorem PredRankBerkeleyCountableOrd.two_maps {δ : V} (pr : PredRankBerkeleyCountableOrd δ) :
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
  -- Build consecutive-run countable ordinal set `A1 = runSet α` encoding `(μ, δ)`
  let μ := ordAdd (succ δ) (omega V)
  have oμ : Ord μ := ord_ordAdd od.succ ord_omega
  have hδμ : δ ∈ μ := ordAdd_le_left ord_omega δ (self_mem_succ δ)
  have h0μ : (∅ : V) ∈ μ :=
    ord_empty.mem_of_subset_ne oμ (fun _ u => (not_mem_empty _ u).elim) (neEmpty_of_mem hδμ).symm
  have hlimμ : ∀ u, u ∈ μ → succ u ∈ μ :=
    ordAdd_limit_right od.succ ord_omega empty_mem_omega (fun _ h => succ_mem_omega h)
  let α : V → V := fun m => ifSet (m = ∅) μ (ordAdd (app (muBlock μ) m) δ)
  have dα : T₁ α := by unfold α muBlock; definable
  obtain ⟨hB_ord, _, _, _⟩ := muBlock_props oμ h0μ hlimμ
  have hα_ord : ∀ m, m ∈ omega V → Ord (α m) := by
    intro m hm
    unfold α
    by_cases h0 : m = ∅
    · rw [ifSet_pos h0]; exact oμ
    · rw [ifSet_neg h0]; exact ord_ordAdd (hB_ord m hm) od
  have hα_lo : ∀ m, m ∈ omega V → app (muBlock μ) m ⊆ α m := by
    intro m hm
    unfold α
    by_cases h0 : m = ∅
    · rw [ifSet_pos h0, h0, muBlock_zero]; exact fun _ u => u
    · rw [ifSet_neg h0]; exact ordAdd_le_left od
  have hα_hi : ∀ m, m ∈ omega V → α m ∈ app (muBlock μ) (succ m) := by
    intro m hm
    unfold α
    by_cases h0 : m = ∅
    · rw [ifSet_pos h0, h0, muBlock_succ empty_mem_omega, muBlock_zero]
      have h1 := ordAdd_strict_mono (a := μ) oμ h0μ
      rwa [ordAdd_zero] at h1
    · rw [ifSet_neg h0, muBlock_succ hm]
      exact ordAdd_strict_mono oμ hδμ
  have hA1_count : IsCountableOrdSet (runSet α) :=
    runSet_countable dα oμ h0μ hlimμ hα_ord hα_lo hα_hi
  let topOrd := bin (succ θ) (bin (succ (aboveSet (runSet α))) (succ (ordAdd μ μ)))
  have otop : Ord topOrd :=
    ord_bin oθ.succ (ord_bin (ord_aboveSet (runSet α)).succ (ord_ordAdd oμ oμ).succ)
  obtain ⟨ζ, cζ, htopζ, hextra⟩ := exists_closedLimit_above otop
    (extraLand δ) (extraLand_df δ) (fun β _ => ord_extraLand δ β)
  have hM := trans_vRank cζ.ord
  have hθζ : θ ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ θ)))
  have hθM : θ ∈ vRank ζ := ord_mem_vRank cζ.ord hθζ
  have habvζ : aboveSet (runSet α) ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inl (self_mem_succ _)))))
  have hμμζ : ordAdd μ μ ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inr (self_mem_succ _)))))
  have hμζ : μ ∈ ζ := cζ.ord.subset_mem oμ hμμζ (ordAdd_le_left oμ)
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans hμζ hδμ
  have hμM : μ ∈ vRank ζ := ord_mem_vRank cζ.ord hμζ
  have hμμM : ordAdd μ μ ∈ vRank ζ := ord_mem_vRank cζ.ord hμμζ
  have hδM : δ ∈ vRank ζ := ord_mem_vRank cζ.ord hδζ
  have hA1_sub : runSet α ⊆ aboveSet (runSet α) := by
    intro y hy
    exact mem_aboveSet (hA1_count.1 y hy) hy
  have hA1_M : runSet α ∈ vRank ζ := cζ.sub_mem (ord_mem_vRank cζ.ord habvζ) hA1_sub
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
  -- Invoke `PredRankBerkeleyCountableOrd` on `(runSet α, ζ)`!
  obtain ⟨j, ej, ⟨c, cp, hcδ⟩, hpred⟩ := pr.2 (runSet α) hA1_count ζ cζ hδζ hA1_M
  have hfixα := runSet_pointwise_fixed cζ dα oμ h0μ hlimμ hα_ord hα_lo hα_hi hA1_M ej hpred
  have hfixμ : app j μ = μ := by
    have h0 := hfixα ∅ empty_mem_omega
    unfold α at h0; rwa [ifSet_pos rfl] at h0
  have hfixμμ : app j (ordAdd μ μ) = ordAdd μ μ := by
    rw [ej.ordAdd_map cζ oμ oμ hμM hμM, hfixμ]
  have hfixδ : app j δ = δ := by
    have h1 := hfixα (succ ∅) (succ_mem_omega empty_mem_omega)
    have hne : succ (∅ : V) ≠ ∅ := neEmpty_of_mem (self_mem_succ ∅)
    unfold α at h1
    rw [ifSet_neg hne, muBlock_succ empty_mem_omega, muBlock_zero] at h1
    rw [ej.ordAdd_map cζ (ord_ordAdd oμ oμ) od hμμM hδM, hfixμμ] at h1
    exact ordAdd_left_cancel ((ej.preserves_MP1 (MP.Ord_mp cζ) hδM).mp od) od h1
  have hfixH : app j H = H := by
    have h1 := (ej.preserves_MP2 (MP.IsTestSeqO_mp cζ) hδM hHM).mp hH_is
    rw [hfixδ] at h1
    exact hH_uniq (app j H) (ej.1.app hHM) h1
  -- Defeat `F_land δ` at `h := app H c`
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

/-! ## Section 5: Call #2 (`PredRankBerkeleyCountableOrd.localWitness`) -/

theorem PredRankBerkeleyCountableOrd.localWitness {δ h s : V}
    (pr : PredRankBerkeleyCountableOrd δ)
    (oh : Ord h) (th : Thin h) (dh : δ ∈ h) (ls : ListAt h s)
    (each : ∀ n, n ∈ omega V → app s n ∈ KW h h) :
    row h s ∈ δ ∧ ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
      LocalGood h t ∧ Pass h s t ∧ app t (row h s) ≠ row h s := by
  have od : Ord δ := pr.1
  obtain ⟨h', oh', th', hh'⟩ := exists_thin_above oh
  have hbound : IsFun (kRank h h) (KW h h) h' := th.bound oh th' oh' hh'
  have hrk_mem : ∀ n, n ∈ omega V → app (kRank h h) (app s n) ∈ h' := fun n hn =>
    hbound.app (each n hn)
  -- Set limit block base `μ := ordAdd h' (omega V)` so `h, h', rk_h(s_n) ∈ μ`
  let μ := ordAdd h' (omega V)
  have oμ : Ord μ := ord_ordAdd oh' ord_omega
  have hh'μ : h' ∈ μ := by
    have h1 := ordAdd_strict_mono (a := h') ord_omega empty_mem_omega
    rwa [ordAdd_zero] at h1
  have hhμ : h ∈ μ := oμ.mem_trans hh'μ hh'
  have h0μ : (∅ : V) ∈ μ :=
    ord_empty.mem_of_subset_ne oμ (fun _ u => (not_mem_empty _ u).elim) (neEmpty_of_mem hh'μ).symm
  have hlimμ : ∀ u, u ∈ μ → succ u ∈ μ :=
    ordAdd_limit_right oh' ord_omega empty_mem_omega (fun _ u => succ_mem_omega u)
  obtain ⟨hB_ord, _, _, _⟩ := muBlock_props oμ h0μ hlimμ
  -- Encode `(μ, h, h', ⟨rk_h(s_k) : k ∈ ω⟩)` into `α : ω → Ord`
  let α : V → V := fun m =>
    ifSet (m = ∅) μ
      (ifSet (m = succ ∅) (ordAdd (app (muBlock μ) (succ ∅)) h)
        (ifSet (m = succ (succ ∅)) (ordAdd (app (muBlock μ) (succ (succ ∅))) h')
          (ordAdd (app (muBlock μ) m) (app (kRank h h) (app s (pred3 m))))))
  have dα : T₁ α := by unfold α muBlock; definable
  have hα0 : α ∅ = μ := by unfold α; rw [ifSet_pos rfl]
  have hα1 : α (succ ∅) = ordAdd (app (muBlock μ) (succ ∅)) h := by
    unfold α
    have h10 : succ (∅ : V) ≠ ∅ := neEmpty_of_mem (self_mem_succ ∅)
    rw [ifSet_neg h10, ifSet_pos rfl]
  have hα2 : α (succ (succ ∅)) = ordAdd (app (muBlock μ) (succ (succ ∅))) h' := by
    unfold α
    have h20 : succ (succ (∅ : V)) ≠ ∅ := neEmpty_of_mem (self_mem_succ _)
    have h21 : succ (succ (∅ : V)) ≠ succ ∅ := fun e =>
      neEmpty_of_mem (self_mem_succ ∅) (succ_inj_ord ord_empty.succ ord_empty e)
    rw [ifSet_neg h20, ifSet_neg h21, ifSet_pos rfl]
  have hα3 : ∀ k, k ∈ omega V →
      α (succ (succ (succ k))) =
        ordAdd (app (muBlock μ) (succ (succ (succ k)))) (app (kRank h h) (app s k)) := by
    intro k hk
    have ok := ord_of_mem_omega hk
    have hne0 : succ (succ (succ k)) ≠ ∅ := neEmpty_of_mem (self_mem_succ _)
    have hne1 : succ (succ (succ k)) ≠ succ ∅ := fun e =>
      neEmpty_of_mem (self_mem_succ _) (succ_inj_ord ok.succ.succ ord_empty e)
    have hne2 : succ (succ (succ k)) ≠ succ (succ ∅) := fun e =>
      neEmpty_of_mem (self_mem_succ k)
        (succ_inj_ord ok.succ ord_empty (succ_inj_ord ok.succ.succ ord_empty.succ e))
    unfold α
    rw [ifSet_neg hne0, ifSet_neg hne1, ifSet_neg hne2, pred3_eq hk]
  have hα_ord : ∀ m, m ∈ omega V → Ord (α m) := by
    intro m hm
    rcases omega_cases hm with rfl | rfl | rfl | ⟨k, hk, rfl⟩
    · rw [hα0]; exact oμ
    · rw [hα1]; exact ord_ordAdd (hB_ord _ hm) oh
    · rw [hα2]; exact ord_ordAdd (hB_ord _ hm) oh'
    · rw [hα3 k hk]; exact ord_ordAdd (hB_ord _ hm) (oh'.mem (hrk_mem k hk))
  have hα_lo : ∀ m, m ∈ omega V → app (muBlock μ) m ⊆ α m := by
    intro m hm
    rcases omega_cases hm with rfl | rfl | rfl | ⟨k, hk, rfl⟩
    · rw [hα0, muBlock_zero]; exact fun _ u => u
    · rw [hα1]; exact ordAdd_le_left oh
    · rw [hα2]; exact ordAdd_le_left oh'
    · rw [hα3 k hk]; exact ordAdd_le_left (oh'.mem (hrk_mem k hk))
  have hα_hi : ∀ m, m ∈ omega V → α m ∈ app (muBlock μ) (succ m) := by
    intro m hm
    rcases omega_cases hm with rfl | rfl | rfl | ⟨k, hk, rfl⟩
    · rw [hα0, muBlock_succ empty_mem_omega, muBlock_zero]
      have h1 := ordAdd_strict_mono (a := μ) oμ h0μ
      rwa [ordAdd_zero] at h1
    · rw [hα1, muBlock_succ hm]; exact ordAdd_strict_mono oμ hhμ
    · rw [hα2, muBlock_succ hm]; exact ordAdd_strict_mono oμ hh'μ
    · rw [hα3 k hk, muBlock_succ hm]
      exact ordAdd_strict_mono oμ (oμ.mem_trans hh'μ (hrk_mem k hk))
  have hA2_count : IsCountableOrdSet (runSet α) :=
    runSet_countable dα oμ h0μ hlimμ hα_ord hα_lo hα_hi
  -- Pick `ClosedLimit ζ` above `aboveSet (runSet α)` and `succ (succ μ)`
  let topOrd := bin (succ (aboveSet (runSet α))) (succ (succ μ))
  have otop : Ord topOrd := ord_bin (ord_aboveSet (runSet α)).succ oμ.succ.succ
  obtain ⟨ζ, cζ, htopζ, _⟩ := exists_closedLimit_above otop
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have hM := trans_vRank cζ.ord
  have habvζ : aboveSet (runSet α) ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ _)))
  have hsμζ : succ μ ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (self_mem_succ _)))
  have hμζ : μ ∈ ζ := cζ.ord.mem_trans hsμζ (self_mem_succ μ)
  have hh'ζ : h' ∈ ζ := cζ.ord.mem_trans hμζ hh'μ
  have hhζ : h ∈ ζ := cζ.ord.mem_trans hh'ζ hh'
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans hhζ dh
  have hμM : μ ∈ vRank ζ := ord_mem_vRank cζ.ord hμζ
  have hh'M : h' ∈ vRank ζ := ord_mem_vRank cζ.ord hh'ζ
  have hhM : h ∈ vRank ζ := ord_mem_vRank cζ.ord hhζ
  have hA2_sub : runSet α ⊆ aboveSet (runSet α) := fun y hy => mem_aboveSet (hA2_count.1 y hy) hy
  have hA2_M : runSet α ∈ vRank ζ := cζ.sub_mem (ord_mem_vRank cζ.ord habvζ) hA2_sub
  -- Invoke `PredRankBerkeleyCountableOrd` on `(runSet α, ζ)`!
  obtain ⟨j, ej, ⟨c, cp, hcδ⟩, hpred⟩ := pr.2 (runSet α) hA2_count ζ cζ hδζ hA2_M
  have hfixα := runSet_pointwise_fixed cζ dα oμ h0μ hlimμ hα_ord hα_lo hα_hi hA2_M ej hpred
  have hfixμ : app j μ = μ := by
    have h0 := hfixα ∅ empty_mem_omega
    rwa [hα0] at h0
  have hB_in_ζ : ∀ n, n ∈ omega V → app (muBlock μ) n ∈ ζ := by
    refine omega_induction (fun n => app (muBlock μ) n ∈ ζ) (by definable) ?_ ?_
    · rw [muBlock_zero]; exact hμζ
    · intro n hn ih; rw [muBlock_succ hn]
      exact ordAdd_mem_closedLimit cζ (hB_ord n hn) oμ ih hμζ
  have hfixB : ∀ n, n ∈ omega V → app j (app (muBlock μ) n) = app (muBlock μ) n := by
    refine omega_induction (fun n => app j (app (muBlock μ) n) = app (muBlock μ) n) (by definable) ?_ ?_
    · rw [muBlock_zero]; exact hfixμ
    · intro n hn ih
      rw [muBlock_succ hn,
        ej.ordAdd_map cζ (hB_ord n hn) oμ (ord_mem_vRank cζ.ord (hB_in_ζ n hn)) hμM,
        ih, hfixμ]
  have hfixh : app j h = h := by
    have h1 := hfixα (succ ∅) (succ_mem_omega empty_mem_omega)
    rw [hα1,
      ej.ordAdd_map cζ (hB_ord _ (succ_mem_omega empty_mem_omega)) oh
        (ord_mem_vRank cζ.ord (hB_in_ζ _ (succ_mem_omega empty_mem_omega))) hhM,
      hfixB _ (succ_mem_omega empty_mem_omega)] at h1
    exact ordAdd_left_cancel ((ej.preserves_MP1 (MP.Ord_mp cζ) hhM).mp oh) oh h1
  have hfixh' : app j h' = h' := by
    have h2 := hfixα (succ (succ ∅)) (succ_mem_omega (succ_mem_omega empty_mem_omega))
    rw [hα2,
      ej.ordAdd_map cζ (hB_ord _ (succ_mem_omega (succ_mem_omega empty_mem_omega))) oh'
        (ord_mem_vRank cζ.ord (hB_in_ζ _ (succ_mem_omega (succ_mem_omega empty_mem_omega)))) hh'M,
      hfixB _ (succ_mem_omega (succ_mem_omega empty_mem_omega))] at h2
    exact ordAdd_left_cancel ((ej.preserves_MP1 (MP.Ord_mp cζ) hh'M).mp oh') oh' h2
  have hfix_rk : ∀ k, k ∈ omega V →
      app j (app (kRank h h) (app s k)) = app (kRank h h) (app s k) := by
    intro k hk
    have hrk_o : Ord (app (kRank h h) (app s k)) := oh'.mem (hrk_mem k hk)
    have hrk_M : app (kRank h h) (app s k) ∈ vRank ζ :=
      ord_mem_vRank cζ.ord (cζ.ord.mem_trans hh'ζ (hrk_mem k hk))
    have hjrk_o : Ord (app j (app (kRank h h) (app s k))) :=
      (ej.preserves_MP1 (MP.Ord_mp cζ) hrk_M).mp hrk_o
    have h3ω := succ_mem_omega (succ_mem_omega (succ_mem_omega hk))
    have h1 := hfixα (succ (succ (succ k))) h3ω
    rw [hα3 k hk,
      ej.ordAdd_map cζ (hB_ord _ h3ω) hrk_o
        (ord_mem_vRank cζ.ord (hB_in_ζ _ h3ω)) hrk_M,
      hfixB _ h3ω] at h1
    exact ordAdd_left_cancel hjrk_o hrk_o h1
  -- Apply `Tests.fixed` at `succ h'` to deduce `app j s = s`
  have hfix_sh' : app j (succ h') = succ h' := by
    rw [ej.preserves_MT1 (MT.succ_mt cζ) hh'M, hfixh']
  have act' := ej.action_of_closedLimit cζ (cζ.succ_mem hh'M) hfix_sh'
  have tst := act'.tests oh'.succ (agree_refl _ _) (mem_succ.mpr (.inl hh')) hfixh
  have hfix_s : app j s = s := by
    apply tst.2 s ls
    intro k hk
    exact tst.fixed oh (th.kwf oh) (each k hk) (mem_succ.mpr (.inl (hrk_mem k hk))) (hfix_rk k hk)
  -- Apply `LowerMap (succ h) (localRecord (succ h)) j` to extract the local witness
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

/-! ## Section 6: Headline Pure-`ZF` Refutations (Route T1 Theorem B2) -/

/-- **Route T1 Theorem B2(2) in `[ZF V]`:**
No ordinal `δ` satisfies predicate-preserving rank-Berkeley on countable sets of ordinals
(`PredRankBerkeleyCountableOrd δ`). -/
theorem no_predRankBerkeleyCountableOrd : ¬ ∃ δ : V, PredRankBerkeleyCountableOrd δ := by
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

/-- **Route T1 Theorem B2(1) in `[ZF V]`:**
No ordinal `δ` satisfies bounded-critical-point rank embeddings on countable sets of
ordinals (`BoundedCritCountableOrd δ`). -/
theorem no_boundedCritCountableOrd : ¬ ∃ δ : V, BoundedCritCountableOrd δ := by
  rintro ⟨δ, hb⟩
  exact no_predRankBerkeleyCountableOrd ⟨δ, hb.toPredRankBerkeley⟩

end

/-! ## Section 7: First-Order `ZF` Model Lifts (`Bk.ModelsZFAxioms`) -/

/-- **Route T1 Theorem B2(1) lifted to every first-order model `m : ModelsZFAxioms V` of `ZF`:**
In every model of first-order `ZF` (including nonstandard models, zero `AC`/`DC`/`KM`),
no ordinal `δ` satisfies `BoundedCritCountableOrd δ`. -/
theorem ModelsZFAxioms.no_boundedCritCountableOrd {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, BoundedCritCountableOrd δ := by
  letI := m.modelsZF.interface
  exact Bk.no_boundedCritCountableOrd

/-- **Route T1 Theorem B2(2) lifted to every first-order model `m : ModelsZFAxioms V` of `ZF`:**
In every model of first-order `ZF` (including nonstandard models, zero `AC`/`DC`/`KM`),
no ordinal `δ` satisfies `PredRankBerkeleyCountableOrd δ`. -/
theorem ModelsZFAxioms.no_predRankBerkeleyCountableOrd {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, PredRankBerkeleyCountableOrd δ := by
  letI := m.modelsZF.interface
  exact Bk.no_predRankBerkeleyCountableOrd

end Bk

#print axioms Bk.no_boundedCritCountableOrd
#print axioms Bk.no_predRankBerkeleyCountableOrd
#print axioms Bk.ModelsZFAxioms.no_boundedCritCountableOrd
#print axioms Bk.ModelsZFAxioms.no_predRankBerkeleyCountableOrd
