import CommutingEmbeddingsNoGo
import FiniteNames

/-!
# End-to-End First-Order `ZF` Theorems on the Least Rank-Berkeley Cardinal

Built directly on top of `CommutingNoGo6A.lean` and `FiniteNames.lean` (zero modifications
to any existing module in `upstream_berkeley_base/` or `end2end_zf/`, zero `sorry`,
zero custom axioms, `-DwarningAsError=true`, `leanchecker --fresh` verified).

Main theorems proved directly in `[ZF V]` and lifted to every model `m : ModelsZFAxioms V`
of first-order `ZF` (including externally nonstandard models):

1. **Universal Floor & Zero-Fixity Gap** (`least_rBC_universal_floor` &
   `ModelsZFAxioms.least_rBC_universal_floor`):
   If `LeastRankBerkeley lam`, there exists an ordinal `betaStar` (`Ord betaStar`) such that
   for EVERY `ClosedLimit τ` with `betaStar ∈ τ ∧ lam ∈ τ`, and EVERY `j` with
   `Elementary (vRank τ) j` and `CriticalAt j κ` (`κ ∈ lam`):
   - `lam ⊆ critSup j κ` (i.e. `λ(j) := sup_{n ∈ ω} j^n(κ) ≥ lam`), AND
   - `∀ γ, Ord γ → κ ∈ γ → γ ∈ lam → app j γ ≠ γ` (`Fix_Ord(j) ∩ [crit(j), lam) = ∅`).

2. **Countable Cofinality of the Least Rank-Berkeley Cardinal**
   (`least_rBC_cofinality_omega_of_fixing`, `least_rBC_cofinality_omega`, and
   `ModelsZFAxioms` lifts):
   - Fixing version: any `j : V_τ ≺ V_τ` (`ClosedLimit τ`, `betaStar ∈ τ ∧ lam ∈ τ`) with
     `CriticalAt j κ` (`κ ∈ lam`) and `app j lam = lam` satisfies `critSup j κ = lam`,
     making `iterCritSeq j κ` a strictly increasing cofinal map `omega V → lam`.
   - Unconditional version: from `LeastRankBerkeley lam` ALONE (constructing a `ClosedLimit`
     cardinal `χ > max(betaStar, lam)` and using finite-ordinal coding `b = χ + (lam + 1)`
     inside `V_{b+5}`), `lam` unconditionally has cofinality `omega V` (witnessed by a
     `ClosedLimit χ` and `j : V_χ ≺ V_χ` fixing `lam` with `critSup j κ = lam`).
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. Internal Tarski Satisfaction `evalAll` & `IntElementary` -/

/-- Standard numerals embedded into `omega V`. -/
def natV : Nat → V
  | 0 => ∅
  | n + 1 => succ (natV n)

theorem natV_mem_omega (n : Nat) : natV (V := V) n ∈ omega V := by
  induction n with
  | zero => exact empty_mem_omega
  | succ _ ih => exact succ_mem_omega ih

theorem natV_ord (n : Nat) : Ord (natV (V := V) n) :=
  ord_of_mem_omega (natV_mem_omega n)

theorem natV_lt {m n : Nat} (h : m < n) : natV (V := V) m ∈ natV (V := V) n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [natV, mem_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · exact Or.inl (ih hlt)
    · exact Or.inr rfl

theorem natV_ne {m n : Nat} (h : m ≠ n) : natV (V := V) m ≠ natV (V := V) n := by
  intro heq
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · have hmem := natV_lt (V := V) hlt
    rw [heq] at hmem
    exact mem_not_self _ hmem
  · have hmem := natV_lt (V := V) hgt
    rw [heq] at hmem
    exact mem_not_self _ hmem

theorem MT.natV_mt {ζ : V} (cζ : ClosedLimit ζ) (n : Nat) : MT0 (vRank ζ) (natV (V := V) n) := by
  induction n with
  | zero => exact MT.empty_mt cζ
  | succ _ ih => intro Γ; exact MT.succ_mt cζ (ih (Γ := Γ))

/-- `vRank (omega V)` is closed under unordered pairs. -/
theorem up_mem_vRank_omega {x y : V} (hx : x ∈ vRank (omega V)) (hy : y ∈ vRank (omega V)) :
    up x y ∈ vRank (omega V) := by
  obtain ⟨m, hm, hxsub⟩ := (mem_vRank_iff ord_omega).mp hx
  obtain ⟨n, hn, hysub⟩ := (mem_vRank_iff ord_omega).mp hy
  let k := bin m n
  have hk : k ∈ omega V := mem_bin_ord ord_omega hm hn
  have ok := ord_of_mem_omega hk
  have hsk : succ k ∈ omega V := succ_mem_omega hk
  have hx' : x ∈ vRank (succ k) := (mem_vRank_iff ok.succ).mpr
    ⟨m, ok.succ.subset_mem (ord_of_mem_omega hm) (self_mem_succ k) (fun _ h => mem_bin.mpr (.inl h)), hxsub⟩
  have hy' : y ∈ vRank (succ k) := (mem_vRank_iff ok.succ).mpr
    ⟨n, ok.succ.subset_mem (ord_of_mem_omega hn) (self_mem_succ k) (fun _ h => mem_bin.mpr (.inr h)), hysub⟩
  refine (mem_vRank_iff ord_omega).mpr ⟨succ k, hsk, fun z hz => ?_⟩
  rcases mem_up.mp hz with rfl | rfl <;> assumption

/-- `vRank (omega V)` is closed under Kuratowski ordered pairs. -/
theorem op_mem_vRank_omega {x y : V} (hx : x ∈ vRank (omega V)) (hy : y ∈ vRank (omega V)) :
    op x y ∈ vRank (omega V) :=
  up_mem_vRank_omega (up_mem_vRank_omega hx hx) (up_mem_vRank_omega hx hy)

/-- Ambient bounding set for internal formula codes `(k, φ)` (`k ∈ ω, φ ∈ V_ω`). -/
def formBound (V : Type) [ZF V] : V := pow (pow (bin (omega V) (vRank (omega V))))

/-- Ambient bounding set for `k`-ary relations `R ⊆ M^k` (`k ∈ ω`). -/
def relBound (M : V) : V := pow (pow (pow (pow (bin (omega V) M))))

/-- Ambient bounding set for pairs `((k, φ), R)` in the internal satisfaction table of `M`. -/
def evalBound (M : V) : V := pow (pow (bin (formBound V) (relBound M)))

theorem mem_formBound {k φ : V} (hk : k ∈ omega V) (hφ : φ ∈ vRank (omega V)) :
    op k φ ∈ formBound V :=
  op_mem_pow (mem_bin.mpr (.inl hk)) (mem_bin.mpr (.inr hφ))

theorem mem_relBound {M k R : V} (hk : k ∈ omega V) (hR : R ⊆ funcs k M) :
    R ∈ relBound M := by
  unfold relBound
  rw [mem_pow]
  intro s hs
  have hfun : IsFun s k M := mem_funcs.mp (hR s hs)
  rw [mem_pow]
  intro z hz
  obtain ⟨i, hi, rfl⟩ := hfun.mem.mp hz
  exact op_mem_pow (mem_bin.mpr (.inl (ord_omega.mem_trans hk hi))) (mem_bin.mpr (.inr (hfun.app hi)))

theorem mem_evalBound {M k φ R : V} (hk : k ∈ omega V) (hφ : φ ∈ vRank (omega V))
    (hR : R ⊆ funcs k M) : op (op k φ) R ∈ evalBound M :=
  op_mem_pow (mem_bin.mpr (.inl (mem_formBound hk hφ))) (mem_bin.mpr (.inr (mem_relBound hk hR)))

/-- Stage-0 atomic satisfaction pairs `((k, code), R)` for equality (tag 0) and membership (tag 1). -/
def evalBase (M : V) : V :=
  sep (evalBound M) (fun p =>
    ∃ k, k ∈ omega V ∧ ∃ i, i ∈ k ∧ ∃ j, j ∈ k ∧
      (p = op (op k (op (natV 0) (op i j))) (sep (funcs k M) (fun s => app s i = app s j)) ∨
       p = op (op k (op (natV 1) (op i j))) (sep (funcs k M) (fun s => app s i ∈ app s j))))

/-- One inductive step adding negation (tag 2), conjunction (tag 3), and existential projection (tag 4). -/
def evalStepNew (M T : V) : V :=
  sep (evalBound M) (fun p =>
    ∃ k, k ∈ omega V ∧
      ((∃ φ R, op (op k φ) R ∈ T ∧
          p = op (op k (op (natV 2) φ)) (diff (funcs k M) R)) ∨
       (∃ φ₁ φ₂ R₁ R₂, op (op k φ₁) R₁ ∈ T ∧ op (op k φ₂) R₂ ∈ T ∧
          p = op (op k (op (natV 3) (op φ₁ φ₂))) (cap R₁ R₂)) ∨
       (∃ φ R, op (op (succ k) φ) R ∈ T ∧
          p = op (op k (op (natV 4) φ))
            (sep (funcs k M) (fun s => ∃ x, x ∈ M ∧ bin s (up (op k x) (op k x)) ∈ R)))))

def evalStep (M T : V) : V := bin T (evalStepNew M T)

/-- The `ω`-indexed recursion building all finite-depth Tarski satisfaction pairs on `(M, ∈)`. -/
def evalStage (M : V) : V := omegaRec (evalBase M) (evalStep M)

/-- The complete internal Tarski satisfaction table `evalAll M` for `(M, ∈)`. -/
def evalAll (M : V) : V := un (repl (omega V) (app (evalStage M)))

/-- Internal first-order elementarity `IntElementary M j`: `j : M → M` preserves EVERY
internal formula relation in `evalAll M` (a SINGLE first-order `ZF` predicate!). -/
def IntElementary (M j : V) : Prop :=
  IsFun j M M ∧
  ∀ k φ R, k ∈ omega V → op (op k φ) R ∈ evalAll M →
    ∀ s, s ∈ funcs k M → (s ∈ R ↔ compGraph k j s ∈ R)

section EvalDefinability
variable {Γ : Ctx V} {M T j : Γ.I → V}

theorem relBound_df (dM : DT Γ M) : DT Γ (fun i => relBound (M i)) := by
  unfold relBound; definable

theorem evalBound_df (dM : DT Γ M) : DT Γ (fun i => evalBound (M i)) := by
  unfold evalBound relBound formBound; definable

theorem evalBase_df (dM : DT Γ M) : DT Γ (fun i => evalBase (M i)) := by
  unfold evalBase evalBound relBound formBound natV; definable

theorem evalStepNew_df (dM : DT Γ M) (dT : DT Γ T) : DT Γ (fun i => evalStepNew (M i) (T i)) := by
  unfold evalStepNew evalBound relBound formBound natV; definable

theorem evalStep_df (dM : DT Γ M) (dT : DT Γ T) : DT Γ (fun i => evalStep (M i) (T i)) := by
  unfold evalStep; exact bin_df dT (evalStepNew_df dM dT)

theorem evalStage_df (dM : DT Γ M) : DT Γ (fun i => evalStage (M i)) := by
  unfold evalStage
  exact omegaRec_df (evalBase_df dM) (evalStep_df dM.old DT.last)

theorem evalAll_df (dM : DT Γ M) : DT Γ (fun i => evalAll (M i)) := by
  unfold evalAll
  exact un_df (repl_df (.par (omega V)) (app_df (evalStage_df dM.old) DT.last))

theorem IntElementary_df (dM : DT Γ M) (dj : DT Γ j) :
    DP Γ (fun i => IntElementary (M i) (j i)) := by
  unfold IntElementary compGraph
  have dEA := evalAll_df dM
  refine .and (IsFun_df dj dM dM) ?_
  apply DP.all; apply DP.all; apply DP.all
  refine .imp (.mem DT.last.old.old (.par (omega V)))
    (.imp (.mem (op_df (op_df DT.last.old.old DT.last.old) DT.last) dEA.old.old.old) ?_)
  apply DP.all
  refine .imp (.mem DT.last (funcs_df DT.last.old.old.old dM.old.old.old.old))
    (.iff (.mem DT.last DT.last.old)
      (.mem (graph_df DT.last.old.old.old
        (app_df dj.old.old.old.old.old (app_df DT.last.old DT.last))) DT.last.old))

end EvalDefinability

theorem evalStage_zero (M : V) : app (evalStage M) ∅ = evalBase M :=
  omegaRec_zero (fun {_ _} dT => evalStep_df (.par M) dT)

theorem evalStage_succ (M : V) {n : V} (hn : n ∈ omega V) :
    app (evalStage M) (succ n) = evalStep M (app (evalStage M) n) :=
  omegaRec_succ (fun {_ _} dT => evalStep_df (.par M) dT) hn

theorem mem_evalAll_iff {M p : V} :
    p ∈ evalAll M ↔ ∃ n, n ∈ omega V ∧ p ∈ app (evalStage M) n := by
  unfold evalAll; rw [mem_un]
  have d : T₁ (app (evalStage M)) := by definable
  constructor
  · rintro ⟨w, hw, hpw⟩
    obtain ⟨n, hn, rfl⟩ := (mem_repl d).mp hw
    exact ⟨n, hn, hpw⟩
  · rintro ⟨n, hn, hpn⟩
    exact ⟨app (evalStage M) n, (mem_repl d).mpr ⟨n, hn, rfl⟩, hpn⟩

theorem evalStage_sub_all {M n p : V} (hn : n ∈ omega V) (hp : p ∈ app (evalStage M) n) :
    p ∈ evalAll M :=
  mem_evalAll_iff.mpr ⟨n, hn, hp⟩

theorem evalStage_mono (M : V) :
    ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ⊆ n →
      app (evalStage M) m ⊆ app (evalStage M) n := by
  intro m hm
  refine omega_induction
    (fun n => m ⊆ n → app (evalStage M) m ⊆ app (evalStage M) n)
    (by definable) ?_ ?_
  · intro hsub
    have hm0 : m = ∅ := ext fun z => ⟨fun hz => hsub z hz, fun hz => (not_mem_empty z hz).elim⟩
    rw [hm0]; exact fun _ h => h
  · intro n hn ih hsub
    rcases ((ord_of_mem_omega hm).subset_iff (ord_of_mem_omega hn).succ).mp hsub with hlt | rfl
    · have hle : m ⊆ n := by
        rcases mem_succ.mp hlt with hmn | rfl
        · exact (ord_of_mem_omega hn).mem_subset hmn
        · exact fun _ h => h
      intro z hz
      rw [evalStage_succ M hn, evalStep, mem_bin]
      exact .inl (ih hle z hz)
    · exact fun _ h => h

/-- Every entry `p ∈ app (evalStage M) n` lies in `evalBound M` and has `p = op (op k φ) R`
with `k ∈ ω`, `φ ∈ vRank ω`, and `R ⊆ funcs k M`. -/
theorem evalStage_shape (M : V) :
    ∀ n, n ∈ omega V → ∀ p, p ∈ app (evalStage M) n →
      p ∈ evalBound M ∧
      ∃ k φ R, p = op (op k φ) R ∧ k ∈ omega V ∧ φ ∈ vRank (omega V) ∧ R ⊆ funcs k M := by
  refine omega_induction
    (fun n => ∀ p, p ∈ app (evalStage M) n →
      p ∈ evalBound M ∧
      ∃ k φ R, p = op (op k φ) R ∧ k ∈ omega V ∧ φ ∈ vRank (omega V) ∧ R ⊆ funcs k M)
    (by unfold evalBound relBound formBound; definable) ?_ ?_
  · intro p hp
    rw [evalStage_zero] at hp
    obtain ⟨hb, k, hk, i, hi, j, hj, rfl | rfl⟩ := (mem_sep (by definable)).mp hp
    · have hφ : op (natV 0) (op i j) ∈ vRank (omega V) :=
        op_mem_vRank_omega (ord_mem_vRank ord_omega (natV_mem_omega 0))
          (op_mem_vRank_omega (ord_mem_vRank ord_omega (ord_omega.mem_trans hk hi))
            (ord_mem_vRank ord_omega (ord_omega.mem_trans hk hj)))
      exact ⟨hb, k, _, _, rfl, hk, hφ, fun _ h => ((mem_sep (by definable)).mp h).1⟩
    · have hφ : op (natV 1) (op i j) ∈ vRank (omega V) :=
        op_mem_vRank_omega (ord_mem_vRank ord_omega (natV_mem_omega 1))
          (op_mem_vRank_omega (ord_mem_vRank ord_omega (ord_omega.mem_trans hk hi))
            (ord_mem_vRank ord_omega (ord_omega.mem_trans hk hj)))
      exact ⟨hb, k, _, _, rfl, hk, hφ, fun _ h => ((mem_sep (by definable)).mp h).1⟩
  · intro n hn ih p hp
    rw [evalStage_succ M hn, evalStep, mem_bin] at hp
    rcases hp with hp | hp
    · exact ih p hp
    · obtain ⟨hb, k, hk, hcase⟩ := (mem_sep (by definable)).mp hp
      rcases hcase with ⟨φ, R, hT, rfl⟩ | ⟨φ₁, φ₂, R₁, R₂, hT1, hT2, rfl⟩ | ⟨φ, R, hT, rfl⟩
      · obtain ⟨_, k', φ', R', heq, _, hφ', _⟩ := ih _ hT
        obtain ⟨he1, _⟩ := op_inj heq
        obtain ⟨_, rfl⟩ := op_inj he1
        have hφ2 : op (natV 2) φ ∈ vRank (omega V) :=
          op_mem_vRank_omega (ord_mem_vRank ord_omega (natV_mem_omega 2)) hφ'
        exact ⟨hb, k, _, _, rfl, hk, hφ2, fun _ h => (mem_diff.mp h).1⟩
      · obtain ⟨_, _, _, _, heq1, _, hφ1, hR1⟩ := ih _ hT1
        obtain ⟨_, _, _, _, heq2, _, hφ2, _⟩ := ih _ hT2
        obtain ⟨he1, rfl⟩ := op_inj heq1; obtain ⟨rfl, rfl⟩ := op_inj he1
        obtain ⟨he2, _⟩ := op_inj heq2; obtain ⟨_, rfl⟩ := op_inj he2
        have hφ3 : op (natV 3) (op φ₁ φ₂) ∈ vRank (omega V) :=
          op_mem_vRank_omega (ord_mem_vRank ord_omega (natV_mem_omega 3))
            (op_mem_vRank_omega hφ1 hφ2)
        exact ⟨hb, k, _, _, rfl, hk, hφ3, fun z hz => hR1 z (mem_cap.mp hz).1⟩
      · obtain ⟨_, _, _, _, heq, _, hφ', _⟩ := ih _ hT
        obtain ⟨he1, _⟩ := op_inj heq; obtain ⟨_, rfl⟩ := op_inj he1
        have hφ4 : op (natV 4) φ ∈ vRank (omega V) :=
          op_mem_vRank_omega (ord_mem_vRank ord_omega (natV_mem_omega 4)) hφ'
        exact ⟨hb, k, _, _, rfl, hk, hφ4, fun _ h => ((mem_sep (by definable)).mp h).1⟩

theorem evalAll_shape {M p : V} (hp : p ∈ evalAll M) :
    p ∈ evalBound M ∧
    ∃ k φ R, p = op (op k φ) R ∧ k ∈ omega V ∧ φ ∈ vRank (omega V) ∧ R ⊆ funcs k M := by
  obtain ⟨n, hn, hpn⟩ := mem_evalAll_iff.mp hp
  exact evalStage_shape M n hn p hpn

/-- Origin lemma: every entry in `app (evalStage M) m` either comes from `evalBase M`
or from `evalStepNew M (app (evalStage M) m')` at some `m' ∈ ω`. -/
theorem evalStage_origin {M m p : V} (hm : m ∈ omega V) (hp : p ∈ app (evalStage M) m) :
    p ∈ evalBase M ∨ ∃ m', m' ∈ omega V ∧ p ∈ evalStepNew M (app (evalStage M) m') := by
  let S := sep (succ m) (fun u => p ∈ app (evalStage M) u)
  have dS : D₁ (fun u => p ∈ app (evalStage M) u) := by definable
  have hmS : m ∈ S := (mem_sep dS).mpr ⟨self_mem_succ m, hp⟩
  obtain ⟨m₀, hm₀S, hmin⟩ := (ord_of_mem_omega hm).succ.minimal
    (fun _ h => ((mem_sep dS).mp h).1) (neEmpty_of_mem hmS)
  obtain ⟨hm₀_sm, hpm₀⟩ := (mem_sep dS).mp hm₀S
  have hm₀_ω : m₀ ∈ omega V := by
    rcases mem_succ.mp hm₀_sm with h | rfl
    · exact ord_omega.mem_trans hm h
    · exact hm
  rcases omega_zero_or_succ hm₀_ω with rfl | ⟨m', hm', rfl⟩
  · left; rwa [evalStage_zero] at hpm₀
  · right
    have hnot : p ∉ app (evalStage M) m' := by
      intro hpm'
      have hm'S : m' ∈ S := (mem_sep dS).mpr
        ⟨(ord_of_mem_omega hm).succ.mem_trans hm₀_sm (self_mem_succ m'), hpm'⟩
      exact mem_not_self m' (hmin m' hm'S m' (self_mem_succ m'))
    rw [evalStage_succ M hm', evalStep, mem_bin] at hpm₀
    exact ⟨m', hm', hpm₀.resolve_left hnot⟩

/-- `evalAll M` is single-valued on formula codes `e = op k φ`! -/
theorem evalAll_functional {M e R₁ R₂ : V}
    (h1 : op e R₁ ∈ evalAll M) (h2 : op e R₂ ∈ evalAll M) : R₁ = R₂ := by
  have hmain : ∀ n, n ∈ omega V → ∀ e R₁, op e R₁ ∈ app (evalStage M) n →
      ∀ m, m ∈ omega V → ∀ R₂, op e R₂ ∈ app (evalStage M) m → R₁ = R₂ := by
    refine omega_induction
      (fun n => ∀ e R₁, op e R₁ ∈ app (evalStage M) n →
        ∀ m, m ∈ omega V → ∀ R₂, op e R₂ ∈ app (evalStage M) m → R₁ = R₂)
      (by definable) ?_ ?_
    · intro e R₁ h1 m hm R₂ h2
      rw [evalStage_zero] at h1
      obtain ⟨_, k, _, i, _, j, _, heq1 | heq1⟩ := (mem_sep (by definable)).mp h1
      · obtain ⟨rfl, rfl⟩ := op_inj heq1
        rcases evalStage_origin hm h2 with hb2 | ⟨m', _, hnew2⟩
        · obtain ⟨_, k', _, i', _, j', _, heq2 | heq2⟩ := (mem_sep (by definable)).mp hb2
          · obtain ⟨he, rfl⟩ := op_inj heq2
            obtain ⟨rfl, hφ⟩ := op_inj he
            obtain ⟨_, hij⟩ := op_inj hφ
            obtain ⟨rfl, rfl⟩ := op_inj hij
            rfl
          · obtain ⟨he, _⟩ := op_inj heq2
            obtain ⟨_, hφ⟩ := op_inj he
            exact (natV_ne (by decide : (0 : Nat) ≠ 1) (op_inj hφ).1).elim
        · obtain ⟨_, k', _, hcase2⟩ := (mem_sep (by definable)).mp hnew2
          rcases hcase2 with ⟨_, _, _, heq2⟩ | ⟨_, _, _, _, _, _, heq2⟩ | ⟨_, _, _, heq2⟩
          · exact (natV_ne (by decide : (0 : Nat) ≠ 2) (op_inj (op_inj (op_inj heq2).1).2).1).elim
          · exact (natV_ne (by decide : (0 : Nat) ≠ 3) (op_inj (op_inj (op_inj heq2).1).2).1).elim
          · exact (natV_ne (by decide : (0 : Nat) ≠ 4) (op_inj (op_inj (op_inj heq2).1).2).1).elim
      · obtain ⟨rfl, rfl⟩ := op_inj heq1
        rcases evalStage_origin hm h2 with hb2 | ⟨m', _, hnew2⟩
        · obtain ⟨_, k', _, i', _, j', _, heq2 | heq2⟩ := (mem_sep (by definable)).mp hb2
          · obtain ⟨he, _⟩ := op_inj heq2
            obtain ⟨_, hφ⟩ := op_inj he
            exact (natV_ne (by decide : (1 : Nat) ≠ 0) (op_inj hφ).1).elim
          · obtain ⟨he, rfl⟩ := op_inj heq2
            obtain ⟨rfl, hφ⟩ := op_inj he
            obtain ⟨_, hij⟩ := op_inj hφ
            obtain ⟨rfl, rfl⟩ := op_inj hij
            rfl
        · obtain ⟨_, k', _, hcase2⟩ := (mem_sep (by definable)).mp hnew2
          rcases hcase2 with ⟨_, _, _, heq2⟩ | ⟨_, _, _, _, _, _, heq2⟩ | ⟨_, _, _, heq2⟩
          · exact (natV_ne (by decide : (1 : Nat) ≠ 2) (op_inj (op_inj (op_inj heq2).1).2).1).elim
          · exact (natV_ne (by decide : (1 : Nat) ≠ 3) (op_inj (op_inj (op_inj heq2).1).2).1).elim
          · exact (natV_ne (by decide : (1 : Nat) ≠ 4) (op_inj (op_inj (op_inj heq2).1).2).1).elim
    · intro n hn ih e R₁ h1 m hm R₂ h2
      rw [evalStage_succ M hn, evalStep, mem_bin] at h1
      rcases h1 with h1old | h1new
      · exact ih e R₁ h1old m hm R₂ h2
      · obtain ⟨_, k, _, hcase1⟩ := (mem_sep (by definable)).mp h1new
        rcases hcase1 with ⟨φ, R', hT1, heq1⟩ | ⟨φ₁, φ₂, R₁', R₂', hT1a, hT1b, heq1⟩ | ⟨φ, R', hT1, heq1⟩
        · obtain ⟨rfl, rfl⟩ := op_inj heq1
          rcases evalStage_origin hm h2 with hb2 | ⟨m', hm', hnew2⟩
          · obtain ⟨_, _, _, _, _, _, _, heq2 | heq2⟩ := (mem_sep (by definable)).mp hb2
            · exact (natV_ne (by decide : (2 : Nat) ≠ 0) (op_inj (op_inj (op_inj heq2).1).2).1).elim
            · exact (natV_ne (by decide : (2 : Nat) ≠ 1) (op_inj (op_inj (op_inj heq2).1).2).1).elim
          · obtain ⟨_, k', _, hcase2⟩ := (mem_sep (by definable)).mp hnew2
            rcases hcase2 with ⟨φ', R'', hT2, heq2⟩ | ⟨_, _, _, _, _, _, heq2⟩ | ⟨_, _, _, heq2⟩
            · obtain ⟨he, rfl⟩ := op_inj heq2
              obtain ⟨rfl, hφ⟩ := op_inj he
              obtain ⟨_, rfl⟩ := op_inj hφ
              rw [ih (op k φ) R' hT1 m' hm' R'' hT2]
            · exact (natV_ne (by decide : (2 : Nat) ≠ 3) (op_inj (op_inj (op_inj heq2).1).2).1).elim
            · exact (natV_ne (by decide : (2 : Nat) ≠ 4) (op_inj (op_inj (op_inj heq2).1).2).1).elim
        · obtain ⟨rfl, rfl⟩ := op_inj heq1
          rcases evalStage_origin hm h2 with hb2 | ⟨m', hm', hnew2⟩
          · obtain ⟨_, _, _, _, _, _, _, heq2 | heq2⟩ := (mem_sep (by definable)).mp hb2
            · exact (natV_ne (by decide : (3 : Nat) ≠ 0) (op_inj (op_inj (op_inj heq2).1).2).1).elim
            · exact (natV_ne (by decide : (3 : Nat) ≠ 1) (op_inj (op_inj (op_inj heq2).1).2).1).elim
          · obtain ⟨_, k', _, hcase2⟩ := (mem_sep (by definable)).mp hnew2
            rcases hcase2 with ⟨_, _, _, heq2⟩ | ⟨φ₁', φ₂', R₁'', R₂'', hT2a, hT2b, heq2⟩ | ⟨_, _, _, heq2⟩
            · exact (natV_ne (by decide : (3 : Nat) ≠ 2) (op_inj (op_inj (op_inj heq2).1).2).1).elim
            · obtain ⟨he, rfl⟩ := op_inj heq2
              obtain ⟨rfl, hφ⟩ := op_inj he
              obtain ⟨_, hφ12⟩ := op_inj hφ
              obtain ⟨rfl, rfl⟩ := op_inj hφ12
              rw [ih (op k φ₁) R₁' hT1a m' hm' R₁'' hT2a,
                  ih (op k φ₂) R₂' hT1b m' hm' R₂'' hT2b]
            · exact (natV_ne (by decide : (3 : Nat) ≠ 4) (op_inj (op_inj (op_inj heq2).1).2).1).elim
        · obtain ⟨rfl, rfl⟩ := op_inj heq1
          rcases evalStage_origin hm h2 with hb2 | ⟨m', hm', hnew2⟩
          · obtain ⟨_, _, _, _, _, _, _, heq2 | heq2⟩ := (mem_sep (by definable)).mp hb2
            · exact (natV_ne (by decide : (4 : Nat) ≠ 0) (op_inj (op_inj (op_inj heq2).1).2).1).elim
            · exact (natV_ne (by decide : (4 : Nat) ≠ 1) (op_inj (op_inj (op_inj heq2).1).2).1).elim
          · obtain ⟨_, k', _, hcase2⟩ := (mem_sep (by definable)).mp hnew2
            rcases hcase2 with ⟨_, _, _, heq2⟩ | ⟨_, _, _, _, _, _, heq2⟩ | ⟨φ', R'', hT2, heq2⟩
            · exact (natV_ne (by decide : (4 : Nat) ≠ 2) (op_inj (op_inj (op_inj heq2).1).2).1).elim
            · exact (natV_ne (by decide : (4 : Nat) ≠ 3) (op_inj (op_inj (op_inj heq2).1).2).1).elim
            · obtain ⟨he, rfl⟩ := op_inj heq2
              obtain ⟨rfl, hφ⟩ := op_inj he
              obtain ⟨_, rfl⟩ := op_inj hφ
              rw [ih (op (succ k) φ) R' hT1 m' hm' R'' hT2]
  obtain ⟨n, hn, h1n⟩ := mem_evalAll_iff.mp h1
  obtain ⟨m, hm, h2m⟩ := mem_evalAll_iff.mp h2
  exact hmain n hn e R₁ h1n m hm R₂ h2m

/-! ### Closure helpers for `evalAll` & `IntElementary → Elementary` -/

theorem evalAll_eq {M k i j : V} (hk : k ∈ omega V) (hi : i ∈ k) (hj : j ∈ k) :
    op (op k (op (natV 0) (op i j))) (sep (funcs k M) (fun s => app s i = app s j)) ∈ evalAll M := by
  apply evalStage_sub_all empty_mem_omega
  rw [evalStage_zero]
  refine (mem_sep (by definable)).mpr ⟨mem_evalBound hk ?_ fun _ h => ((mem_sep (by definable)).mp h).1,
    k, hk, i, hi, j, hj, .inl rfl⟩
  exact op_mem_vRank_omega (ord_mem_vRank ord_omega (natV_mem_omega 0))
    (op_mem_vRank_omega (ord_mem_vRank ord_omega (ord_omega.mem_trans hk hi))
      (ord_mem_vRank ord_omega (ord_omega.mem_trans hk hj)))

theorem evalAll_mem {M k i j : V} (hk : k ∈ omega V) (hi : i ∈ k) (hj : j ∈ k) :
    op (op k (op (natV 1) (op i j))) (sep (funcs k M) (fun s => app s i ∈ app s j)) ∈ evalAll M := by
  apply evalStage_sub_all empty_mem_omega
  rw [evalStage_zero]
  refine (mem_sep (by definable)).mpr ⟨mem_evalBound hk ?_ fun _ h => ((mem_sep (by definable)).mp h).1,
    k, hk, i, hi, j, hj, .inr rfl⟩
  exact op_mem_vRank_omega (ord_mem_vRank ord_omega (natV_mem_omega 1))
    (op_mem_vRank_omega (ord_mem_vRank ord_omega (ord_omega.mem_trans hk hi))
      (ord_mem_vRank ord_omega (ord_omega.mem_trans hk hj)))

theorem evalAll_neg {M k φ R : V} (hk : k ∈ omega V) (h : op (op k φ) R ∈ evalAll M) :
    op (op k (op (natV 2) φ)) (diff (funcs k M) R) ∈ evalAll M := by
  obtain ⟨_, _, _, _, heq, _, hφ, _⟩ := evalAll_shape h
  obtain ⟨he1, _⟩ := op_inj heq; obtain ⟨_, rfl⟩ := op_inj he1
  obtain ⟨n, hn, hTn⟩ := mem_evalAll_iff.mp h
  apply evalStage_sub_all (succ_mem_omega hn)
  rw [evalStage_succ M hn, evalStep, mem_bin]
  right
  refine (mem_sep (by definable)).mpr ⟨mem_evalBound hk
    (op_mem_vRank_omega (ord_mem_vRank ord_omega (natV_mem_omega 2)) hφ)
    (fun _ hz => (mem_diff.mp hz).1), k, hk, .inl ⟨φ, R, hTn, rfl⟩⟩

theorem evalAll_and {M k φ₁ φ₂ R₁ R₂ : V} (hk : k ∈ omega V)
    (h1 : op (op k φ₁) R₁ ∈ evalAll M) (h2 : op (op k φ₂) R₂ ∈ evalAll M) :
    op (op k (op (natV 3) (op φ₁ φ₂))) (cap R₁ R₂) ∈ evalAll M := by
  obtain ⟨_, _, _, _, heq1, _, hφ1, hR1⟩ := evalAll_shape h1
  obtain ⟨he1, rfl⟩ := op_inj heq1; obtain ⟨rfl, rfl⟩ := op_inj he1
  obtain ⟨_, _, _, _, heq2, _, hφ2, _⟩ := evalAll_shape h2
  obtain ⟨he2, _⟩ := op_inj heq2; obtain ⟨_, rfl⟩ := op_inj he2
  obtain ⟨n₁, hn₁, hT1⟩ := mem_evalAll_iff.mp h1
  obtain ⟨n₂, hn₂, hT2⟩ := mem_evalAll_iff.mp h2
  let n := bin n₁ n₂
  have hn : n ∈ omega V := mem_bin_ord ord_omega hn₁ hn₂
  have h1n := evalStage_mono M n₁ hn₁ n hn (fun _ u => mem_bin.mpr (.inl u)) _ hT1
  have h2n := evalStage_mono M n₂ hn₂ n hn (fun _ u => mem_bin.mpr (.inr u)) _ hT2
  apply evalStage_sub_all (succ_mem_omega hn)
  rw [evalStage_succ M hn, evalStep, mem_bin]
  right
  refine (mem_sep (by definable)).mpr ⟨mem_evalBound hk
    (op_mem_vRank_omega (ord_mem_vRank ord_omega (natV_mem_omega 3)) (op_mem_vRank_omega hφ1 hφ2))
    (fun z hz => hR1 z (mem_cap.mp hz).1), k, hk, .inr (.inl ⟨φ₁, φ₂, R₁, R₂, h1n, h2n, rfl⟩)⟩

theorem evalAll_ex {M k φ R : V} (hk : k ∈ omega V) (h : op (op (succ k) φ) R ∈ evalAll M) :
    op (op k (op (natV 4) φ))
      (sep (funcs k M) (fun s => ∃ x, x ∈ M ∧ bin s (up (op k x) (op k x)) ∈ R)) ∈ evalAll M := by
  obtain ⟨_, _, _, _, heq, _, hφ, _⟩ := evalAll_shape h
  obtain ⟨he1, _⟩ := op_inj heq; obtain ⟨_, rfl⟩ := op_inj he1
  obtain ⟨n, hn, hTn⟩ := mem_evalAll_iff.mp h
  apply evalStage_sub_all (succ_mem_omega hn)
  rw [evalStage_succ M hn, evalStep, mem_bin]
  right
  refine (mem_sep (by definable)).mpr ⟨mem_evalBound hk
    (op_mem_vRank_omega (ord_mem_vRank ord_omega (natV_mem_omega 4)) hφ)
    (fun _ hz => ((mem_sep (by definable)).mp hz).1), k, hk, .inr (.inr ⟨φ, R, hTn, rfl⟩)⟩

/-- Extending a function `s : k → M` at `k ∉ k` with `x ∈ M`. -/
theorem isFun_ext_succ {M k s x : V} (hs : IsFun s k M) (hx : x ∈ M) :
    IsFun (bin s (up (op k x) (op k x))) (succ k) M ∧
    (∀ i, i ∈ k → app (bin s (up (op k x) (op k x))) i = app s i) ∧
    app (bin s (up (op k x) (op k x))) k = x := by
  let g : V → V := fun a => ifSet (a = k) x (app s a)
  have dg : T₁ g := by unfold g; definable
  have hgr : bin s (up (op k x) (op k x)) = graph (succ k) g := by
    apply ext; intro z
    rw [mem_bin, mem_up, mem_graph dg]
    constructor
    · intro hz
      rcases hz with hzs | hzu
      · obtain ⟨a, ha, rfl⟩ := hs.mem.mp hzs
        have hne : a ≠ k := fun h => mem_not_self k (h ▸ ha)
        exact ⟨a, mem_succ.mpr (.inl ha), by dsimp only [g]; rw [ifSet_neg hne]⟩
      · rcases hzu with rfl | rfl <;>
          exact ⟨k, self_mem_succ k, by dsimp only [g]; rw [ifSet_pos rfl]⟩
    · rintro ⟨a, ha, rfl⟩
      rcases mem_succ.mp ha with hak | rfl
      · have hne : a ≠ k := fun h => mem_not_self k (h ▸ hak)
        dsimp only [g]; rw [ifSet_neg hne]
        exact .inl (hs.op_mem.mpr ⟨hak, rfl⟩)
      · dsimp only [g]; rw [ifSet_pos rfl]
        exact .inr (.inl rfl)
  have hfun : IsFun (graph (succ k) g) (succ k) M := isFun_graph dg fun a ha => by
    rcases mem_succ.mp ha with hak | rfl
    · have hne : a ≠ k := fun h => mem_not_self k (h ▸ hak)
      dsimp only [g]; rw [ifSet_neg hne]; exact hs.app hak
    · dsimp only [g]; rw [ifSet_pos rfl]; exact hx
  rw [hgr]
  refine ⟨hfun, ?_, ?_⟩
  · intro i hi
    have hne : i ≠ k := fun h => mem_not_self k (h ▸ hi)
    rw [app_graph dg (mem_succ.mpr (.inl hi))]
    dsimp only [g]; rw [ifSet_neg hne]
  · rw [app_graph dg (self_mem_succ k)]
    dsimp only [g]; rw [ifSet_pos rfl]

/-- Syntactic size of a meta-level `Bk.Formula`. -/
def Formula.size : {α : Type} → Formula α → Nat
  | _, .mem _ _ => 1
  | _, .eq _ _ => 1
  | _, .neg a => a.size + 1
  | _, .and a b => a.size + b.size + 1
  | _, .all a => a.size + 1

theorem Formula.size_ren {α β : Type} (φ : Formula α) (f : α → β) :
    (φ.ren f).size = φ.size := by
  induction φ generalizing β with
  | mem _ _ => rfl
  | eq _ _ => rfl
  | neg a ih => exact congrArg (· + 1) (ih f)
  | and a b iha ihb =>
    change (a.ren f).size + (b.ren f).size + 1 = a.size + b.size + 1
    rw [iha f, ihb f]
  | all a ih =>
    change (a.ren (Option.map f)).size + 1 = a.size + 1
    rw [ih (Option.map f)]

/-- Every meta-level `Formula.sat` is definable (`DP`) in `ZF`. -/
theorem Formula.sat_df {α : Type} (φ : Formula α) :
    ∀ {Γ : Ctx V} {M : Γ.I → V} {v : Γ.I → α → V},
      DT Γ M → (∀ a, DT Γ (fun i => v i a)) →
      DP Γ (fun i => φ.sat (M i) (v i)) := by
  induction φ with
  | mem a b => intro _ _ _ _ dv; exact .mem (dv a) (dv b)
  | eq a b => intro _ _ _ _ dv; exact .eq (dv a) (dv b)
  | neg ψ ih => intro _ _ _ dM dv; exact .neg (ih dM dv)
  | and ψ₁ ψ₂ ih₁ ih₂ => intro _ _ _ dM dv; exact .and (ih₁ dM dv) (ih₂ dM dv)
  | all ψ ih =>
    intro Γ M v dM dv
    apply DP.all
    apply DP.imp (.mem DT.last dM.old)
    refine ih (Γ := Γ.more) (M := fun i => M i.1) (v := fun i o => extendEnv (v i.1) i.2 o) dM.old ?_
    intro o
    cases o with
    | none => exact DT.last
    | some a => exact (dv a).old

private theorem sat_app_d1 (M : V) {k : Nat} (φ : Formula (Fin k)) :
    D₁ (fun s => φ.sat M (fun i => app s (natV i.1))) :=
  fun {_ _} du => Formula.sat_df φ (DT.par M) (fun j => app_df du (DT.par (natV j.1)))

/-- Every standard Lean `Formula (Fin k)` has an internal satisfaction pair in `evalAll M`. -/
theorem evalAll_of_meta_formula (M : V) :
    ∀ (N : Nat) {k : Nat} (φ : Formula (Fin k)), φ.size ≤ N →
      ∃ c, op (op (natV k) c)
        (sep (funcs (natV k) M) (fun s => φ.sat M (fun i => app s (natV i.1)))) ∈ evalAll M := by
  intro N
  induction N with
  | zero =>
    intro k φ hle
    cases φ <;> simp [Formula.size] at hle
  | succ n ih =>
    intro k φ hle
    cases φ with
    | eq a b =>
      exact ⟨_, evalAll_eq (natV_mem_omega k) (natV_lt a.2) (natV_lt b.2)⟩
    | mem a b =>
      exact ⟨_, evalAll_mem (natV_mem_omega k) (natV_lt a.2) (natV_lt b.2)⟩
    | neg ψ =>
      obtain ⟨c, hc⟩ := ih ψ (by simp [Formula.size] at hle; omega)
      have hneg := evalAll_neg (natV_mem_omega k) hc
      have d1 : D₁ (fun s => ψ.sat M (fun i => app s (natV i.1))) := sat_app_d1 M ψ
      have d2 : D₁ (fun s => (Formula.neg ψ).sat M (fun i => app s (natV i.1))) :=
        fun du => DP.neg (d1 du)
      have heq : diff (funcs (natV k) M)
          (sep (funcs (natV k) M) (fun s => ψ.sat M (fun i => app s (natV i.1)))) =
          sep (funcs (natV k) M) (fun s => (Formula.neg ψ).sat M (fun i => app s (natV i.1))) := by
        apply ext; intro s; rw [mem_diff, mem_sep d1, mem_sep d2]
        exact ⟨fun ⟨hs, hn⟩ => ⟨hs, fun h => hn ⟨hs, h⟩⟩, fun ⟨hs, hn⟩ => ⟨hs, fun ⟨_, h⟩ => hn h⟩⟩
      exact ⟨_, heq ▸ hneg⟩
    | and ψ₁ ψ₂ =>
      obtain ⟨c₁, hc₁⟩ := ih ψ₁ (by simp [Formula.size] at hle; omega)
      obtain ⟨c₂, hc₂⟩ := ih ψ₂ (by simp [Formula.size] at hle; omega)
      have hand := evalAll_and (natV_mem_omega k) hc₁ hc₂
      have d1 : D₁ (fun s => ψ₁.sat M (fun i => app s (natV i.1))) := sat_app_d1 M ψ₁
      have d2 : D₁ (fun s => ψ₂.sat M (fun i => app s (natV i.1))) := sat_app_d1 M ψ₂
      have d12 : D₁ (fun s => (ψ₁.and ψ₂).sat M (fun i => app s (natV i.1))) :=
        fun du => DP.and (d1 du) (d2 du)
      have heq : cap
          (sep (funcs (natV k) M) (fun s => ψ₁.sat M (fun i => app s (natV i.1))))
          (sep (funcs (natV k) M) (fun s => ψ₂.sat M (fun i => app s (natV i.1)))) =
          sep (funcs (natV k) M) (fun s => (ψ₁.and ψ₂).sat M (fun i => app s (natV i.1))) := by
        apply ext; intro s; rw [mem_cap, mem_sep d1, mem_sep d2, mem_sep d12]
        exact ⟨fun ⟨⟨hs, ha⟩, ⟨_, hb⟩⟩ => ⟨hs, ha, hb⟩, fun ⟨hs, ha, hb⟩ => ⟨⟨hs, ha⟩, ⟨hs, hb⟩⟩⟩
      exact ⟨_, heq ▸ hand⟩
    | all ψ =>
      let emb : Option (Fin k) → Fin (k + 1) := fun
        | none => ⟨k, Nat.lt_succ_self k⟩
        | some i => ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      let ψ' : Formula (Fin (k + 1)) := ψ.ren emb
      have hsz : ψ'.size ≤ n := by
        dsimp only [ψ']; rw [Formula.size_ren]; simp [Formula.size] at hle; omega
      obtain ⟨c, hc⟩ := ih ψ' hsz
      have hneg := evalAll_neg (natV_mem_omega (k + 1)) hc
      have hex := evalAll_ex (natV_mem_omega k) hneg
      have hall := evalAll_neg (natV_mem_omega k) hex
      have dψ' : D₁ (fun s => ψ'.sat M (fun i => app s (natV i.1))) := sat_app_d1 M ψ'
      have dall : D₁ (fun s => (Formula.all ψ).sat M (fun i => app s (natV i.1))) :=
        sat_app_d1 M (Formula.all ψ)
      have heq : diff (funcs (natV k) M)
          (sep (funcs (natV k) M) (fun s => ∃ x, x ∈ M ∧ bin s (up (op (natV k) x) (op (natV k) x)) ∈
            diff (funcs (natV (k + 1)) M)
              (sep (funcs (natV (k + 1)) M) (fun s' => ψ'.sat M (fun i => app s' (natV i.1)))))) =
          sep (funcs (natV k) M) (fun s => (Formula.all ψ).sat M (fun i => app s (natV i.1))) := by
        apply ext; intro s; rw [mem_diff, mem_sep (by definable), mem_sep dall]
        constructor
        · rintro ⟨hs, hnot⟩
          refine ⟨hs, fun x hx => Classical.byContradiction fun hnsat => hnot ⟨hs, x, hx, ?_⟩⟩
          have hext := isFun_ext_succ (mem_funcs.mp hs) hx
          rw [mem_diff, mem_sep dψ']
          refine ⟨mem_funcs.mpr hext.1, fun ⟨_, hsat⟩ => hnsat ?_⟩
          have hmv := (Formula.sat_ren ψ emb (w := fun i => app (bin s (up (op (natV k) x) (op (natV k) x))) (natV i.1))
            (v := extendEnv (fun i => app s (natV i.1)) x)
            (fun o => match o with
              | none => hext.2.2
              | some i => hext.2.1 (natV i.1) (natV_lt i.2))).mp hsat
          exact hmv
        · rintro ⟨hs, hallSat⟩
          refine ⟨hs, fun ⟨_, x, hx, hmem⟩ => ?_⟩
          rw [mem_diff, mem_sep dψ'] at hmem
          apply hmem.2
          have hext := isFun_ext_succ (mem_funcs.mp hs) hx
          refine ⟨mem_funcs.mpr hext.1, ?_⟩
          exact (Formula.sat_ren ψ emb (w := fun i => app (bin s (up (op (natV k) x) (op (natV k) x))) (natV i.1))
            (v := extendEnv (fun i => app s (natV i.1)) x)
            (fun o => match o with
              | none => hext.2.2
              | some i => hext.2.1 (natV i.1) (natV_lt i.2))).mpr (hallSat x hx)
      exact ⟨_, heq ▸ hall⟩

/-- Encode any finite tuple `v : Fin k → M` as an internal function `s ∈ funcs (natV k) M`. -/
theorem encode_fin_tuple {M : V} :
    ∀ (k : Nat) (v : Fin k → V), (∀ i, v i ∈ M) →
      ∃ s, s ∈ funcs (natV k) M ∧ ∀ i : Fin k, app s (natV i.1) = v i := by
  intro k
  induction k with
  | zero =>
    intro _ _
    refine ⟨∅, mem_funcs.mpr ⟨?_, fun x hx => (not_mem_empty x hx).elim⟩, fun i => Fin.elim0 i⟩
    apply ext; intro z
    rw [mem_graph (by definable)]
    exact ⟨fun hz => (not_mem_empty z hz).elim, fun ⟨x, hx, _⟩ => (not_mem_empty x hx).elim⟩
  | succ k ih =>
    intro v hv
    obtain ⟨s, hs, hval⟩ := ih (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => hv _)
    have hext := isFun_ext_succ (mem_funcs.mp hs) (hv ⟨k, Nat.lt_succ_self k⟩)
    refine ⟨bin s (up (op (natV k) (v ⟨k, Nat.lt_succ_self k⟩)) (op (natV k) (v ⟨k, Nat.lt_succ_self k⟩))),
      mem_funcs.mpr hext.1, fun ⟨m, hm⟩ => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl
    · rw [hext.2.1 (natV m) (natV_lt hlt)]; exact hval ⟨m, hlt⟩
    · exact hext.2.2

/-- **Key Bridge Lemma 1 (`IntElementary → Elementary`)**:
Every internally elementary map `j : M → M` is externally `Elementary M j`. -/
theorem IntElementary.toElementary {M j : V} (h : IntElementary M j) : Elementary M j := by
  by_cases hM : M = ∅
  · refine ⟨h.1, fun φ v hv => ?_⟩
    have hveq : (fun i => app j (v i)) = v := funext fun i => by
      exfalso; have := hv i; rw [hM] at this; exact not_mem_empty _ this
    rw [hveq]
  · obtain ⟨d, hd⟩ := exists_mem hM
    apply (Audit.finite_iff_elementary hd).mp
    refine ⟨h.1, fun k φ v hv => ?_⟩
    obtain ⟨s, hs, hsval⟩ := encode_fin_tuple k v hv
    obtain ⟨c, hc⟩ := evalAll_of_meta_formula M φ.size φ (Nat.le_refl _)
    have hpres := h.2 (natV k) c _ (natV_mem_omega k) hc s hs
    have dsat : D₁ (fun s => φ.sat M (fun i => app s (natV i.1))) := sat_app_d1 M φ
    rw [mem_sep dsat, mem_sep dsat] at hpres
    have hcomp_fun : compGraph (natV k) j s ∈ funcs (natV k) M := mem_funcs.mpr
      (isFun_graph (by definable) (fun x hx => h.1.app ((mem_funcs.mp hs).app hx)))
    have h1 : (fun i : Fin k => app s (natV i.1)) = v := funext hsval
    have h2 : (fun i : Fin k => app (compGraph (natV k) j s) (natV i.1)) =
        (fun i : Fin k => app j (v i)) := funext fun i => by
      rw [app_compGraph (natV_lt i.2), hsval i]
    rw [h1, h2] at hpres
    exact ⟨fun hv' => (hpres.mp ⟨hs, hv'⟩).2, fun hjv => (hpres.mpr ⟨hcomp_fun, hjv⟩).2⟩

/-! ### Internalization `MT1 (vRank τ) evalAll`, `MP2 (vRank τ) IntElementary`, & `restrictV_intElementary` -/

section EvalInternal
variable {ζ : V} (cζ : ClosedLimit ζ)
include cζ

theorem MT.formBound_mt : MT0 (vRank ζ) (formBound V) := fun {_} =>
  MT.pow_mt cζ (MT.pow_mt cζ (MT.bin_mt cζ (MT.omega_mt cζ)
    (MT.congr (MT.vRankG_mt cζ (MT.omega_mt cζ)) (fun _ _ => vRankG_of_ord ord_omega))))

theorem MT.relBound_mt : MT1 (vRank ζ) (relBound (V := V)) := fun dM =>
  MT.pow_mt cζ (MT.pow_mt cζ (MT.pow_mt cζ (MT.pow_mt cζ (MT.bin_mt cζ (MT.omega_mt cζ) dM))))

theorem MT.evalBound_mt : MT1 (vRank ζ) (evalBound (V := V)) := fun dM =>
  MT.pow_mt cζ (MT.pow_mt cζ (MT.bin_mt cζ (MT.formBound_mt cζ) (MT.relBound_mt cζ dM)))

theorem MT.evalBase_mt : MT1 (vRank ζ) (evalBase (V := V)) := by
  intro Γ M dM
  have hM := trans_vRank cζ.ord
  unfold evalBase
  refine MT.sep_mt cζ (MT.evalBound_mt cζ dM) ?_ (fun _ => by unfold natV; definable)
  exact MP.bex hM (MT.omega_mt cζ)
    (MP.bex hM .last
      (MP.bex hM MT.last.old
        (.or
          (.eq MT.last.old.old.old
            (MT.op_mt cζ
              (MT.op_mt cζ MT.last.old.old (MT.op_mt cζ (MT.natV_mt cζ 0) (MT.op_mt cζ MT.last.old .last)))
              (MT.sep_mt cζ (MT.funcs_mt cζ MT.last.old.old dM.old.old.old.old)
                (.eq (MT.app_mt cζ .last MT.last.old.old) (MT.app_mt cζ .last MT.last.old))
                (fun _ => by definable))))
          (.eq MT.last.old.old.old
            (MT.op_mt cζ
              (MT.op_mt cζ MT.last.old.old (MT.op_mt cζ (MT.natV_mt cζ 1) (MT.op_mt cζ MT.last.old .last)))
              (MT.sep_mt cζ (MT.funcs_mt cζ MT.last.old.old dM.old.old.old.old)
                (.mem (MT.app_mt cζ .last MT.last.old.old) (MT.app_mt cζ .last MT.last.old))
                (fun _ => by definable)))))))

theorem MT.evalStepNew_mt : MT2 (vRank ζ) (evalStepNew (V := V)) := by
  intro Γ M T dM dT
  have hM := trans_vRank cζ.ord
  unfold evalStepNew
  refine MT.sep_mt cζ (MT.evalBound_mt cζ dM) ?_ (fun _ => by unfold natV; definable)
  refine MP.bex hM (MT.omega_mt cζ) ?_
  have dC2 : MP (vRank ζ) Γ.more.more (fun u =>
      ∃ φ R, op (op u.2 φ) R ∈ T u.1.1 ∧
        u.1.2 = op (op u.2 (op (natV 2) φ)) (diff (funcs u.2 (M u.1.1)) R)) := by
    refine MP.congr
      (MP.ex (p := fun (u : Γ.more.more.I) φ =>
        ∃ R, R ∈ vRank ζ ∧ op (op u.2 φ) R ∈ T u.1.1 ∧
          u.1.2 = op (op u.2 (op (natV 2) φ)) (diff (funcs u.2 (M u.1.1)) R))
        (MP.ex (p := fun (u : Γ.more.more.more.I) R =>
          op (op u.1.2 u.2) R ∈ T u.1.1.1 ∧
            u.1.1.2 = op (op u.1.2 (op (natV 2) u.2)) (diff (funcs u.1.2 (M u.1.1.1)) R))
          (.and (.mem (MT.op_mt cζ (MT.op_mt cζ MT.last.old.old MT.last.old) .last) dT.old.old.old.old)
            (.eq MT.last.old.old.old
              (MT.op_mt cζ (MT.op_mt cζ MT.last.old.old (MT.op_mt cζ (MT.natV_mt cζ 2) MT.last.old))
                (MT.diff_mt cζ (MT.funcs_mt cζ MT.last.old.old dM.old.old.old.old) .last))))))
      (fun u hu => by
        have hTM := dT.old.old.inM hu
        constructor
        · rintro ⟨φ, _, R, _, h1, h2⟩; exact ⟨φ, R, h1, h2⟩
        · rintro ⟨φ, R, h1, h2⟩
          obtain ⟨hkφM, hRM⟩ := op_parts hM (hM _ hTM _ h1)
          exact ⟨φ, (op_parts hM hkφM).2, R, hRM, h1, h2⟩)
  have dC3 : MP (vRank ζ) Γ.more.more (fun u =>
      ∃ φ₁ φ₂ R₁ R₂, op (op u.2 φ₁) R₁ ∈ T u.1.1 ∧ op (op u.2 φ₂) R₂ ∈ T u.1.1 ∧
        u.1.2 = op (op u.2 (op (natV 3) (op φ₁ φ₂))) (cap R₁ R₂)) := by
    refine MP.congr
      (MP.ex (p := fun (u : Γ.more.more.I) φ₁ =>
        ∃ φ₂, φ₂ ∈ vRank ζ ∧ ∃ R₁, R₁ ∈ vRank ζ ∧ ∃ R₂, R₂ ∈ vRank ζ ∧
          op (op u.2 φ₁) R₁ ∈ T u.1.1 ∧ op (op u.2 φ₂) R₂ ∈ T u.1.1 ∧
          u.1.2 = op (op u.2 (op (natV 3) (op φ₁ φ₂))) (cap R₁ R₂))
        (MP.ex (p := fun (u : Γ.more.more.more.I) φ₂ =>
          ∃ R₁, R₁ ∈ vRank ζ ∧ ∃ R₂, R₂ ∈ vRank ζ ∧
            op (op u.1.2 u.2) R₁ ∈ T u.1.1.1 ∧ op (op u.1.2 φ₂) R₂ ∈ T u.1.1.1 ∧
            u.1.1.2 = op (op u.1.2 (op (natV 3) (op u.2 φ₂))) (cap R₁ R₂))
          (MP.ex (p := fun (u : Γ.more.more.more.more.I) R₁ =>
            ∃ R₂, R₂ ∈ vRank ζ ∧
              op (op u.1.1.2 u.1.2) R₁ ∈ T u.1.1.1.1 ∧ op (op u.1.1.2 u.2) R₂ ∈ T u.1.1.1.1 ∧
              u.1.1.1.2 = op (op u.1.1.2 (op (natV 3) (op u.1.2 u.2))) (cap R₁ R₂))
            (MP.ex (p := fun (u : Γ.more.more.more.more.more.I) R₂ =>
              op (op u.1.1.1.2 u.1.1.2) u.2 ∈ T u.1.1.1.1.1 ∧ op (op u.1.1.1.2 u.1.2) R₂ ∈ T u.1.1.1.1.1 ∧
              u.1.1.1.1.2 = op (op u.1.1.1.2 (op (natV 3) (op u.1.1.2 u.1.2))) (cap u.2 R₂))
              (.and (.mem (MT.op_mt cζ (MT.op_mt cζ MT.last.old.old.old.old MT.last.old.old.old) MT.last.old)
                  dT.old.old.old.old.old.old)
                (.and (.mem (MT.op_mt cζ (MT.op_mt cζ MT.last.old.old.old.old MT.last.old.old) .last)
                    dT.old.old.old.old.old.old)
                  (.eq MT.last.old.old.old.old.old
                    (MT.op_mt cζ
                      (MT.op_mt cζ MT.last.old.old.old.old
                        (MT.op_mt cζ (MT.natV_mt cζ 3) (MT.op_mt cζ MT.last.old.old.old MT.last.old.old)))
                      (MT.cap_mt cζ MT.last.old .last)))))))))
      (fun u hu => by
        have hTM := dT.old.old.inM hu
        constructor
        · rintro ⟨φ₁, _, φ₂, _, R₁, _, R₂, _, h1, h2, h3⟩; exact ⟨φ₁, φ₂, R₁, R₂, h1, h2, h3⟩
        · rintro ⟨φ₁, φ₂, R₁, R₂, h1, h2, h3⟩
          obtain ⟨hk1, hR1M⟩ := op_parts hM (hM _ hTM _ h1)
          obtain ⟨hk2, hR2M⟩ := op_parts hM (hM _ hTM _ h2)
          exact ⟨φ₁, (op_parts hM hk1).2, φ₂, (op_parts hM hk2).2, R₁, hR1M, R₂, hR2M, h1, h2, h3⟩)
  have dC4 : MP (vRank ζ) Γ.more.more (fun u =>
      ∃ φ R, op (op (succ u.2) φ) R ∈ T u.1.1 ∧
        u.1.2 = op (op u.2 (op (natV 4) φ))
          (sep (funcs u.2 (M u.1.1)) (fun s => ∃ x, x ∈ M u.1.1 ∧ bin s (up (op u.2 x) (op u.2 x)) ∈ R))) := by
    refine MP.congr
      (MP.ex (p := fun (u : Γ.more.more.I) φ =>
        ∃ R, R ∈ vRank ζ ∧ op (op (succ u.2) φ) R ∈ T u.1.1 ∧
          u.1.2 = op (op u.2 (op (natV 4) φ))
            (sep (funcs u.2 (M u.1.1)) (fun s => ∃ x, x ∈ M u.1.1 ∧ bin s (up (op u.2 x) (op u.2 x)) ∈ R)))
        (MP.ex (p := fun (u : Γ.more.more.more.I) R =>
          op (op (succ u.1.2) u.2) R ∈ T u.1.1.1 ∧
            u.1.1.2 = op (op u.1.2 (op (natV 4) u.2))
              (sep (funcs u.1.2 (M u.1.1.1)) (fun s => ∃ x, x ∈ M u.1.1.1 ∧ bin s (up (op u.1.2 x) (op u.1.2 x)) ∈ R)))
          (.and (.mem (MT.op_mt cζ (MT.op_mt cζ (MT.succ_mt cζ MT.last.old.old) MT.last.old) .last)
              dT.old.old.old.old)
            (.eq MT.last.old.old.old
              (MT.op_mt cζ (MT.op_mt cζ MT.last.old.old (MT.op_mt cζ (MT.natV_mt cζ 4) MT.last.old))
                (MT.sep_mt cζ (MT.funcs_mt cζ MT.last.old.old dM.old.old.old.old)
                  (MP.bex hM dM.old.old.old.old.old
                    (.mem
                      (MT.bin_mt cζ MT.last.old
                        (MT.up_mt cζ (MT.op_mt cζ MT.last.old.old.old.old .last)
                          (MT.op_mt cζ MT.last.old.old.old.old .last)))
                      MT.last.old.old))
                  (fun _ => by definable)))))))
      (fun u hu => by
        have hTM := dT.old.old.inM hu
        constructor
        · rintro ⟨φ, _, R, _, h1, h2⟩; exact ⟨φ, R, h1, h2⟩
        · rintro ⟨φ, R, h1, h2⟩
          obtain ⟨hkφM, hRM⟩ := op_parts hM (hM _ hTM _ h1)
          exact ⟨φ, (op_parts hM hkφM).2, R, hRM, h1, h2⟩)
  exact .or dC2 (.or dC3 dC4)

theorem MT.evalStep_mt : MT2 (vRank ζ) (evalStep (V := V)) := fun dM dT =>
  MT.bin_mt cζ dT (MT.evalStepNew_mt cζ dM dT)

omit cζ in
theorem sep_sub_any (a : V) (p : V → Prop) : sep a p ⊆ a := by
  intro z hz
  unfold sep desc at hz
  split at hz
  · rename_i h
    exact (((Classical.choose_spec h (Classical.choose h)).mpr rfl z).mp hz).1
  · exact (not_mem_empty z hz).elim

theorem evalBound_mem_vRank {M : V} (hMM : M ∈ vRank ζ) : evalBound M ∈ vRank ζ := by
  have hvω : vRank (omega V) ∈ vRank ζ := vRank_mem_vRank cζ ord_omega cζ.omega_mem
  have hFB : formBound V ∈ vRank ζ := cζ.pow_mem (cζ.pow_mem (cζ.bin_mem cζ.omega_vRank hvω))
  have hRB : relBound M ∈ vRank ζ :=
    cζ.pow_mem (cζ.pow_mem (cζ.pow_mem (cζ.pow_mem (cζ.bin_mem cζ.omega_vRank hMM))))
  exact cζ.pow_mem (cζ.pow_mem (cζ.bin_mem hFB hRB))

theorem evalAll_mem_vRank {M : V} (hMM : M ∈ vRank ζ) : evalAll M ∈ vRank ζ :=
  cζ.sub_mem (evalBound_mem_vRank cζ hMM) (fun _ hp => (evalAll_shape hp).1)

theorem evalStage_mem_vRank {M : V} (hMM : M ∈ vRank ζ) : evalStage M ∈ vRank ζ := by
  have hM := trans_vRank cζ.ord
  have hEB : evalBound M ∈ vRank ζ := evalBound_mem_vRank cζ hMM
  have hbase : evalBase M ∈ pow (evalBound M) :=
    mem_pow.mpr (sep_sub_any (evalBound M) _)
  have hstep : ∀ y, y ∈ pow (evalBound M) → evalStep M y ∈ pow (evalBound M) := by
    intro y hy
    apply mem_pow.mpr; intro z hz
    rcases mem_bin.mp hz with h | h
    · exact mem_pow.mp hy z h
    · exact sep_sub_any (evalBound M) _ z h
  have hfun : IsFun (evalStage M) (omega V) (pow (evalBound M)) :=
    omegaRec_fun (fun {_ _} dT => evalStep_df (.par M) dT) hbase hstep
  exact hM _ (cζ.funcs_mem cζ.omega_vRank (cζ.pow_mem hEB)) _ (mem_funcs.mpr hfun)

theorem MT.evalStage_mt : MT1 (vRank ζ) (evalStage (V := V)) := by
  intro Γ M dM
  have dStep : MT (vRank ζ) Γ.more.more (fun i =>
      omegaStep (evalBase (M i.1.1)) (evalStep (M i.1.1)) i.2 i.1.2) := by
    refine MT.unique (p := fun i w =>
        (i.2 = ∅ ∧ w = evalBase (M i.1.1)) ∨
        (i.2 ≠ ∅ ∧ w = evalStep (M i.1.1) (app i.1.2 (un i.2))))
      (.or (.and (.eq MT.last.old (MT.empty_mt cζ)) (.eq .last (MT.evalBase_mt cζ dM.old.old.old)))
        (.and (MT.ne MT.last.old (MT.empty_mt cζ))
          (.eq .last (MT.evalStep_mt cζ dM.old.old.old
            (MT.app_mt cζ MT.last.old.old (MT.un_mt cζ MT.last.old)))))) ?_
    intro i hi
    unfold omegaStep
    by_cases h0 : i.2 = ∅
    · rw [ifSet_pos h0]
      refine ⟨(MT.evalBase_mt cζ dM.old.old).inM hi, fun w _ => ?_⟩
      constructor
      · rintro (⟨_, rfl⟩ | ⟨hne, _⟩)
        · rfl
        · exact (hne h0).elim
      · rintro rfl; exact .inl ⟨h0, rfl⟩
    · rw [ifSet_neg h0]
      have hwM := (MT.evalStep_mt cζ dM.old.old
        (MT.app_mt cζ MT.last.old (MT.un_mt cζ .last))).inM hi
      refine ⟨hwM, fun w _ => ?_⟩
      constructor
      · rintro (⟨heq, _⟩ | ⟨_, rfl⟩)
        · exact (h0 heq).elim
        · rfl
      · rintro rfl; exact .inr ⟨h0, rfl⟩
  have dRG := MT.isRecGraph_mp cζ (Γ := Γ.more) (a := fun _ => omega V)
    (g := fun j => j.2) (F := fun j => omegaStep (evalBase (M j.1)) (evalStep (M j.1)))
    (MT.omega_mt cζ) .last dStep
  refine MT.unique (p := fun i g =>
      IsRecGraph (vRank ζ) (omega V) (omegaStep (evalBase (M i)) (evalStep (M i))) g) dRG ?_
  intro i hi
  have hrecM : evalStage (M i) ∈ vRank ζ := evalStage_mem_vRank cζ (dM.inM hi)
  refine ⟨hrecM, fun g hgM => ?_⟩
  exact isRecGraph_iff_eq cζ (by definable)
    (defOmegaStep (evalBase (M i)) (fun {_ _} dT => evalStep_df (.par (M i)) dT))
    (mem_wfOn (omega V)) (omegaStep_local (evalBase (M i)) (evalStep (M i))) hrecM hgM

theorem MT.evalAll_mt : MT1 (vRank ζ) (evalAll (V := V)) := by
  intro Γ M dM
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ.more (fun u =>
      ∀ z, z ∈ vRank ζ → (z ∈ u.2 ↔ ∃ n, n ∈ omega V ∧ z ∈ app (evalStage (M u.1)) n)) :=
    MP.all (p := fun (u : Γ.more.I) z => z ∈ u.2 ↔ ∃ n, n ∈ omega V ∧ z ∈ app (evalStage (M u.1)) n)
      (.iff (.mem .last MT.last.old)
        (MP.bex hM (MT.omega_mt cζ)
          (.mem MT.last.old (MT.app_mt cζ (MT.evalStage_mt cζ dM.old.old.old) .last))))
  refine MT.unique (p := fun i w =>
      ∀ z, z ∈ vRank ζ → (z ∈ w ↔ ∃ n, n ∈ omega V ∧ z ∈ app (evalStage (M i)) n)) dP ?_
  intro i hi
  have hEA : evalAll (M i) ∈ vRank ζ := evalAll_mem_vRank cζ (dM.inM hi)
  refine ⟨hEA, fun w hwM => ?_⟩
  constructor
  · intro hw
    apply ext; intro z; rw [mem_evalAll_iff]
    constructor
    · intro hz; exact (hw z (hM _ hwM _ hz)).mp hz
    · intro hz; exact (hw z (hM _ hEA _ (mem_evalAll_iff.mpr hz))).mpr hz
  · rintro rfl z _; exact mem_evalAll_iff

theorem MP.IntElementary_mp : MP2 (vRank ζ) (IntElementary (V := V)) := by
  intro Γ M j dM dj
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ (fun i =>
      IsFun (j i) (M i) (M i) ∧
      ∀ p, p ∈ evalAll (M i) → ∀ k, k ∈ omega V →
        ∀ φ, φ ∈ vRank (omega V) → ∀ R, R ∈ relBound (M i) →
          p = op (op k φ) R → ∀ s, s ∈ funcs k (M i) →
            (s ∈ R ↔ compGraph k (j i) s ∈ R)) := by
    have hvω : MT0 (vRank ζ) (vRank (omega V)) := fun {_} =>
      MT.congr (MT.vRankG_mt cζ (MT.omega_mt cζ)) (fun _ _ => vRankG_of_ord ord_omega)
    refine .and (MP.IsFun_mp cζ dj dM dM) ?_
    refine MP.ball hM (MT.evalAll_mt cζ dM)
      (MP.ball hM (MT.omega_mt cζ)
        (MP.ball hM (hvω (Γ := Γ.more.more))
          (MP.ball hM (MT.relBound_mt cζ dM.old.old.old)
            (.imp (.eq MT.last.old.old.old (MT.op_mt cζ (MT.op_mt cζ MT.last.old.old MT.last.old) .last))
              (MP.ball hM (MT.funcs_mt cζ MT.last.old.old dM.old.old.old.old)
                (.iff (.mem .last MT.last.old)
                  (.mem (MT.compGraph_mt cζ MT.last.old.old.old dj.old.old.old.old.old .last)
                    MT.last.old)))))))
  refine MP.congr dP (fun i _ => ?_)
  unfold IntElementary
  apply and_congr_right; intro _
  constructor
  · intro h k φ R hk hmem s hs
    obtain ⟨_, _, _, _, heq, _, hφ, hR⟩ := evalAll_shape hmem
    obtain ⟨he1, rfl⟩ := op_inj heq; obtain ⟨rfl, rfl⟩ := op_inj he1
    exact h _ hmem k hk φ hφ R (mem_relBound hk hR) rfl s hs
  · intro h p hp k hk φ _ R _ heq s hs
    exact h k φ R hk (heq ▸ hp) s hs

/-- **Key Bridge Lemma 2 (`Elementary.omega_lt_crit`)**:
Any `j : V_ζ ≺ V_ζ` (`ClosedLimit ζ`) with `CriticalAt j κ` (`κ ∈ ζ`) satisfies `omega V ∈ κ`. -/
theorem Elementary.omega_lt_crit {j κ : V} (ej : Elementary (vRank ζ) j)
    (cp : CriticalAt j κ) (_hκ : κ ∈ ζ) : omega V ∈ κ := by
  rcases ord_omega.trichotomy cp.1 with hlt | heq | hgt
  · exact hlt
  · exfalso
    have hfix : app j (omega V) = omega V := ej.preserves_MT0 (MT.omega_mt cζ)
    exact cp.2.1 (heq ▸ hfix)
  · exact (cp.2.1 (ej.fixes_omega cζ κ hgt)).elim

omit cζ in
theorem isFun_compGraph {A B C f g : V} (hf : IsFun f A B) (hg : IsFun g B C) :
    IsFun (compGraph A g f) A C :=
  isFun_graph (f := fun x => app g (app f x)) (by definable) (fun x hx => hg.app (hf.app hx))

/-- **Key Bridge Lemma 3 (`Elementary.restrictV_intElementary`)**:
If `j : V_ζ ≺ V_ζ` (`ClosedLimit ζ`) has `CriticalAt j κ` (`κ ∈ ζ`) and fixes `β ∈ ζ`
(`Ord β`, `app j β = β`), then `restrictV j β` is **internally elementary** on `vRank β`
(even in externally nonstandard models of `ZF`!). -/
theorem Elementary.restrictV_intElementary {j κ β : V} (ej : Elementary (vRank ζ) j)
    (cp : CriticalAt j κ) (hκ : κ ∈ ζ) (oβ : Ord β) (hβ : β ∈ ζ) (hfixβ : app j β = β) :
    IntElementary (vRank β) (restrictV j β) := by
  have hM := trans_vRank cζ.ord
  have hωκ : omega V ∈ κ := ej.omega_lt_crit cζ cp hκ
  have hfixVω : ∀ x, x ∈ vRank (omega V) → app j x = x := fun x hx =>
    ej.fixes_vRank_below_crit cζ cp hκ x (vRank_sub_of_mem cp.1 hωκ x hx)
  have hVβM : vRank β ∈ vRank ζ := vRank_mem_vRank cζ oβ hβ
  have hfixVβ : app j (vRank β) = vRank β := (ej.vRank_map cζ oβ hβ).trans (congrArg vRank hfixβ)
  have hEA_M : evalAll (vRank β) ∈ vRank ζ := evalAll_mem_vRank cζ hVβM
  have hfixEA : app j (evalAll (vRank β)) = evalAll (vRank β) :=
    (ej.preserves_MT1 (MT.evalAll_mt cζ) hVβM).trans (congrArg evalAll hfixVβ)
  have hresFun : IsFun (restrictV j β) (vRank β) (vRank β) := by
    have h1 := restrictV_isFun_of_vRank_map cζ ej.1 (fun _ _ hx hy => ej.mem_iff hx hy)
      (fun _ oγ hγ => ej.vRank_map cζ oγ hγ) oβ hβ
    rwa [hfixβ] at h1
  refine ⟨hresFun, fun k φ R hk hmem s hs => ?_⟩
  obtain ⟨_, _, _, _, heq, _, hφ, _⟩ := evalAll_shape hmem
  obtain ⟨he1, rfl⟩ := op_inj heq; obtain ⟨rfl, rfl⟩ := op_inj he1
  have hkφ_Vω : op k φ ∈ vRank (omega V) := op_mem_vRank_omega (ord_mem_vRank ord_omega hk) hφ
  have hfix_kφ : app j (op k φ) = op k φ := hfixVω _ hkφ_Vω
  have hpM : op (op k φ) R ∈ vRank ζ := hM _ hEA_M _ hmem
  obtain ⟨hkφM, hRM⟩ := op_parts hM hpM
  have hjmem : op (op k φ) (app j R) ∈ evalAll (vRank β) := by
    have h1 : app j (op (op k φ) R) ∈ app j (evalAll (vRank β)) :=
      (ej.mem_iff hpM hEA_M).mp hmem
    have h2 : app j (op (op k φ) R) = op (op k φ) (app j R) :=
      (ej.preserves_MT2 (MT.op_mt cζ) hkφM hRM).trans (congrArg (fun u => op u (app j R)) hfix_kφ)
    rw [h2, hfixEA] at h1
    exact h1
  have hfixR : app j R = R := evalAll_functional hjmem hmem
  have hkM : k ∈ vRank ζ := hM _ cζ.omega_vRank _ hk
  have hsM : s ∈ vRank ζ := hM _ (cζ.funcs_mem hkM hVβM) _ hs
  have hsFun : IsFun s k (vRank β) := mem_funcs.mp hs
  have hjsFun : IsFun (app j s) k (vRank β) := by
    have h1 := (ej.preserves_MP3 (MP.IsFun_mp cζ) hsM hkM hVβM).mp hsFun
    rw [ej.fixes_omega cζ k hk, hfixVβ] at h1
    exact h1
  have hcgFun : IsFun (compGraph k (restrictV j β) s) k (vRank β) :=
    isFun_compGraph hsFun hresFun
  have hjs_eq : app j s = compGraph k (restrictV j β) s := by
    apply hjsFun.ext hcgFun
    intro i hi
    have hiω : i ∈ omega V := ord_omega.mem_trans hk hi
    have hiM : i ∈ vRank ζ := hM _ cζ.omega_vRank _ hiω
    have hfi : app j i = i := ej.fixes_omega cζ i hiω
    have hstep1 : app (app j s) i = app (app j s) (app j i) := congrArg (app (app j s)) hfi.symm
    have hstep2 : app (app j s) (app j i) = app j (app s i) :=
      (ej.preserves_MT2 (MT.app_mt cζ) hsM hiM).symm
    have hstep3 : app j (app s i) = app (restrictV j β) (app s i) :=
      (app_restrictV (hsFun.app hi)).symm
    have hstep4 : app (restrictV j β) (app s i) = app (compGraph k (restrictV j β) s) i :=
      (app_compGraph hi).symm
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
  have hiff : s ∈ R ↔ app j s ∈ app j R := ej.mem_iff hsM hRM
  rw [hjs_eq, hfixR] at hiff
  exact hiff

end EvalInternal

/-! ## 2. `RankBerkeley`, `LeastRankBerkeley`, Universal Floor & Zero-Fixity Gap -/

/-- `lam` is a Rank-Berkeley cardinal (standard first-order `Elementary` formulation):
nonzero ordinal `lam` such that for every `α < lam` and every ordinal `β ≥ lam`, there exists
an elementary `j : V_β ≺ V_β` with `α < crit(j) < lam`. -/
def RankBerkeley (lam : V) : Prop :=
  Ord lam ∧ lam ≠ ∅ ∧
  ∀ α, α ∈ lam → ∀ β, Ord β → lam ⊆ β →
    ∃ j, Elementary (vRank β) j ∧ ∃ κ, CriticalAt j κ ∧ α ∈ κ ∧ κ ∈ lam

/-- Internal Rank-Berkeley property using `IntElementary (vRank β) j` (a single `ZF` predicate). -/
def IntRankBerkeley (lam : V) : Prop :=
  Ord lam ∧ lam ≠ ∅ ∧
  ∀ α, α ∈ lam → ∀ β, Ord β → lam ⊆ β →
    ∃ j, IntElementary (vRank β) j ∧ ∃ κ, CriticalAt j κ ∧ α ∈ κ ∧ κ ∈ lam

/-- `lam` is the **least** Rank-Berkeley cardinal. -/
def LeastRankBerkeley (lam : V) : Prop :=
  RankBerkeley lam ∧ ∀ γ, γ ∈ lam → ¬ RankBerkeley γ

theorem IntRankBerkeley.toRankBerkeley {lam : V} (h : IntRankBerkeley lam) : RankBerkeley lam :=
  ⟨h.1, h.2.1, fun α hα β oβ hsub =>
    let ⟨j, ej, κ, cp, hακ, hκl⟩ := h.2.2 α hα β oβ hsub
    ⟨j, ej.toElementary, κ, cp, hακ, hκl⟩⟩

/-- Failure witness predicate: `β ≥ γ` witnesses that `γ` fails `IntRankBerkeley`. -/
def FailAt (γ β : V) : Prop :=
  Ord β ∧ γ ⊆ β ∧ ∃ α, α ∈ γ ∧
    ¬ ∃ k, IntElementary (vRank β) k ∧ ∃ c, CriticalAt k c ∧ α ∈ c ∧ c ∈ γ

/-- Least height `β` witnessing failure of `IntRankBerkeley` at `γ`. -/
def failHeight (γ : V) : V := leastOrd (FailAt γ)

/-- Universal floor ordinal `betaStar lam = sup_{0 < γ < lam} failHeight γ`. -/
def betaStar (lam : V) : V :=
  un (repl lam (fun γ => ifSet (γ = ∅) ∅ (failHeight γ)))

theorem FailAt_df {Γ : Ctx V} {γ β : Γ.I → V} (dγ : DT Γ γ) (dβ : DT Γ β) :
    DP Γ (fun i => FailAt (γ i) (β i)) := by
  unfold FailAt
  refine .and (Ord_df dβ) (.and (dγ.sub dβ) ?_)
  apply DP.ex
  refine .and (.mem DT.last dγ.old) (.neg ?_)
  apply DP.ex
  refine .and (IntElementary_df (vRank_df dβ.old.old) DT.last) ?_
  apply DP.ex
  exact .and (CriticalAt_df DT.last.old DT.last)
    (.and (.mem DT.last.old.old DT.last) (.mem DT.last dγ.old.old.old))

theorem failHeight_df : T₁ (failHeight (V := V)) := by
  intro Γ γ dγ
  unfold failHeight leastOrd
  apply desc_df
  refine .and (Ord_df DT.last) (.and (FailAt_df dγ.old DT.last) ?_)
  apply DP.all
  exact .imp (Ord_df DT.last) (.imp (FailAt_df dγ.old.old DT.last) (DT.last.old.sub DT.last))

theorem ord_failHeight (γ : V) : Ord (failHeight γ) :=
  ord_leastOrd (fun {_ _} dβ => FailAt_df (.par γ) dβ)

theorem ord_betaStar (lam : V) : Ord (betaStar lam) := by
  apply ord_un_of_ord_members
  intro y hy
  have d : T₁ (fun γ => ifSet (γ = (∅ : V)) (∅ : V) (failHeight γ)) :=
    fun {_ _} dγ => ifSet_df (.eq dγ (.par (∅ : V))) (.par (∅ : V)) (failHeight_df dγ)
  obtain ⟨γ, _, rfl⟩ := (mem_repl d).mp hy
  by_cases h0 : γ = ∅
  · rw [ifSet_pos h0]; exact ord_empty
  · rw [ifSet_neg h0]; exact ord_failHeight γ

theorem failHeight_spec_of_least {lam γ : V} (hl : LeastRankBerkeley lam)
    (hγ : γ ∈ lam) (hne : γ ≠ ∅) :
    Ord (failHeight γ) ∧ FailAt γ (failHeight γ) ∧
    (∀ β, Ord β → FailAt γ β → failHeight γ ⊆ β) ∧
    failHeight γ ⊆ betaStar lam := by
  have hnotInt : ¬ IntRankBerkeley γ := fun hi => hl.2 γ hγ hi.toRankBerkeley
  have oγ : Ord γ := hl.1.1.mem hγ
  have hex : ∃ β, Ord β ∧ FailAt γ β := by
    apply Classical.byContradiction; intro hno
    apply hnotInt
    refine ⟨oγ, hne, fun α hα β oβ hsub => ?_⟩
    apply Classical.byContradiction; intro hnone
    exact hno ⟨β, oβ, oβ, hsub, α, hα, hnone⟩
  have hsp := leastOrd_spec (p := FailAt γ) (fun {_ _} dβ => FailAt_df (.par γ) dβ) hex
  refine ⟨hsp.1, hsp.2.1, hsp.2.2, fun u hu => ?_⟩
  have d : T₁ (fun x => ifSet (x = (∅ : V)) (∅ : V) (failHeight x)) :=
    fun {_ _} dx => ifSet_df (.eq dx (.par (∅ : V))) (.par (∅ : V)) (failHeight_df dx)
  refine mem_un.mpr ⟨failHeight γ, (mem_repl d).mpr ⟨γ, hγ, by rw [ifSet_neg hne]⟩, hu⟩

section FloorHelpers
variable {τ : V} (cτ : ClosedLimit τ)
include cτ

theorem MP.FailAt_mp : MP2 (vRank τ) (FailAt (V := V)) := by
  intro Γ γ β dγ dβ
  have hM := trans_vRank cτ.ord
  have dP : MP (vRank τ) Γ (fun i =>
      Ord (β i) ∧ γ i ⊆ β i ∧ ∃ α, α ∈ γ i ∧
        ¬ ∃ k, k ∈ funcs (vRankG (β i)) (vRankG (β i)) ∧
          IntElementary (vRankG (β i)) k ∧
          ∃ c, c ∈ γ i ∧ CriticalAt k c ∧ α ∈ c) :=
    .and (MP.Ord_mp cτ dβ)
      (.and (MT.sub hM dγ dβ)
        (MP.bex hM dγ
          (.neg (MP.bex hM (MT.funcs_mt cτ (MT.vRankG_mt cτ dβ.old) (MT.vRankG_mt cτ dβ.old))
            (.and (MP.IntElementary_mp cτ (MT.vRankG_mt cτ dβ.old.old) .last)
              (MP.bex hM dγ.old.old
                (.and (MP.CriticalAt_mp cτ MT.last.old .last)
                  (.mem MT.last.old.old .last))))))))
  refine MP.congr dP (fun i _ => ?_)
  unfold FailAt
  apply and_congr_right; intro oβ
  rw [vRankG_of_ord oβ]
  apply and_congr_right; intro _
  apply exists_congr; intro α
  apply and_congr_right; intro _
  apply not_congr
  constructor
  · rintro ⟨k, _, ek, c, hcγ, cp, hαc⟩
    exact ⟨k, ek, c, cp, hαc, hcγ⟩
  · rintro ⟨k, ek, c, cp, hαc, hcγ⟩
    exact ⟨k, mem_funcs.mpr ek.1, ek, c, hcγ, cp, hαc⟩

/-- Basic properties of `iterCritSeq j κ` and `critSup j κ` for `j : V_τ ≺ V_τ`. -/
theorem iterCritSeq_props {j κ : V} (ej : Elementary (vRank τ) j)
    (cp : CriticalAt j κ) (hκ : κ ∈ τ) :
    (∀ n, n ∈ omega V → Ord (app (iterCritSeq j κ) n) ∧ app (iterCritSeq j κ) n ∈ τ ∧
      app (iterCritSeq j κ) n ∈ app (iterCritSeq j κ) (succ n)) ∧
    Ord (critSup j κ) ∧
    (∀ n, n ∈ omega V → app (iterCritSeq j κ) n ∈ critSup j κ) ∧
    κ ∈ critSup j κ := by
  have dstep : T₁ (app j) := by definable
  have hall : ∀ n, n ∈ omega V → Ord (app (iterCritSeq j κ) n) ∧ app (iterCritSeq j κ) n ∈ τ ∧
      app (iterCritSeq j κ) n ∈ app (iterCritSeq j κ) (succ n) := by
    refine omega_induction
      (fun n => Ord (app (iterCritSeq j κ) n) ∧ app (iterCritSeq j κ) n ∈ τ ∧
        app (iterCritSeq j κ) n ∈ app (iterCritSeq j κ) (succ n))
      (by unfold iterCritSeq; definable) ?_ ?_
    · unfold iterCritSeq
      rw [omegaRec_zero dstep, omegaRec_succ dstep empty_mem_omega, omegaRec_zero dstep]
      exact ⟨cp.1, hκ, ej.ord_lt_of_crit cτ cp hκ⟩
    · intro n hn ih
      obtain ⟨on, hnτ, hlt⟩ := ih
      have hsn_eq : app (iterCritSeq j κ) (succ n) = app j (app (iterCritSeq j κ) n) :=
        omegaRec_succ dstep hn
      have hssn_eq : app (iterCritSeq j κ) (succ (succ n)) = app j (app (iterCritSeq j κ) (succ n)) :=
        omegaRec_succ dstep (succ_mem_omega hn)
      have hnM := ord_mem_vRank cτ.ord hnτ
      have osn : Ord (app (iterCritSeq j κ) (succ n)) := by
        rw [hsn_eq]; exact (ej.preserves_MP1 (MP.Ord_mp cτ) hnM).mp on
      have hsnτ : app (iterCritSeq j κ) (succ n) ∈ τ := by
        rw [hsn_eq]; exact (cτ.ord_mem_iff ((ej.preserves_MP1 (MP.Ord_mp cτ) hnM).mp on)).mp (ej.1.app hnM)
      have hsnM := ord_mem_vRank cτ.ord hsnτ
      refine ⟨osn, hsnτ, ?_⟩
      rw [hsn_eq, hssn_eq]
      exact (ej.mem_iff hnM hsnM).mp hlt
  have dseq : T₁ (app (iterCritSeq j κ)) := by definable
  have oSup : Ord (critSup j κ) := by
    apply ord_un_of_ord_members
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (mem_repl dseq).mp hy
    exact (hall n hn).1
  have hmemSup : ∀ n, n ∈ omega V → app (iterCritSeq j κ) n ∈ critSup j κ := fun n hn =>
    mem_un.mpr ⟨app (iterCritSeq j κ) (succ n),
      (mem_repl dseq).mpr ⟨succ n, succ_mem_omega hn, rfl⟩, (hall n hn).2.2⟩
  have hκSup : κ ∈ critSup j κ := by
    have h0 := hmemSup ∅ empty_mem_omega
    unfold iterCritSeq at h0
    rwa [omegaRec_zero dstep] at h0
  exact ⟨hall, oSup, hmemSup, hκSup⟩

/-- Strictly increasing monotonicity of `iterCritSeq j κ` on `omega V`. -/
theorem iterCritSeq_strict_mono {j κ : V} (ej : Elementary (vRank τ) j)
    (cp : CriticalAt j κ) (hκ : κ ∈ τ) :
    ∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
      app (iterCritSeq j κ) m ∈ app (iterCritSeq j κ) n := by
  have hprops := (iterCritSeq_props cτ ej cp hκ).1
  intro m n hm hn hmn
  revert hmn
  refine omega_induction
    (fun k => m ∈ k → app (iterCritSeq j κ) m ∈ app (iterCritSeq j κ) k)
    (by unfold iterCritSeq; definable) ?_ ?_ n hn
  · intro h; exact (not_mem_empty m h).elim
  · intro k hk ih hmsk
    rcases mem_succ.mp hmsk with hmk | rfl
    · exact (hprops (succ k) (succ_mem_omega hk)).1.mem_trans (hprops k hk).2.2 (ih hmk)
    · exact (hprops m hm).2.2

/-- If `critSup j κ ∈ τ`, then `j` fixes `critSup j κ`. -/
theorem Elementary.fixes_critSup {j κ : V} (ej : Elementary (vRank τ) j)
    (cp : CriticalAt j κ) (hκ : κ ∈ τ) (hsupτ : critSup j κ ∈ τ) :
    app j (critSup j κ) = critSup j κ := by
  have hM := trans_vRank cτ.ord
  obtain ⟨hall, _, hmemSup, _⟩ := iterCritSeq_props cτ ej cp hκ
  have dseq : T₁ (app (iterCritSeq j κ)) := by definable
  have dstep : T₁ (app j) := by definable
  have hγM : critSup j κ ∈ vRank τ := ord_mem_vRank cτ.ord hsupτ
  have hseqFun : IsFun (iterCritSeq j κ) (omega V) (critSup j κ) := by
    refine ⟨?_, hmemSup⟩
    unfold iterCritSeq omegaRec recGraph
    apply ext; intro z
    rw [mem_graph (by definable), mem_graph (by definable)]
    exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph (by definable) hx]
  have hseqM : iterCritSeq j κ ∈ vRank τ :=
    hM _ (cτ.funcs_mem cτ.omega_vRank hγM) _ (mem_funcs.mpr hseqFun)
  have hjseqVal : ∀ n, n ∈ omega V →
      app (app j (iterCritSeq j κ)) n = app (iterCritSeq j κ) (succ n) := by
    intro n hn
    have hnM := hM _ cτ.omega_vRank n hn
    rw [← ej.fixes_omega cτ n hn, ← ej.preserves_MT2 (MT.app_mt cτ) hseqM hnM,
      ej.fixes_omega cτ n hn]
    exact (omegaRec_succ dstep hn).symm
  let Psup : V → V → Prop := fun g u =>
    ∀ x, x ∈ vRank τ → (x ∈ u ↔ ∃ n, n ∈ omega V ∧ x ∈ app g n)
  have dPsup : MP2 (vRank τ) Psup := by
    intro Γ g u dg du
    exact MP.all (p := fun (i : Γ.I) x => x ∈ u i ↔ ∃ n, n ∈ omega V ∧ x ∈ app (g i) n)
      (.iff (.mem .last du.old)
        (MP.bex hM (MT.omega_mt cτ) (.mem MT.last.old (MT.app_mt cτ dg.old.old .last))))
  have hPsup1 : Psup (iterCritSeq j κ) (critSup j κ) := by
    intro x _; unfold critSup; rw [mem_un]
    constructor
    · rintro ⟨y, hy, hxy⟩; obtain ⟨n, hn, rfl⟩ := (mem_repl dseq).mp hy; exact ⟨n, hn, hxy⟩
    · rintro ⟨n, hn, hxn⟩; exact ⟨app (iterCritSeq j κ) n, (mem_repl dseq).mpr ⟨n, hn, rfl⟩, hxn⟩
  have hPsup2 : Psup (app j (iterCritSeq j κ)) (app j (critSup j κ)) :=
    (ej.preserves_MP2 (p := Psup) dPsup hseqM hγM).mp hPsup1
  have hjγM : app j (critSup j κ) ∈ vRank τ := ej.1.app hγM
  apply ext; intro x
  constructor
  · intro hx
    obtain ⟨n, hn, hxn⟩ := (hPsup2 x (hM _ hjγM x hx)).mp hx
    rw [hjseqVal n hn] at hxn
    exact (hPsup1 x (hM _ hjγM x hx)).mpr ⟨succ n, succ_mem_omega hn, hxn⟩
  · intro hx
    obtain ⟨n, hn, hxn⟩ := (hPsup1 x (hM _ hγM x hx)).mp hx
    have hxsn : x ∈ app (iterCritSeq j κ) (succ n) :=
      (hall (succ n) (succ_mem_omega hn)).1.mem_trans (hall n hn).2.2 hxn
    exact (hPsup2 x (hM _ hγM x hx)).mpr ⟨n, hn, by rw [hjseqVal n hn]; exact hxsn⟩

/-- If `j : V_τ ≺ V_τ` fixes `γ ∈ τ` (`FailAt γ (failHeight γ)` and `failHeight γ ∈ τ`),
then `j` fixes `failHeight γ`. -/
theorem Elementary.fixes_failHeight {j γ : V} (ej : Elementary (vRank τ) j)
    (hγτ : γ ∈ τ) (hβτ : failHeight γ ∈ τ) (hfail : FailAt γ (failHeight γ))
    (hmin : ∀ β, Ord β → FailAt γ β → failHeight γ ⊆ β)
    (hfixγ : app j γ = γ) : app j (failHeight γ) = failHeight γ := by
  have hM := trans_vRank cτ.ord
  let β := failHeight γ
  have oβ : Ord β := ord_failHeight γ
  have hγM : γ ∈ vRank τ := ord_mem_vRank cτ.ord hγτ
  have hβM : β ∈ vRank τ := ord_mem_vRank cτ.ord hβτ
  have hjFail : FailAt γ (app j β) := by
    have h1 := (ej.preserves_MP2 (MP.FailAt_mp cτ) hγM hβM).mp hfail
    rwa [hfixγ] at h1
  have hsub : β ⊆ app j β := hmin (app j β) hjFail.1 hjFail
  have hNoBelow : ∀ η, η ∈ β → ¬ FailAt γ η := fun η hη hF =>
    mem_not_self η (hmin η (oβ.mem hη) hF η hη)
  have dNoBelow : MP2 (vRank τ) (fun g b => ∀ η, η ∈ b → ¬ FailAt g η) := fun dg db =>
    MP.ball hM db (.neg (MP.FailAt_mp cτ dg.old .last))
  have hjNoBelow : ∀ η, η ∈ app j β → ¬ FailAt γ η := by
    have h1 := (ej.preserves_MP2 (p := fun g b => ∀ η, η ∈ b → ¬ FailAt g η) dNoBelow hγM hβM).mp hNoBelow
    rwa [hfixγ] at h1
  rcases (oβ.subset_iff hjFail.1).mp hsub with hlt | heq
  · exact (hjNoBelow β hlt hfail).elim
  · exact heq.symm

end FloorHelpers

/-- **Universal Floor & Zero-Fixity Gap at the explicit witness `betaStar lam`**: -/
theorem least_rBC_universal_floor_at_betaStar {lam τ j κ : V} (hl : LeastRankBerkeley lam)
    (cτ : ClosedLimit τ) (hbsτ : betaStar lam ∈ τ) (hlamτ : lam ∈ τ)
    (ej : Elementary (vRank τ) j) (cp : CriticalAt j κ) (hκlam : κ ∈ lam) :
    lam ⊆ critSup j κ ∧ ∀ γ, Ord γ → κ ∈ γ → γ ∈ lam → app j γ ≠ γ := by
  have hκτ : κ ∈ τ := cτ.ord.mem_trans hlamτ hκlam
  obtain ⟨hall, oSup, hmemSup, hκSup⟩ := iterCritSeq_props cτ ej cp hκτ
  have hlamSub : lam ⊆ critSup j κ := by
    apply Classical.byContradiction
    intro hnsub
    have hγlam : critSup j κ ∈ lam := by
      rcases hl.1.1.trichotomy oSup with hlt | heq | hgt
      · exact (hnsub (oSup.mem_subset hlt)).elim
      · exact (hnsub (fun _ h => heq ▸ h)).elim
      · exact hgt
    let γ := critSup j κ
    have hγne : γ ≠ ∅ := neEmpty_of_mem hκSup
    have hγτ : γ ∈ τ := cτ.ord.mem_trans hlamτ hγlam
    have hfixγ : app j γ = γ := ej.fixes_critSup cτ cp hκτ hγτ
    obtain ⟨oβ, hfail, hmin, hβ_sub_bs⟩ := failHeight_spec_of_least hl hγlam hγne
    let β := failHeight γ
    have hβτ : β ∈ τ := cτ.ord.subset_mem oβ hbsτ hβ_sub_bs
    have hfixβ : app j β = β := ej.fixes_failHeight cτ hγτ hβτ hfail hmin hfixγ
    have hVβM : vRank β ∈ vRank τ := vRank_mem_vRank cτ oβ hβτ
    have hfixVβ : app j (vRank β) = vRank β := by rw [ej.vRank_map cτ oβ hβτ, hfixβ]
    let k₀ := restrictV j β
    have hk₀M : k₀ ∈ vRank τ := ej.restrictV_mem_vRank cτ oβ hβτ
    have hk₀Int : IntElementary (vRank β) k₀ :=
      ej.restrictV_intElementary cτ cp hκτ oβ hβτ hfixβ
    have hκβ : κ ∈ β := hfail.2.1 κ hκSup
    have hk₀Crit : CriticalAt k₀ κ := by
      refine ⟨cp.1, ?_, ?_⟩
      · rw [app_restrictV (ord_mem_vRank oβ hκβ)]; exact cp.2.1
      · intro x hx
        rw [app_restrictV (ord_mem_vRank oβ (oβ.mem_trans hκβ hx))]
        exact cp.2.2 x hx
    -- Iterate `k_{n+1} = j(k_n)` along `n ∈ omega V`!
    let K := omegaRec k₀ (app j)
    have dstep : T₁ (app j) := by definable
    have dInv : D₁ (fun n => app K n ∈ vRank τ ∧ IntElementary (vRank β) (app K n) ∧
        CriticalAt (app K n) (app (iterCritSeq j κ) n)) := by
      intro Γ u du
      exact .and (.mem (app_df (.par K) du) (.par (vRank τ)))
        (.and (IntElementary_df (.par (vRank β)) (app_df (.par K) du))
          (CriticalAt_df (app_df (.par K) du) (app_df (.par (iterCritSeq j κ)) du)))
    have hIter : ∀ n, n ∈ omega V →
        app K n ∈ vRank τ ∧ IntElementary (vRank β) (app K n) ∧
        CriticalAt (app K n) (app (iterCritSeq j κ) n) := by
      refine omega_induction _ dInv ?_ ?_
      · unfold K iterCritSeq
        rw [omegaRec_zero dstep, omegaRec_zero dstep]
        exact ⟨hk₀M, hk₀Int, hk₀Crit⟩
      · intro n hn ih
        obtain ⟨hKnM, hKnInt, hKnCrit⟩ := ih
        have hcnM : app (iterCritSeq j κ) n ∈ vRank τ := ord_mem_vRank cτ.ord (hall n hn).2.1
        rw [show app K (succ n) = app j (app K n) from omegaRec_succ dstep hn,
            show app (iterCritSeq j κ) (succ n) = app j (app (iterCritSeq j κ) n) from omegaRec_succ dstep hn]
        refine ⟨ej.1.app hKnM, ?_, ?_⟩
        · have h1 := (ej.preserves_MP2 (MP.IntElementary_mp cτ) hVβM hKnM).mp hKnInt
          rwa [hfixVβ] at h1
        · exact (ej.preserves_MP2 (MP.CriticalAt_mp cτ) hKnM hcnM).mp hKnCrit
    -- Extract `α ∈ γ` from `FailAt γ β` and match against some iterate `n ∈ ω`!
    obtain ⟨_, _, α, hαγ, hnoK⟩ := hfail
    have dseq : T₁ (app (iterCritSeq j κ)) := by definable
    obtain ⟨y, hy, hαy⟩ := mem_un.mp hαγ
    obtain ⟨n, hn, rfl⟩ := (mem_repl dseq).mp hy
    obtain ⟨_, hKnInt, hKnCrit⟩ := hIter n hn
    exact hnoK ⟨app K n, hKnInt, app (iterCritSeq j κ) n, hKnCrit, hαy, hmemSup n hn⟩
  -- Zero-Fixity Gap: `Fix_Ord(j) ∩ [κ, lam) = ∅`
  refine ⟨hlamSub, fun γ oγ hκγ hγlam hfixγ => ?_⟩
  have hγτ : γ ∈ τ := cτ.ord.mem_trans hlamτ hγlam
  have hγM : γ ∈ vRank τ := ord_mem_vRank cτ.ord hγτ
  have dstep : T₁ (app j) := by definable
  have hallInγ : ∀ n, n ∈ omega V → app (iterCritSeq j κ) n ∈ γ := by
    refine omega_induction (fun n => app (iterCritSeq j κ) n ∈ γ) (by unfold iterCritSeq; definable) ?_ ?_
    · unfold iterCritSeq; rw [omegaRec_zero dstep]; exact hκγ
    · intro n hn ih
      rw [show app (iterCritSeq j κ) (succ n) = app j (app (iterCritSeq j κ) n) from omegaRec_succ dstep hn]
      have h1 := (ej.mem_iff (ord_mem_vRank cτ.ord (hall n hn).2.1) hγM).mp ih
      rwa [hfixγ] at h1
  have hSupSubγ : critSup j κ ⊆ γ := by
    intro x hx
    have dseq : T₁ (app (iterCritSeq j κ)) := by definable
    obtain ⟨y, hy, hxy⟩ := mem_un.mp hx
    obtain ⟨n, hn, rfl⟩ := (mem_repl dseq).mp hy
    exact oγ.mem_trans (hallInγ n hn) hxy
  exact mem_not_self γ (hSupSubγ γ (hlamSub γ hγlam))

/-- **Main Theorem 1 (`least_rBC_universal_floor`)**:
If `LeastRankBerkeley lam`, there exists an ordinal `betaStar` (`betaStar lam`) such that
for EVERY `ClosedLimit τ` with `betaStar ∈ τ ∧ lam ∈ τ` and EVERY `j` with
`Elementary (vRank τ) j` and `CriticalAt j κ` (`κ ∈ lam`):
1. `lam ⊆ critSup j κ` (`λ(j) ≥ lam`), AND
2. **Zero-Fixity Gap:** `∀ γ, Ord γ → κ ∈ γ → γ ∈ lam → app j γ ≠ γ`. -/
theorem least_rBC_universal_floor {lam : V} (hl : LeastRankBerkeley lam) :
    ∃ bs : V, Ord bs ∧
      ∀ τ j κ : V, ClosedLimit τ → bs ∈ τ → lam ∈ τ →
        Elementary (vRank τ) j → CriticalAt j κ → κ ∈ lam →
        lam ⊆ critSup j κ ∧ ∀ γ, Ord γ → κ ∈ γ → γ ∈ lam → app j γ ≠ γ :=
  ⟨betaStar lam, ord_betaStar lam, fun _ _ _ cτ hbsτ hlamτ ej cp hκlam =>
    least_rBC_universal_floor_at_betaStar hl cτ hbsτ hlamτ ej cp hκlam⟩

/-- **Main Theorem 2a (`least_rBC_cofinality_omega_of_fixing`)**:
If `LeastRankBerkeley lam` and `j : V_τ ≺ V_τ` (`ClosedLimit τ`, `betaStar lam ∈ τ ∧ lam ∈ τ`)
has `CriticalAt j κ` (`κ ∈ lam`) and fixes `lam` (`app j lam = lam`), then `critSup j κ = lam`,
so `iterCritSeq j κ` is a strictly increasing cofinal map `omega V → lam`. -/
theorem least_rBC_cofinality_omega_of_fixing {lam τ j κ : V} (hl : LeastRankBerkeley lam)
    (cτ : ClosedLimit τ) (hbsτ : betaStar lam ∈ τ) (hlamτ : lam ∈ τ)
    (ej : Elementary (vRank τ) j) (cp : CriticalAt j κ) (hκlam : κ ∈ lam)
    (hfixlam : app j lam = lam) :
    critSup j κ = lam ∧
    IsFun (iterCritSeq j κ) (omega V) lam ∧
    (∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
      app (iterCritSeq j κ) m ∈ app (iterCritSeq j κ) n) ∧
    un (repl (omega V) (app (iterCritSeq j κ))) = lam := by
  have hκτ : κ ∈ τ := cτ.ord.mem_trans hlamτ hκlam
  obtain ⟨hall, _, _, _⟩ := iterCritSeq_props cτ ej cp hκτ
  have hlamM : lam ∈ vRank τ := ord_mem_vRank cτ.ord hlamτ
  have dstep : T₁ (app j) := by definable
  have hallInLam : ∀ n, n ∈ omega V → app (iterCritSeq j κ) n ∈ lam := by
    refine omega_induction (fun n => app (iterCritSeq j κ) n ∈ lam) (by unfold iterCritSeq; definable) ?_ ?_
    · unfold iterCritSeq; rw [omegaRec_zero dstep]; exact hκlam
    · intro n hn ih
      rw [show app (iterCritSeq j κ) (succ n) = app j (app (iterCritSeq j κ) n) from omegaRec_succ dstep hn]
      have h1 := (ej.mem_iff (ord_mem_vRank cτ.ord (hall n hn).2.1) hlamM).mp ih
      rwa [hfixlam] at h1
  have hSupSubLam : critSup j κ ⊆ lam := by
    intro x hx
    have dseq : T₁ (app (iterCritSeq j κ)) := by definable
    obtain ⟨y, hy, hxy⟩ := mem_un.mp hx
    obtain ⟨n, hn, rfl⟩ := (mem_repl dseq).mp hy
    exact hl.1.1.mem_trans (hallInLam n hn) hxy
  have hLamSubSup : lam ⊆ critSup j κ :=
    (least_rBC_universal_floor_at_betaStar hl cτ hbsτ hlamτ ej cp hκlam).1
  have heq : critSup j κ = lam := ext fun x => ⟨hSupSubLam x, hLamSubSup x⟩
  have hfun : IsFun (iterCritSeq j κ) (omega V) lam := by
    refine ⟨?_, hallInLam⟩
    unfold iterCritSeq omegaRec recGraph
    apply ext; intro z
    rw [mem_graph (by definable), mem_graph (by definable)]
    exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph (by definable) hx]
  exact ⟨heq, hfun, iterCritSeq_strict_mono cτ ej cp hκτ, heq⟩

/-! ## 3. Unconditional `least_rBC_cofinality_omega` via `thetaOrd` & `V_{b+5}` Finite-Ordinal Coding -/

/-- Lindenbaum–Hartogs ordinal `Θ(α)`: all ordinals admitting a surjection from a subset of `α`. -/
def thetaOrd (α : V) : V :=
  sep (succ (Height.bound α)) (fun β => Ord β ∧ ∃ A, A ⊆ α ∧ ∃ f, Onto f A β)

/-- `χ` is a Lindenbaum cardinal: no smaller ordinal `α ∈ χ` surjects onto `χ`. -/
def NoSurj (χ : V) : Prop :=
  ∀ α, α ∈ χ → ∀ f, ¬ Onto f α χ

theorem thetaOrd_df : T₁ (thetaOrd (V := V)) := by
  unfold thetaOrd; definable

theorem mem_thetaOrd {α β : V} :
    β ∈ thetaOrd α ↔ Ord β ∧ ∃ A, A ⊆ α ∧ ∃ f, Onto f A β := by
  unfold thetaOrd
  rw [mem_sep (by definable)]
  constructor
  · exact And.right
  · rintro ⟨oβ, A, hA, f, hf⟩
    have hsub := Height.onto_bound hA oβ hf
    refine ⟨?_, oβ, A, hA, f, hf⟩
    rcases (oβ.subset_iff (Height.ord_bound α)).mp hsub with hlt | rfl
    · exact mem_succ.mpr (.inl hlt)
    · exact self_mem_succ _

theorem ord_thetaOrd (α : V) : Ord (thetaOrd α) := by
  constructor
  · intro β hβ η hη
    obtain ⟨oβ, A, hA, f, hf⟩ := mem_thetaOrd.mp hβ
    have oη := oβ.mem hη
    let A' := sep A (fun u => app f u ∈ η)
    have hA'_sub : A' ⊆ α := fun u hu => hA u ((mem_sep (by definable)).mp hu).1
    let f' := graph A' (app f)
    have df' : T₁ (app f) := by definable
    have hf'_onto : Onto f' A' η := by
      refine ⟨isFun_graph df' (fun u hu => ((mem_sep (by definable)).mp hu).2), fun y hy => ?_⟩
      obtain ⟨u, huA, rfl⟩ := hf.2 y (oβ.mem_trans hη hy)
      have huA' : u ∈ A' := (mem_sep (by definable)).mpr ⟨huA, hy⟩
      exact ⟨u, huA', app_graph df' huA'⟩
    exact mem_thetaOrd.mpr ⟨oη, A', hA'_sub, f', hf'_onto⟩
  · intro β hβ
    exact (mem_thetaOrd.mp hβ).1.1

theorem noSurj_of_thetaOrd_closed {χ : V} (oχ : Ord χ)
    (hclosed : ∀ α, α ∈ χ → thetaOrd α ∈ χ) : NoSurj χ := by
  intro α hα f hf
  let θ := thetaOrd α
  have hθχ : θ ∈ χ := hclosed α hα
  let A := sep α (fun u => app f u ∈ θ)
  have hAsub : A ⊆ α := fun _ hu => ((mem_sep (by definable)).mp hu).1
  let g := graph A (app f)
  have dg : T₁ (app f) := by definable
  have hgOnto : Onto g A θ := by
    refine ⟨isFun_graph dg (fun u hu => ((mem_sep (by definable)).mp hu).2), fun y hy => ?_⟩
    obtain ⟨u, huα, rfl⟩ := hf.2 y (oχ.mem_trans hθχ hy)
    have huA : u ∈ A := (mem_sep (by definable)).mpr ⟨huα, hy⟩
    exact ⟨u, huA, app_graph dg huA⟩
  exact mem_not_self θ (mem_thetaOrd.mpr ⟨ord_thetaOrd α, A, hAsub, g, hgOnto⟩)

theorem ord_mem_vRank_iff {α β : V} (oα : Ord α) (oβ : Ord β) :
    β ∈ vRank α ↔ β ∈ α := by
  constructor
  · intro h
    obtain ⟨γ, hγ, hsub⟩ := (mem_vRank_iff oα).mp h
    rcases oβ.trichotomy oα with hlt | rfl | hgt
    · exact hlt
    · exact (ord_not_mem_vRank_self oα h).elim
    · exact (ord_not_mem_vRank_self (oα.mem hγ) (hsub γ (oβ.mem_trans hgt hγ))).elim
  · exact ord_mem_vRank oα

theorem ordAdd_le_right {a b : V} (oa : Ord a) (ob : Ord b) : b ⊆ ordAdd a b := by
  refine ob.succ.induction (fun w => w ⊆ ordAdd a w) (by definable) ?_ b (self_mem_succ b)
  intro w hw ih z hz
  have ow := ob.succ.mem hw
  have hlt := ordAdd_strict_mono (a := a) ow hz
  exact (ord_ordAdd oa ow).subset_mem (ow.mem hz) hlt (ih z hz)

theorem mem_ordAdd_iff {a d z : V} (_oa : Ord a) (od : Ord d) :
    z ∈ ordAdd a d ↔ z ∈ a ∨ ∃ u, u ∈ d ∧ z = ordAdd a u := by
  refine od.succ.induction
    (fun w => ∀ z, z ∈ ordAdd a w ↔ z ∈ a ∨ ∃ u, u ∈ w ∧ z = ordAdd a u)
    (by definable) ?_ d (self_mem_succ d) z
  intro w hw ih x
  have ow := od.succ.mem hw
  have drep : T₁ (fun u => succ (ordAdd a u)) := by definable
  rw [ordAdd_eq ow, mem_bin, mem_un]
  constructor
  · rintro (hxa | ⟨y, hy, hxy⟩)
    · exact .inl hxa
    · obtain ⟨v, hv, rfl⟩ := (mem_repl drep).mp hy
      rcases mem_succ.mp hxy with hlt | rfl
      · rcases (ih v hv x).mp hlt with hxa | ⟨u, huv, rfl⟩
        · exact .inl hxa
        · exact .inr ⟨u, ow.mem_trans hv huv, rfl⟩
      · exact .inr ⟨v, hv, rfl⟩
  · rintro (hxa | ⟨u, hu, rfl⟩)
    · exact .inl hxa
    · exact .inr ⟨succ (ordAdd a u), (mem_repl drep).mpr ⟨u, hu, rfl⟩, self_mem_succ _⟩

/-- Explicit surjection `χ ↠ ordAdd χ lam` for `ClosedLimit χ` and `lam ∈ χ`. -/
theorem exists_onto_ordAdd {χ lam : V} (cχ : ClosedLimit χ) (olam : Ord lam) (hlamχ : lam ∈ χ) :
    ∃ G : V, Onto G χ (ordAdd χ lam) := by
  have h0χ : (∅ : V) ∈ χ := cχ.ord.mem_trans cχ.omega_mem empty_mem_omega
  let f : V → V := fun x =>
    ifSet (x ∈ lam) (ordAdd χ x) (desc (fun y => Ord y ∧ ordAdd lam y = x))
  have df : T₁ f := by unfold f; definable
  let G := graph χ f
  refine ⟨G, isFun_graph df (fun x hx => ?_), fun z hz => ?_⟩
  · dsimp only [f]
    by_cases hxl : x ∈ lam
    · rw [ifSet_pos hxl]; exact ordAdd_strict_mono olam hxl
    · rw [ifSet_neg hxl]
      by_cases hex : ∃ u, ∀ y, (Ord y ∧ ordAdd lam y = x) ↔ y = u
      · obtain ⟨u, hu⟩ := hex
        have hspec := (hu u).mpr rfl
        have hdeq : desc (fun y => Ord y ∧ ordAdd lam y = x) = u :=
          desc_eq hspec (fun y hy => (hu y).mp hy)
        rw [hdeq]
        have hu_sub_x : u ⊆ x := hspec.2 ▸ ordAdd_le_right olam hspec.1
        exact ordAdd_le_left olam u (cχ.ord.subset_mem hspec.1 hx hu_sub_x)
      · unfold desc; rw [dif_neg hex]
        exact ordAdd_le_left olam ∅ h0χ
  · rcases (mem_ordAdd_iff cχ.ord olam).mp hz with hzχ | ⟨u, hulam, rfl⟩
    · let x := ordAdd lam z
      have oz := cχ.ord.mem hzχ
      have hxχ : x ∈ χ := ordAdd_mem_closedLimit cχ olam oz hlamχ hzχ
      have hxnotl : x ∉ lam := fun hxl => mem_not_self x (ordAdd_le_left oz x hxl)
      refine ⟨x, hxχ, ?_⟩
      rw [app_graph df hxχ]
      dsimp only [f]; rw [ifSet_neg hxnotl]
      exact desc_eq (x := z) ⟨oz, rfl⟩ (fun y ⟨oy, heq⟩ => ordAdd_left_cancel oy oz heq)
    · have huχ : u ∈ χ := cχ.ord.mem_trans hlamχ hulam
      refine ⟨u, huχ, ?_⟩
      rw [app_graph df huχ]
      dsimp only [f]; rw [ifSet_pos hulam]

/-- Surjection `χ ↠ ξ` lying inside `vRank (succ (succ (succ b)))` for `χ ∈ ξ ∈ b = ordAdd χ (succ lam)`. -/
theorem exists_onto_mem_vRank {χ lam ξ : V} (cχ : ClosedLimit χ) (olam : Ord lam) (hlamχ : lam ∈ χ)
    (oξ : Ord ξ) (hχξ : χ ∈ ξ) (hξb : ξ ∈ ordAdd χ (succ lam)) :
    ∃ G : V, G ∈ vRank (succ (succ (succ (ordAdd χ (succ lam))))) ∧ Onto G χ ξ := by
  let b := ordAdd χ (succ lam)
  have ob : Ord b := ord_ordAdd cχ.ord olam.succ
  have hb_eq : b = succ (ordAdd χ lam) := ordAdd_succ cχ.ord olam
  have hξ_sub : ξ ⊆ ordAdd χ lam := by
    rw [ordAdd_succ cχ.ord olam] at hξb
    rcases mem_succ.mp hξb with hlt | rfl
    · exact (ord_ordAdd cχ.ord olam).mem_subset hlt
    · exact fun _ h => h
  have h0ξ : (∅ : V) ∈ ξ := oξ.mem_trans hχξ (cχ.ord.mem_trans cχ.omega_mem empty_mem_omega)
  obtain ⟨G0, hG0⟩ := exists_onto_ordAdd cχ olam hlamχ
  let g : V → V := fun x => ifSet (app G0 x ∈ ξ) (app G0 x) ∅
  have dg : T₁ g := by unfold g; definable
  let G := graph χ g
  have hGonto : Onto G χ ξ := by
    refine ⟨isFun_graph dg (fun x _ => ?_), fun y hy => ?_⟩
    · dsimp only [g]
      by_cases h : app G0 x ∈ ξ
      · rw [ifSet_pos h]; exact h
      · rw [ifSet_neg h]; exact h0ξ
    · obtain ⟨x, hxχ, hfx⟩ := hG0.2 y (hξ_sub y hy)
      refine ⟨x, hxχ, ?_⟩
      rw [app_graph dg hxχ]
      dsimp only [g]; rw [hfx, ifSet_pos hy]
  have hχb : χ ∈ b := ob.mem_trans hξb hχξ
  have hG_sub : G ⊆ vRank (succ (succ b)) := by
    intro z hz
    obtain ⟨x, hxχ, rfl⟩ := hGonto.1.mem.mp hz
    have hxV : x ∈ vRank b := ord_mem_vRank ob (ob.mem_trans hχb hxχ)
    have hyV : app G x ∈ vRank b := ord_mem_vRank ob (ob.mem_trans hξb (hGonto.1.app hxχ))
    have h1 : up x x ∈ vRank (succ b) := by
      rw [vRank_succ ob, mem_pow]; intro u hu; rcases mem_up.mp hu with rfl | rfl <;> exact hxV
    have h2 : up x (app G x) ∈ vRank (succ b) := by
      rw [vRank_succ ob, mem_pow]; intro u hu; rcases mem_up.mp hu with rfl | rfl
      · exact hxV
      · exact hyV
    rw [vRank_succ ob.succ, mem_pow]
    intro u hu; rcases mem_up.mp hu with rfl | rfl
    · exact h1
    · exact h2
  have hGM : G ∈ vRank (succ (succ (succ b))) := by
    rw [vRank_succ ob.succ.succ, mem_pow]; exact hG_sub
  exact ⟨G, hGM, hGonto⟩

/-! ### Pure Transitive-Set `MP M` Predicates (No `ClosedLimit` Required!) -/

section TransMP
variable {M : V} (hM : TransSet M)
include hM

theorem MP.TransSet_trans : MP1 M (TransSet (V := V)) := fun dx =>
  MP.ball hM dx (MT.sub hM .last dx.old)

theorem MP.Ord_trans : MP1 M (Ord (V := V)) := fun dx =>
  .and (MP.TransSet_trans hM dx) (MP.ball hM dx (MP.TransSet_trans hM .last))

theorem MP.IsSucc_trans : MP2 M (fun x y => y = succ x) := by
  intro Γ x y dx dy
  refine MP.congr
    (MP.all (p := fun (i : Γ.I) z => z ∈ y i ↔ z ∈ x i ∨ z = x i)
      (.iff (.mem .last dy.old) (.or (.mem .last dx.old) (.eq .last dx.old))))
    (fun i hi => ?_)
  have hxM := dx.inM hi
  have hyM := dy.inM hi
  constructor
  · intro h
    apply ext; intro z; rw [mem_succ]
    constructor
    · intro hz; exact (h z (hM _ hyM _ hz)).mp hz
    · rintro (hz | rfl)
      · exact (h z (hM _ hxM _ hz)).mpr (.inl hz)
      · exact (h _ hxM).mpr (.inr rfl)
  · intro h z _
    have h' : y i = succ (x i) := h
    rw [h']; exact mem_succ

theorem MP.IsUp_trans : MP3 M (fun u x y => u = up x y) := by
  intro Γ u x y du dx dy
  refine MP.congr
    (MP.all (p := fun (i : Γ.I) z => z ∈ u i ↔ z = x i ∨ z = y i)
      (.iff (.mem .last du.old) (.or (.eq .last dx.old) (.eq .last dy.old))))
    (fun i hi => ?_)
  have huM := du.inM hi
  have hxM := dx.inM hi
  have hyM := dy.inM hi
  constructor
  · intro h
    apply ext; intro z; rw [mem_up]
    constructor
    · intro hz; exact (h z (hM _ huM _ hz)).mp hz
    · rintro (rfl | rfl)
      · exact (h _ hxM).mpr (.inl rfl)
      · exact (h _ hyM).mpr (.inr rfl)
  · intro h z _
    have h' : u i = up (x i) (y i) := h
    rw [h']; exact mem_up

theorem MP.IsOp_trans : MP3 M (fun p x y => p = op x y) := by
  intro Γ p x y dp dx dy
  refine MP.congr
    (MP.ex (p := fun (i : Γ.I) a => ∃ b, b ∈ M ∧ a = up (x i) (x i) ∧ b = up (x i) (y i) ∧ p i = up a b)
      (MP.ex (p := fun (i : Γ.more.I) b =>
          i.2 = up (x i.1) (x i.1) ∧ b = up (x i.1) (y i.1) ∧ p i.1 = up i.2 b)
        (.and (MP.IsUp_trans hM MT.last.old dx.old.old dx.old.old)
          (.and (MP.IsUp_trans hM .last dx.old.old dy.old.old)
            (MP.IsUp_trans hM dp.old.old MT.last.old .last)))))
    (fun i hi => ?_)
  have hpM := dp.inM hi
  constructor
  · rintro ⟨a, _, b, _, rfl, rfl, hp⟩; exact hp
  · rintro hp
    have hu := up_parts hM (hp ▸ hpM)
    exact ⟨up (x i) (x i), hu.1, up (x i) (y i), hu.2, rfl, rfl, hp⟩

/-- Internalized surjectivity predicate over an arbitrary transitive set `M`. -/
def IsOntoIn (M f a c : V) : Prop :=
  (∀ u, u ∈ a → ∃ v, v ∈ c ∧ (∃ p, p ∈ f ∧ p = op u v) ∧
    ∀ v', v' ∈ M → (∃ p', p' ∈ f ∧ p' = op u v') → v' = v) ∧
  (∀ v, v ∈ c → ∃ u, u ∈ a ∧ ∃ p, p ∈ f ∧ p = op u v)

/-- Internalized `NoSurj` inside an arbitrary transitive set `M`. -/
def NoSurjIn (M γ : V) : Prop :=
  Ord γ ∧ ∀ α, α ∈ γ → ¬ ∃ f, f ∈ M ∧ IsOntoIn M f α γ

theorem MP.IsOntoIn_trans : MP3 M (IsOntoIn M) := by
  intro Γ f a c df da dc
  refine .and
    (MP.ball hM da
      (MP.bex hM dc.old
        (.and (MP.bex hM df.old.old (MP.IsOp_trans hM .last MT.last.old.old MT.last.old))
          (MP.all (p := fun (i : Γ.more.more.I) v' =>
              (∃ p', p' ∈ f i.1.1 ∧ p' = op i.1.2 v') → v' = i.2)
            (.imp (MP.bex hM df.old.old.old (MP.IsOp_trans hM .last MT.last.old.old.old MT.last.old))
              (.eq .last MT.last.old))))))
    (MP.ball hM dc
      (MP.bex hM da.old
        (MP.bex hM df.old.old (MP.IsOp_trans hM .last MT.last.old MT.last.old.old))))

theorem MP.NoSurjIn_trans : MP1 M (NoSurjIn M) := by
  intro Γ γ dγ
  exact .and (MP.Ord_trans hM dγ)
    (MP.ball hM dγ (.neg (MP.ex (p := fun (i : Γ.more.I) f => IsOntoIn M f i.2 (γ i.1))
      (MP.IsOntoIn_trans hM .last MT.last.old dγ.old.old))))

omit hM in
theorem onto_to_isOntoIn {f a c : V} (hf : Onto f a c) : IsOntoIn M f a c := by
  refine ⟨fun u hu => ⟨app f u, hf.1.app hu, ⟨op u (app f u), hf.1.op_mem.mpr ⟨hu, rfl⟩, rfl⟩,
    fun v' _ ⟨p', hp', heq⟩ => ((hf.1.op_mem.mp (heq ▸ hp')).2)⟩,
    fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hf.2 v hv
  exact ⟨u, hu, op u (app f u), hf.1.op_mem.mpr ⟨hu, rfl⟩, rfl⟩

theorem isOntoIn_to_onto {f a c : V} (hcM : c ∈ M) (h : IsOntoIn M f a c) :
    ∃ g : V, Onto g a c := by
  let g := sep f (fun p => ∃ u, u ∈ a ∧ ∃ v, v ∈ c ∧ p = op u v)
  have dg : D₁ (fun p => ∃ u, u ∈ a ∧ ∃ v, v ∈ c ∧ p = op u v) := by definable
  have hop_g : ∀ u v, op u v ∈ g ↔ u ∈ a ∧ v ∈ c ∧ op u v ∈ f := by
    intro u v; unfold g; rw [mem_sep dg]
    constructor
    · rintro ⟨hpf, u', hu', v', hv', heq⟩
      obtain ⟨rfl, rfl⟩ := op_inj heq
      exact ⟨hu', hv', hpf⟩
    · rintro ⟨hu, hv, hpf⟩
      exact ⟨hpf, u, hu, v, hv, rfl⟩
  have happ_g : ∀ u, u ∈ a → app g u ∈ c ∧ op u (app g u) ∈ f := by
    intro u hu
    obtain ⟨v, hvc, ⟨p, hpf, rfl⟩, huniq⟩ := h.1 u hu
    have hdeq : app g u = v := by
      unfold app
      refine desc_eq (x := v) ((hop_g u v).mpr ⟨hu, hvc, hpf⟩) (fun v' hv' => ?_)
      obtain ⟨_, hv'c, hv'f⟩ := (hop_g u v').mp hv'
      exact huniq v' (hM c hcM v' hv'c) ⟨op u v', hv'f, rfl⟩
    rw [hdeq]; exact ⟨hvc, hpf⟩
  have hgfun : IsFun g a c := by
    refine ⟨?_, fun u hu => (happ_g u hu).1⟩
    apply ext; intro z; rw [mem_graph (by definable)]
    constructor
    · intro hz
      obtain ⟨hpf, u, hu, v, hvc, rfl⟩ := (mem_sep dg).mp hz
      obtain ⟨v0, hv0c, ⟨p0, hp0f, rfl⟩, huniq⟩ := h.1 u hu
      have hv_eq : v = v0 := huniq v (hM c hcM v hvc) ⟨op u v, hpf, rfl⟩
      have happ_eq : app g u = v0 := by
        unfold app
        refine desc_eq (x := v0) ((hop_g u v0).mpr ⟨hu, hv0c, hp0f⟩) (fun v' hv' => ?_)
        obtain ⟨_, hv'c, hv'f⟩ := (hop_g u v').mp hv'
        exact huniq v' (hM c hcM v' hv'c) ⟨op u v', hv'f, rfl⟩
      exact ⟨u, hu, by rw [hv_eq, happ_eq]⟩
    · rintro ⟨u, hu, rfl⟩
      exact (hop_g u (app g u)).mpr ⟨hu, (happ_g u hu).1, (happ_g u hu).2⟩
  refine ⟨g, hgfun, fun v hv => ?_⟩
  obtain ⟨u, hu, p, hpf, rfl⟩ := h.2 v hv
  have hop : op u v ∈ g := (hop_g u v).mpr ⟨hu, hv, hpf⟩
  exact ⟨u, hu, ((hgfun.op_mem.mp hop).2).symm⟩

/-- Internalized ordinal-addition witness table inside an arbitrary transitive set `M`. -/
def IsOrdAddTable (M x y z f : V) : Prop :=
  (∀ u, u ∈ M → (u ∈ y ∨ u = y) →
    ∃ v, v ∈ M ∧ (∃ p, p ∈ f ∧ p = op u v) ∧
    (∀ v', v' ∈ M → (∃ p', p' ∈ f ∧ p' = op u v') → v' = v) ∧
    (∀ w, w ∈ M → (w ∈ v ↔ w ∈ x ∨ ∃ t, t ∈ u ∧ ∃ s, s ∈ M ∧ (∃ q, q ∈ f ∧ q = op t s) ∧ (w ∈ s ∨ w = s)))) ∧
  (∃ p, p ∈ f ∧ p = op y z)

def HasOrdAdd (M x y z : V) : Prop :=
  ∃ f, f ∈ M ∧ IsOrdAddTable M x y z f

theorem MP.HasOrdAdd_trans : MP3 M (HasOrdAdd M) := by
  intro Γ x y z dx dy dz
  refine MP.ex (p := fun i f => IsOrdAddTable M (x i) (y i) (z i) f) ?_
  refine .and
    (MP.all (p := fun (i : Γ.more.I) u => (u ∈ y i.1 ∨ u = y i.1) →
        ∃ v, v ∈ M ∧ (∃ p, p ∈ i.2 ∧ p = op u v) ∧
        (∀ v', v' ∈ M → (∃ p', p' ∈ i.2 ∧ p' = op u v') → v' = v) ∧
        (∀ w, w ∈ M → (w ∈ v ↔ w ∈ x i.1 ∨ ∃ t, t ∈ u ∧ ∃ s, s ∈ M ∧ (∃ q, q ∈ i.2 ∧ q = op t s) ∧ (w ∈ s ∨ w = s))))
      (.imp (.or (.mem .last dy.old.old) (.eq .last dy.old.old))
        (MP.ex (p := fun (i : Γ.more.more.I) v =>
            (∃ p, p ∈ i.1.2 ∧ p = op i.2 v) ∧
            (∀ v', v' ∈ M → (∃ p', p' ∈ i.1.2 ∧ p' = op i.2 v') → v' = v) ∧
            (∀ w, w ∈ M → (w ∈ v ↔ w ∈ x i.1.1 ∨ ∃ t, t ∈ i.2 ∧ ∃ s, s ∈ M ∧ (∃ q, q ∈ i.1.2 ∧ q = op t s) ∧ (w ∈ s ∨ w = s))))
          (.and (MP.bex hM MT.last.old.old (MP.IsOp_trans hM .last MT.last.old.old MT.last.old))
            (.and
              (MP.all (p := fun (i : Γ.more.more.more.I) v' =>
                  (∃ p', p' ∈ i.1.1.2 ∧ p' = op i.1.2 v') → v' = i.2)
                (.imp (MP.bex hM MT.last.old.old.old (MP.IsOp_trans hM .last MT.last.old.old.old MT.last.old))
                  (.eq .last MT.last.old)))
              (MP.all (p := fun (i : Γ.more.more.more.I) w =>
                  w ∈ i.2 ↔ w ∈ x i.1.1.1 ∨
                    ∃ t, t ∈ i.1.2 ∧ ∃ s, s ∈ M ∧ (∃ q, q ∈ i.1.1.2 ∧ q = op t s) ∧ (w ∈ s ∨ w = s))
                (.iff (.mem .last MT.last.old)
                  (.or (.mem .last dx.old.old.old.old)
                    (MP.bex hM MT.last.old.old
                      (MP.ex (p := fun (i : Γ.more.more.more.more.more.I) s =>
                          (∃ q, q ∈ i.1.1.1.1.2 ∧ q = op i.2 s) ∧ (i.1.2 ∈ s ∨ i.1.2 = s))
                        (.and (MP.bex hM MT.last.old.old.old.old.old
                            (MP.IsOp_trans hM .last MT.last.old.old MT.last.old))
                          (.or (.mem MT.last.old.old .last) (.eq MT.last.old.old .last)))))))))))))
    (MP.bex hM .last (MP.IsOp_trans hM .last dy.old.old dz.old.old))

theorem hasOrdAdd_sound {x y z : V} (_ox : Ord x) (oy : Ord y) (hxM : x ∈ M)
    (hyM : y ∈ M) (hzM : z ∈ M) (h : HasOrdAdd M x y z) : z = ordAdd x y := by
  obtain ⟨f, _, htab, p, hpf, hp_eq⟩ := h
  have hall : ∀ u, u ∈ succ y → ∀ v, v ∈ M → op u v ∈ f → v = ordAdd x u := by
    refine oy.succ.induction (fun u => ∀ v, v ∈ M → op u v ∈ f → v = ordAdd x u) (by definable) ?_
    intro u hu ih v hvM huvf
    have ou := oy.succ.mem hu
    have huM : u ∈ M := by
      rcases mem_succ.mp hu with hlt | rfl
      · exact hM y hyM u hlt
      · exact hyM
    obtain ⟨v0, hv0M, _, huniq, hspec⟩ := htab u huM (mem_succ.mp hu)
    have hveq : v = v0 := huniq v hvM ⟨op u v, huvf, rfl⟩
    rw [hveq]
    have drep : T₁ (fun t => succ (ordAdd x t)) := by definable
    apply ext; intro w
    rw [ordAdd_eq ou, mem_bin, mem_un]
    constructor
    · intro hw
      have hwM : w ∈ M := hM v0 hv0M w hw
      rcases (hspec w hwM).mp hw with hwx | ⟨t, htu, s, hsM, ⟨q, hqf, hqeq⟩, hws⟩
      · exact .inl hwx
      · have hseq : s = ordAdd x t := ih t htu s hsM (hqeq ▸ hqf)
        rw [hseq] at hws
        exact .inr ⟨succ (ordAdd x t), (mem_repl drep).mpr ⟨t, htu, rfl⟩, mem_succ.mpr hws⟩
    · rintro (hwx | ⟨r, hr, hwr⟩)
      · exact (hspec w (hM x hxM w hwx)).mpr (.inl hwx)
      · obtain ⟨t, htu, rfl⟩ := (mem_repl drep).mp hr
        have htM : t ∈ M := hM u huM t htu
        have hty : t ∈ y ∨ t = y := mem_succ.mp (oy.succ.mem_trans hu htu)
        obtain ⟨s, hsM, ⟨q, hqf, hqeq⟩, _, _⟩ := htab t htM hty
        have hseq : s = ordAdd x t := ih t htu s hsM (hqeq ▸ hqf)
        have hwM : w ∈ M := by
          rw [← hseq] at hwr
          rcases mem_succ.mp hwr with hlt | rfl
          · exact hM s hsM w hlt
          · exact hsM
        exact (hspec w hwM).mpr (.inr ⟨t, htu, s, hsM, ⟨q, hqf, hqeq⟩, hseq ▸ mem_succ.mp hwr⟩)
  exact hall y (self_mem_succ y) z hzM (hp_eq ▸ hpf)

/-- Internalized `vRank` witness table inside an arbitrary transitive set `M`. -/
def IsVRankTable (M x vx g : V) : Prop :=
  (∀ u, u ∈ M → (u ∈ x ∨ u = x) →
    ∃ v, v ∈ M ∧ (∃ p, p ∈ g ∧ p = op u v) ∧
    (∀ v', v' ∈ M → (∃ p', p' ∈ g ∧ p' = op u v') → v' = v) ∧
    (∀ w, w ∈ M → (w ∈ v ↔ ∃ t, t ∈ u ∧ ∃ s, s ∈ M ∧ (∃ q, q ∈ g ∧ q = op t s) ∧ w ⊆ s))) ∧
  (∃ p, p ∈ g ∧ p = op x vx)

def HasVRank (M x vx : V) : Prop :=
  ∃ g, g ∈ M ∧ IsVRankTable M x vx g

theorem MP.HasVRank_trans : MP2 M (HasVRank M) := by
  intro Γ x vx dx dvx
  refine MP.ex (p := fun i g => IsVRankTable M (x i) (vx i) g) ?_
  refine .and
    (MP.all (p := fun (i : Γ.more.I) u => (u ∈ x i.1 ∨ u = x i.1) →
        ∃ v, v ∈ M ∧ (∃ p, p ∈ i.2 ∧ p = op u v) ∧
        (∀ v', v' ∈ M → (∃ p', p' ∈ i.2 ∧ p' = op u v') → v' = v) ∧
        (∀ w, w ∈ M → (w ∈ v ↔ ∃ t, t ∈ u ∧ ∃ s, s ∈ M ∧ (∃ q, q ∈ i.2 ∧ q = op t s) ∧ w ⊆ s)))
      (.imp (.or (.mem .last dx.old.old) (.eq .last dx.old.old))
        (MP.ex (p := fun (i : Γ.more.more.I) v =>
            (∃ p, p ∈ i.1.2 ∧ p = op i.2 v) ∧
            (∀ v', v' ∈ M → (∃ p', p' ∈ i.1.2 ∧ p' = op i.2 v') → v' = v) ∧
            (∀ w, w ∈ M → (w ∈ v ↔ ∃ t, t ∈ i.2 ∧ ∃ s, s ∈ M ∧ (∃ q, q ∈ i.1.2 ∧ q = op t s) ∧ w ⊆ s)))
          (.and (MP.bex hM MT.last.old.old (MP.IsOp_trans hM .last MT.last.old.old MT.last.old))
            (.and
              (MP.all (p := fun (i : Γ.more.more.more.I) v' =>
                  (∃ p', p' ∈ i.1.1.2 ∧ p' = op i.1.2 v') → v' = i.2)
                (.imp (MP.bex hM MT.last.old.old.old (MP.IsOp_trans hM .last MT.last.old.old.old MT.last.old))
                  (.eq .last MT.last.old)))
              (MP.all (p := fun (i : Γ.more.more.more.I) w =>
                  w ∈ i.2 ↔ ∃ t, t ∈ i.1.2 ∧ ∃ s, s ∈ M ∧ (∃ q, q ∈ i.1.1.2 ∧ q = op t s) ∧ w ⊆ s)
                (.iff (.mem .last MT.last.old)
                  (MP.bex hM MT.last.old.old
                    (MP.ex (p := fun (i : Γ.more.more.more.more.more.I) s =>
                        (∃ q, q ∈ i.1.1.1.1.2 ∧ q = op i.2 s) ∧ i.1.2 ⊆ s)
                      (.and (MP.bex hM MT.last.old.old.old.old.old
                          (MP.IsOp_trans hM .last MT.last.old.old MT.last.old))
                        (MT.sub hM MT.last.old.old .last)))))))))))
    (MP.bex hM .last (MP.IsOp_trans hM .last dx.old.old dvx.old.old))

theorem hasVRank_sound {x vx : V} (ox : Ord x) (hxM : x ∈ M) (hvxM : vx ∈ M)
    (hVsub : ∀ u, u ∈ succ x → vRank u ⊆ M) (h : HasVRank M x vx) : vx = vRank x := by
  obtain ⟨g, _, htab, p, hpg, hp_eq⟩ := h
  have hall : ∀ u, u ∈ succ x → ∀ v, v ∈ M → op u v ∈ g → v = vRank u := by
    refine ox.succ.induction (fun u => ∀ v, v ∈ M → op u v ∈ g → v = vRank u) (by definable) ?_
    intro u hu ih v hvM huvg
    have ou := ox.succ.mem hu
    have huM : u ∈ M := by
      rcases mem_succ.mp hu with hlt | rfl
      · exact hM x hxM u hlt
      · exact hxM
    obtain ⟨v0, hv0M, _, huniq, hspec⟩ := htab u huM (mem_succ.mp hu)
    have hveq : v = v0 := huniq v hvM ⟨op u v, huvg, rfl⟩
    rw [hveq]
    apply ext; intro w
    rw [mem_vRank_iff ou]
    constructor
    · intro hw
      obtain ⟨t, htu, s, hsM, ⟨q, hqg, hqeq⟩, hwsub⟩ := (hspec w (hM v0 hv0M w hw)).mp hw
      have hseq : s = vRank t := ih t htu s hsM (hqeq ▸ hqg)
      exact ⟨t, htu, hseq ▸ hwsub⟩
    · rintro ⟨t, htu, hwsub⟩
      have hwM : w ∈ M := hVsub u hu w ((mem_vRank_iff ou).mpr ⟨t, htu, hwsub⟩)
      have htM : t ∈ M := hM u huM t htu
      have htx : t ∈ x ∨ t = x := mem_succ.mp (ox.succ.mem_trans hu htu)
      obtain ⟨s, hsM, ⟨q, hqg, hqeq⟩, _, _⟩ := htab t htM htx
      have hseq : s = vRank t := ih t htu s hsM (hqeq ▸ hqg)
      exact (hspec w hwM).mpr ⟨t, htu, s, hsM, ⟨q, hqg, hqeq⟩, hseq.symm ▸ hwsub⟩
  exact hall x (self_mem_succ x) vx hvxM (hp_eq ▸ hpg)

end TransMP

/-- **Main Theorem 2b (`least_rBC_cofinality_omega` — Unconditional Pure First-Order `ZF`)**:
From `LeastRankBerkeley lam` ALONE (zero `AC`/`DC`, zero extra fixing hypothesis!),
there exists a `ClosedLimit χ` (`betaStar lam ∈ χ ∧ lam ∈ χ`), an elementary embedding
`j : V_χ ≺ V_χ`, and `κ ∈ lam` with `CriticalAt j κ` and `app j lam = lam`, such that
`critSup j κ = lam` and `iterCritSeq j κ` is a strictly increasing cofinal map `omega V → lam`. -/
theorem least_rBC_cofinality_omega {lam : V} (hl : LeastRankBerkeley lam) :
    ∃ χ j κ : V, ClosedLimit χ ∧ betaStar lam ∈ χ ∧ lam ∈ χ ∧
      Elementary (vRank χ) j ∧ CriticalAt j κ ∧ κ ∈ lam ∧ app j lam = lam ∧
      critSup j κ = lam ∧
      IsFun (iterCritSeq j κ) (omega V) lam ∧
      (∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
        app (iterCritSeq j κ) m ∈ app (iterCritSeq j κ) n) ∧
      un (repl (omega V) (app (iterCritSeq j κ))) = lam := by
  have olam : Ord lam := hl.1.1
  have h0lam : (∅ : V) ∈ lam := by
    obtain ⟨x, hx⟩ := exists_mem hl.1.2.1
    rcases ord_empty.trichotomy (olam.mem hx) with hlt | rfl | hgt
    · exact olam.mem_trans hx hlt
    · exact hx
    · exact (not_mem_empty x hgt).elim
  -- 1. Build a `ClosedLimit` cardinal `χ > max(betaStar lam, lam)` via `thetaOrd`.
  obtain ⟨χ, cχ, hbinχ, hθclosed⟩ := exists_closedLimit_above (ord_bin (ord_betaStar lam) olam)
    thetaOrd thetaOrd_df (fun β _ => ord_thetaOrd β)
  have hbsχ : betaStar lam ∈ χ :=
    cχ.ord.subset_mem (ord_betaStar lam) hbinχ (fun _ h => mem_bin.mpr (.inl h))
  have hlamχ : lam ∈ χ :=
    cχ.ord.subset_mem olam hbinχ (fun _ h => mem_bin.mpr (.inr h))
  have hNoSurjχ : NoSurj χ := noSurj_of_thetaOrd_closed cχ.ord hθclosed
  -- 2. Code `lam` inside `V_{b+5}` where `b := ordAdd χ (succ lam)`.
  let b := ordAdd χ (succ lam)
  have ob : Ord b := ord_ordAdd cχ.ord olam.succ
  have hχb : χ ∈ b := by
    have h1 := ordAdd_strict_mono (a := χ) olam.succ (mem_succ.mpr (.inl h0lam))
    rwa [ordAdd_zero] at h1
  let b1 := succ b
  let b2 := succ b1
  let b3 := succ b2
  let b4 := succ b3
  let τTop := succ b4
  have ob1 : Ord b1 := ob.succ
  have ob2 : Ord b2 := ob1.succ
  have ob3 : Ord b3 := ob2.succ
  have ob4 : Ord b4 := ob3.succ
  have oTop : Ord τTop := ob4.succ
  have hM := trans_vRank oTop
  have hlamb : lam ∈ b := ob.mem_trans hχb hlamχ
  have hlam_sub_Top : lam ⊆ τTop := fun u hu =>
    mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl (ob.mem_trans hlamb hu))))))))))
  -- 3. Obtain `j' : V_{b+5} ≺ V_{b+5}` with `0 < crit(j') = κ < lam` from `RankBerkeley lam`.
  obtain ⟨j', ej', κ, cp', _, hκlam⟩ := hl.1.2.2 ∅ h0lam τTop oTop hlam_sub_Top
  -- 4. Pin `b4, b3, b2, b1, b` as fixed points of `j'`.
  have hb4M : b4 ∈ vRank τTop := ord_mem_vRank oTop (self_mem_succ b4)
  have hb3M : b3 ∈ vRank τTop := ord_mem_vRank oTop (mem_succ.mpr (.inl (self_mem_succ b3)))
  have hb2M : b2 ∈ vRank τTop := ord_mem_vRank oTop (mem_succ.mpr (.inl (mem_succ.mpr (.inl (self_mem_succ b2)))))
  have hb1M : b1 ∈ vRank τTop :=
    ord_mem_vRank oTop (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl (self_mem_succ b1)))))))
  have hbM : b ∈ vRank τTop :=
    ord_mem_vRank oTop (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl (self_mem_succ b)))))))))
  have hMaxOrd_mp : MP1 (vRank τTop) (fun α => Ord α ∧ ∀ β, β ∈ vRank τTop → Ord β → α ∉ β) := by
    intro Γ α dα
    exact .and (MP.Ord_trans hM dα)
      (MP.all (p := fun (i : Γ.I) β => Ord β → α i ∉ β) (.imp (MP.Ord_trans hM .last) (MT.notMem dα.old .last)))
  have hb4Max : Ord b4 ∧ ∀ β, β ∈ vRank τTop → Ord β → b4 ∉ β := by
    refine ⟨ob4, fun β hβM oβ hb4β => ?_⟩
    have hβTop : β ∈ τTop := (ord_mem_vRank_iff oTop oβ).mp hβM
    rcases mem_succ.mp hβTop with hlt | rfl
    · exact mem_asymm hb4β hlt
    · exact mem_not_self b4 hb4β
  have hjb4Max := (ej'.preserves_MP1 (p := fun α => Ord α ∧ ∀ β, β ∈ vRank τTop → Ord β → α ∉ β) hMaxOrd_mp hb4M).mp hb4Max
  have hfix_b4 : app j' b4 = b4 := by
    have hjb4Top : app j' b4 ∈ τTop := (ord_mem_vRank_iff oTop hjb4Max.1).mp (ej'.1.app hb4M)
    rcases mem_succ.mp hjb4Top with hlt | heq
    · exact (hjb4Max.2 b4 hb4M ob4 hlt).elim
    · exact heq
  have stepDown : ∀ {x y : V}, Ord x → x ∈ vRank τTop → y ∈ vRank τTop →
      y = succ x → app j' y = y → app j' x = x := by
    intro x y ox hxM hyM hyeq hfixy
    have h1 := (ej'.preserves_MP2 (p := fun a b => b = succ a) (MP.IsSucc_trans hM) hxM hyM).mp hyeq
    rw [hfixy, hyeq] at h1
    have ojx : Ord (app j' x) := (ej'.preserves_MP1 (MP.Ord_trans hM) hxM).mp ox
    exact (ox.succ_inj ojx h1).symm
  have hfix_b3 : app j' b3 = b3 := stepDown ob3 hb3M hb4M rfl hfix_b4
  have hfix_b2 : app j' b2 = b2 := stepDown ob2 hb2M hb3M rfl hfix_b3
  have hfix_b1 : app j' b1 = b1 := stepDown ob1 hb1M hb2M rfl hfix_b2
  have hfix_b : app j' b = b := stepDown ob hbM hb1M rfl hfix_b1
  -- 5. Pin `χ` as the unique largest `NoSurjIn (vRank τTop)` ordinal below `b`, forcing `app j' χ = χ`.
  have hχM : χ ∈ vRank τTop := hM b hbM χ hχb
  have hNoSurjInχ : NoSurjIn (vRank τTop) χ := by
    refine ⟨cχ.ord, fun α hα ⟨f, _, hf⟩ => ?_⟩
    obtain ⟨g, hg⟩ := isOntoIn_to_onto hM hχM hf
    exact hNoSurjχ α hα g hg
  have hNoneAboveχ : ∀ ξ, ξ ∈ b → χ ∈ ξ → ¬ NoSurjIn (vRank τTop) ξ := by
    intro ξ hξb hχξ hNS
    obtain ⟨G, hGb3, hGonto⟩ := exists_onto_mem_vRank cχ olam hlamχ (ob.mem hξb) hχξ hξb
    have hGM : G ∈ vRank τTop := vRank_sub_of_mem oTop (mem_succ.mpr (.inl (self_mem_succ b3))) G hGb3
    exact hNS.2 χ hχξ ⟨G, hGM, onto_to_isOntoIn hGonto⟩
  let IsMaxNS : V → V → Prop := fun b' γ =>
    γ ∈ b' ∧ NoSurjIn (vRank τTop) γ ∧ ∀ ξ, ξ ∈ b' → γ ∈ ξ → ¬ NoSurjIn (vRank τTop) ξ
  have dMaxNS : MP2 (vRank τTop) IsMaxNS := fun db' dγ =>
    .and (.mem dγ db')
      (.and (MP.NoSurjIn_trans hM dγ)
        (MP.ball hM db' (.imp (.mem dγ.old .last) (.neg (MP.NoSurjIn_trans hM .last)))))
  have hjMaxNS : IsMaxNS b (app j' χ) := by
    have h1 := (ej'.preserves_MP2 (p := IsMaxNS) dMaxNS hbM hχM).mp ⟨hχb, hNoSurjInχ, hNoneAboveχ⟩
    rwa [hfix_b] at h1
  have hfix_χ : app j' χ = χ := by
    rcases cχ.ord.trichotomy hjMaxNS.2.1.1 with hlt | heq | hgt
    · exact (hNoneAboveχ (app j' χ) hjMaxNS.1 hlt hjMaxNS.2.1).elim
    · exact heq.symm
    · exact (hjMaxNS.2.2 χ hχb hgt hNoSurjInχ).elim
  -- 6. Pin `lam` via `HasOrdAdd (vRank τTop) χ (succ lam) b`, forcing `app j' lam = lam`!
  have hslamχ : succ lam ∈ χ := cχ.limit lam hlamχ
  have hlamM : lam ∈ vRank τTop := hM χ hχM lam hlamχ
  have hslamM : succ lam ∈ vRank τTop := hM χ hχM (succ lam) hslamχ
  have hj_slam : app j' (succ lam) = succ (app j' lam) :=
    (ej'.preserves_MP2 (p := fun a b => b = succ a) (MP.IsSucc_trans hM) hlamM hslamM).mp rfl
  have ojlam : Ord (app j' lam) := (ej'.preserves_MP1 (MP.Ord_trans hM) hlamM).mp olam
  have hHasOA : HasOrdAdd (vRank τTop) χ (succ lam) b := by
    let f := graph (succ (succ lam)) (ordAdd χ)
    have df : T₁ (ordAdd χ) := by definable
    have hfSub : f ⊆ vRank b3 := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := (mem_graph df).mp hz
      have ou := olam.succ.succ.mem hu
      have hu_le : u ⊆ succ lam := by
        rcases mem_succ.mp hu with hlt | rfl
        · exact olam.succ.mem_subset hlt
        · exact fun _ w => w
      have hu_in_b : u ∈ b := ob.subset_mem ou (ob.mem_trans hχb hslamχ) hu_le
      have huV : u ∈ vRank b1 := ord_mem_vRank ob1 (mem_succ.mpr (.inl hu_in_b))
      have hv_le : ordAdd χ u ⊆ b := by
        rcases (ou.subset_iff olam.succ).mp hu_le with hlt | rfl
        · exact ob.mem_subset (ordAdd_strict_mono olam.succ hlt)
        · exact fun _ w => w
      have hvV : ordAdd χ u ∈ vRank b1 := ord_mem_vRank ob1 (by
        rcases ((ord_ordAdd cχ.ord ou).subset_iff ob).mp hv_le with hlt | heq
        · exact mem_succ.mpr (.inl hlt)
        · rw [heq]; exact self_mem_succ b)
      have h1 : up u u ∈ vRank b2 := by
        rw [vRank_succ ob1, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl <;> exact huV
      have h2 : up u (ordAdd χ u) ∈ vRank b2 := by
        rw [vRank_succ ob1, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl
        · exact huV
        · exact hvV
      rw [vRank_succ ob2, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl
      · exact h1
      · exact h2
    have hfM : f ∈ vRank τTop :=
      vRank_sub_of_mem oTop (self_mem_succ b4) f (by rw [vRank_succ ob3, mem_pow]; exact hfSub)
    refine ⟨f, hfM, fun u _ hu => ?_, ⟨op (succ lam) b, (op_mem_graph df).mpr ⟨self_mem_succ _, rfl⟩, rfl⟩⟩
    have hus : u ∈ succ (succ lam) := mem_succ.mpr hu
    have ou := olam.succ.succ.mem hus
    have hvM : ordAdd χ u ∈ vRank τTop := by
      have hu_le : u ⊆ succ lam := by
        rcases mem_succ.mp hus with hlt | rfl
        · exact olam.succ.mem_subset hlt
        · exact fun _ w => w
      rcases (ou.subset_iff olam.succ).mp hu_le with hlt | rfl
      · exact hM b hbM _ (ordAdd_strict_mono olam.succ hlt)
      · exact hbM
    refine ⟨ordAdd χ u, hvM, ⟨op u (ordAdd χ u), (op_mem_graph df).mpr ⟨hus, rfl⟩, rfl⟩,
      fun v' _ ⟨p', hp', heq⟩ => ((op_mem_graph df).mp (heq ▸ hp')).2, fun w _ => ?_⟩
    have drep : T₁ (fun t => succ (ordAdd χ t)) := by definable
    rw [ordAdd_eq ou, mem_bin, mem_un]
    constructor
    · rintro (hwχ | ⟨r, hr, hwr⟩)
      · exact .inl hwχ
      · obtain ⟨t, htu, rfl⟩ := (mem_repl drep).mp hr
        have hts : t ∈ succ (succ lam) := olam.succ.succ.mem_trans hus htu
        have htvM : ordAdd χ t ∈ vRank τTop :=
          hM (ordAdd χ u) hvM _ (ordAdd_strict_mono ou htu)
        exact .inr ⟨t, htu, ordAdd χ t, htvM,
          ⟨op t (ordAdd χ t), (op_mem_graph df).mpr ⟨hts, rfl⟩, rfl⟩, mem_succ.mp hwr⟩
    · rintro (hwχ | ⟨t, htu, s, _, ⟨q, hqf, hqeq⟩, hws⟩)
      · exact .inl hwχ
      · have hseq : s = ordAdd χ t := ((op_mem_graph df).mp (hqeq ▸ hqf)).2
        rw [hseq] at hws
        exact .inr ⟨succ (ordAdd χ t), (mem_repl drep).mpr ⟨t, htu, rfl⟩, mem_succ.mpr hws⟩
  have hjHasOA : HasOrdAdd (vRank τTop) χ (succ (app j' lam)) b := by
    have h1 := (ej'.preserves_MP3 (MP.HasOrdAdd_trans hM) hχM hslamM hbM).mp hHasOA
    rwa [hfix_χ, hj_slam, hfix_b] at h1
  have hb_eq_j : b = ordAdd χ (succ (app j' lam)) :=
    hasOrdAdd_sound hM cχ.ord ojlam.succ hχM (hj_slam ▸ ej'.1.app hslamM) hbM hjHasOA
  have hfix_lam : app j' lam = lam :=
    ojlam.succ_inj olam (ordAdd_left_cancel ojlam.succ olam.succ hb_eq_j.symm)
  -- 7. Pin `vRank χ` via `HasVRank (vRank τTop) χ (vRank χ)`, forcing `app j' (vRank χ) = vRank χ`!
  have hVχM : vRank χ ∈ vRank τTop :=
    vRank_mem_of_mem oTop (oTop.mem_trans (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl (mem_succ.mpr (.inl (self_mem_succ b))))))))) hχb)
  have hHasVR : HasVRank (vRank τTop) χ (vRank χ) := by
    let g := graph (succ χ) vRank
    have dg : T₁ (vRank (V := V)) := by definable
    have hgSub : g ⊆ vRank b2 := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := (mem_graph dg).mp hz
      have ou := cχ.ord.succ.mem hu
      have huV : u ∈ vRank b := ord_mem_vRank ob (ob.subset_mem ou hχb (by
        rcases mem_succ.mp hu with hlt | rfl
        · exact cχ.ord.mem_subset hlt
        · exact fun _ w => w))
      have hvV : vRank u ∈ vRank b := by
        rcases mem_succ.mp hu with hlt | rfl
        · exact vRank_mem_of_mem ob (ob.mem_trans hχb hlt)
        · exact vRank_mem_of_mem ob hχb
      have h1 : up u u ∈ vRank b1 := by
        rw [vRank_succ ob, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl <;> exact huV
      have h2 : up u (vRank u) ∈ vRank b1 := by
        rw [vRank_succ ob, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl
        · exact huV
        · exact hvV
      rw [vRank_succ ob1, mem_pow]; intro w hw; rcases mem_up.mp hw with rfl | rfl
      · exact h1
      · exact h2
    have hgM : g ∈ vRank τTop :=
      vRank_sub_of_mem oTop (mem_succ.mpr (.inl (self_mem_succ b3))) g (by rw [vRank_succ ob2, mem_pow]; exact hgSub)
    refine ⟨g, hgM, fun u _ hu => ?_, ⟨op χ (vRank χ), (op_mem_graph dg).mpr ⟨self_mem_succ χ, rfl⟩, rfl⟩⟩
    have hus : u ∈ succ χ := mem_succ.mpr hu
    have ou := cχ.ord.succ.mem hus
    have hvM : vRank u ∈ vRank τTop := by
      rcases mem_succ.mp hus with hlt | rfl
      · exact hM _ hVχM _ (vRank_mem_of_mem cχ.ord hlt)
      · exact hVχM
    refine ⟨vRank u, hvM, ⟨op u (vRank u), (op_mem_graph dg).mpr ⟨hus, rfl⟩, rfl⟩,
      fun v' _ ⟨p', hp', heq⟩ => ((op_mem_graph dg).mp (heq ▸ hp')).2, fun w _ => ?_⟩
    rw [mem_vRank_iff ou]
    constructor
    · rintro ⟨t, htu, hwsub⟩
      have hts : t ∈ succ χ := cχ.ord.succ.mem_trans hus htu
      have htvM : vRank t ∈ vRank τTop := hM _ hvM _ (vRank_mem_of_mem ou htu)
      exact ⟨t, htu, vRank t, htvM, ⟨op t (vRank t), (op_mem_graph dg).mpr ⟨hts, rfl⟩, rfl⟩, hwsub⟩
    · rintro ⟨t, htu, s, _, ⟨q, hqg, hqeq⟩, hwsub⟩
      have hseq : s = vRank t := ((op_mem_graph dg).mp (hqeq ▸ hqg)).2
      exact ⟨t, htu, hseq ▸ hwsub⟩
  have hjHasVR : HasVRank (vRank τTop) χ (app j' (vRank χ)) := by
    have h1 := (ej'.preserves_MP2 (MP.HasVRank_trans hM) hχM hVχM).mp hHasVR
    rwa [hfix_χ] at h1
  have hfix_Vχ : app j' (vRank χ) = vRank χ := by
    refine hasVRank_sound hM cχ.ord hχM (ej'.1.app hVχM) (fun u hu w hw => ?_) hjHasVR
    have hsub : vRank u ⊆ vRank χ := vRank_sub_of_sub (cχ.ord.succ.mem hu) cχ.ord (by
      rcases mem_succ.mp hu with hlt | rfl
      · exact cχ.ord.mem_subset hlt
      · exact fun _ z => z)
    exact hM _ hVχM w (hsub w hw)
  -- 8. Restrict `j'` to `vRank χ` and invoke `least_rBC_cofinality_omega_of_fixing`!
  let j := graph (vRank χ) (app j')
  have dj' : T₁ (app j') := by definable
  have ej : Elementary (vRank χ) j := ej'.restrict hM (trans_vRank cχ.ord) hVχM hfix_Vχ
  have hκχ : κ ∈ χ := cχ.ord.mem_trans hlamχ hκlam
  have cp : CriticalAt j κ := by
    refine ⟨cp'.1, ?_, ?_⟩
    · rw [app_graph dj' (ord_mem_vRank cχ.ord hκχ)]; exact cp'.2.1
    · intro x hx
      rw [app_graph dj' (ord_mem_vRank cχ.ord (cχ.ord.mem_trans hκχ hx))]
      exact cp'.2.2 x hx
  have hfix_lam_j : app j lam = lam := (app_graph dj' (ord_mem_vRank cχ.ord hlamχ)).trans hfix_lam
  obtain ⟨hsup, hfun, hmono, hco⟩ :=
    least_rBC_cofinality_omega_of_fixing hl cχ hbsχ hlamχ ej cp hκlam hfix_lam_j
  exact ⟨χ, j, κ, cχ, hbsχ, hlamχ, ej, cp, hκlam, hfix_lam_j, hsup, hfun, hmono, hco⟩

end

/-! ## 4. End-to-End First-Order `ModelsZFAxioms` Lifts -/

/-- **First-order `ZF` Theorem 1 (Universal Floor & Zero-Fixity Gap)**:
In every model `m : ModelsZFAxioms V` of the first-order axioms of `ZF`, if
`LeastRankBerkeley lam`, then there exists an ordinal `bs` such that for every
`ClosedLimit τ` with `bs ∈ τ ∧ lam ∈ τ` and every `j : V_τ ≺ V_τ` with `CriticalAt j κ`
(`κ ∈ lam`), `lam ⊆ critSup j κ` and `∀ γ, Ord γ → κ ∈ γ → γ ∈ lam → app j γ ≠ γ`. -/
theorem ModelsZFAxioms.least_rBC_universal_floor {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam : V, LeastRankBerkeley lam →
      ∃ bs : V, Ord bs ∧
        ∀ τ j κ : V, ClosedLimit τ → bs ∈ τ → lam ∈ τ →
          Elementary (vRank τ) j → CriticalAt j κ → κ ∈ lam →
          lam ⊆ critSup j κ ∧ ∀ γ, Ord γ → κ ∈ γ → γ ∈ lam → app j γ ≠ γ := by
  letI := m.modelsZF.interface
  intro lam hl
  exact Bk.least_rBC_universal_floor hl

/-- **First-order `ZF` Theorem 2a (Countable Cofinality Given a `lam`-Fixing Embedding)**:
In every model `m : ModelsZFAxioms V` of `ZF`, if `LeastRankBerkeley lam` and
`j : V_τ ≺ V_τ` (`ClosedLimit τ`, `betaStar lam ∈ τ ∧ lam ∈ τ`) has `CriticalAt j κ`
(`κ ∈ lam`) and `app j lam = lam`, then `critSup j κ = lam` and `iterCritSeq j κ` is a
strictly increasing cofinal map `omega V → lam`. -/
theorem ModelsZFAxioms.least_rBC_cofinality_omega_of_fixing {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam τ j κ : V, LeastRankBerkeley lam →
      ClosedLimit τ → betaStar lam ∈ τ → lam ∈ τ →
      Elementary (vRank τ) j → CriticalAt j κ → κ ∈ lam → app j lam = lam →
      critSup j κ = lam ∧
      IsFun (iterCritSeq j κ) (omega V) lam ∧
      (∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
        app (iterCritSeq j κ) m ∈ app (iterCritSeq j κ) n) ∧
      un (repl (omega V) (app (iterCritSeq j κ))) = lam := by
  letI := m.modelsZF.interface
  intro lam τ j κ hl cτ hbsτ hlamτ ej cp hκlam hfix
  exact Bk.least_rBC_cofinality_omega_of_fixing hl cτ hbsτ hlamτ ej cp hκlam hfix

/-- **First-order `ZF` Theorem 2b (Unconditional Countable Cofinality of the Least Rank-Berkeley Cardinal)**:
In every model `m : ModelsZFAxioms V` of first-order `ZF`, `LeastRankBerkeley lam`
unconditionally implies the existence of a `ClosedLimit χ` (`betaStar lam ∈ χ ∧ lam ∈ χ`),
`j : V_χ ≺ V_χ`, and `κ ∈ lam` with `CriticalAt j κ`, `app j lam = lam`, and
`critSup j κ = lam` (giving a strictly increasing cofinal map `omega V → lam`). -/
theorem ModelsZFAxioms.least_rBC_cofinality_omega {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam : V, LeastRankBerkeley lam →
      ∃ χ j κ : V, ClosedLimit χ ∧ betaStar lam ∈ χ ∧ lam ∈ χ ∧
        Elementary (vRank χ) j ∧ CriticalAt j κ ∧ κ ∈ lam ∧ app j lam = lam ∧
        critSup j κ = lam ∧
        IsFun (iterCritSeq j κ) (omega V) lam ∧
        (∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
          app (iterCritSeq j κ) m ∈ app (iterCritSeq j κ) n) ∧
        un (repl (omega V) (app (iterCritSeq j κ))) = lam := by
  letI := m.modelsZF.interface
  intro lam hl
  exact Bk.least_rBC_cofinality_omega hl

end Bk

#print axioms Bk.IntElementary.toElementary
#print axioms Bk.Elementary.restrictV_intElementary
#print axioms Bk.least_rBC_universal_floor
#print axioms Bk.least_rBC_cofinality_omega_of_fixing
#print axioms Bk.least_rBC_cofinality_omega
#print axioms Bk.ModelsZFAxioms.least_rBC_universal_floor
#print axioms Bk.ModelsZFAxioms.least_rBC_cofinality_omega_of_fixing
#print axioms Bk.ModelsZFAxioms.least_rBC_cofinality_omega

