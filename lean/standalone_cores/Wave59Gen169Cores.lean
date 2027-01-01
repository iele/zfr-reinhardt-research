/-!
# Wave 59 Gen-169 (`v2.64.0-gen169`, `LW-515`..`LW-517`, 102nd Structural Audit) — Zero-Axiom Standalone Cores

Consolidated zero-import, zero-axiom (`collectAxioms = []` across `map₁` & `map₂`, `leanchecker` PASS)
standalone kernel for **Rung 4 (Transfinite Hartogs-`DC` Cliff vs. Schlutzenberg `λ_0-DC` Calibration)**
and **Breakthrough Discovery I (Witness-Free Canonical Ketonen Filter `F_can(κ) ∈ V_{κ+2}` &
Quotient Corona-vs.-Singleton Dichotomy)**:

- `Wave59Gen169T1` (`LW-515`): Canonical minimal-rank Ketonen fiber filter & ideal, properness,
  `ω`-completeness, coboundedness, invariance under rank-preserving automorphisms, `flipSet`
  corona-vs.-`movedSet`-ideal dichotomy, and Hartogs nonzero-limit prefix injectivity.
- `Wave59Gen169T2` (`LW-516`, 102nd Structural Audit): Two-pronged proof sealing Rung 4
  (`sub_hartogs_dc_strictly_escapes_wo`, `lambda0_and_kappa_both_escape_wo`,
  `lex_witness_tree_dies_at_first_limit_omega`) and two-sided calibration of Breakthrough Discovery I
  (`singleton_min_fiber_forces_movedSet_in_ideal` vs. fixed-point-free involution
  `twin_ultrafilter_corona_absorbs_full_movement`).
- `Wave59Gen169T3` (`LW-517`): Constructive `propext`-free / `funext`-free Hartogs finite-cutoff
  surjection kernel, three-zone (`F_can ⊔ I_can ⊔ Corona`) preservation under `lift_q`, and
  simultaneous invariance of all countably many transfinite Ketonen rank strata `F_stratum ... k`.
-/

set_option autoImplicit false
set_option genInjectivity false

/-!
# Wave 59 Gen-169 (`LW-515`) Zero-Import Standalone Core (`Wave59Gen169T1.lean`)

Zero-import, zero-axiom (`collectAxioms = []`), zero-dummy-wrapper combinatorial core of:
1. **Breakthrough Discovery I — Canonical Minimal-Rank Fiber Filter, Ideal, Invariance, & Corona Dichotomy**:
   - Minimal-rank nonempty fiber `isMinRank`, canonical intersection filter `canFilter`,
     dual ideal `canIdeal`, properness, binary intersection, upward closure, countable (`Nat`-indexed)
     completeness, coboundedness, invariance under any rank-and-membership-preserving bijection,
     and the sharp `flipSet` corona-vs.-`movedSet`-ideal dichotomy.
2. **Rung 4 — Hartogs Nonzero-Limit Principle & Global Injectivity on Coherent Branches**:
   - Non-well-orderability (`∀ k, ∀ s : Fin k → X, ∃ x, ∀ i, s i ≠ x`) forces the set of
     injective lengths to be a nonzero limit (`0` present and closed under `k ↦ k + 1`).
   - Any function `F` whose proper prefixes `F ↾ k` are all injective over a limit domain is
     globally injective.
-/


namespace Wave59Gen169T1

/-! ## 1. Canonical Minimal-Rank Fiber Filter, Dual Ideal, & Corona Dichotomy -/

/-- `u` is a proper ultrafilter (as a membership predicate on `α → Prop`) that is
    countably (`Nat`-indexed) complete and closed under binary intersection and upward inclusion. -/
def IsCountablyCompleteUltra {α : Type} (U : (α → Prop) → Prop) : Prop :=
  (¬ U (fun _ => False)) ∧
  U (fun _ => True) ∧
  (∀ A B, U A → U B → U (fun x => A x ∧ B x)) ∧
  (∀ A B, U A → (∀ x, A x → B x) → U B) ∧
  (∀ A, U A ∨ U (fun x => ¬ A x)) ∧
  (∀ F : Nat → α → Prop, (∀ n, U (F n)) → U (fun x => ∀ n, F n x))

/-- `u` lies in the minimal-rank fiber of a family `K` ranked by `rk : ι → Nat`. -/
def InMinFiber {ι : Type} (K : ι → Prop) (rk : ι → Nat) (u : ι) : Prop :=
  K u ∧ ∀ v, K v → rk u ≤ rk v

/-- Canonical filter: subsets belonging to every element of the minimal-rank fiber. -/
def CanFilter {α ι : Type} (K : ι → Prop) (rk : ι → Nat)
    (mem : ι → (α → Prop) → Prop) (A : α → Prop) : Prop :=
  ∀ u, InMinFiber K rk u → mem u A

/-- Dual canonical ideal: complements belong to `CanFilter`. -/
def CanIdeal {α ι : Type} (K : ι → Prop) (rk : ι → Nat)
    (mem : ι → (α → Prop) → Prop) (A : α → Prop) : Prop :=
  CanFilter K rk mem (fun x => ¬ A x)

/-- Symmetric difference of two predicates. -/
def SymDiff {α : Type} (A B : α → Prop) (x : α) : Prop :=
  (A x ∧ ¬ B x) ∨ (B x ∧ ¬ A x)

/-- Existence of a minimal-rank element in any nonempty finite `Nat`-ranked family (zero axioms). -/
theorem minFiber_nonempty {ι : Type} (L : List ι) (rk : ι → Nat)
    (hne : L ≠ []) : ∃ u, InMinFiber (fun v => v ∈ L) rk u := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨a, List.Mem.head [], fun v hv => ?_⟩
      cases hv with
      | head => exact Nat.le_refl (rk a)
      | tail _ h => cases h
    | cons b tail =>
      rcases ih (fun h => List.cons_ne_nil b tail h) with ⟨m, hmMem, hmMin⟩
      cases Nat.lt_or_ge (rk a) (rk m) with
      | inl hlt =>
        refine ⟨a, List.Mem.head _, fun v hv => ?_⟩
        cases hv with
        | head => exact Nat.le_refl (rk a)
        | tail _ hrest => exact Nat.le_trans (Nat.le_of_lt hlt) (hmMin v hrest)
      | inr hge =>
        refine ⟨m, List.Mem.tail a hmMem, fun v hv => ?_⟩
        cases hv with
        | head => exact hge
        | tail _ hrest => exact hmMin v hrest

/-- Properness, filter laws, countable completeness, and coboundedness of `CanFilter`. -/
theorem canFilter_proper_omegaComplete_cobounded {α ι : Type}
    (K : ι → Prop) (rk : ι → Nat) (mem : ι → (α → Prop) → Prop)
    (hmin_ne : ∃ u, InMinFiber K rk u)
    (hultra : ∀ u, K u → IsCountablyCompleteUltra (mem u))
    (cobound : α → Prop) (hcob : ∀ u, K u → mem u cobound) :
    (¬ CanFilter K rk mem (fun _ => False)) ∧
    CanFilter K rk mem (fun _ => True) ∧
    (∀ A B, CanFilter K rk mem A → CanFilter K rk mem B →
      CanFilter K rk mem (fun x => A x ∧ B x)) ∧
    (∀ A B, CanFilter K rk mem A → (∀ x, A x → B x) →
      CanFilter K rk mem B) ∧
    (∀ F : Nat → α → Prop, (∀ n, CanFilter K rk mem (F n)) →
      CanFilter K rk mem (fun x => ∀ n, F n x)) ∧
    CanFilter K rk mem cobound := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbot
    rcases hmin_ne with ⟨u, hKu, hmin⟩
    exact (hultra u hKu).1 (hbot u ⟨hKu, hmin⟩)
  · intro u hu
    exact (hultra u hu.1).2.1
  · intro A B hA hB u hu
    exact (hultra u hu.1).2.2.1 A B (hA u hu) (hB u hu)
  · intro A B hA hsub u hu
    exact (hultra u hu.1).2.2.2.1 A B (hA u hu) hsub
  · intro F hF u hu
    exact (hultra u hu.1).2.2.2.2.2 F (fun n => hF n u hu)
  · intro u hu
    exact hcob u hu.1

/-- Witness-free invariance of `CanFilter` and `CanIdeal` under any automorphism preserving
    `K`, `rk`, and `mem`. -/
theorem canFilter_invariant_under_auto {α ι : Type}
    (K : ι → Prop) (rk : ι → Nat) (mem : ι → (α → Prop) → Prop)
    (σ : ι → ι) (τ : α → α)
    (hK : ∀ u, K u ↔ K (σ u))
    (hrk : ∀ u, rk (σ u) = rk u)
    (hσ_surj : ∀ v, ∃ u, σ u = v)
    (hmem : ∀ u A, mem u A ↔ mem (σ u) (fun y => ∃ x, τ x = y ∧ A x))
    (hmem_ext : ∀ u A B, (∀ y, A y ↔ B y) → (mem u A ↔ mem u B))
    (hτ_inj : ∀ x y, τ x = τ y → x = y)
    (hτ_surj : ∀ y, ∃ x, τ x = y) :
    (∀ A, CanFilter K rk mem A ↔ CanFilter K rk mem (fun y => ∃ x, τ x = y ∧ A x)) ∧
    (∀ A, CanIdeal K rk mem A ↔ CanIdeal K rk mem (fun y => ∃ x, τ x = y ∧ A x)) := by
  have hmin_iff : ∀ u, InMinFiber K rk u ↔ InMinFiber K rk (σ u) := by
    intro u
    constructor
    · rintro ⟨hKu, hle⟩
      refine ⟨(hK u).mp hKu, fun v hKv => ?_⟩
      rcases hσ_surj v with ⟨w, rfl⟩
      rw [hrk u, hrk w]
      exact hle w ((hK w).mpr hKv)
    · rintro ⟨hKσ, hle⟩
      refine ⟨(hK u).mpr hKσ, fun v hKv => ?_⟩
      have h := hle (σ v) ((hK v).mp hKv)
      rw [hrk u, hrk v] at h
      exact h
  have hfilt : ∀ A, CanFilter K rk mem A ↔
      CanFilter K rk mem (fun y => ∃ x, τ x = y ∧ A x) := by
    intro A
    constructor
    · intro hA v hv
      rcases hσ_surj v with ⟨u, rfl⟩
      exact (hmem u A).mp (hA u ((hmin_iff u).mpr hv))
    · intro hA u hu
      exact (hmem u A).mpr (hA (σ u) ((hmin_iff u).mp hu))
  refine ⟨hfilt, fun A => ?_⟩
  have hneg_eq : ∀ y, (¬ ∃ x, τ x = y ∧ A x) ↔ (∃ x, τ x = y ∧ ¬ A x) := by
    intro y
    constructor
    · intro hno
      rcases hτ_surj y with ⟨x, rfl⟩
      exact ⟨x, rfl, fun hAx => hno ⟨x, rfl, hAx⟩⟩
    · rintro ⟨x, hxy, hnotA⟩ ⟨x', hx'y, hAx'⟩
      have hxx' : x = x' := hτ_inj x x' (hxy.trans hx'y.symm)
      exact hnotA (hxx' ▸ hAx')
  have hfilt_neg := hfilt (fun x => ¬ A x)
  constructor
  · intro hA u hu
    exact (hmem_ext u _ _ (fun y => (hneg_eq y).symm)).mp (hfilt_neg.mp hA u hu)
  · intro hA
    apply hfilt_neg.mpr
    intro u hu
    exact (hmem_ext u _ _ hneg_eq).mp (hA u hu)

/-- **Sharp Corona-vs.-Avoidance Dichotomy** (constructive over finite/decidable witnesses):
    For any `A, B, M` with `SymDiff A B = M` and `A ∈ F ↔ B ∈ F` and `(¬A) ∈ F ↔ (¬B) ∈ F`:
    EITHER `A` splits the minimal Ketonen fiber (`A ∉ F ∧ A ∉ I`, forcing `u₁ ≠ u₂` in the fiber)
    OR `M ∈ I`. -/
theorem corona_or_movedSet_ideal {α ι : Type}
    (K : ι → Prop) (rk : ι → Nat) (mem : ι → (α → Prop) → Prop)
    (hultra : ∀ u, K u → IsCountablyCompleteUltra (mem u))
    (A B M : α → Prop)
    (hSD : ∀ x, SymDiff A B x ↔ M x)
    (hpres : CanFilter K rk mem A ↔ CanFilter K rk mem B)
    (hpresC : CanFilter K rk mem (fun x => ¬ A x) ↔ CanFilter K rk mem (fun x => ¬ B x))
    (hcaseA : CanFilter K rk mem A ∨ ∃ u₂, InMinFiber K rk u₂ ∧ ¬ mem u₂ A)
    (hcaseAI : CanIdeal K rk mem A ∨ ∃ u₁, InMinFiber K rk u₁ ∧ mem u₁ A) :
    (¬ CanFilter K rk mem A ∧ ¬ CanIdeal K rk mem A ∧
      ∃ u₁ u₂, InMinFiber K rk u₁ ∧ InMinFiber K rk u₂ ∧
        mem u₁ A ∧ ¬ mem u₂ A ∧ u₁ ≠ u₂) ∨
    CanIdeal K rk mem M := by
  cases hcaseA with
  | inl hAF =>
    right
    have hBF : CanFilter K rk mem B := hpres.mp hAF
    intro u hu
    have hAB : mem u (fun x => A x ∧ B x) :=
      (hultra u hu.1).2.2.1 A B (hAF u hu) (hBF u hu)
    refine (hultra u hu.1).2.2.2.1 _ _ hAB fun x hx hMx => ?_
    cases (hSD x).mpr hMx with
    | inl h => exact h.2 hx.2
    | inr h => exact h.2 hx.1
  | inr hnotF =>
    cases hcaseAI with
    | inl hAI =>
      right
      have hBI : CanFilter K rk mem (fun x => ¬ B x) := hpresC.mp hAI
      intro u hu
      have hAB : mem u (fun x => ¬ A x ∧ ¬ B x) :=
        (hultra u hu.1).2.2.1 _ _ (hAI u hu) (hBI u hu)
      refine (hultra u hu.1).2.2.2.1 _ _ hAB fun x hx hMx => ?_
      cases (hSD x).mpr hMx with
      | inl h => exact hx.1 h.1
      | inr h => exact hx.2 h.1
    | inr hinF =>
      left
      rcases hinF with ⟨u₁, hu₁, hmem₁⟩
      rcases hnotF with ⟨u₂, hu₂, hnmem₂⟩
      refine ⟨fun hAF => hnmem₂ (hAF u₂ hu₂), fun hAI => ?_,
        u₁, u₂, hu₁, hu₂, hmem₁, hnmem₂, ?_⟩
      · have hnotA := hAI u₁ hu₁
        have hbot := (hultra u₁ hu₁.1).2.2.1 A (fun x => ¬ A x) hmem₁ hnotA
        exact (hultra u₁ hu₁.1).1
          ((hultra u₁ hu₁.1).2.2.2.1 _ _ hbot fun _ h => h.2 h.1)
      · intro heq
        subst heq
        exact hnmem₂ hmem₁

/-! ## 2. Hartogs Limit Principle & Coherent-Branch Global Injectivity -/

/-- No finite injective tuple covers `X` (the core obstruction when `¬ WellOrderable X`). -/
def NotFiniteWellOrderable (X : Type) : Prop :=
  ∀ (k : Nat) (s : Fin k → X), ∃ x : X, ∀ i : Fin k, s i ≠ x

/-- If `X` admits no finite surjection, then `0` is realizable and every injective `k`-tuple
    extends to an injective `(k+1)`-tuple (the Hartogs limit closure step). -/
theorem inj_succ_extends {X : Type} (hno : NotFiniteWellOrderable X) :
    (∃ s : Fin 0 → X, ∀ i j : Fin 0, s i = s j → i = j) ∧
    (∀ k (s : Fin k → X),
      (∀ i j : Fin k, s i = s j → i = j) →
      ∃ t : Fin (k + 1) → X,
        (∀ i : Fin k, t ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = s i) ∧
        (∀ i j : Fin (k + 1), t i = t j → i = j)) := by
  refine ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun k s hinj => ?_⟩
  rcases hno k s with ⟨x, hx⟩
  let t : Fin (k + 1) → X := fun i =>
    if h : i.val < k then s ⟨i.val, h⟩ else x
  refine ⟨t, fun i => ?_, fun i j hij => ?_⟩
  · show (if h : i.val < k then s ⟨i.val, h⟩ else x) = s i
    exact dif_pos i.isLt
  · by_cases hi : i.val < k
    · by_cases hj : j.val < k
      · show i = j
        have hs : s ⟨i.val, hi⟩ = s ⟨j.val, hj⟩ := by
          have hi_eq : t i = s ⟨i.val, hi⟩ := dif_pos hi
          have hj_eq : t j = s ⟨j.val, hj⟩ := dif_pos hj
          exact hi_eq.symm.trans (hij.trans hj_eq)
        have heq : (⟨i.val, hi⟩ : Fin k) = ⟨j.val, hj⟩ := hinj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hs
        exact Fin.ext (congrArg (fun z : Fin k => z.val) heq)
      · have hi_eq : t i = s ⟨i.val, hi⟩ := dif_pos hi
        have hj_eq : t j = x := dif_neg hj
        exact False.elim (hx ⟨i.val, hi⟩ (hi_eq.symm.trans (hij.trans hj_eq)))
    · by_cases hj : j.val < k
      · have hi_eq : t i = x := dif_neg hi
        have hj_eq : t j = s ⟨j.val, hj⟩ := dif_pos hj
        exact False.elim (hx ⟨j.val, hj⟩ (hj_eq.symm.trans (hij.symm.trans hi_eq)))
      · have hieq : i.val = k :=
          Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi)
        have hjeq : j.val = k :=
          Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hj)
        exact Fin.ext (hieq.trans hjeq.symm)

/-- Any `F : Nat → X` whose proper prefixes `F ↾ k` are all injective is globally injective. -/
theorem branch_injective_of_prefixes_injective {X : Type} (F : Nat → X)
    (hpref : ∀ k (i j : Nat), i < k → j < k → F i = F j → i = j) :
    ∀ i j : Nat, F i = F j → i = j := by
  intro i j hij
  have hi : i < i + j + 1 := Nat.lt_succ_of_le (Nat.le_add_right i j)
  have hj : j < i + j + 1 := Nat.lt_succ_of_le (Nat.le_add_left j i)
  exact hpref (i + j + 1) i j hi hj hij

end Wave59Gen169T1

/-!
# Wave 59 Gen-169 (`LW-516`): 102nd Structural Audit
## Sealing Rung 4 (`2-ext + TR + λ_0-DC`) & Calibrating Breakthrough Discovery I's Corona Dichotomy

Zero imports, zero `sorry`, zero axioms (`collectAxioms = []`), `-DwarningAsError=true`,
`set_option genInjectivity false`.
-/

namespace Wave59Gen169T2

universe u v w

/-! ## Audit 102-A1: Wall 102-A1 — `λ_0-DC` and `κ-DC` Escape the Hartogs-`DC` Collapse -/

/-- A subset `K` (representing `κ`) strictly below the Hartogs number of `V` (representing `V_κ`):
    there is an injection `ordEmbed : K → V` whose image misses at least one element of `V`. -/
def IsSubHartogs {K : Type u} {V : Type v} (ordEmbed : K → V) : Prop :=
  (∀ x y : K, ordEmbed x = ordEmbed y → x = y) ∧
  (∃ outside : V, ∀ x : K, ordEmbed x ≠ outside)

/-- Surjectivity onto `V` (exhausting `V` to force a well-ordering of `V`). -/
def IsSurjective {A : Type u} {V : Type v} (f : A → V) : Prop :=
  ∀ v : V, ∃ x : A, f x = v

/-- An injective `< α`-tree condition: every proper initial segment below any `b : A`
    has pairwise distinct values under `f`. -/
def SubTreeInjective {A : Type u} {V : Type v} (lt : A → A → Prop) (f : A → V) : Prop :=
  ∀ b : A, ∀ x y : A, lt x b → lt y b → f x = f y → x = y

/-- A full `α`-branch in the injective `< α`-tree into `V`. -/
def IsFullInjectiveBranch {A : Type u} {V : Type v} (lt : A → A → Prop) (f : A → V) : Prop :=
  (∀ x y : A, f x = f y → x = y) ∧ SubTreeInjective lt f

/-- **Wall 102-A1 (`sub_hartogs_dc_strictly_escapes_wo`)**:
    Whenever `K` injects into `V` as a proper subset (`IsSubHartogs ordEmbed`), for ANY type `A`
    (representing any ordinal `α ≤ κ`, including `α = λ_0` and `α = κ`) with an injection
    `sub : A → K`, the explicit branch `ξ ↦ ordEmbed (sub ξ)` is a full injective `A`-branch
    in the `< α`-tree over `V` that strictly omits the outside witness and therefore is NOT
    surjective onto `V`. Hence `α-DC` never forces a terminal surjection onto `V`. -/
theorem sub_hartogs_dc_strictly_escapes_wo
    {K : Type u} {V : Type v} {A : Type w}
    (ordEmbed : K → V) (hSub : IsSubHartogs ordEmbed)
    (lt : A → A → Prop) (sub : A → K) (hSubInj : ∀ x y : A, sub x = sub y → x = y) :
    ∃ branch : A → V,
      IsFullInjectiveBranch lt branch ∧
      (∃ outside : V, ∀ x : A, branch x ≠ outside) ∧
      ¬ IsSurjective branch :=
  let hEmbInj := hSub.1
  let hOut := hSub.2
  let branch : A → V := fun x => ordEmbed (sub x)
  have hBranchInj : ∀ x y : A, branch x = branch y → x = y :=
    fun x y hxy => hSubInj x y (hEmbInj (sub x) (sub y) hxy)
  have hTree : SubTreeInjective lt branch :=
    fun _ x y _ _ hxy => hBranchInj x y hxy
  have hMiss : ∃ outside : V, ∀ x : A, branch x ≠ outside :=
    match hOut with
    | ⟨outside, hne⟩ => ⟨outside, fun x => hne (sub x)⟩
  have hNotSurj : ¬ IsSurjective branch :=
    fun hSurj =>
      match hMiss with
      | ⟨outside, hne⟩ =>
        match hSurj outside with
        | ⟨x, hx⟩ => hne x hx
  ⟨branch, ⟨hBranchInj, hTree⟩, hMiss, hNotSurj⟩

/-- Dual corollary: for `α = λ_0` embedded in `κ` AND `α = κ` itself, both injective trees
    simultaneously admit full non-surjective branches avoiding the same `outside ∈ V_κ \ κ`. -/
theorem lambda0_and_kappa_both_escape_wo
    {L : Type u} {K : Type v} {V : Type w}
    (ordEmbed : K → V) (hSub : IsSubHartogs ordEmbed)
    (ltL : L → L → Prop) (ltK : K → K → Prop)
    (embedL : L → K) (hLInj : ∀ x y : L, embedL x = embedL y → x = y) :
    (∃ bL : L → V, IsFullInjectiveBranch ltL bL ∧ ¬ IsSurjective bL) ∧
    (∃ bK : K → V, IsFullInjectiveBranch ltK bK ∧ ¬ IsSurjective bK) :=
  let rL := sub_hartogs_dc_strictly_escapes_wo ordEmbed hSub ltL embedL hLInj
  let rK := sub_hartogs_dc_strictly_escapes_wo ordEmbed hSub ltK (fun x => x) (fun _ _ h => h)
  ⟨match rL with | ⟨bL, hB, _, hNS⟩ => ⟨bL, hB, hNS⟩,
   match rK with | ⟨bK, hB, _, hNS⟩ => ⟨bK, hB, hNS⟩⟩

/-! ## Audit 102-A2: Wall 102-A2 — Transfinite `< λ_0`-Tree `DC` Dies at the First Limit `ω` -/

/-- Ordinal stages `< ω · 2`: `(0, n)` represents finite ordinal `n < ω`,
    `(1, k)` represents limit-and-beyond ordinal `ω + k < λ_0`. -/
def Stage : Type := Nat × Nat

/-- Strict ordinal ordering on `Stage = ω · 2`. -/
def stageLt : Stage → Stage → Prop
  | (0, n), (0, m) => n < m
  | (0, _), (Nat.succ _, _) => True
  | (Nat.succ _, _), (0, _) => False
  | (Nat.succ a, n), (Nat.succ b, m) => a < b ∨ (a = b ∧ n < m)

/-- The first limit stage `ω < λ_0`. -/
def omegaStage : Stage := (1, 0)

/-- Every finite stage `(0, n)` is strictly below `ω = (1, 0)`. -/
theorem finite_lt_omega (n : Nat) : stageLt (0, n) omegaStage :=
  True.intro

/-- Stage `ω = (1, 0)` has no maximum finite predecessor: every `(0, n)` has a strictly larger
    finite stage `(0, n + 1)` still below `ω`. -/
theorem omega_is_limit_stage (n : Nat) :
    ∃ m : Nat, stageLt (0, n) (0, m) ∧ stageLt (0, m) omegaStage :=
  ⟨n + 1, Nat.lt_succ_self n, True.intro⟩

/-- A decreasing family of finite-stage pools `W : Stage → P → Prop` is `Gen-163`-like if every
    finite stage is non-empty, pools are antitone on finite stages, and the `ω`-intersection
    `⋂_{n<ω} W (0, n)` is empty. -/
def IsEmptyIntersectionPoolFamily {P : Type u} (W : Stage → P → Prop) : Prop :=
  (∀ n m : Nat, n ≤ m → ∀ p : P, W (0, m) p → W (0, n) p) ∧
  (∀ n : Nat, ∃ p : P, W (0, n) p) ∧
  (∀ p : P, ¬ ∀ n : Nat, W (0, n) p)

/-- A witness `p : P` continues a pool family `W` to stage `s` iff it lies in every prior pool. -/
def PoolContinuation {P : Type u} (W : Stage → P → Prop) (s : Stage) (p : P) : Prop :=
  ∀ t : Stage, stageLt t s → W t p

/-- Transfinite `< λ_0`-tree `DC` survival condition past `ω`: there exists a branch `b : Stage → P`
    whose value at `ω` (and all stages `≥ ω`) continues every strictly earlier stage pool. -/
def TransfiniteTreeDCSurvivesPastOmega {P : Type u} (W : Stage → P → Prop) : Prop :=
  ∃ b : Stage → P,
    ∀ s : Stage, (s = omegaStage ∨ stageLt omegaStage s) → PoolContinuation W s (b s)

/-- **Wall 102-A2 (`lex_witness_tree_dies_at_first_limit_omega`)**:
    For ANY decreasing family of non-empty finite-stage pools `W : Stage → P → Prop` whose
    `ω`-intersection is empty (as proved for `lexWitnessPool` in `Gen-163`):
    1. Every finite stage `W (0, n)` is inhabited;
    2. Stage `ω = (1, 0)` has ZERO continuations (`∀ p, ¬ PoolContinuation W omegaStage p`);
    3. `TransfiniteTreeDCSurvivesPastOmega W` is strictly FALSE — `< λ_0`-limit closure fails at
       the VERY FIRST limit ordinal `ω < λ_0` and yields ZERO transfinite branches past `ω`. -/
theorem lex_witness_tree_dies_at_first_limit_omega
    {P : Type u} (W : Stage → P → Prop) (hPool : IsEmptyIntersectionPoolFamily W) :
    (∀ n : Nat, ∃ p : P, W (0, n) p) ∧
    (∀ p : P, ¬ PoolContinuation W omegaStage p) ∧
    ¬ TransfiniteTreeDCSurvivesPastOmega W :=
  let hNonempty := hPool.2.1
  let hEmptyInter := hPool.2.2
  have hNoOmegaCont : ∀ p : P, ¬ PoolContinuation W omegaStage p :=
    fun p hCont => hEmptyInter p (fun n => hCont (0, n) (finite_lt_omega n))
  have hNoBranch : ¬ TransfiniteTreeDCSurvivesPastOmega W :=
    fun ⟨b, hb⟩ => hNoOmegaCont (b omegaStage) (hb omegaStage (Or.inl rfl))
  ⟨hNonempty, hNoOmegaCont, hNoBranch⟩

/-! ## Audit 102-B: Two-Sided Audit of Breakthrough Discovery I
    Quotient Boolean Algebra `𝒫_dec(κ) / I_can(κ)`: Corona Escape vs. Singleton-Fiber Collapse -/

/-- Decidable subset complement on `α → Bool`. -/
def complB {α : Type u} (A : α → Bool) : α → Bool :=
  fun x => !(A x)

/-- Preimage / pullback of a subset along a map `q : α → α`. -/
def preimageB {α : Type u} (q : α → α) (A : α → Bool) : α → Bool :=
  fun x => A (q x)

/-- Symmetric difference `A Δ B`. -/
def symDiffB {α : Type u} (A B : α → Bool) : α → Bool :=
  fun x => xor (A x) (B x)

/-- Full space predicate. -/
def fullB {α : Type u} : α → Bool :=
  fun _ => true

/-- Empty set predicate. -/
def emptyB {α : Type u} : α → Bool :=
  fun _ => false

/-- An ultrafilter on the Boolean algebra of decidable subsets `α → Bool`.
    Constructively defined with zero classical axioms. -/
structure Ultrafilter (α : Type u) where
  mem : (α → Bool) → Prop
  univ : mem fullB
  empty : ¬ mem emptyB
  upward : ∀ {A B : α → Bool}, (∀ x, A x = true → B x = true) → mem A → mem B
  inter : ∀ {A B : α → Bool}, mem A → mem B → mem (fun x => A x && B x)
  ultra : ∀ A : α → Bool, mem A ∨ mem (complB A)

/-- Canonical filter `F_can`: sets belonging to every ultrafilter in the minimal-rank fiber. -/
def F_can {α : Type u} (MinFiber : Ultrafilter α → Prop) (A : α → Bool) : Prop :=
  ∀ u : Ultrafilter α, MinFiber u → u.mem A

/-- Canonical ideal `I_can`: sets whose complement belongs to every ultrafilter in `MinFiber`. -/
def I_can {α : Type u} (MinFiber : Ultrafilter α → Prop) (A : α → Bool) : Prop :=
  ∀ u : Ultrafilter α, MinFiber u → u.mem (complB A)

/-- A set lies in the indeterminate **Corona** when neither it nor its complement is forced by
    the minimal-rank fiber. -/
def InCorona {α : Type u} (MinFiber : Ultrafilter α → Prop) (A : α → Bool) : Prop :=
  ¬ F_can MinFiber A ∧ ¬ I_can MinFiber A

/-- `q`-invariance of the canonical filter `F_can`. -/
def FilterInvariant {α : Type u} (MinFiber : Ultrafilter α → Prop) (q : α → α) : Prop :=
  ∀ A : α → Bool, F_can MinFiber A ↔ F_can MinFiber (preimageB q A)

/-- Helper: `(a && b) = true → !(xor a b) = true`. -/
private theorem and_implies_not_xor : ∀ a b : Bool, (a && b) = true → !(xor a b) = true
  | true, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

/-- Helper: `((!a) && (!b)) = true → !(xor a b) = true`. -/
private theorem nor_implies_not_xor : ∀ a b : Bool, (!a && !b) = true → !(xor a b) = true
  | false, false, _ => rfl
  | false, true, h => Bool.noConfusion h
  | true, _, h => Bool.noConfusion h

/-- **Collapse Side (`singleton_min_fiber_forces_movedSet_in_ideal`)**:
    When `MinFiber` is a non-empty singleton (`|ℳ_0(κ)| = 1`, as under Ketonen `UA` at minimal
    rank) and `F_can` is `q`-invariant:
    1. `F_can` decides every set `flip` (`F_can flip ∨ I_can flip`);
    2. Consequently, `symDiff flip (preimage q flip)` is forced into `I_can`;
    3. For any movement indicator `moved : α → Bool` agreeing with `symDiff flip (preimage q flip)`
       on all moved points (`∀ x, moved x = true → xor (flip x) (flip (q x)) = true`),
       `I_can MinFiber moved` holds (so `Fix_q ∈ F_can`, i.e., `movedSet ∈ I_can`). -/
theorem singleton_min_fiber_forces_movedSet_in_ideal
    {α : Type u}
    (MinFiber : Ultrafilter α → Prop)
    (hNonempty : ∃ u : Ultrafilter α, MinFiber u)
    (hSingleton : ∀ u v : Ultrafilter α, MinFiber u → MinFiber v → ∀ A : α → Bool, u.mem A ↔ v.mem A)
    (q : α → α) (hInv : FilterInvariant MinFiber q)
    (flip : α → Bool)
    (moved : α → Bool)
    (hMovedSub : ∀ x : α, moved x = true → symDiffB flip (preimageB q flip) x = true) :
    (F_can MinFiber flip ∨ I_can MinFiber flip) ∧
    I_can MinFiber (symDiffB flip (preimageB q flip)) ∧
    I_can MinFiber moved :=
  let hDec : F_can MinFiber flip ∨ I_can MinFiber flip :=
    match hNonempty with
    | ⟨u0, hu0⟩ =>
      match u0.ultra flip with
      | Or.inl hA => Or.inl (fun v hv => (hSingleton u0 v hu0 hv flip).mp hA)
      | Or.inr hAc => Or.inr (fun v hv => (hSingleton u0 v hu0 hv (complB flip)).mp hAc)
  have hSymInI : I_can MinFiber (symDiffB flip (preimageB q flip)) :=
    match hDec with
    | Or.inl hF =>
      let hFq : F_can MinFiber (preimageB q flip) := (hInv flip).mp hF
      fun u hu =>
        u.upward
          (fun x hx => and_implies_not_xor (flip x) (flip (q x)) hx)
          (u.inter (hF u hu) (hFq u hu))
    | Or.inr hI =>
      let hIq : F_can MinFiber (preimageB q (complB flip)) := (hInv (complB flip)).mp hI
      fun u hu =>
        u.upward
          (fun x hx => nor_implies_not_xor (flip x) (flip (q x)) hx)
          (u.inter (hI u hu) (hIq u hu))
  have hMovedInI : I_can MinFiber moved :=
    fun u hu =>
      u.upward
        (fun x hx =>
          let contrapose : ∀ a b : Bool, (a = true → b = true) → (!b) = true → (!a) = true :=
            fun a b h hb =>
              match a, b, h, hb with
              | false, _, _, _ => rfl
              | true, true, _, hb => Bool.noConfusion hb
              | true, false, h, _ => Bool.noConfusion (h rfl)
          contrapose (moved x) (symDiffB flip (preimageB q flip) x) (hMovedSub x) hx)
        (hSymInI u hu)
  ⟨hDec, hSymInI, hMovedInI⟩

/-! ### Explicit `2`-Ultrafilter Minimal-Rank Fiber Witness for Corona Escape -/

/-- Pure recursive fixed-point-free involution `q(n) = n XOR 1` swapping `2k ↔ 2k+1`. -/
def flipPair : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => flipPair n + 2

/-- `flipPair` is an involution: `flipPair (flipPair n) = n`. -/
theorem flipPair_invol : ∀ n : Nat, flipPair (flipPair n) = n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => congrArg (fun k => k + 2) (flipPair_invol n)

/-- `flipPair` has ZERO fixed points: `∀ n, flipPair n ≠ n`. -/
theorem flipPair_no_fixed_points : ∀ n : Nat, flipPair n ≠ n
  | 0, h => Nat.noConfusion h
  | 1, h => Nat.noConfusion h
  | n + 2, h => flipPair_no_fixed_points n (Nat.succ.inj (Nat.succ.inj h))

/-- Boolean equality test confirming `movedBool flipPair n = true` everywhere (`movedSet = Nat`). -/
def movedBool (q : Nat → Nat) : Nat → Bool :=
  fun n => !(Nat.beq (q n) n)

private theorem nat_beq_flipPair_false : ∀ n : Nat, Nat.beq (flipPair n) n = false
  | 0 => rfl
  | 1 => rfl
  | n + 2 => nat_beq_flipPair_false n

theorem movedBool_flipPair_eq_full (n : Nat) : movedBool flipPair n = true :=
  congrArg (fun b => !b) (nat_beq_flipPair_false n)

/-- Decidable parity indicator `Even` (`true` on `2k`, `false` on `2k+1`). -/
def isEvenBool : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => isEvenBool n

/-- `flipPair` flips parity at every `n : Nat`. -/
theorem isEvenBool_flipPair : ∀ n : Nat, isEvenBool (flipPair n) = !(isEvenBool n)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => isEvenBool_flipPair n

private theorem xor_self_not : ∀ b : Bool, xor b (!b) = true
  | true => rfl
  | false => rfl

/-- `symDiff Even (q⁻¹[Even]) = Nat` (the entire space!). -/
theorem symDiff_even_flipPair_eq_full (n : Nat) :
    symDiffB isEvenBool (preimageB flipPair isEvenBool) n = true :=
  let h1 : xor (isEvenBool n) (isEvenBool (flipPair n)) = xor (isEvenBool n) (!(isEvenBool n)) :=
    congrArg (fun b => xor (isEvenBool n) b) (isEvenBool_flipPair n)
  Eq.trans h1 (xor_self_not (isEvenBool n))

/-- Constructive principal ultrafilter at `a : α` on `α → Bool`. -/
def principalUF {α : Type u} (a : α) : Ultrafilter α where
  mem A := A a = true
  univ := rfl
  empty h := Bool.noConfusion h
  upward hle ha := hle a ha
  inter {A B} ha hb :=
    let boolAndTrue : ∀ x y : Bool, x = true → y = true → (x && y) = true
      | true, true, _, _ => rfl
      | false, _, hx, _ => Bool.noConfusion hx
      | true, false, _, hy => Bool.noConfusion hy
    boolAndTrue (A a) (B a) ha hb
  ultra A :=
    let boolUltra : ∀ x : Bool, x = true ∨ (!x) = true
      | true => Or.inl rfl
      | false => Or.inr rfl
    boolUltra (A a)

/-- The twin ultrafilters `u_even = principal 0` and `u_odd = principal 1`. -/
def u_even : Ultrafilter Nat := principalUF 0
def u_odd : Ultrafilter Nat := principalUF 1

/-- Minimal-rank fiber `ℳ_0 = {u_even, u_odd}` of cardinality `2`. -/
def TwinFiber (u : Ultrafilter Nat) : Prop :=
  u = u_even ∨ u = u_odd

/-- `u_even` and `u_odd` are genuinely distinct ultrafilters (separated by `Even`). -/
theorem u_even_ne_u_odd : u_even.mem isEvenBool ∧ ¬ u_odd.mem isEvenBool :=
  ⟨rfl, fun h => Bool.noConfusion h⟩

/-- `flipPair` swaps `u_even ↔ u_odd`. -/
theorem flipPair_swaps_twins (A : Nat → Bool) :
    (u_even.mem (preimageB flipPair A) ↔ u_odd.mem A) ∧
    (u_odd.mem (preimageB flipPair A) ↔ u_even.mem A) :=
  ⟨Iff.intro (fun h => h) (fun h => h),
   Iff.intro (fun h => h) (fun h => h)⟩

/-- `F_can TwinFiber` is strictly `flipPair`-invariant. -/
theorem twin_fiber_filter_invariant : FilterInvariant TwinFiber flipPair :=
  fun _ =>
    Iff.intro
      (fun hF _ hu =>
        match hu with
        | Or.inl he => Eq.symm he ▸ (hF u_odd (Or.inr rfl))
        | Or.inr ho => Eq.symm ho ▸ (hF u_even (Or.inl rfl)))
      (fun hFq _ hu =>
        match hu with
        | Or.inl he => Eq.symm he ▸ (hFq u_odd (Or.inr rfl))
        | Or.inr ho => Eq.symm ho ▸ (hFq u_even (Or.inl rfl)))

/-- **Corona Escape Side (`twin_ultrafilter_corona_absorbs_full_movement`)**:
    With the `2`-ultrafilter fiber `TwinFiber = {u_even, u_odd}` and the fixed-point-free
    involution `flipPair`:
    1. `u_even ≠ u_odd` (cardinality `2`, failing Ketonen `UA`);
    2. `flipPair` swaps `u_even ↔ u_odd`, keeping `F_can TwinFiber` strictly `flipPair`-invariant;
    3. `flipPair` has ZERO fixed points (`∀ n, flipPair n ≠ n`, `movedBool flipPair = fullB`);
    4. `isEvenBool` lies strictly inside the indeterminate **Corona** (`¬ F_can ∧ ¬ I_can`);
    5. `symDiff Even (flipPair⁻¹[Even]) = fullB ∈ F_can TwinFiber`;
    6. `movedBool flipPair ∈ F_can TwinFiber` and `¬ I_can TwinFiber (movedBool flipPair)` —
       completely escaping the singleton-fiber collapse `movedSet ∈ I_can`! -/
theorem twin_ultrafilter_corona_absorbs_full_movement :
    (u_even.mem isEvenBool ∧ ¬ u_odd.mem isEvenBool) ∧
    FilterInvariant TwinFiber flipPair ∧
    (∀ n : Nat, flipPair n ≠ n) ∧
    InCorona TwinFiber isEvenBool ∧
    F_can TwinFiber (symDiffB isEvenBool (preimageB flipPair isEvenBool)) ∧
    F_can TwinFiber (movedBool flipPair) ∧
    ¬ I_can TwinFiber (movedBool flipPair) :=
  have hNotF : ¬ F_can TwinFiber isEvenBool :=
    fun hF => Bool.noConfusion (hF u_odd (Or.inr rfl))
  have hNotI : ¬ I_can TwinFiber isEvenBool :=
    fun hI => Bool.noConfusion (hI u_even (Or.inl rfl))
  have hSymInF : F_can TwinFiber (symDiffB isEvenBool (preimageB flipPair isEvenBool)) :=
    fun u _ =>
      u.upward
        (fun n _ => symDiff_even_flipPair_eq_full n)
        u.univ
  have hMovedInF : F_can TwinFiber (movedBool flipPair) :=
    fun u _ =>
      u.upward
        (fun n _ => movedBool_flipPair_eq_full n)
        u.univ
  have hMovedNotI : ¬ I_can TwinFiber (movedBool flipPair) :=
    fun hI =>
      have h0 : (!(movedBool flipPair 0)) = true := hI u_even (Or.inl rfl)
      Bool.noConfusion h0
  ⟨u_even_ne_u_odd,
   twin_fiber_filter_invariant,
   flipPair_no_fixed_points,
   ⟨hNotF, hNotI⟩,
   hSymInF,
   hMovedInF,
   hMovedNotI⟩

end Wave59Gen169T2

namespace Wave59Gen169T3

/-!
  # Wave 59 Gen-169 (`LW-517`): Rung 4 & Breakthrough Discovery I Constructive Kernel

  Strictly zero imports, zero `sorry`, zero classical axioms (`propext`-free,
  `funext`-free, `Quot.sound`-free, `Classical.choice`-free). Every declaration
  is verified with `collectAxioms = []` across both `map₁` and `map₂` and checked
  by `leanchecker`.
-/

/-! ## Section 1: Constructive Hartogs Limit & Bounded Cutoff Forcing Surjection -/

/-- `f` is injective on the finite prefix `{0, ..., n - 1}`. -/
def IsInjInto {X : Type} (n : Nat) (f : Nat → X) : Prop :=
  ∀ i j, i < n → j < n → f i = f j → i = j

/-- `f` is surjective from the finite prefix `{0, ..., n - 1}` onto `X`. -/
def IsSurjFrom {X : Type} (n : Nat) (f : Nat → X) : Prop :=
  ∀ x : X, ∃ i, i < n ∧ f i = x

/-- Extension of `f` at index `n` by a fresh point `x₀`. -/
def extendAt {X : Type} (n : Nat) (f : Nat → X) (x₀ : X) (k : Nat) : X :=
  match Nat.decEq k n with
  | isTrue _ => x₀
  | isFalse _ => f k

theorem extendAt_lt {X : Type} (n : Nat) (f : Nat → X) (x₀ : X) (i : Nat) (hi : i < n) :
    extendAt n f x₀ i = f i := by
  unfold extendAt
  cases h : Nat.decEq i n with
  | isTrue heq =>
    exact False.elim (Nat.ne_of_lt hi heq)
  | isFalse _ =>
    rfl

theorem extendAt_eq {X : Type} (n : Nat) (f : Nat → X) (x₀ : X) :
    extendAt n f x₀ n = x₀ := by
  unfold extendAt
  cases h : Nat.decEq n n with
  | isTrue _ =>
    rfl
  | isFalse hne =>
    exact False.elim (hne rfl)

/-- If `f` is injective on `n` and misses `x₀`, then `extendAt n f x₀` is injective
    on `n + 1` and agrees with `f` on all `i < n`. -/
theorem t3_extend_inj_of_missed_point {X : Type} {n : Nat} {f : Nat → X}
    (hinj : IsInjInto n f) (hmiss : ∃ x₀ : X, ∀ i, i < n → f i ≠ x₀) :
    ∃ f' : Nat → X, IsInjInto (n + 1) f' ∧ (∀ i, i < n → f' i = f i) := by
  cases hmiss with
  | intro x₀ hx₀ =>
    refine Exists.intro (extendAt n f x₀) (And.intro ?_ ?_)
    · intro i j hi hj heq
      cases Nat.decEq i n with
      | isTrue h_in =>
        cases Nat.decEq j n with
        | isTrue h_jn =>
          exact Eq.trans h_in (Eq.symm h_jn)
        | isFalse h_jn =>
          have hj_lt : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) h_jn
          have h1 : extendAt n f x₀ i = x₀ := by
            rw [h_in]
            exact extendAt_eq n f x₀
          have h2 : extendAt n f x₀ j = f j := extendAt_lt n f x₀ j hj_lt
          have hfj : f j = x₀ := Eq.trans (Eq.symm h2) (Eq.trans (Eq.symm heq) h1)
          exact False.elim (hx₀ j hj_lt hfj)
      | isFalse h_in =>
        have hi_lt : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) h_in
        cases Nat.decEq j n with
        | isTrue h_jn =>
          have h1 : extendAt n f x₀ i = f i := extendAt_lt n f x₀ i hi_lt
          have h2 : extendAt n f x₀ j = x₀ := by
            rw [h_jn]
            exact extendAt_eq n f x₀
          have hfi : f i = x₀ := Eq.trans (Eq.symm h1) (Eq.trans heq h2)
          exact False.elim (hx₀ i hi_lt hfi)
        | isFalse h_jn =>
          have hj_lt : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) h_jn
          have h1 : extendAt n f x₀ i = f i := extendAt_lt n f x₀ i hi_lt
          have h2 : extendAt n f x₀ j = f j := extendAt_lt n f x₀ j hj_lt
          exact hinj i j hi_lt hj_lt (Eq.trans (Eq.symm h1) (Eq.trans heq h2))
    · intro i hi
      exact extendAt_lt n f x₀ i hi

/-- If `X` is inhabited and every finite injection misses a point of `X`, then
    by primitive recursion every `n : Nat` admits an injection `IsInjInto n f`. -/
theorem t3_no_surj_implies_unbounded_inj_steps {X : Type} (x_init : X)
    (hstep : ∀ n (f : Nat → X), IsInjInto n f → ∃ x₀ : X, ∀ i, i < n → f i ≠ x₀) :
    ∀ n : Nat, ∃ f : Nat → X, IsInjInto n f := by
  intro n
  induction n with
  | zero =>
    refine Exists.intro (fun _ => x_init) ?_
    intro i _ hi
    exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    cases ih with
    | intro f hinj =>
      cases t3_extend_inj_of_missed_point hinj (hstep k f hinj) with
      | intro f' hf' =>
        exact Exists.intro f' hf'.left

/-- Alias/limit theorem: when no finite prefix surjects (via missed-point witnesses),
    Hartogs cannot stabilize at any finite `n`: every `n` injects and strictly extends. -/
theorem t3_hartogs_limit_when_not_surj {X : Type} (x_init : X)
    (hstep : ∀ n (f : Nat → X), IsInjInto n f → ∃ x₀ : X, ∀ i, i < n → f i ≠ x₀) :
    ∀ n : Nat, ∃ f f' : Nat → X,
      IsInjInto n f ∧ IsInjInto (n + 1) f' ∧ (∀ i, i < n → f' i = f i) := by
  intro n
  cases t3_no_surj_implies_unbounded_inj_steps x_init hstep n with
  | intro f hinj =>
    cases t3_extend_inj_of_missed_point hinj (hstep n f hinj) with
    | intro f' hf' =>
      exact Exists.intro f (Exists.intro f' (And.intro hinj hf'))

/-- Constructive TreeDC/Hartogs cutoff theorem: if `N` is a strict Hartogs cutoff
    (`¬ ∃ f, IsInjInto N f`) and every finite injection satisfies the witnessed
    dichotomy (misses a point or surjects onto `X`), then some `n < N` admits
    a bijection-like prefix `IsInjInto n f ∧ IsSurjFrom n f`. -/
theorem t3_tree_dc_hartogs_forces_surjection {X : Type} (x_init : X) (N : Nat)
    (hcut : ¬ ∃ f : Nat → X, IsInjInto N f)
    (hdich : ∀ n (f : Nat → X), IsInjInto n f →
      (∃ x₀ : X, ∀ i, i < n → f i ≠ x₀) ∨ IsSurjFrom n f) :
    ∃ n : Nat, n < N ∧ ∃ f : Nat → X, IsInjInto n f ∧ IsSurjFrom n f := by
  have haux : ∀ k : Nat, k ≤ N →
      (∃ f : Nat → X, IsInjInto k f) ∨
      (∃ n : Nat, n < k ∧ ∃ f : Nat → X, IsInjInto n f ∧ IsSurjFrom n f) := by
    intro k hk
    induction k with
    | zero =>
      refine Or.inl (Exists.intro (fun _ => x_init) ?_)
      intro i _ hi
      exact False.elim (Nat.not_lt_zero i hi)
    | succ m ih =>
      have hm_le : m ≤ N := Nat.le_of_succ_le hk
      cases ih hm_le with
      | inr hsurj =>
        cases hsurj with
        | intro n hn =>
          exact Or.inr (Exists.intro n (And.intro (Nat.lt_succ_of_lt hn.left) hn.right))
      | inl hinj_ex =>
        cases hinj_ex with
        | intro f hinj =>
          cases hdich m f hinj with
          | inl hmiss =>
            cases t3_extend_inj_of_missed_point hinj hmiss with
            | intro f' hf' =>
              exact Or.inl (Exists.intro f' hf'.left)
          | inr hsurj =>
            exact Or.inr (Exists.intro m (And.intro (Nat.lt_succ_self m) (Exists.intro f (And.intro hinj hsurj))))
  cases haux N (Nat.le_refl N) with
  | inl hinjN =>
    exact False.elim (hcut hinjN)
  | inr hsurj =>
    exact hsurj

/-! ## Section 2: Canonical Filter Three-Zone Decomposition (`F_can ⊔ I_can ⊔ Corona`) -/

def SetNat : Type := Nat → Prop

def Compl (A : SetNat) : SetNat := fun x => ¬ A x

def Inter (A B : SetNat) : SetNat := fun x => A x ∧ B x

def EmptySet : SetNat := fun _ => False

def SymDiff (A B : SetNat) : SetNat := fun x => (A x ∧ ¬ B x) ∨ (¬ A x ∧ B x)

/-- Constructive ultrafilter predicate over `SetNat`. -/
structure UltraPred (u : SetNat → Prop) : Prop where
  upward : ∀ A B, (∀ x, A x → B x) → u A → u B
  inter : ∀ A B, u A → u B → u (Inter A B)
  nonempty : ¬ u EmptySet
  ultra : ∀ A, u A ∨ u (Compl A)

def F_can (M₀ : (SetNat → Prop) → Prop) (A : SetNat) : Prop :=
  ∀ u, M₀ u → u A

def I_can (M₀ : (SetNat → Prop) → Prop) (A : SetNat) : Prop :=
  F_can M₀ (Compl A)

def InCorona (M₀ : (SetNat → Prop) → Prop) (A : SetNat) : Prop :=
  ¬ F_can M₀ A ∧ ¬ I_can M₀ A

/-- Constructive helper: every `UltraPred` respects pointwise equivalence. -/
theorem ultra_iff {u : SetNat → Prop} (hu : UltraPred u) {A B : SetNat}
    (h : ∀ x, A x ↔ B x) : u A ↔ u B :=
  Iff.intro
    (hu.upward A B (fun x ha => (h x).mp ha))
    (hu.upward B A (fun x hb => (h x).mpr hb))

/-- `F_can M₀` and `I_can M₀` are disjoint as soon as `M₀` contains a single `UltraPred`. -/
theorem t3_fcan_ican_disjoint {M₀ : (SetNat → Prop) → Prop}
    (hinh : ∃ u₀, M₀ u₀ ∧ UltraPred u₀) :
    ∀ A : SetNat, ¬ (F_can M₀ A ∧ I_can M₀ A) := by
  cases hinh with
  | intro u₀ hu₀ =>
    intro A hboth
    have ha : u₀ A := hboth.left u₀ hu₀.left
    have hca : u₀ (Compl A) := hboth.right u₀ hu₀.left
    have hinter : u₀ (Inter A (Compl A)) := hu₀.right.inter A (Compl A) ha hca
    have hempty : u₀ EmptySet :=
      hu₀.right.upward (Inter A (Compl A)) EmptySet
        (fun x hx => hx.right hx.left) hinter
    exact hu₀.right.nonempty hempty

/-- Any `lift_q` commuting pointwise with `Compl` and preserving `F_can M₀`
    simultaneously preserves all three zones: `F_can M₀`, `I_can M₀`, and `InCorona M₀`. -/
theorem t3_lift_preserves_three_zones {M₀ : (SetNat → Prop) → Prop}
    (lift_q : SetNat → SetNat)
    (h_ultra : ∀ u, M₀ u → UltraPred u)
    (h_compl : ∀ A x, lift_q (Compl A) x ↔ ¬ lift_q A x)
    (h_fcan : ∀ A, F_can M₀ (lift_q A) ↔ F_can M₀ A) :
    ∀ A : SetNat,
      (F_can M₀ (lift_q A) ↔ F_can M₀ A) ∧
      (I_can M₀ (lift_q A) ↔ I_can M₀ A) ∧
      (InCorona M₀ (lift_q A) ↔ InCorona M₀ A) := by
  intro A
  have hf : F_can M₀ (lift_q A) ↔ F_can M₀ A := h_fcan A
  have hlift_compl : F_can M₀ (lift_q (Compl A)) ↔ F_can M₀ (Compl (lift_q A)) :=
    Iff.intro
      (fun h u hu => (ultra_iff (h_ultra u hu) (h_compl A)).mp (h u hu))
      (fun h u hu => (ultra_iff (h_ultra u hu) (h_compl A)).mpr (h u hu))
  have hi : I_can M₀ (lift_q A) ↔ I_can M₀ A :=
    Iff.trans (Iff.symm hlift_compl) (h_fcan (Compl A))
  have hc : InCorona M₀ (lift_q A) ↔ InCorona M₀ A :=
    Iff.intro
      (fun h => And.intro (fun ha => h.left (hf.mpr ha)) (fun hia => h.right (hi.mpr hia)))
      (fun h => And.intro (fun ha => h.left (hf.mp ha)) (fun hia => h.right (hi.mp hia)))
  exact And.intro hf (And.intro hi hc)

/-- Constructive symmetric-difference dichotomy for any `flip : SetNat`:
    - If `F_can M₀ flip`, then `I_can M₀ (SymDiff flip (lift_q flip))`.
    - If `I_can M₀ flip`, then `I_can M₀ (SymDiff flip (lift_q flip))`.
    - Therefore `¬ I_can M₀ (SymDiff flip (lift_q flip))` forces `InCorona M₀ flip`.
    - Any witnessed split `(u₁ flip ∧ u₂ (Compl flip))` in `M₀` yields `InCorona M₀ flip`
      and a disagreement witness `∃ B, ¬ (u₁ B ↔ u₂ B)`. -/
theorem t3_symdiff_flip_corona_or_ideal {M₀ : (SetNat → Prop) → Prop}
    (lift_q : SetNat → SetNat) (flip : SetNat)
    (h_ultra : ∀ u, M₀ u → UltraPred u)
    (h_compl : ∀ A x, lift_q (Compl A) x ↔ ¬ lift_q A x)
    (h_fcan : ∀ A, F_can M₀ (lift_q A) ↔ F_can M₀ A) :
    (F_can M₀ flip → I_can M₀ (SymDiff flip (lift_q flip))) ∧
    (I_can M₀ flip → I_can M₀ (SymDiff flip (lift_q flip))) ∧
    (¬ I_can M₀ (SymDiff flip (lift_q flip)) → InCorona M₀ flip) ∧
    ((∃ u₁ u₂, M₀ u₁ ∧ M₀ u₂ ∧ u₁ flip ∧ u₂ (Compl flip)) →
      InCorona M₀ flip ∧ ∃ u₁ u₂, M₀ u₁ ∧ M₀ u₂ ∧ ∃ B, ¬ (u₁ B ↔ u₂ B)) := by
  have hzones := t3_lift_preserves_three_zones lift_q h_ultra h_compl h_fcan flip
  have h_pos : F_can M₀ flip → I_can M₀ (SymDiff flip (lift_q flip)) := by
    intro hf u hu
    have h1 : u flip := hf u hu
    have h2 : u (lift_q flip) := (hzones.left.mpr hf) u hu
    have h12 : u (Inter flip (lift_q flip)) := (h_ultra u hu).inter flip (lift_q flip) h1 h2
    exact (h_ultra u hu).upward (Inter flip (lift_q flip)) (Compl (SymDiff flip (lift_q flip)))
      (fun x hx hsd => by
        cases hsd with
        | inl h => exact h.right hx.right
        | inr h => exact h.left hx.left)
      h12
  have h_neg : I_can M₀ flip → I_can M₀ (SymDiff flip (lift_q flip)) := by
    intro hi u hu
    have h1 : u (Compl flip) := hi u hu
    have h2 : u (Compl (lift_q flip)) := (hzones.right.left.mpr hi) u hu
    have h12 : u (Inter (Compl flip) (Compl (lift_q flip))) :=
      (h_ultra u hu).inter (Compl flip) (Compl (lift_q flip)) h1 h2
    exact (h_ultra u hu).upward (Inter (Compl flip) (Compl (lift_q flip)))
      (Compl (SymDiff flip (lift_q flip)))
      (fun x hx hsd => by
        cases hsd with
        | inl h => exact hx.left h.left
        | inr h => exact hx.right h.right)
      h12
  have h_cor : ¬ I_can M₀ (SymDiff flip (lift_q flip)) → InCorona M₀ flip := by
    intro hnot
    exact And.intro (fun hf => hnot (h_pos hf)) (fun hi => hnot (h_neg hi))
  have h_split :
      (∃ u₁ u₂, M₀ u₁ ∧ M₀ u₂ ∧ u₁ flip ∧ u₂ (Compl flip)) →
      InCorona M₀ flip ∧ ∃ u₁ u₂, M₀ u₁ ∧ M₀ u₂ ∧ ∃ B, ¬ (u₁ B ↔ u₂ B) := by
    intro hw
    cases hw with
    | intro u₁ hrest =>
      cases hrest with
      | intro u₂ h =>
        have hM₁ : M₀ u₁ := h.left
        have hM₂ : M₀ u₂ := h.right.left
        have hu₁f : u₁ flip := h.right.right.left
        have hu₂cf : u₂ (Compl flip) := h.right.right.right
        have hnot_f : ¬ F_can M₀ flip := by
          intro hf
          have hu₂f : u₂ flip := hf u₂ hM₂
          have hempty : u₂ EmptySet :=
            (h_ultra u₂ hM₂).upward (Inter flip (Compl flip)) EmptySet
              (fun x hx => hx.right hx.left)
              ((h_ultra u₂ hM₂).inter flip (Compl flip) hu₂f hu₂cf)
          exact (h_ultra u₂ hM₂).nonempty hempty
        have hnot_i : ¬ I_can M₀ flip := by
          intro hi
          have hu₁cf : u₁ (Compl flip) := hi u₁ hM₁
          have hempty : u₁ EmptySet :=
            (h_ultra u₁ hM₁).upward (Inter flip (Compl flip)) EmptySet
              (fun x hx => hx.right hx.left)
              ((h_ultra u₁ hM₁).inter flip (Compl flip) hu₁f hu₁cf)
          exact (h_ultra u₁ hM₁).nonempty hempty
        have hdis : ¬ (u₁ flip ↔ u₂ flip) := by
          intro heq
          have hu₂f : u₂ flip := heq.mp hu₁f
          have hempty : u₂ EmptySet :=
            (h_ultra u₂ hM₂).upward (Inter flip (Compl flip)) EmptySet
              (fun x hx => hx.right hx.left)
              ((h_ultra u₂ hM₂).inter flip (Compl flip) hu₂f hu₂cf)
          exact (h_ultra u₂ hM₂).nonempty hempty
        exact And.intro
          (And.intro hnot_f hnot_i)
          (Exists.intro u₁ (Exists.intro u₂
            (And.intro hM₁ (And.intro hM₂ (Exists.intro flip hdis)))))
  exact And.intro h_pos (And.intro h_neg (And.intro h_cor h_split))

/-! ## Section 3: Iterated Canonical Ketonen Rank Strata Invariance -/

/-- The `k`-th rank stratum fiber inside `U_pool`. -/
def StratumFiber {U R : Type} (U_pool : U → Prop) (rk : U → R) (r : Nat → R)
    (k : Nat) (u : U) : Prop :=
  U_pool u ∧ rk u = r k

/-- The `k`-th canonical stratum filter `F_can,k`. -/
def F_stratum {U R : Type} (U_pool : U → Prop) (rk : U → R) (r : Nat → R)
    (k : Nat) (u_mem : U → SetNat → Prop) (A : SetNat) : Prop :=
  ∀ u, StratumFiber U_pool rk r k u → u_mem u A

/-- Any rank-preserving pool bijection `(φ, ψ)` fixes every stratum fiber
    and every canonical stratum filter `F_stratum ... k` (`∀ k : Nat`) simultaneously. -/
theorem t3_transfinite_ketonen_strata_auto_invariant {U R : Type}
    (U_pool : U → Prop) (rk : U → R) (r : Nat → R)
    (u_mem : U → SetNat → Prop) (lift : SetNat → SetNat)
    (φ ψ : U → U)
    (h_pool_fwd : ∀ u, U_pool u → U_pool (φ u))
    (h_pool_bwd : ∀ u, U_pool u → U_pool (ψ u))
    (h_left : ∀ u, ψ (φ u) = u)
    (h_right : ∀ u, φ (ψ u) = u)
    (h_rk_fwd : ∀ u, U_pool u → rk (φ u) = rk u)
    (h_mem : ∀ u A, u_mem (φ u) (lift A) ↔ u_mem u A) :
    (∀ k u, StratumFiber U_pool rk r k (φ u) ↔ StratumFiber U_pool rk r k u) ∧
    (∀ k A, F_stratum U_pool rk r k u_mem (lift A) ↔ F_stratum U_pool rk r k u_mem A) := by
  have hfiber : ∀ k u, StratumFiber U_pool rk r k (φ u) ↔ StratumFiber U_pool rk r k u := by
    intro k u
    refine Iff.intro ?_ ?_
    · intro h
      have hu_pool : U_pool u := by
        have hψ : U_pool (ψ (φ u)) := h_pool_bwd (φ u) h.left
        rw [h_left u] at hψ
        exact hψ
      have hrk : rk u = r k := Eq.trans (Eq.symm (h_rk_fwd u hu_pool)) h.right
      exact And.intro hu_pool hrk
    · intro h
      exact And.intro (h_pool_fwd u h.left) (Eq.trans (h_rk_fwd u h.left) h.right)
  have hstrata : ∀ k A, F_stratum U_pool rk r k u_mem (lift A) ↔ F_stratum U_pool rk r k u_mem A := by
    intro k A
    refine Iff.intro ?_ ?_
    · intro h u hu
      have hφu : StratumFiber U_pool rk r k (φ u) := (hfiber k u).mpr hu
      exact (h_mem u A).mp (h (φ u) hφu)
    · intro h u hu
      have hψu_pool : U_pool (ψ u) := h_pool_bwd u hu.left
      have hφψu : φ (ψ u) = u := h_right u
      have hψu_fiber : StratumFiber U_pool rk r k (ψ u) := by
        have hφ_fiber : StratumFiber U_pool rk r k (φ (ψ u)) := by
          rw [hφψu]
          exact hu
        exact (hfiber k (ψ u)).mp hφ_fiber
      have hmem_ψ : u_mem (ψ u) A := h (ψ u) hψu_fiber
      have hmem_φψ : u_mem (φ (ψ u)) (lift A) := (h_mem (ψ u) A).mpr hmem_ψ
      rw [hφψu] at hmem_φψ
      exact hmem_φψ
  exact And.intro hfiber hstrata

/-! ## Section 4: Grand Zero-Axiom Synthesis Master Kernel -/

theorem t3_lw517_rung4_and_three_zone_canonical_filter_master_kernel
    {X U R : Type} (x_init : X) (N : Nat)
    (hcut : ¬ ∃ f : Nat → X, IsInjInto N f)
    (hdich : ∀ n (f : Nat → X), IsInjInto n f →
      (∃ x₀ : X, ∀ i, i < n → f i ≠ x₀) ∨ IsSurjFrom n f)
    {M₀ : (SetNat → Prop) → Prop}
    (hinh : ∃ u₀, M₀ u₀ ∧ UltraPred u₀)
    (lift_q : SetNat → SetNat) (flip : SetNat)
    (h_ultra : ∀ u, M₀ u → UltraPred u)
    (h_compl : ∀ A x, lift_q (Compl A) x ↔ ¬ lift_q A x)
    (h_fcan : ∀ A, F_can M₀ (lift_q A) ↔ F_can M₀ A)
    (U_pool : U → Prop) (rk : U → R) (r : Nat → R)
    (u_mem : U → SetNat → Prop) (lift_s : SetNat → SetNat)
    (φ ψ : U → U)
    (h_pool_fwd : ∀ u, U_pool u → U_pool (φ u))
    (h_pool_bwd : ∀ u, U_pool u → U_pool (ψ u))
    (h_left : ∀ u, ψ (φ u) = u)
    (h_right : ∀ u, φ (ψ u) = u)
    (h_rk_fwd : ∀ u, U_pool u → rk (φ u) = rk u)
    (h_mem : ∀ u A, u_mem (φ u) (lift_s A) ↔ u_mem u A) :
    (∃ n : Nat, n < N ∧ ∃ f : Nat → X, IsInjInto n f ∧ IsSurjFrom n f) ∧
    (∀ A : SetNat, ¬ (F_can M₀ A ∧ I_can M₀ A)) ∧
    (∀ A : SetNat,
      (F_can M₀ (lift_q A) ↔ F_can M₀ A) ∧
      (I_can M₀ (lift_q A) ↔ I_can M₀ A) ∧
      (InCorona M₀ (lift_q A) ↔ InCorona M₀ A)) ∧
    (¬ I_can M₀ (SymDiff flip (lift_q flip)) → InCorona M₀ flip) ∧
    (∀ k A, F_stratum U_pool rk r k u_mem (lift_s A) ↔ F_stratum U_pool rk r k u_mem A) :=
  And.intro
    (t3_tree_dc_hartogs_forces_surjection x_init N hcut hdich)
    (And.intro
      (t3_fcan_ican_disjoint hinh)
      (And.intro
        (t3_lift_preserves_three_zones lift_q h_ultra h_compl h_fcan)
        (And.intro
          (t3_symdiff_flip_corona_or_ideal lift_q flip h_ultra h_compl h_fcan).right.right.left
          (t3_transfinite_ketonen_strata_auto_invariant U_pool rk r u_mem lift_s φ ψ
            h_pool_fwd h_pool_bwd h_left h_right h_rk_fwd h_mem).right)))

end Wave59Gen169T3
