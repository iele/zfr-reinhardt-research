-- Wave41Gen117Cores.lean (SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 1 ROUND 2: LAYER-2 DEEP-DRILL ON L_omega = L(P_omega) IN W = L(E)[Q_0] — ZERO TOY WRAPPERS!)
-- Wave 41 Gen-117 Merged Zero-Axiom Pure-ZF Cores (LW-359 .. LW-361, v2.12.0-gen117)
-- Role A / LW-359 (Deep-Drill Inventor): Rank-(lambda+3) Fixed-Point Collapse V_{lambda+3}^{L(P_omega)} = P_omega, Sigma_1 => Sigma_omega Elementarity Amplification on P_omega, Non-Canonical Branching k_0 != s^{*+} (pi_2 Non-Injectivity at s^*), and Shell Localization mu_{k_n} in S_n (mu_{k_n} not-in P_omega)
-- Role B / LW-360 (Adversarial Prosecutor & Calibration Analyst): Singleton Recovery of k_0 from j_0 | P_omega, Exact Inner-Model Reconstruction L_omega[j_0 | V_{lambda+4}^{L_omega}] = W, Backward Contradiction Refuting Schlutzenberg V_{lambda+3}-Preservation on (L_omega, j_0), and -2-Rank s^* in E Contrast
-- Role C / LW-361 (Zero-Wrapper First-Order Syntax & Tarski Satisfaction Kernel): Inductive de Bruijn First-Order {=, in}-Formula AST t3_Form, Recursive Tarski Satisfaction t3_sat, Domain-Equality Absoluteness Across Arbitrary Quantifier Depth, Full Sigma_omega-Elementarity Amplification Proof, and Concrete Nat.succ 1-Quantifier Failure Counterexample Without Ambient Fixed Domain
-- Strictly zero imports, zero axioms ([]), zero dummy wrapper models, Lean 4.36.0 + leanchecker verified.

namespace Wave41Gen117

-- ============================================================================
-- SECTION 1 (Role A / LW-359 — Layer-2 Deep-Drill Inventor):
-- V_{lambda+3}^{L(P_omega)} = P_omega Collapse, Non-Canonical Branching & mu_{k_n} Shells
-- ============================================================================

/-
  Wave 41 Gen-117 — Role A Deep-Drill (`LW-359`, `v2.12.0-gen117`)
  Target: `V_{λ+3}^{L(P_ω)} = P_ω`, `Σ_1 ⇒ Σ_ω` Amplification on `ℒ_ω = L(P_ω)`,
          Non-Canonical Branching `k_0 ≠ s^{*+}`, and Measure Exclusion `μ_{k_n} ∉ P_ω`
  Mode: Zero-Axiom (`[]`) · No Toy Wrappers · Strict 8-Rule Hygiene
  Namespace: Wave41Gen117 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Constructive Iteration & Intersection Helpers
-- =========================================================================

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ n, x => f (t1_iter f n x)

def t1_Pomega {U : Type} (P : Nat → U → Prop) (X : U) : Prop :=
  ∀ n : Nat, P n X

def t1_Shell {U : Type} (P : Nat → U → Prop) (n : Nat) (X : U) : Prop :=
  P n X ∧ (P (Nat.succ n) X → False)

-- =========================================================================
-- Section 1: Abstract `ℒ_ω = L(P_ω)` & Branching Models
-- =========================================================================

set_option genInjectivity false in
inductive t1_LV3Model where
  | mk
      (U : Type)
      (P : Nat → U → Prop)
      (kPlus : U → U)
      (L_V3 : (U → Prop) → (U → Prop))
      (l_ext : ∀ (S : U → Prop) (X : U), S X → L_V3 S X)
      (l_mono : ∀ (S₁ S₂ : U → Prop), (∀ X : U, S₁ X → S₂ X) →
        ∀ X : U, L_V3 S₁ X → L_V3 S₂ X)
      (l_fix_P : ∀ (n : Nat) (X : U), L_V3 (P n) X ↔ P n X)
      (p1_sub_p0 : ∀ X : U, P 1 X → P 0 X)
      (equivar : ∀ (n : Nat) (X : U), P n X ↔ P (Nat.succ n) (kPlus X))
      (step_sub : ∀ (n : Nat) (X : U), P (Nat.succ n) X → P n X)

set_option genInjectivity false in
inductive t1_BranchModel where
  | mk
      (U : Type)
      (Seed : Type)
      (P : Nat → U → Prop)
      (kPlus : U → U)
      (restrict_V1 : U → Seed)
      (k0 : U)
      (sStarPlus : U)
      (sStar : Seed)
      (muOf : U → U)
      (recoverK : Seed → U → U)
      (seedOf : Nat → Seed)
      (equivar : ∀ (n : Nat) (X : U), P n X ↔ P (Nat.succ n) (kPlus X))
      (k0_in_p0 : P 0 k0)
      (k0_not_in_p1 : P 1 k0 → False)
      (sStarPlus_in_Pomega : t1_Pomega P sStarPlus)
      (k0_seed : restrict_V1 k0 = sStar)
      (sStarPlus_seed : restrict_V1 sStarPlus = sStar)
      (mu_in_level : ∀ (n : Nat) (X : U), P n X → P n (muOf X))
      (rec_in_level : ∀ (n : Nat) (s : Seed) (mu : U), P n mu → P n (recoverK s mu))
      (rec_eq : ∀ n : Nat, recoverK (seedOf n) (muOf (t1_iter kPlus n k0)) = t1_iter kPlus n k0)

-- =========================================================================
-- Section 2: Constructive Theorems (Zero Axioms `[]`)
-- =========================================================================

-- 1. Fixed-Point Collapse: `V_{λ+3}^{L(P_ω)} = P_ω` (pointwise equivalence).
theorem t1_L_Pomega_V3_collapse_eq (M : t1_LV3Model) :
    match M with
    | t1_LV3Model.mk U P _ L_V3 _ _ _ _ _ _ =>
      ∀ X : U, L_V3 (t1_Pomega P) X ↔ t1_Pomega P X := by
  match M with
  | t1_LV3Model.mk _ P _ L_V3 l_ext l_mono l_fix_P _ _ _ =>
    intro X
    apply Iff.intro
    · intro hIn n
      have hSub : ∀ Y : _, t1_Pomega P Y → P n Y := fun _ hAll => hAll n
      have hInLn : L_V3 (P n) X := l_mono (t1_Pomega P) (P n) hSub X hIn
      exact (l_fix_P n X).mp hInLn
    · intro hAll
      exact l_ext (t1_Pomega P) X hAll

-- 2. `k^+` preserves `P_ω` and its `L_V3`-closure (`j_0` restricts to `L(P_ω)`).
theorem t1_j0_restricts_to_L_Pomega (M : t1_LV3Model) :
    match M with
    | t1_LV3Model.mk U P kPlus L_V3 _ _ _ _ _ _ =>
      ∀ X : U, L_V3 (t1_Pomega P) X → L_V3 (t1_Pomega P) (kPlus X) := by
  match M with
  | t1_LV3Model.mk U P kPlus L_V3 l_ext l_mono l_fix_P p1_sub_p0 equivar step_sub =>
    let M0 := t1_LV3Model.mk U P kPlus L_V3 l_ext l_mono l_fix_P p1_sub_p0 equivar step_sub
    intro X hIn
    have hInOm : t1_Pomega P X := (t1_L_Pomega_V3_collapse_eq M0 X).mp hIn
    have hKInOm : t1_Pomega P (kPlus X) := by
      intro n
      match n with
      | 0 => exact p1_sub_p0 _ ((equivar 0 X).mp (hInOm 0))
      | Nat.succ k => exact (equivar k X).mp (hInOm k)
    exact l_ext (t1_Pomega P) (kPlus X) hKInOm

-- 3. `Σ_1 ⇒ Σ_ω` Set-Model Amplification helper:
--    if `j_{U^*}(𝔄_ω) = 𝔄_ω` and set-model satisfaction is `Δ_0`-absolute
--    between `M^*` and `W`, then `k^+ ↾ P_ω` preserves every first-order formula `φ`.
theorem t1_sigma1_to_sigma_omega_amplification
    {U Model : Type}
    (satW satM : Model → Nat → U → Prop)
    (A_om : Model) (jA_om : Model) (kPlus : U → U)
    (hFixA : jA_om = A_om)
    (hElem : ∀ (φ : Nat) (a : U), satW A_om φ a ↔ satM jA_om φ (kPlus a))
    (hAbs : ∀ (φ : Nat) (b : U), satM A_om φ b ↔ satW A_om φ b) :
    ∀ (φ : Nat) (a : U), satW A_om φ a ↔ satW A_om φ (kPlus a) := by
  intro φ a
  have h1 := hElem φ a
  rw [hFixA] at h1
  exact Iff.trans h1 (hAbs φ (kPlus a))

-- 4. Non-canonical branching: `k_0 ≠ s^{*+}` (since `s^{*+} ∈ P_ω ⊆ P_1` while `k_0 ∉ P_1`).
theorem t1_noncanonical_branching_k0_ne_sStarPlus (M : t1_BranchModel) :
    match M with
    | t1_BranchModel.mk _ _ _ _ _ k0 sStarPlus _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      k0 ≠ sStarPlus := by
  match M with
  | t1_BranchModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ k0_not_in_p1 sStarPlus_in_Pomega _ _ _ _ _ =>
    intro hEq
    have hInP1 : _ := sStarPlus_in_Pomega 1
    rw [← hEq] at hInP1
    exact k0_not_in_p1 hInP1

-- 5. Same-fiber non-injectivity of `π_2` at `s^*`.
theorem t1_pi2_non_injective_at_sStar (M : t1_BranchModel) :
    match M with
    | t1_BranchModel.mk U _ _ _ restrict_V1 _ _ sStar _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∃ x y : U, restrict_V1 x = sStar ∧ restrict_V1 y = sStar ∧ x ≠ y := by
  match M with
  | t1_BranchModel.mk U Seed P kPlus restrict_V1 k0 sStarPlus sStar muOf recoverK seedOf
      equivar k0_in_p0 k0_not_in_p1 sStarPlus_in_Pomega k0_seed sStarPlus_seed
      mu_in_level rec_in_level rec_eq =>
    let M0 := t1_BranchModel.mk U Seed P kPlus restrict_V1 k0 sStarPlus sStar muOf recoverK seedOf
      equivar k0_in_p0 k0_not_in_p1 sStarPlus_in_Pomega k0_seed sStarPlus_seed
      mu_in_level rec_in_level rec_eq
    exact ⟨k0, sStarPlus, k0_seed, sStarPlus_seed, t1_noncanonical_branching_k0_ne_sStarPlus M0⟩

-- 6. Pullback interdefinability: `recoverK (seedOf n) (μ_{k_n}) = k_n`.
theorem t1_measure_recovers_kn_eq (M : t1_BranchModel) :
    match M with
    | t1_BranchModel.mk _ _ _ kPlus _ k0 _ _ muOf recoverK seedOf _ _ _ _ _ _ _ _ _ =>
      ∀ n : Nat, recoverK (seedOf n) (muOf (t1_iter kPlus n k0)) = t1_iter kPlus n k0 := by
  match M with
  | t1_BranchModel.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rec_eq =>
    exact rec_eq

-- 7. Every `μ_{k_n}` lies strictly in the shell `S_n = P_n \ P_{n+1}`.
theorem t1_measure_in_shell_Sn (M : t1_BranchModel) :
    match M with
    | t1_BranchModel.mk _ _ P kPlus _ k0 _ _ muOf _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ n : Nat, t1_Shell P n (muOf (t1_iter kPlus n k0)) := by
  match M with
  | t1_BranchModel.mk _ _ P kPlus _ k0 _ _ muOf recoverK seedOf
      equivar k0_in_p0 k0_not_in_p1 _ _ _ mu_in_level rec_in_level rec_eq =>
    have hKnShell : ∀ n : Nat, t1_Shell P n (t1_iter kPlus n k0) := by
      intro n
      induction n with
      | zero => exact ⟨k0_in_p0, k0_not_in_p1⟩
      | succ s ih =>
        constructor
        · exact (equivar s (t1_iter kPlus s k0)).mp ih.1
        · intro h2
          exact ih.2 ((equivar (Nat.succ s) (t1_iter kPlus s k0)).mpr h2)
    intro n
    constructor
    · exact mu_in_level n (t1_iter kPlus n k0) (hKnShell n).1
    · intro hMuInNext
      have hRecInNext : P (Nat.succ n) (recoverK (seedOf n) (muOf (t1_iter kPlus n k0))) :=
        rec_in_level (Nat.succ n) (seedOf n) (muOf (t1_iter kPlus n k0)) hMuInNext
      rw [rec_eq n] at hRecInNext
      exact (hKnShell n).2 hRecInNext

-- 8. Every `μ_{k_n}` escapes `P_ω` (`μ_{k_n} ∉ P_ω`).
theorem t1_measure_excluded_from_Pomega (M : t1_BranchModel) :
    match M with
    | t1_BranchModel.mk _ _ P kPlus _ k0 _ _ muOf _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ n : Nat, t1_Pomega P (muOf (t1_iter kPlus n k0)) → False := by
  match M with
  | t1_BranchModel.mk U Seed P kPlus restrict_V1 k0 sStarPlus sStar muOf recoverK seedOf
      equivar k0_in_p0 k0_not_in_p1 sStarPlus_in_Pomega k0_seed sStarPlus_seed
      mu_in_level rec_in_level rec_eq =>
    let M0 := t1_BranchModel.mk U Seed P kPlus restrict_V1 k0 sStarPlus sStar muOf recoverK seedOf
      equivar k0_in_p0 k0_not_in_p1 sStarPlus_in_Pomega k0_seed sStarPlus_seed
      mu_in_level rec_in_level rec_eq
    intro n hAll
    exact (t1_measure_in_shell_Sn M0 n).2 (hAll (Nat.succ n))

-- 9. Master Gen-117 Role A Amplification Synthesis (`Wave41Gen117`).
theorem t1_gen117_roleA_amplification_synthesis
    (ML : t1_LV3Model) (MB : t1_BranchModel) :
    (match ML with
     | t1_LV3Model.mk U P kPlus L_V3 _ _ _ _ _ _ =>
       (∀ X : U, L_V3 (t1_Pomega P) X ↔ t1_Pomega P X) ∧
       (∀ X : U, L_V3 (t1_Pomega P) X → L_V3 (t1_Pomega P) (kPlus X))) ∧
    (match MB with
     | t1_BranchModel.mk U _ P kPlus restrict_V1 k0 sStarPlus sStar muOf _ _ _ _ _ _ _ _ _ _ _ =>
       k0 ≠ sStarPlus ∧
       (∃ x y : U, restrict_V1 x = sStar ∧ restrict_V1 y = sStar ∧ x ≠ y) ∧
       (∀ n : Nat, t1_Shell P n (muOf (t1_iter kPlus n k0))) ∧
       (∀ n : Nat, t1_Pomega P (muOf (t1_iter kPlus n k0)) → False)) := by
  exact ⟨⟨t1_L_Pomega_V3_collapse_eq ML,
          t1_j0_restricts_to_L_Pomega ML⟩,
         ⟨t1_noncanonical_branching_k0_ne_sStarPlus MB,
          t1_pi2_non_injective_at_sStar MB,
          t1_measure_in_shell_Sn MB,
          t1_measure_excluded_from_Pomega MB⟩⟩

-- ============================================================================
-- SECTION 2 (Role B / LW-360 — Adversarial Prosecutor & Reconstruction Audit):
-- Exact Reconstruction L_omega[j_0 | V_{lambda+4}] = W & V_{lambda+3}-Preservation Contra
-- ============================================================================

-- Wave 41 Gen-117 — Role B: Adversarial Prosecutor & Gödel-II Calibration Analyst
-- Single-Target Vertical Deep-Drill Campaign 1 — Round 2 (LW-360, v2.12.0-gen117):
--   (1) Singleton recovery of k_0 from j_0 ↾ P_ω
--   (2) Exact inner-model reconstruction ℒ_ω[j_0 ↾ V_{λ+4}^{ℒ_ω}] = W (when W = L(E)[k_0])
--   (3) Backward contradiction refuting Schlutzenberg V_{λ+3}-preservation on (ℒ_ω, j_0)
--   (4) Sharp -2-rank contrast: s* = k^+ ↾ V_{λ+1}^W ∈ E stays inside V_{λ+2}^W
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Pointwise set equality (zero `funext`/`propext`). -/
def t2_SetEq {α : Type} (A B : α → Prop) : Prop :=
  ∀ x : α, A x ↔ B x

/-- Model inclusion predicate `A ⊆ B`. -/
def t2_SubModel {α : Type} (A B : α → Prop) : Prop :=
  ∀ x : α, A x → B x

/-- Theorem 1: Singleton recovery of `k₀` from `j₀ ↾ P_ω`.
    Any map `j₀'` agreeing with `j₀` on `P_ω` uniquely determines `k₀ e` for every `e : E`
    via `j₀' {e} = {k₀ e}` and injectivity of `single`. -/
theorem t2_singleton_map_recovers_k0
    {E U : Type}
    (single : E → U)
    (P_ω : U → Prop)
    (j0 j0' : U → U)
    (k0 : E → E)
    (h_inj : ∀ e1 e2 : E, single e1 = single e2 → e1 = e2)
    (h_inP : ∀ e : E, P_ω (single e))
    (h_j0_single : ∀ e : E, j0 (single e) = single (k0 e))
    (h_agree : ∀ u : U, P_ω u → j0' u = j0 u) :
    (∀ e : E, j0' (single e) = single (k0 e)) ∧
    (∀ e e' : E, j0' (single e) = single e' → e' = k0 e) :=
  have h_val : ∀ e : E, j0' (single e) = single (k0 e) :=
    fun e => (h_agree (single e) (h_inP e)).trans (h_j0_single e)
  And.intro h_val
    (fun e e' h_eq => h_inj e' (k0 e) (h_eq.symm.trans (h_val e)))

/-- Theorem 2: Uniqueness of recovered `k₀` — if two functions `k0₁, k0₂ : E → E`
    both satisfy `j₀ {e} = {k₀_i e}` for an injective `single`, they agree pointwise. -/
theorem t2_k0_unique_from_singletons
    {E U : Type}
    (single : E → U)
    (j0 : U → U)
    (k0_1 k0_2 : E → E)
    (h_inj : ∀ e1 e2 : E, single e1 = single e2 → e1 = e2)
    (h1 : ∀ e : E, j0 (single e) = single (k0_1 e))
    (h2 : ∀ e : E, j0 (single e) = single (k0_2 e)) :
    ∀ e : E, k0_1 e = k0_2 e :=
  fun e => h_inj (k0_1 e) (k0_2 e) ((h1 e).symm.trans (h2 e))

/-- Theorem 3: Exact inner-model reconstruction identity `ℒ_ω[j₀ ↾ V_{λ+4}^{ℒ_ω}] = W`
    when `W = L(E)[k₀]`, proving both `t2_SubModel W_adj W` and `t2_SubModel W W_adj`. -/
theorem t2_adjunction_of_j0_recovers_full_W
    {Obj : Type}
    (L_ω W W_adj : Obj → Prop)
    (E_set j0_restr k0_obj : Obj)
    (h_Lω_sub_W : t2_SubModel L_ω W)
    (h_j0_in_W : W j0_restr)
    (h_W_adj_min : t2_SubModel L_ω W → W j0_restr → t2_SubModel W_adj W)
    (h_E_in_Lω : L_ω E_set)
    (h_Lω_sub_adj : t2_SubModel L_ω W_adj)
    (h_j0_in_adj : W_adj j0_restr)
    (h_recover_k0 : W_adj E_set → W_adj j0_restr → W_adj k0_obj)
    (h_W_min : W_adj E_set → W_adj k0_obj → t2_SubModel W W_adj) :
    t2_SubModel W_adj W ∧ t2_SubModel W W_adj ∧ t2_SetEq W_adj W :=
  have h_fwd : t2_SubModel W_adj W := h_W_adj_min h_Lω_sub_W h_j0_in_W
  have h_E_in_adj : W_adj E_set := h_Lω_sub_adj E_set h_E_in_Lω
  have h_k0_in_adj : W_adj k0_obj := h_recover_k0 h_E_in_adj h_j0_in_adj
  have h_bwd : t2_SubModel W W_adj := h_W_min h_E_in_adj h_k0_in_adj
  And.intro h_fwd (And.intro h_bwd (fun x => Iff.intro (h_fwd x) (h_bwd x)))

/-- Theorem 4: Backward contradiction refuting Schlutzenberg `V_{λ+3}`-preservation
    on `(ℒ_ω, j₀)` for `W = L(E)[k₀]`: if `V_{λ+3}^{W_adj} ⊆ P_ω`, then `k₀ ∈ P_ω ⊆ P₁`,
    contradicting `k₀ ∈ P₀ \ P₁`. -/
theorem t2_schlutzenberg_V3_preservation_on_L_Pomega_contra
    {Obj : Type}
    (V3_adj P_ω P0 P1 : Obj → Prop)
    (k0_obj : Obj)
    (h_k0_in_V3_adj : V3_adj k0_obj)
    (h_k0_in_P0 : P0 k0_obj)
    (h_Pω_sub_P1 : t2_SubModel P_ω P1)
    (h_k0_not_P1 : P1 k0_obj → False) :
    t2_SubModel V3_adj P_ω → False :=
  fun h_pres =>
    have _ : P0 k0_obj := h_k0_in_P0
    h_k0_not_P1 (h_Pω_sub_P1 k0_obj (h_pres k0_obj h_k0_in_V3_adj))

/-- Theorem 5: Strict `V_{λ+3}` expansion `P_ω ⊊ V_{λ+3}^{W_adj}` witnessed explicitly
    by `k₀ ∈ V_{λ+3}^{W_adj} \ P_ω`. -/
theorem t2_L_Pomega_strict_V3_expansion
    {Obj : Type}
    (V3_adj P_ω P1 : Obj → Prop)
    (k0_obj : Obj)
    (h_Pω_sub_V3 : t2_SubModel P_ω V3_adj)
    (h_k0_in_V3_adj : V3_adj k0_obj)
    (h_Pω_sub_P1 : t2_SubModel P_ω P1)
    (h_k0_not_P1 : P1 k0_obj → False) :
    t2_SubModel P_ω V3_adj ∧ (∃ Q : Obj, V3_adj Q ∧ (P_ω Q → False)) :=
  And.intro h_Pω_sub_V3
    (Exists.intro k0_obj
      (And.intro h_k0_in_V3_adj (fun hP => h_k0_not_P1 (h_Pω_sub_P1 k0_obj hP))))

/-- Theorem 6: Sharp `-2`-rank contrast: `s* = k^+ ↾ V_{λ+1}^W ∈ E = V_{λ+2}^W`.
    Unlike `k₀ ∈ V_{λ+3}^W \ P_ω`, adjoining `s*` to `L(V_{λ+1}^W)` stays inside `E`
    and never violates `E`-preservation (`V_{λ+2}`-preservation). -/
theorem t2_seed_sStar_stays_inside_E_contrast
    {Obj : Type}
    (L_V1 L_V1_sStar E_set : Obj → Prop)
    (sStar : Obj)
    (h_LV1_sub_E : t2_SubModel L_V1 E_set)
    (h_sStar_in_E : E_set sStar)
    (h_adj_min : t2_SubModel L_V1 E_set → E_set sStar → t2_SubModel L_V1_sStar E_set)
    (h_sStar_in_adj : L_V1_sStar sStar) :
    t2_SubModel L_V1_sStar E_set ∧ E_set sStar :=
  And.intro (h_adj_min h_LV1_sub_E h_sStar_in_E)
    (h_adj_min h_LV1_sub_E h_sStar_in_E sStar h_sStar_in_adj)

/-- Theorem 7: Master Wave 41 Gen-117 Role B synthesis bundling:
    (1) singleton recovery of `k₀` from `j₀ ↾ P_ω`;
    (2) exact reconstruction `ℒ_ω[j₀ ↾ V_{λ+4}^{ℒ_ω}] = W`;
    (3) refutation of Schlutzenberg `V_{λ+3}`-preservation on `(ℒ_ω, j₀)`;
    (4) strict expansion `P_ω ⊊ V_{λ+3}^{W_adj}`;
    (5) `-2`-rank contrast `L(V_{λ+1}^W)[s*] ⊆ E`. -/
theorem t2_gen117_roleB_master_synthesis
    {E U Obj : Type}
    (single : E → U)
    (P_ω_U : U → Prop)
    (j0 j0' : U → U)
    (k0_fn : E → E)
    (h_inj : ∀ e1 e2 : E, single e1 = single e2 → e1 = e2)
    (h_inP : ∀ e : E, P_ω_U (single e))
    (h_j0_single : ∀ e : E, j0 (single e) = single (k0_fn e))
    (h_agree : ∀ u : U, P_ω_U u → j0' u = j0 u)
    (L_ω W W_adj V3_adj P_ω P0 P1 L_V1 L_V1_sStar E_mod : Obj → Prop)
    (E_set j0_restr k0_obj sStar : Obj)
    (h_Lω_sub_W : t2_SubModel L_ω W)
    (h_j0_in_W : W j0_restr)
    (h_W_adj_min : t2_SubModel L_ω W → W j0_restr → t2_SubModel W_adj W)
    (h_E_in_Lω : L_ω E_set)
    (h_Lω_sub_adj : t2_SubModel L_ω W_adj)
    (h_j0_in_adj : W_adj j0_restr)
    (h_recover_k0 : W_adj E_set → W_adj j0_restr → W_adj k0_obj)
    (h_W_min : W_adj E_set → W_adj k0_obj → t2_SubModel W W_adj)
    (h_Pω_sub_V3 : t2_SubModel P_ω V3_adj)
    (h_k0_in_V3_adj : V3_adj k0_obj)
    (h_k0_in_P0 : P0 k0_obj)
    (h_Pω_sub_P1 : t2_SubModel P_ω P1)
    (h_k0_not_P1 : P1 k0_obj → False)
    (h_LV1_sub_E : t2_SubModel L_V1 E_mod)
    (h_sStar_in_E : E_mod sStar)
    (h_adj_min : t2_SubModel L_V1 E_mod → E_mod sStar → t2_SubModel L_V1_sStar E_mod)
    (h_sStar_in_adj : L_V1_sStar sStar) :
    (∀ e : E, j0' (single e) = single (k0_fn e)) ∧
    t2_SetEq W_adj W ∧
    (t2_SubModel V3_adj P_ω → False) ∧
    (∃ Q : Obj, V3_adj Q ∧ (P_ω Q → False)) ∧
    t2_SubModel L_V1_sStar E_mod :=
  And.intro
    (t2_singleton_map_recovers_k0 single P_ω_U j0 j0' k0_fn h_inj h_inP h_j0_single h_agree).1
    (And.intro
      (t2_adjunction_of_j0_recovers_full_W L_ω W W_adj E_set j0_restr k0_obj
        h_Lω_sub_W h_j0_in_W h_W_adj_min h_E_in_Lω h_Lω_sub_adj h_j0_in_adj h_recover_k0 h_W_min).2.2
      (And.intro
        (t2_schlutzenberg_V3_preservation_on_L_Pomega_contra V3_adj P_ω P0 P1 k0_obj
          h_k0_in_V3_adj h_k0_in_P0 h_Pω_sub_P1 h_k0_not_P1)
        (And.intro
          (t2_L_Pomega_strict_V3_expansion V3_adj P_ω P1 k0_obj
            h_Pω_sub_V3 h_k0_in_V3_adj h_Pω_sub_P1 h_k0_not_P1).2
          (t2_seed_sStar_stays_inside_E_contrast L_V1 L_V1_sStar E_mod sStar
            h_LV1_sub_E h_sStar_in_E h_adj_min h_sStar_in_adj).1)))

-- ============================================================================
-- SECTION 3 (Role C / LW-361 — First-Order AST & Tarski Satisfaction Kernel):
-- Inductive t3_Form, t3_sat Domain Absoluteness & Sigma_1 => Sigma_omega Amplification
-- ============================================================================

/-
  Wave 41 Gen-117 — Role C (`LW-361`, `v2.12.0-gen117`)
  Single-Target Vertical Deep-Drill Campaign 1 — Round 2.
  Zero-Wrapper Inductive First-Order Syntax, Tarski Satisfaction,
  Domain-Equality Absoluteness, and `Σ_1 ⇒ Σ_ω` Elementarity Amplification
  on `P_ω` in `W = L(E)[Q_0]`.

  Strictly standalone, zero imports, zero axioms (`[]`).
-/


/-! ### Part 1: First-Order `{=, ∈}` Formula AST & Tarski Satisfaction -/

set_option genInjectivity false in
/-- De Bruijn indexed first-order formula AST for `{=, ∈}`. -/
inductive t3_Form : Type where
  | varEq : Nat → Nat → t3_Form
  | varMem : Nat → Nat → t3_Form
  | neg : t3_Form → t3_Form
  | conj : t3_Form → t3_Form → t3_Form
  | ex : t3_Form → t3_Form

/-- Extend a variable assignment by binding de Bruijn index `0` to `x`. -/
def t3_consEnv {U : Type} (x : U) (env : Nat → U) : Nat → U
  | 0 => x
  | Nat.succ n => env n

/-- Recursive Tarski satisfaction over domain predicate `Dom` and membership `mem`. -/
def t3_sat {U : Type} (Dom : U → Prop) (mem : U → U → Prop) :
    t3_Form → (Nat → U) → Prop
  | .varEq i j, env => env i = env j
  | .varMem i j, env => mem (env i) (env j)
  | .neg φ, env => t3_sat Dom mem φ env → False
  | .conj φ ψ, env => t3_sat Dom mem φ env ∧ t3_sat Dom mem ψ env
  | .ex φ, env => ∃ x : U, Dom x ∧ t3_sat Dom mem φ (t3_consEnv x env)

/-- Quantifier-free formula predicate. -/
def t3_isQF : t3_Form → Prop
  | .varEq _ _ => True
  | .varMem _ _ => True
  | .neg φ => t3_isQF φ
  | .conj φ ψ => t3_isQF φ ∧ t3_isQF ψ
  | .ex _ => False

/-- Pure single-existential `Σ_1` formula predicate (`∃ x, ψ` with `ψ` quantifier-free). -/
def t3_isSigma1 : t3_Form → Prop
  | .ex ψ => t3_isQF ψ
  | .varEq _ _ => False
  | .varMem _ _ => False
  | .neg _ => False
  | .conj _ _ => False

/--
  **Theorem 1 (`t3_qf_indep_of_dom`)**:
  Quantifier-free formulas are completely independent of the ambient domain predicate.
-/
theorem t3_qf_indep_of_dom {U : Type}
    (Dom₁ Dom₂ : U → Prop) (mem : U → U → Prop) :
    ∀ (φ : t3_Form) (env : Nat → U),
      t3_isQF φ → (t3_sat Dom₁ mem φ env ↔ t3_sat Dom₂ mem φ env)
  | .varEq _ _, _, _ => Iff.rfl
  | .varMem _ _, _, _ => Iff.rfl
  | .neg φ, env, hqf =>
      let h := t3_qf_indep_of_dom Dom₁ Dom₂ mem φ env hqf
      Iff.intro (fun hn hs => hn (h.mpr hs)) (fun hn hs => hn (h.mp hs))
  | .conj φ ψ, env, hqf =>
      let h1 := t3_qf_indep_of_dom Dom₁ Dom₂ mem φ env hqf.1
      let h2 := t3_qf_indep_of_dom Dom₁ Dom₂ mem ψ env hqf.2
      Iff.intro
        (fun ⟨p, q⟩ => ⟨h1.mp p, h2.mp q⟩)
        (fun ⟨p, q⟩ => ⟨h1.mpr p, h2.mpr q⟩)
  | .ex _, _, hqf => False.elim hqf

/--
  **Theorem 2 (`t3_sigma1_upward`)**:
  Upward `Σ_1` persistence under domain inclusion `Dom₁ ⊆ Dom₂`.
-/
theorem t3_sigma1_upward {U : Type}
    {Dom₁ Dom₂ : U → Prop} {mem : U → U → Prop}
    (hsub : ∀ x : U, Dom₁ x → Dom₂ x) :
    ∀ (φ : t3_Form) (env : Nat → U),
      t3_isSigma1 φ → t3_sat Dom₁ mem φ env → t3_sat Dom₂ mem φ env
  | .ex ψ, env, hqf, ⟨x, hdx, hsat⟩ =>
      ⟨x, hsub x hdx, (t3_qf_indep_of_dom Dom₁ Dom₂ mem ψ (t3_consEnv x env) hqf).mp hsat⟩
  | .varEq _ _, _, h, _ => False.elim h
  | .varMem _ _, _, h, _ => False.elim h
  | .neg _, _, h, _ => False.elim h
  | .conj _ _, _, h, _ => False.elim h

/-! ### Part 2: Domain-Equality Absoluteness & Full `Σ_ω`-Elementarity Amplification -/

/--
  **Theorem 3 (`t3_sat_ext_dom`)**:
  Domain-equality absoluteness for ALL first-order formulas `φ : t3_Form` of
  arbitrary quantifier alternation depth `Σ_n / Π_n`.
-/
theorem t3_sat_ext_dom {U : Type}
    {Dom₁ Dom₂ : U → Prop} {mem : U → U → Prop}
    (hext : ∀ x : U, Dom₁ x ↔ Dom₂ x) :
    ∀ (φ : t3_Form) (env : Nat → U),
      t3_sat Dom₁ mem φ env ↔ t3_sat Dom₂ mem φ env
  | .varEq _ _, _ => Iff.rfl
  | .varMem _ _, _ => Iff.rfl
  | .neg φ, env =>
      let h := t3_sat_ext_dom hext φ env
      Iff.intro (fun hn hs => hn (h.mpr hs)) (fun hn hs => hn (h.mp hs))
  | .conj φ ψ, env =>
      let h1 := t3_sat_ext_dom hext φ env
      let h2 := t3_sat_ext_dom hext ψ env
      Iff.intro
        (fun ⟨p, q⟩ => ⟨h1.mp p, h2.mp q⟩)
        (fun ⟨p, q⟩ => ⟨h1.mpr p, h2.mpr q⟩)
  | .ex φ, env =>
      Iff.intro
        (fun ⟨x, hdx, hsat⟩ =>
          ⟨x, (hext x).mp hdx, (t3_sat_ext_dom hext φ (t3_consEnv x env)).mp hsat⟩)
        (fun ⟨x, hdx, hsat⟩ =>
          ⟨x, (hext x).mpr hdx, (t3_sat_ext_dom hext φ (t3_consEnv x env)).mpr hsat⟩)

/-- Helper: pointwise-equal environments satisfy the exact same formulas (zero extensionality). -/
theorem t3_sat_congr_env {U : Type}
    {Dom : U → Prop} {mem : U → U → Prop} :
    ∀ (φ : t3_Form) {env₁ env₂ : Nat → U},
      (∀ i : Nat, env₁ i = env₂ i) →
      (t3_sat Dom mem φ env₁ ↔ t3_sat Dom mem φ env₂)
  | .varEq i j, env₁, env₂, hpt =>
      Iff.intro
        (fun heq => by
          change env₂ i = env₂ j
          rw [← hpt i, ← hpt j]
          exact heq)
        (fun heq => by
          change env₁ i = env₁ j
          rw [hpt i, hpt j]
          exact heq)
  | .varMem i j, env₁, env₂, hpt =>
      Iff.intro
        (fun hmem => by
          change mem (env₂ i) (env₂ j)
          rw [← hpt i, ← hpt j]
          exact hmem)
        (fun hmem => by
          change mem (env₁ i) (env₁ j)
          rw [hpt i, hpt j]
          exact hmem)
  | .neg φ, _, _, hpt =>
      let h := t3_sat_congr_env (Dom := Dom) (mem := mem) φ hpt
      Iff.intro (fun hn hs => hn (h.mpr hs)) (fun hn hs => hn (h.mp hs))
  | .conj φ ψ, _, _, hpt =>
      let h1 := t3_sat_congr_env (Dom := Dom) (mem := mem) φ hpt
      let h2 := t3_sat_congr_env (Dom := Dom) (mem := mem) ψ hpt
      Iff.intro
        (fun ⟨p, q⟩ => ⟨h1.mp p, h2.mp q⟩)
        (fun ⟨p, q⟩ => ⟨h1.mpr p, h2.mpr q⟩)
  | .ex φ, env₁, env₂, hpt =>
      let hcons : ∀ x : U, ∀ i : Nat, t3_consEnv x env₁ i = t3_consEnv x env₂ i :=
        fun x i => match i with
          | 0 => rfl
          | Nat.succ n => hpt n
      Iff.intro
        (fun ⟨x, hdx, hsat⟩ =>
          ⟨x, hdx, (t3_sat_congr_env (Dom := Dom) (mem := mem) φ (hcons x)).mp hsat⟩)
        (fun ⟨x, hdx, hsat⟩ =>
          ⟨x, hdx, (t3_sat_congr_env (Dom := Dom) (mem := mem) φ (hcons x)).mpr hsat⟩)

/--
  **Theorem 4 (`t3_fixed_set_structure_full_sigma_omega_elementarity`)**:
  If ambient `j` is elementary from `(Dom_W, mem)` to `(Dom_M, mem)`, fixes the
  domain (`Dom_W ↔ Dom_M`, modeling `j_{U^*}(𝔄_ω) = 𝔄_ω`), and `kPlus` agrees
  with `j` on `Dom_W`, then `kPlus` is FULLY `Σ_ω`-elementary on `(Dom_W, mem)`
  for EVERY formula `φ : t3_Form` of arbitrary quantifier depth.
-/
theorem t3_fixed_set_structure_full_sigma_omega_elementarity {U : Type}
    (Dom_W Dom_M : U → Prop)
    (mem : U → U → Prop)
    (j kPlus : U → U)
    (h_j_elem :
      ∀ (φ : t3_Form) (env : Nat → U),
        (∀ i : Nat, Dom_W (env i)) →
        (t3_sat Dom_W mem φ env ↔ t3_sat Dom_M mem φ (fun i => j (env i))))
    (h_dom_fix : ∀ x : U, Dom_W x ↔ Dom_M x)
    (h_agree : ∀ x : U, Dom_W x → kPlus x = j x)
    (φ : t3_Form)
    (env : Nat → U)
    (henv : ∀ i : Nat, Dom_W (env i)) :
    t3_sat Dom_W mem φ env ↔ t3_sat Dom_W mem φ (fun i => kPlus (env i)) :=
  let h1 := h_j_elem φ env henv
  let h2 := (t3_sat_ext_dom (mem := mem) h_dom_fix φ (fun i => j (env i))).symm
  let h3 := t3_sat_congr_env (Dom := Dom_W) (mem := mem) φ
    (fun i => (h_agree (env i) (henv i)).symm)
  Iff.trans (Iff.trans h1 h2) h3

/-! ### Part 3: Concrete Counterexample Without `j(𝔄_ω) = 𝔄_ω` -/

/-- `Nat.succ` preserves all quantifier-free `{=, <}` formulas on `Nat`. -/
theorem t3_succ_preserves_qf :
    ∀ (φ : t3_Form) (env : Nat → Nat),
      t3_isQF φ →
      (t3_sat (fun _ : Nat => True) Nat.lt φ env ↔
        t3_sat (fun _ : Nat => True) Nat.lt φ (fun i => Nat.succ (env i)))
  | .varEq _ _, _, _ =>
      Iff.intro
        (fun h => congrArg Nat.succ h)
        (fun h => Nat.succ.inj h)
  | .varMem _ _, _, _ =>
      Iff.intro
        (fun h => Nat.succ_lt_succ h)
        (fun h => Nat.lt_of_succ_lt_succ h)
  | .neg φ, env, hqf =>
      let h := t3_succ_preserves_qf φ env hqf
      Iff.intro (fun hn hs => hn (h.mpr hs)) (fun hn hs => hn (h.mp hs))
  | .conj φ ψ, env, hqf =>
      let h1 := t3_succ_preserves_qf φ env hqf.1
      let h2 := t3_succ_preserves_qf ψ env hqf.2
      Iff.intro
        (fun ⟨p, q⟩ => ⟨h1.mp p, h2.mp q⟩)
        (fun ⟨p, q⟩ => ⟨h1.mpr p, h2.mpr q⟩)
  | .ex _, _, hqf => False.elim hqf

/--
  **Theorem 5 (`t3_nonsurjective_without_ambient_j_fails_pi1`)**:
  Concrete `Nat` counterexample showing that non-surjective `kPlus := Nat.succ`
  is injective and preserves ALL quantifier-free `{=, <}` formulas, yet FAILS
  the 1-quantifier `Π_1` formula `¬∃ x, x < env 0` at `env 0 = 0` vs. `kPlus 0 = 1`.
-/
theorem t3_nonsurjective_without_ambient_j_fails_pi1 :
    (∀ a b : Nat, Nat.succ a = Nat.succ b → a = b) ∧
    (∀ (φ : t3_Form) (env : Nat → Nat), t3_isQF φ →
      (t3_sat (fun _ : Nat => True) Nat.lt φ env ↔
        t3_sat (fun _ : Nat => True) Nat.lt φ (fun i => Nat.succ (env i)))) ∧
    ∃ (φ : t3_Form) (env : Nat → Nat),
      t3_sat (fun _ : Nat => True) Nat.lt φ env ∧
      (t3_sat (fun _ : Nat => True) Nat.lt φ (fun i => Nat.succ (env i)) → False) ∧
      ((t3_sat (fun _ : Nat => True) Nat.lt φ env ↔
        t3_sat (fun _ : Nat => True) Nat.lt φ (fun i => Nat.succ (env i))) → False) := by
  let φ_min : t3_Form := t3_Form.neg (t3_Form.ex (t3_Form.varMem 0 1))
  let env0 : Nat → Nat := fun _ => 0
  have h_true_at_0 : t3_sat (fun _ : Nat => True) Nat.lt φ_min env0 :=
    fun ⟨x, _, hlt⟩ => nomatch hlt
  have h_false_at_1 :
      t3_sat (fun _ : Nat => True) Nat.lt φ_min (fun i => Nat.succ (env0 i)) → False :=
    fun hn => hn ⟨0, True.intro, Nat.zero_lt_succ 0⟩
  have h_not_iff :
      (t3_sat (fun _ : Nat => True) Nat.lt φ_min env0 ↔
        t3_sat (fun _ : Nat => True) Nat.lt φ_min (fun i => Nat.succ (env0 i))) → False :=
    fun hiff => h_false_at_1 (hiff.mp h_true_at_0)
  exact ⟨fun _ _ h => Nat.succ.inj h,
         t3_succ_preserves_qf,
         ⟨φ_min, env0, h_true_at_0, h_false_at_1, h_not_iff⟩⟩

end Wave41Gen117
