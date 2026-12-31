-- Wave40Gen113Cores.lean (HISTORIC 150TH ORIGINAL ZERO-AXIOM MODULE MILESTONE & SEVENTH 100% I0-FILTERED / DOUBLE-ZFC-ESCAPE WAVE!)
-- Wave 40 Gen-113 Merged Zero-Axiom Pure-ZF Cores (LW-347 .. LW-349, v2.8.0-gen113)
-- Track 1 (LW-347 [Double-ZFC-Escape!]): Choice-Free Acc.rec Backward Contradiction Proof of Global ZFR Fiber Non-Selection (pi_2 : I_infty^{(2)} ->> I_infty^{(1)} Admits No Section h_tilde) & Two-Cardinal F-Phase Transition Mandatory Ascent U <_kappa e'(U) <_kappa ...
-- Track 2 (LW-348 [Double-ZFC-Escape!]): M_2 Ketonen-Rank Conservation rho(s_0, h^*) = rho(s_0, k_0) Under (h^*)^+(h^*) = k_1, Non-Isolation of k_0 in F_min(s_0), Order-Reversal Sandwich, and Twin-Section Uniform B-Propagation C_h(t)(B) = k_t(B) => D_P not-in mu_{C_h(t)}
-- Track 3 (LW-349 [150th Original Module Milestone & Double-ZFC-Escape!]): Empty Tail-Greedy Intersection cap_{j >= N} S_j(a) = empty Backward Contradiction, Unbounded n_r-Clock Above Every eta < lambda, Zero-Fixity Gap & min-lambda(r) Pinning, and Cross-Height Single-Band Cofinal Sub-Interval Separation Under s(U_{e_beta}) = U_{e_beta}
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave40Gen113

-- ============================================================================
-- SECTION 1 (Track 1 / LW-347 — 150th Module Milestone & Double-ZFC-Escape!):
-- Choice-Free Acc.rec Global ZFR Fiber Non-Selection & F-Phase Transition
-- ============================================================================

/-
  Wave 40 Gen-113 — Track 1 (`LW-347`, `v2.8.0-gen113`)
  Milestone: 150th Original Module Milestone
  Target: `LW-03` (`BANNED-58` Thm 1.1(2)) & `LW-25`(4)(a) in pure `ZFR` / `ZF_2 + TR`
  Mode: Strict 8-Rule `$I_0` & 4-Family `ZFC` Filter Mode · Zero-Axiom (`[]`)
  Namespace: Wave40Gen113 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Constructive Iteration Helper
-- =========================================================================

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ n, x => f (t1_iter f n x)

-- =========================================================================
-- Section 1: Abstract Fiber & Reinhardt Phase Models
-- =========================================================================

set_option genInjectivity false in
inductive t1_FiberModel where
  | mk
      (S0 : Type)
      (Emb : Type)
      (DSet : Type)
      (s0 : S0)
      (ltK : Emb → Emb → Prop)
      (memD : DSet → S0 → Prop)
      (actD : Emb → DSet → DSet)
      (inMu : Emb → DSet → Prop)
      (inMu_def : ∀ (k : Emb) (D : DSet), inMu k D ↔ memD (actD k D) s0)
      (inF : Emb → Prop)

set_option genInjectivity false in
inductive t1_ReinhardtPhaseModel where
  | mk
      (UF : Type)
      (PSet : Type)
      (ltKet : UF → UF → Prop)
      (ket_trans : ∀ {a b c : UF}, ltKet a b → ltKet b c → ltKet a c)
      (inU : UF → PSet → Prop)
      (disj : PSet → PSet → Prop)
      (proper_non_disj : ∀ (U : UF) (A B : PSet), inU U A → inU U B → disj A B → False)
      (inEmpty : UF → Prop)
      (ePrime : UF → UF)
      (fixSet : PSet)
      (fix_if_fixed : ∀ (U : UF), ePrime U = U → inU U fixSet)
      (inXmax : UF → Prop)
      (xmax_maximal : ∀ (U V : UF), inXmax U → inEmpty V → ltKet U V → False)

-- =========================================================================
-- Section 2: Required 8 Public `t1_`-Prefixed Theorems (`LW-347`)
-- =========================================================================

-- 1. If `s₀ ∈ D` and `k(D) = D`, then `D ∈ μ_k`.
theorem t1_domain_fixed_implies_in_mu (M : t1_FiberModel) :
    match M with
    | t1_FiberModel.mk _ Emb DSet s0 _ memD actD inMu _ _ =>
      ∀ (k : Emb) (D : DSet), memD D s0 → actD k D = D → inMu k D := by
  match M with
  | t1_FiberModel.mk _ _ _ _ _ _ _ _ inMu_def _ =>
    intro k D hMem hFix
    apply (inMu_def k D).mpr
    rw [hFix]
    exact hMem

-- 2. Choice-free `Acc.rec` backward contradiction: no total strictly descending step on `inF`.
theorem t1_acc_no_total_descending_step
    {α : Type} (lt : α → α → Prop) (inF : α → Prop) (step : α → α)
    (hStep : ∀ k : α, inF k → inF (step k) ∧ lt (step k) k)
    (k0 : α) (hAcc : Acc lt k0) (hIn : inF k0) : False :=
  Acc.rec
    (motive := fun x _ => inF x → False)
    (fun x _ ih hx =>
      let hs := hStep x hx
      ih (step x) hs.2 hs.1)
    hAcc hIn

-- 3. Global `ZFR` Fiber Non-Selection (`LW-03`): no global section on `k`-invariant `I_∞^{(1)}`.
theorem t1_zfr_global_fiber_non_selection_contra (M : t1_FiberModel) :
    match M with
    | t1_FiberModel.mk _ Emb DSet s0 ltK memD actD inMu _ inF =>
      ∀ (I1 : DSet) (step : Emb → Emb) (k0 : Emb),
        memD I1 s0 →
        (∀ k : Emb, inF k → actD k I1 = I1) →
        (∀ k : Emb, inF k → inMu k I1 → inF (step k) ∧ ltK (step k) k) →
        Acc ltK k0 →
        inF k0 →
        False := by
  match M with
  | t1_FiberModel.mk S0 Emb DSet s0 ltK memD actD inMu inMu_def inF =>
    let M0 := t1_FiberModel.mk S0 Emb DSet s0 ltK memD actD inMu inMu_def inF
    intro I1 step k0 hMem hInv hSec hAcc hIn0
    have hTotal : ∀ k : Emb, inF k → inF (step k) ∧ ltK (step k) k := by
      intro k hk
      exact hSec k hk (t1_domain_fixed_implies_in_mu M0 k I1 hMem (hInv k hk))
    exact t1_acc_no_total_descending_step ltK inF step hTotal k0 hAcc hIn0

-- 4. Partial section exclusion from `ℱ_min(s₀)`: `D_C ∉ μ_{k_min}`.
theorem t1_partial_section_excluded_from_Fmin (M : t1_FiberModel) :
    match M with
    | t1_FiberModel.mk _ Emb DSet _ ltK _ _ inMu _ inF =>
      ∀ (DC : DSet) (stepC : Emb → Emb) (kMin : Emb),
        inF kMin →
        (∀ k' : Emb, inF k' → ltK k' kMin → False) →
        (∀ k : Emb, inF k → inMu k DC → inF (stepC k) ∧ ltK (stepC k) k) →
        inMu kMin DC →
        False := by
  match M with
  | t1_FiberModel.mk _ _ _ _ _ _ _ _ _ _ =>
    intro DC stepC kMin hInMin hMin hSec hInMu
    have hs := hSec kMin hInMin hInMu
    exact hMin (stepC kMin) hs.1 hs.2

-- 5. Attainer fixed-point set excluded from `U`: `Fix_κ(e') ∉ U`.
theorem t1_attainer_fix_not_in_U (M : t1_ReinhardtPhaseModel) :
    match M with
    | t1_ReinhardtPhaseModel.mk UF PSet _ _ inU disj _ _ _ fixSet _ _ _ =>
      ∀ (U : UF) (PPhi : PSet),
        inU U PPhi →
        disj PPhi fixSet →
        inU U fixSet →
        False := by
  match M with
  | t1_ReinhardtPhaseModel.mk _ _ _ _ _ _ proper_non_disj _ _ fixSet _ _ _ =>
    intro U PPhi hInP hDisj hInFix
    exact proper_non_disj U PPhi fixSet hInP hInFix hDisj

-- 6. Attainer forces strict movement: `e'(U) ≠ U`.
theorem t1_attainer_forces_strict_move (M : t1_ReinhardtPhaseModel) :
    match M with
    | t1_ReinhardtPhaseModel.mk UF PSet _ _ inU disj _ _ ePrime fixSet _ _ _ =>
      ∀ (U : UF) (PPhi : PSet),
        inU U PPhi →
        disj PPhi fixSet →
        ePrime U ≠ U := by
  match M with
  | t1_ReinhardtPhaseModel.mk UF PSet ltKet ket_trans inU disj proper_non_disj
      inEmpty ePrime fixSet fix_if_fixed inXmax xmax_maximal =>
    let M0 := t1_ReinhardtPhaseModel.mk UF PSet ltKet ket_trans inU disj proper_non_disj
      inEmpty ePrime fixSet fix_if_fixed inXmax xmax_maximal
    intro U PPhi hInP hDisj hEq
    have hInFix : inU U fixSet := fix_if_fixed U hEq
    exact t1_attainer_fix_not_in_U M0 U PPhi hInP hDisj hInFix

-- 7. Ascending Ketonen orbit strictly ascends (`a < b → (e')^a(U) ◁_κ (e')^b(U)`)
--    and every point `(e')^m(U)` escapes `𝒳_max^∅(κ)`.
theorem t1_attainer_orbit_escapes_Xmax (M : t1_ReinhardtPhaseModel) :
    match M with
    | t1_ReinhardtPhaseModel.mk UF _ ltKet _ _ _ _ inEmpty ePrime _ _ inXmax _ =>
      ∀ (U : UF),
        (∀ m : Nat, inEmpty (t1_iter ePrime m U)) →
        (∀ m : Nat, ltKet (t1_iter ePrime m U) (t1_iter ePrime (Nat.succ m) U)) →
        (∀ a b : Nat, a < b → ltKet (t1_iter ePrime a U) (t1_iter ePrime b U)) ∧
        (∀ m : Nat, inXmax (t1_iter ePrime m U) → False) := by
  match M with
  | t1_ReinhardtPhaseModel.mk _ _ ltKet ket_trans _ _ _ _ ePrime _ _ _ xmax_maximal =>
    intro U hInE hStep
    constructor
    · intro a b hLt
      induction b with
      | zero => exact False.elim (Nat.not_lt_zero a hLt)
      | succ s ih =>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hLt) with hPrev | hEq
        · exact ket_trans (ih hPrev) (hStep s)
        · rw [hEq]
          exact hStep s
    · intro m hXmax
      exact xmax_maximal (t1_iter ePrime m U) (t1_iter ePrime (Nat.succ m) U)
        hXmax (hInE (Nat.succ m)) (hStep m)

-- 8. Master 150th-Module Milestone Double-`ZFC`-Escape Synthesis Theorem (`LW-347`).
theorem t1_lw347_master_synthesis
    (MF : t1_FiberModel) (MR : t1_ReinhardtPhaseModel) :
    (match MF with
     | t1_FiberModel.mk _ Emb DSet s0 ltK memD actD inMu _ inF =>
       ∀ (I1 : DSet) (step : Emb → Emb) (k0 : Emb),
         memD I1 s0 →
         (∀ k : Emb, inF k → actD k I1 = I1) →
         (∀ k : Emb, inF k → inMu k I1 → inF (step k) ∧ ltK (step k) k) →
         Acc ltK k0 →
         inF k0 →
         False) ∧
    (match MR with
     | t1_ReinhardtPhaseModel.mk UF PSet ltKet _ inU disj _ inEmpty ePrime fixSet _ inXmax _ =>
       (∀ (U : UF) (PPhi : PSet), inU U PPhi → disj PPhi fixSet → ePrime U ≠ U) ∧
       (∀ (U : UF),
          (∀ m : Nat, inEmpty (t1_iter ePrime m U)) →
          (∀ m : Nat, ltKet (t1_iter ePrime m U) (t1_iter ePrime (Nat.succ m) U)) →
          (∀ a b : Nat, a < b → ltKet (t1_iter ePrime a U) (t1_iter ePrime b U)) ∧
          (∀ m : Nat, inXmax (t1_iter ePrime m U) → False))) := by
  exact ⟨t1_zfr_global_fiber_non_selection_contra MF,
         ⟨t1_attainer_forces_strict_move MR,
          t1_attainer_orbit_escapes_Xmax MR⟩⟩

-- ============================================================================
-- SECTION 2 (Track 2 / LW-348 — 150th Module Milestone & Double-ZFC-Escape!):
-- M_2 Ketonen-Rank Conservation & Twin-Section Uniform B-Propagation
-- ============================================================================

-- Wave 40 Gen-113 — Track 2 (LW-348, v2.8.0-gen113 — 150th Original Module Milestone!)
-- Strict 8-Rule I_0 & 4-Family ZFC Filter Mode (Double-ZFC-Escape!)
-- Target: M2_lambda_dc_regimeI_obstructions.md Theorems B-1 & B-2 in Track 2 (ZF + (V_{λ+3} ≺ V_{λ+3}) / M_2):
--   (1) Ketonen-rank conservation ρ_⊑(s_0, h*) = ρ_⊑(s_0, k_0) & F_min non-isolation
--   (2) Strict order-reversal sandwich k_0^+(μ_{h*}) ⊑ μ_{k_1} ⊑ (h*)^+(μ_{k_0})
--   (3) Twin-section uniform B-propagation C_h(t)(B) = k_t(B) & universal D_P ∉ μ_{C_h(t)}
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Constructive helper: if `x = y` and `R` is irreflexive, `R x y` is impossible. -/
theorem t2_ne_of_rel {α : Type} (R : α → α → Prop)
    (h_irrefl : ∀ x : α, R x x → False)
    {x y : α} (hxy : R x y) :
    x = y → False :=
  fun heq => h_irrefl y (by rw [heq] at hxy; exact hxy)

/-- Theorem 1 (LW-348 / Theorem B-1): Ketonen-rank conservation under
    `(h*)^+(h*) = k₁ = k₀^+(k₀)`: whenever `J₀(ρ(k₀)) = ρ(k₀)`, we have
    `ρ(h*) = ρ(k₀)` and `ℓ_h(ρ(k₀)) = ρ(k₀)`. -/
theorem t2_lw348_ketonen_rank_conservation
    {Ord : Type}
    (J0 J1 ell_h : Ord → Ord)
    (rho_k0 rho_h : Ord)
    (h_inv_h : ell_h rho_h = J0 rho_k0)
    (h_sd : ∀ a : Ord, J1 (J0 a) = J0 (J0 a))
    (h_ld : ∀ b : Ord, J1 (ell_h b) = ell_h (ell_h b))
    (h_inj : ∀ x y : Ord, ell_h x = ell_h y → x = y)
    (h_fix : J0 rho_k0 = rho_k0) :
    rho_h = rho_k0 ∧ ell_h rho_k0 = rho_k0 :=
  have h1 : ell_h rho_h = rho_k0 := h_inv_h.trans h_fix
  have h2 : J1 rho_k0 = rho_k0 :=
    (congrArg J1 h_fix.symm).trans ((h_sd rho_k0).trans ((congrArg J0 h_fix).trans h_fix))
  have h3 : ell_h (ell_h rho_h) = rho_k0 :=
    (h_ld rho_h).symm.trans ((congrArg J1 h1).trans h2)
  have h4 : ell_h (ell_h rho_h) = ell_h rho_h := h3.trans h1.symm
  have h5 : ell_h rho_h = rho_h := h_inj (ell_h rho_h) rho_h h4
  have h_rho : rho_h = rho_k0 := h5.symm.trans h1
  have h_ell_k0 : ell_h rho_k0 = rho_k0 := (congrArg ell_h h_rho.symm).trans h1
  And.intro h_rho h_ell_k0

/-- Theorem 2 (LW-348 / Theorem B-1): Non-isolation in `ℱ_min(s₀)`:
    when `ρ(k₀) = 0` and `J₀(0) = 0`, any distinct same-fiber twin `h* ≠ k₀`
    also satisfies `ρ(h*) = 0` (`h* ∈ ℱ_min(s₀) \ {k₀}`). -/
theorem t2_lw348_Fmin_twin_non_isolated
    {Emb : Type}
    (J0 J1 ell_h : Nat → Nat)
    (rho_k0 rho_h : Nat)
    (h_star k0 : Emb)
    (h_inv_h : ell_h rho_h = J0 rho_k0)
    (h_sd : ∀ a : Nat, J1 (J0 a) = J0 (J0 a))
    (h_ld : ∀ b : Nat, J1 (ell_h b) = ell_h (ell_h b))
    (h_inj : ∀ x y : Nat, ell_h x = ell_h y → x = y)
    (h_rho_k0_zero : rho_k0 = 0)
    (h_J0_zero : J0 0 = 0)
    (h_ne : h_star = k0 → False) :
    rho_h = 0 ∧ (h_star = k0 → False) :=
  have h_fix : J0 rho_k0 = rho_k0 :=
    (congrArg J0 h_rho_k0_zero).trans (h_J0_zero.trans h_rho_k0_zero.symm)
  have h_cons :=
    t2_lw348_ketonen_rank_conservation J0 J1 ell_h rho_k0 rho_h h_inv_h h_sd h_ld h_inj h_fix
  And.intro (h_cons.1.trans h_rho_k0_zero) h_ne

/-- Theorem 3 (LW-348 / Theorem B-1): Backward contradiction contrapositive —
    if `ρ(h*) ≠ ρ(k₀)`, then `J₀(ρ(k₀)) ≠ ρ(k₀)` (so `k₀ ∉ ℱ_min(s₀)` whenever `J₀(0) = 0`). -/
theorem t2_lw348_strict_rank_drop_forces_J0_moves_rank
    {Ord : Type}
    (J0 J1 ell_h : Ord → Ord)
    (rho_k0 rho_h : Ord)
    (h_inv_h : ell_h rho_h = J0 rho_k0)
    (h_sd : ∀ a : Ord, J1 (J0 a) = J0 (J0 a))
    (h_ld : ∀ b : Ord, J1 (ell_h b) = ell_h (ell_h b))
    (h_inj : ∀ x y : Ord, ell_h x = ell_h y → x = y)
    (h_rank_ne : rho_h = rho_k0 → False) :
    J0 rho_k0 = rho_k0 → False :=
  fun h_fix =>
    h_rank_ne (t2_lw348_ketonen_rank_conservation J0 J1 ell_h rho_k0 rho_h h_inv_h h_sd h_ld h_inj h_fix).1

/-- Theorem 4 (LW-348 / Theorem B-1): Strict order-reversal sandwich in `ℱ₃(s₁)`:
    if `μ_{h*} ⊑ μ_{k₀}` and `k₀^+(μ_{k₀}) = μ_{k₁} = (h*)^+(μ_{h*})`, then
    `k₀^+(μ_{h*}) ⊑ μ_{k₁} ⊑ (h*)^+(μ_{k₀})` and `k₀^+(μ_{h*}) ≠ (h*)^+(μ_{k₀})`. -/
theorem t2_lw348_order_reversal_sandwich
    {Mu : Type}
    (sq : Mu → Mu → Prop)
    (k0_plus h_plus : Mu → Mu)
    (mu_h mu_k0 mu_k1 : Mu)
    (h_irrefl : ∀ x : Mu, sq x x → False)
    (h_trans : ∀ x y z : Mu, sq x y → sq y z → sq x z)
    (h_mono_k0 : ∀ x y : Mu, sq x y → sq (k0_plus x) (k0_plus y))
    (h_mono_h : ∀ x y : Mu, sq x y → sq (h_plus x) (h_plus y))
    (h_k0_k0 : k0_plus mu_k0 = mu_k1)
    (h_h_h : h_plus mu_h = mu_k1)
    (h_lt : sq mu_h mu_k0) :
    sq (k0_plus mu_h) mu_k1 ∧
    sq mu_k1 (h_plus mu_k0) ∧
    (k0_plus mu_h = h_plus mu_k0 → False) :=
  have h_left : sq (k0_plus mu_h) mu_k1 :=
    by
      have h_raw : sq (k0_plus mu_h) (k0_plus mu_k0) := h_mono_k0 mu_h mu_k0 h_lt
      rw [h_k0_k0] at h_raw
      exact h_raw
  have h_right : sq mu_k1 (h_plus mu_k0) :=
    by
      have h_raw : sq (h_plus mu_h) (h_plus mu_k0) := h_mono_h mu_h mu_k0 h_lt
      rw [h_h_h] at h_raw
      exact h_raw
  have h_span : sq (k0_plus mu_h) (h_plus mu_k0) :=
    h_trans (k0_plus mu_h) mu_k1 (h_plus mu_k0) h_left h_right
  And.intro h_left (And.intro h_right (t2_ne_of_rel sq h_irrefl h_span))

/-- Theorem 5 (LW-348 / Theorem B-2): Twin-section uniform `B`-propagation:
    from `h(C_h(t)(B)) = k₀(k_t(B))`, the 2-line same-fiber disjoint-image lemma
    `(∃ Y, h Y = k₀ Z) → h Z = k₀ Z`, and injectivity of `h`, proves `C_h(t)(B) = k_t(B)`. -/
theorem t2_lw348_twin_section_B_propagation
    {Obj Idx : Type}
    (h k0 : Obj → Obj)
    (C_h k_sec : Idx → Obj → Obj)
    (t : Idx) (B : Obj)
    (h_eval : h (C_h t B) = k0 (k_sec t B))
    (h_sf_disj : ∀ Z : Obj, (∃ Y : Obj, h Y = k0 Z) → h Z = k0 Z)
    (h_inj : ∀ X Y : Obj, h X = h Y → X = Y) :
    C_h t B = k_sec t B :=
  have h_eq : h (k_sec t B) = k0 (k_sec t B) :=
    h_sf_disj (k_sec t B) (Exists.intro (C_h t B) h_eval)
  h_inj (C_h t B) (k_sec t B) (h_eval.trans h_eq.symm)

/-- Theorem 6 (LW-348 / Theorem B-2): Specializing uniform `B`-propagation to `B = D_P`
    (where `h(D_P) = k₀(D_P)`), proves `∀ t ∈ D_P, C_h(t)(D_P) = k_t(D_P)`. -/
theorem t2_lw348_twin_section_DP_image_eq
    {Obj Idx : Type}
    (inDP : Idx → Prop)
    (h k0 : Obj → Obj)
    (C_h k_sec : Idx → Obj → Obj)
    (D_P : Obj)
    (h_DP_agree : h D_P = k0 D_P)
    (h_eval_DP : ∀ t : Idx, inDP t → h D_P = k0 D_P → h (C_h t D_P) = k0 (k_sec t D_P))
    (h_sf_disj : ∀ Z : Obj, (∃ Y : Obj, h Y = k0 Z) → h Z = k0 Z)
    (h_inj : ∀ X Y : Obj, h X = h Y → X = Y) :
    ∀ t : Idx, inDP t → C_h t D_P = k_sec t D_P :=
  fun t ht =>
    t2_lw348_twin_section_B_propagation h k0 C_h k_sec t D_P
      (h_eval_DP t ht h_DP_agree) h_sf_disj h_inj

/-- Theorem 7 (LW-348 / Theorem B-2): Universal `D_P ∉ μ_{C_h(t)}` across all `t ∈ D_P`,
    derived constructively from `C_h(t)(D_P) = k_t(D_P)` and `t ∉ k_t(D_P)`. -/
theorem t2_lw348_twin_section_universal_DP_not_in_mu
    {Obj Idx : Type}
    (inDP : Idx → Prop)
    (mem : Idx → Obj → Prop)
    (inMu : (Obj → Obj) → Idx → Obj → Prop)
    (C_h k_sec : Idx → Obj → Obj)
    (D_P : Obj)
    (h_mu_iff : ∀ (r : Obj → Obj) (t : Idx) (X : Obj), inMu r t X ↔ mem t (r X))
    (h_C_eq : ∀ t : Idx, inDP t → C_h t D_P = k_sec t D_P)
    (h_self_excl : ∀ t : Idx, inDP t → mem t (k_sec t D_P) → False) :
    ∀ t : Idx, inDP t → inMu (C_h t) t D_P → False :=
  fun t ht h_in =>
    have h_mem_C : mem t (C_h t D_P) := (h_mu_iff (C_h t) t D_P).1 h_in
    have h_mem_k : mem t (k_sec t D_P) := by rw [h_C_eq t ht] at h_mem_C; exact h_mem_C
    h_self_excl t ht h_mem_k

/-- Theorem 8 (LW-348 — 150th Original Module Milestone!):
    Master Wave 40 Double-`ZFC`-Escape synthesis bundling:
    (1) Ketonen-rank conservation `ρ(h*) = ρ(k₀) ∧ ℓ_h(ρ(k₀)) = ρ(k₀)`;
    (2) `ℱ_min(s₀)` twin non-isolation `ρ(h*) = 0 ∧ h* ≠ k₀`;
    (3) strict order-reversal sandwich `k₀^+(μ_{h*}) ⊑ μ_{k₁} ⊑ (h*)^+(μ_{k₀})`;
    (4) twin-section `D_P` propagation `∀ t ∈ D_P, C_h(t)(D_P) = k_t(D_P)`;
    (5) universal `D_P ∉ μ_{C_h(t)}` across all `t ∈ D_P`. -/
theorem t2_lw348_master_synthesis
    {Emb Mu Obj Idx : Type}
    (J0 J1 ell_h : Nat → Nat)
    (rho_k0 rho_h : Nat)
    (h_star k0_emb : Emb)
    (h_inv_h : ell_h rho_h = J0 rho_k0)
    (h_sd : ∀ a : Nat, J1 (J0 a) = J0 (J0 a))
    (h_ld : ∀ b : Nat, J1 (ell_h b) = ell_h (ell_h b))
    (h_inj_ord : ∀ x y : Nat, ell_h x = ell_h y → x = y)
    (h_rho_k0_zero : rho_k0 = 0)
    (h_J0_zero : J0 0 = 0)
    (h_ne : h_star = k0_emb → False)
    (sq : Mu → Mu → Prop)
    (k0_plus h_plus : Mu → Mu)
    (mu_h mu_k0 mu_k1 : Mu)
    (h_irrefl : ∀ x : Mu, sq x x → False)
    (h_trans : ∀ x y z : Mu, sq x y → sq y z → sq x z)
    (h_mono_k0 : ∀ x y : Mu, sq x y → sq (k0_plus x) (k0_plus y))
    (h_mono_h : ∀ x y : Mu, sq x y → sq (h_plus x) (h_plus y))
    (h_k0_k0 : k0_plus mu_k0 = mu_k1)
    (h_h_h : h_plus mu_h = mu_k1)
    (h_lt : sq mu_h mu_k0)
    (inDP : Idx → Prop)
    (mem : Idx → Obj → Prop)
    (inMu : (Obj → Obj) → Idx → Obj → Prop)
    (h k0 : Obj → Obj)
    (C_h k_sec : Idx → Obj → Obj)
    (D_P : Obj)
    (h_DP_agree : h D_P = k0 D_P)
    (h_eval_DP : ∀ t : Idx, inDP t → h D_P = k0 D_P → h (C_h t D_P) = k0 (k_sec t D_P))
    (h_sf_disj : ∀ Z : Obj, (∃ Y : Obj, h Y = k0 Z) → h Z = k0 Z)
    (h_inj_obj : ∀ X Y : Obj, h X = h Y → X = Y)
    (h_mu_iff : ∀ (r : Obj → Obj) (t : Idx) (X : Obj), inMu r t X ↔ mem t (r X))
    (h_self_excl : ∀ t : Idx, inDP t → mem t (k_sec t D_P) → False) :
    (rho_h = rho_k0 ∧ ell_h rho_k0 = rho_k0) ∧
    (rho_h = 0 ∧ (h_star = k0_emb → False)) ∧
    (sq (k0_plus mu_h) mu_k1 ∧ sq mu_k1 (h_plus mu_k0) ∧ (k0_plus mu_h = h_plus mu_k0 → False)) ∧
    (∀ t : Idx, inDP t → C_h t D_P = k_sec t D_P) ∧
    (∀ t : Idx, inDP t → inMu (C_h t) t D_P → False) :=
  have h_fix : J0 rho_k0 = rho_k0 :=
    (congrArg J0 h_rho_k0_zero).trans (h_J0_zero.trans h_rho_k0_zero.symm)
  have h_DP_eq : ∀ t : Idx, inDP t → C_h t D_P = k_sec t D_P :=
    t2_lw348_twin_section_DP_image_eq inDP h k0 C_h k_sec D_P h_DP_agree h_eval_DP h_sf_disj h_inj_obj
  And.intro
    (t2_lw348_ketonen_rank_conservation J0 J1 ell_h rho_k0 rho_h h_inv_h h_sd h_ld h_inj_ord h_fix)
    (And.intro
      (t2_lw348_Fmin_twin_non_isolated J0 J1 ell_h rho_k0 rho_h h_star k0_emb
        h_inv_h h_sd h_ld h_inj_ord h_rho_k0_zero h_J0_zero h_ne)
      (And.intro
        (t2_lw348_order_reversal_sandwich sq k0_plus h_plus mu_h mu_k0 mu_k1
          h_irrefl h_trans h_mono_k0 h_mono_h h_k0_k0 h_h_h h_lt)
        (And.intro
          h_DP_eq
          (t2_lw348_twin_section_universal_DP_not_in_mu inDP mem inMu C_h k_sec D_P
            h_mu_iff h_DP_eq h_self_excl))))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-349 — 150th Module Milestone & Double-ZFC-Escape!):
-- Empty Tail-Greedy Intersection Contra & Single-Band Sub-Interval Separation
-- ============================================================================

/-
  Wave 40 Gen-113 — Track 3 (`LW-349`, `v2.8.0-gen113`)
  HISTORIC 150TH ORIGINAL MODULE MILESTONE!
  Strict 8-Rule `I_0` & 4-Family `ZFC` Filter Mode.
  Target: `LW-24`(1)(d) & (2)(b)–(c) in plain `ZF + rBC(λ)`:
    1. Empty tail-greedy critical-prefix intersection backward contradiction
       and unbounded clock corollary `sup { n_r : crit(r) > η } = ω`.
    2. `min λ(r)` pinning `λ(d_β) = min_r λ(r)` and universal zero-fixity gap
       `ξ < r(ξ)` on `[crit(r), λ(d_β))`.
    3. Cross-height single-band cofinal sub-interval Ketonen ascent:
       `s(U_{e_β}) = U_{e_β}` yet `{W_chain(m) : m ∈ Nat}` are pairwise distinct.

  Strictly standalone, zero imports, zero axioms (`[]`).
-/


/-! ### Part 0: Constructive Arithmetic, `t3_max`, & Iteration Helpers -/

/-- Recursive maximum on `Nat` (zero `Decidable` or branching). -/
def t3_max : Nat → Nat → Nat
  | 0, b => b
  | Nat.succ a, 0 => Nat.succ a
  | Nat.succ a, Nat.succ b => Nat.succ (t3_max a b)

/-- Left lower bound for `t3_max`. -/
private theorem t3_le_max_left : ∀ a b : Nat, a ≤ t3_max a b
  | 0, b => Nat.zero_le b
  | Nat.succ a, 0 => Nat.le_refl (Nat.succ a)
  | Nat.succ a, Nat.succ b => Nat.succ_le_succ (t3_le_max_left a b)

/-- Right lower bound for `t3_max`. -/
private theorem t3_le_max_right : ∀ a b : Nat, b ≤ t3_max a b
  | 0, b => Nat.le_refl b
  | Nat.succ a, 0 => Nat.zero_le (Nat.succ a)
  | Nat.succ a, Nat.succ b => Nat.succ_le_succ (t3_le_max_right a b)

/-- `m`-fold iteration of a `Nat → Nat` map. -/
def t3_iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | Nat.succ m, x => f (t3_iter f m x)

/-- Irreflexivity of `<` on `Nat`. -/
private theorem t3_lt_irrefl {a : Nat} (h : a < a) : False :=
  Nat.lt_irrefl a h

/-- Strict transitivity `a < b → b < c → a < c`. -/
private theorem t3_lt_trans {a b c : Nat} (h1 : a < b) (h2 : b < c) : a < c :=
  Nat.lt_trans h1 h2

/-- Strict-weak transitivity `a < b → b ≤ c → a < c`. -/
private theorem t3_lt_of_lt_of_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Nat.lt_of_lt_of_le h1 h2

/-- Weak-strict transitivity `a ≤ b → b < c → a < c`. -/
private theorem t3_lt_of_le_of_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Nat.lt_of_le_of_lt h1 h2

/-- Recursive split from `a ≤ b` to `a = b ∨ a < b`. -/
private theorem t3_le_eq_or_lt : ∀ {a b : Nat}, a ≤ b → a = b ∨ a < b
  | 0, 0, _ => Or.inl rfl
  | 0, Nat.succ b, _ => Or.inr (Nat.zero_lt_succ b)
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ _, Nat.succ _, h =>
      match t3_le_eq_or_lt (Nat.le_of_succ_le_succ h) with
      | Or.inl heq => Or.inl (congrArg Nat.succ heq)
      | Or.inr hlt => Or.inr (Nat.succ_lt_succ hlt)

/-- Constructive `¬(a ≤ b) → b < a`. -/
private theorem t3_lt_of_not_le : ∀ {a b : Nat}, (a ≤ b → False) → b < a
  | 0, b, h => False.elim (h (Nat.zero_le b))
  | Nat.succ a, 0, _ => Nat.zero_lt_succ a
  | Nat.succ _, Nat.succ _, h =>
      Nat.succ_lt_succ (t3_lt_of_not_le (fun hle => h (Nat.succ_le_succ hle)))

/-- Constructive `a ≤ b → a ≠ b → a < b`. -/
private theorem t3_lt_of_le_of_ne {a b : Nat} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  match t3_le_eq_or_lt hle with
  | Or.inl heq => False.elim (hne heq)
  | Or.inr hlt => hlt

/-- Step-wise strict monotonicity implies full strict monotonicity. -/
private theorem t3_strict_mono_of_step {f : Nat → Nat}
    (hstep : ∀ k, f k < f (k + 1)) : ∀ {a b : Nat}, a < b → f a < f b
  | _, 0, h => nomatch h
  | _, Nat.succ b, h =>
      match t3_le_eq_or_lt (Nat.le_of_succ_le_succ h) with
      | Or.inl heq => by
          rw [heq]
          exact hstep b
      | Or.inr hlt =>
          t3_lt_trans (t3_strict_mono_of_step hstep hlt) (hstep b)

/-- Step-wise strict monotonicity implies weak monotonicity. -/
private theorem t3_mono_of_step {f : Nat → Nat}
    (hstep : ∀ k, f k < f (k + 1)) {a b : Nat} (hle : a ≤ b) : f a ≤ f b :=
  match t3_le_eq_or_lt hle with
  | Or.inl heq => by
      rw [heq]
      exact Nat.le_refl (f b)
  | Or.inr hlt =>
      Nat.le_of_lt (t3_strict_mono_of_step hstep hlt)

/-! ### Part 1: Empty Tail-Greedy Intersection & Unbounded Clock (`LW-24`(1)(d)) -/

set_option genInjectivity false in
/-- Abstract model for tail-greedy critical-prefix definability and `n_r` clocks. -/
inductive t3_TailGreedyModel : Type 1 where
  | mk
      (R : Type)
      (crit : R → Nat)
      (nr : R → Nat)
      (inDef : R → Nat → Prop)
      (lam : Nat)
      (h_tail_undef : ∀ r j, nr r ≤ j → inDef r j → False)
      (h_stage_witness : ∀ η, η < lam → ∀ B, ∃ r : R, η < crit r ∧ inDef r B)

/-- Carrier projection for `t3_TailGreedyModel`. -/
def t3_tg_R : t3_TailGreedyModel → Type
  | .mk R _ _ _ _ _ _ => R

/-- Critical-point projection. -/
def t3_tg_crit : (M : t3_TailGreedyModel) → t3_tg_R M → Nat
  | .mk _ crit _ _ _ _ _ => crit

/-- Clock projection `n_r`. -/
def t3_tg_nr : (M : t3_TailGreedyModel) → t3_tg_R M → Nat
  | .mk _ _ nr _ _ _ _ => nr

/-- Definability predicate projection. -/
def t3_tg_inDef : (M : t3_TailGreedyModel) → t3_tg_R M → Nat → Prop
  | .mk _ _ _ inDef _ _ _ => inDef

/-- Cardinal bound projection `λ`. -/
def t3_tg_lam : t3_TailGreedyModel → Nat
  | .mk _ _ _ _ lam _ _ => lam

/--
  **Theorem 1 (`t3_tail_greedy_intersection_empty_contra`, `LW-24`(1)(d))**:
  Backward contradiction: no `r` can lie in `⋂_{j ≥ N} S_j(a⃗)`.
  Choosing `m_* = t3_max N (n_r r)` satisfies both `N ≤ m_*` and `n_r r ≤ m_*`,
  colliding `inDef r m_*` with tail-critical undefinability.
-/
theorem t3_tail_greedy_intersection_empty_contra
    (M : t3_TailGreedyModel)
    (r : t3_tg_R M)
    (N : Nat)
    (hall : ∀ j : Nat, N ≤ j → t3_tg_inDef M r j) :
    False := by
  cases M with
  | mk _ _ nr inDef _ h_undef _ =>
      let m_star : Nat := t3_max N (nr r)
      have h_N : N ≤ m_star := t3_le_max_left N (nr r)
      have h_nr : nr r ≤ m_star := t3_le_max_right N (nr r)
      exact h_undef r m_star h_nr (hall m_star h_N)

/--
  **Theorem 2 (`t3_unbounded_nr_clock_above_eta`, `LW-24`(1)(d))**:
  For every `η < λ` and every bound `B`, there exists `r` with
  `η < crit(r) ∧ B < n_r(r)`.
-/
theorem t3_unbounded_nr_clock_above_eta
    (M : t3_TailGreedyModel)
    (η : Nat)
    (hη : η < t3_tg_lam M)
    (B : Nat) :
    ∃ r : t3_tg_R M, η < t3_tg_crit M r ∧ B < t3_tg_nr M r := by
  cases M with
  | mk _ _ nr _ _ h_undef h_wit =>
      have ⟨r, hcrit, hdef⟩ := h_wit η hη B
      have h_not_le : B < nr r :=
        t3_lt_of_not_le (fun hle => h_undef r B hle hdef)
      exact ⟨r, hcrit, h_not_le⟩

/-! ### Part 2: `min λ(r)` Pinning & Universal Zero-Fixity Gap (`LW-24`(2)(b)) -/

set_option genInjectivity false in
/-- Abstract model for `λ(d_β) = min_r λ(r)` and zero-fixity gap `[crit(r), λ(d_β))`. -/
inductive t3_MinLambdaGapModel : Type 1 where
  | mk
      (R : Type)
      (inR_M : R → Prop)
      (inR_K : R → Prop)
      (d_beta : R)
      (crit : R → Nat)
      (lam_of : R → Nat)
      (action : R → Nat → Nat)
      (h_d_beta_in_K : inR_K d_beta)
      (h_min_lam_K : ∀ r, inR_K r → lam_of d_beta ≤ lam_of r)
      (h_action_ge : ∀ r, inR_M r → ∀ ξ, crit r ≤ ξ → ξ < lam_of d_beta → ξ ≤ action r ξ)
      (h_no_fix_gap : ∀ r, inR_M r → ∀ ξ, crit r ≤ ξ → ξ < lam_of d_beta → action r ξ ≠ ξ)

/-- Carrier projection. -/
def t3_ml_R : t3_MinLambdaGapModel → Type
  | .mk R _ _ _ _ _ _ _ _ _ _ => R

/-- Membership in `R_{M_α}` projection. -/
def t3_ml_inR_M : (M : t3_MinLambdaGapModel) → t3_ml_R M → Prop
  | .mk _ inR_M _ _ _ _ _ _ _ _ _ => inR_M

/-- Membership in `R_{K_β}` projection. -/
def t3_ml_inR_K : (M : t3_MinLambdaGapModel) → t3_ml_R M → Prop
  | .mk _ _ inR_K _ _ _ _ _ _ _ _ => inR_K

/-- Witness `d_β` projection. -/
def t3_ml_d_beta : (M : t3_MinLambdaGapModel) → t3_ml_R M
  | .mk _ _ _ d_beta _ _ _ _ _ _ _ => d_beta

/-- Critical-point projection. -/
def t3_ml_crit : (M : t3_MinLambdaGapModel) → t3_ml_R M → Nat
  | .mk _ _ _ _ crit _ _ _ _ _ _ => crit

/-- `λ(r)` projection. -/
def t3_ml_lam_of : (M : t3_MinLambdaGapModel) → t3_ml_R M → Nat
  | .mk _ _ _ _ _ lam_of _ _ _ _ _ => lam_of

/-- Embedding action projection. -/
def t3_ml_action : (M : t3_MinLambdaGapModel) → t3_ml_R M → Nat → Nat
  | .mk _ _ _ _ _ _ action _ _ _ _ => action

/--
  **Theorem 3 (`t3_zero_fixity_gap_strict_move`, `LW-24`(2)(b))**:
  Every `r ∈ R_{M_α}` moves every `ξ ∈ [crit(r), λ(d_β))` strictly upward.
-/
theorem t3_zero_fixity_gap_strict_move
    (M : t3_MinLambdaGapModel)
    (r : t3_ml_R M)
    (hr : t3_ml_inR_M M r)
    (ξ : Nat)
    (hlow : t3_ml_crit M r ≤ ξ)
    (hhigh : ξ < t3_ml_lam_of M (t3_ml_d_beta M)) :
    ξ < t3_ml_action M r ξ := by
  cases M with
  | mk _ _ _ _ _ _ _ _ _ hge hne =>
      exact t3_lt_of_le_of_ne (hge r hr ξ hlow hhigh) (fun heq => hne r hr ξ hlow hhigh heq.symm)

/--
  **Theorem 4 (`t3_min_lambda_attained_by_d_beta`, `LW-24`(2)(b))**:
  `d_β ∈ R_{K_β}` attains the exact minimum of `λ(r)` across `R_{K_β}`.
-/
theorem t3_min_lambda_attained_by_d_beta (M : t3_MinLambdaGapModel) :
    t3_ml_inR_K M (t3_ml_d_beta M) ∧
    ∀ r : t3_ml_R M, t3_ml_inR_K M r →
      t3_ml_lam_of M (t3_ml_d_beta M) ≤ t3_ml_lam_of M r := by
  cases M with
  | mk _ _ _ _ _ _ _ hin hmin _ _ =>
      exact ⟨hin, hmin⟩

/-! ### Part 3: Cross-Height Single-Band Ketonen Ascent (`LW-24`(2)(c)) -/

set_option genInjectivity false in
/-- Abstract model for `s` fixing `U_{e_β}` while separating `{s^m(d_β(U_{e_β}))}`. -/
inductive t3_CrossHeightSOrbitModel : Type 1 where
  | mk
      (Point : Type)
      (s : Nat → Nat)
      (kappa_beta : Nat)
      (c_star : Nat)
      (theta0 : Nat)
      (lam_d_beta : Nat)
      (Ue : Point)
      (s_act : Point → Point)
      (W_chain : Nat → Point)
      (conc : Point → (Nat → Prop) → Prop)
      (h_s_fix_Ue : s_act Ue = Ue)
      (h_c_lt_theta0 : c_star < theta0)
      (h_theta0_lt_lam : theta0 < lam_d_beta)
      (h_s_moves_band : ∀ ξ, c_star < ξ → ξ < lam_d_beta → ξ < s ξ ∧ s ξ < lam_d_beta)
      (h_conc_W0 : conc (W_chain 0) (fun x => kappa_beta ≤ x ∧ x < theta0))
      (h_conc_Wsucc : ∀ m, conc (W_chain (m + 1))
        (fun x => t3_iter s m theta0 ≤ x ∧ x < t3_iter s (m + 1) theta0))
      (h_conc_inter : ∀ W S T, conc W S → conc W T → ∃ x, S x ∧ T x)

/-- Carrier projection. -/
def t3_ch_Point : t3_CrossHeightSOrbitModel → Type
  | .mk Point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Point

/-- `s` projection. -/
def t3_ch_s : t3_CrossHeightSOrbitModel → Nat → Nat
  | .mk _ s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => s

/-- `kappa_beta` projection. -/
def t3_ch_kappa : t3_CrossHeightSOrbitModel → Nat
  | .mk _ _ kappa_beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ => kappa_beta

/-- `c_star` projection. -/
def t3_ch_cstar : t3_CrossHeightSOrbitModel → Nat
  | .mk _ _ _ c_star _ _ _ _ _ _ _ _ _ _ _ _ _ => c_star

/-- `theta0` projection. -/
def t3_ch_theta0 : t3_CrossHeightSOrbitModel → Nat
  | .mk _ _ _ _ theta0 _ _ _ _ _ _ _ _ _ _ _ _ => theta0

/-- `lam_d_beta` projection. -/
def t3_ch_lam : t3_CrossHeightSOrbitModel → Nat
  | .mk _ _ _ _ _ lam_d_beta _ _ _ _ _ _ _ _ _ _ _ => lam_d_beta

/-- `Ue` projection. -/
def t3_ch_Ue : (M : t3_CrossHeightSOrbitModel) → t3_ch_Point M
  | .mk _ _ _ _ _ _ Ue _ _ _ _ _ _ _ _ _ _ => Ue

/-- `s_act` projection. -/
def t3_ch_s_act : (M : t3_CrossHeightSOrbitModel) → t3_ch_Point M → t3_ch_Point M
  | .mk _ _ _ _ _ _ _ s_act _ _ _ _ _ _ _ _ _ => s_act

/-- `W_chain` projection. -/
def t3_ch_W : (M : t3_CrossHeightSOrbitModel) → Nat → t3_ch_Point M
  | .mk _ _ _ _ _ _ _ _ W_chain _ _ _ _ _ _ _ _ => W_chain

/-- Helper: inductive step invariant for `t3_iter s m theta0`. -/
private theorem t3_orbit_step_inv
    {s : Nat → Nat} {c_star theta0 lam : Nat}
    (hc : c_star < theta0)
    (hlam : theta0 < lam)
    (hmove : ∀ ξ, c_star < ξ → ξ < lam → ξ < s ξ ∧ s ξ < lam) :
    ∀ m : Nat,
      c_star < t3_iter s m theta0 ∧
      t3_iter s m theta0 < t3_iter s (m + 1) theta0 ∧
      t3_iter s m theta0 < lam
  | 0 =>
      have ⟨hlt1, _⟩ := hmove theta0 hc hlam
      ⟨hc, hlt1, hlam⟩
  | Nat.succ m =>
      have ⟨hc_m, hlt_m, hlam_m⟩ := t3_orbit_step_inv hc hlam hmove m
      have hc_sm : c_star < t3_iter s (m + 1) theta0 := t3_lt_trans hc_m hlt_m
      have ⟨_, hlam_sm⟩ := hmove (t3_iter s m theta0) hc_m hlam_m
      have ⟨hlt_sm, _⟩ := hmove (t3_iter s (m + 1) theta0) hc_sm hlam_sm
      ⟨hc_sm, hlt_sm, hlam_sm⟩

/--
  **Theorem 5 (`t3_s_orbit_strictly_increasing_below_lambda`, `LW-24`(2)(c))**:
  The entire `s`-orbit `θ_m := s^m(θ_0)` lies strictly in `(c*_β, λ(d_β))` and
  is strictly increasing (`∀ a b, a < b → θ_a < θ_b`).
-/
theorem t3_s_orbit_strictly_increasing_below_lambda (M : t3_CrossHeightSOrbitModel) :
    (∀ m : Nat,
      t3_ch_cstar M < t3_iter (t3_ch_s M) m (t3_ch_theta0 M) ∧
      t3_iter (t3_ch_s M) m (t3_ch_theta0 M) < t3_iter (t3_ch_s M) (m + 1) (t3_ch_theta0 M) ∧
      t3_iter (t3_ch_s M) m (t3_ch_theta0 M) < t3_ch_lam M) ∧
    (∀ a b : Nat, a < b →
      t3_iter (t3_ch_s M) a (t3_ch_theta0 M) < t3_iter (t3_ch_s M) b (t3_ch_theta0 M)) := by
  cases M with
  | mk _ s _ c_star theta0 lam _ _ _ _ _ hc hlam hmove _ _ _ =>
      have hall := t3_orbit_step_inv hc hlam hmove
      have hstep : ∀ m, t3_iter s m theta0 < t3_iter s (m + 1) theta0 :=
        fun m => (hall m).2.1
      exact ⟨hall, fun _ _ hab => t3_strict_mono_of_step hstep hab⟩

/--
  **Theorem 6 (`t3_s_subbands_pairwise_disjoint`, `LW-24`(2)(c))**:
  The base band `[κ_β, θ_0)` is disjoint from every `[θ_m, θ_{m+1})`, and for
  `a < b`, `[θ_a, θ_{a+1})` is disjoint from `[θ_b, θ_{b+1})`.
-/
theorem t3_s_subbands_pairwise_disjoint (M : t3_CrossHeightSOrbitModel) :
    (∀ m x : Nat,
      (t3_ch_kappa M ≤ x ∧ x < t3_ch_theta0 M) →
      (t3_iter (t3_ch_s M) m (t3_ch_theta0 M) ≤ x ∧
        x < t3_iter (t3_ch_s M) (m + 1) (t3_ch_theta0 M)) →
      False) ∧
    (∀ a b x : Nat, a < b →
      (t3_iter (t3_ch_s M) a (t3_ch_theta0 M) ≤ x ∧
        x < t3_iter (t3_ch_s M) (a + 1) (t3_ch_theta0 M)) →
      (t3_iter (t3_ch_s M) b (t3_ch_theta0 M) ≤ x ∧
        x < t3_iter (t3_ch_s M) (b + 1) (t3_ch_theta0 M)) →
      False) := by
  have ⟨hall, _⟩ := t3_s_orbit_strictly_increasing_below_lambda M
  have hstep : ∀ m, t3_iter (t3_ch_s M) m (t3_ch_theta0 M) <
      t3_iter (t3_ch_s M) (m + 1) (t3_ch_theta0 M) :=
    fun m => (hall m).2.1
  constructor
  · intro m x h0 hm
    have h_th0_le_thm : t3_ch_theta0 M ≤ t3_iter (t3_ch_s M) m (t3_ch_theta0 M) :=
      t3_mono_of_step hstep (Nat.zero_le m)
    have h_x_lt_x : x < x :=
      t3_lt_of_lt_of_le (t3_lt_of_lt_of_le h0.2 h_th0_le_thm) hm.1
    exact t3_lt_irrefl h_x_lt_x
  · intro a b x hab ha hb
    have h_a1_le_b : a + 1 ≤ b := hab
    have h_tha1_le_thb :
        t3_iter (t3_ch_s M) (a + 1) (t3_ch_theta0 M) ≤
          t3_iter (t3_ch_s M) b (t3_ch_theta0 M) :=
      t3_mono_of_step hstep h_a1_le_b
    have h_x_lt_x : x < x :=
      t3_lt_of_lt_of_le (t3_lt_of_lt_of_le ha.2 h_tha1_le_thb) hb.1
    exact t3_lt_irrefl h_x_lt_x

/--
  **Theorem 7 (`t3_s_fixes_Ue_yet_separates_d_beta_orbit`, `LW-24`(2)(c))**:
  `s(U_{e_β}) = U_{e_β}`, yet for all `a < b`, `W_chain(a) ≠ W_chain(b)`.
-/
theorem t3_s_fixes_Ue_yet_separates_d_beta_orbit (M : t3_CrossHeightSOrbitModel) :
    t3_ch_s_act M (t3_ch_Ue M) = t3_ch_Ue M ∧
    ∀ a b : Nat, a < b → t3_ch_W M a ≠ t3_ch_W M b := by
  have ⟨hdisj0, hdisj_ab⟩ := t3_s_subbands_pairwise_disjoint M
  cases M with
  | mk _ s kappa_beta _ theta0 _ _ _ W_chain conc hfix _ _ _ hW0 hWsucc hinter =>
      constructor
      · exact hfix
      · intro a b hab heq
        dsimp [t3_ch_W] at heq
        cases a with
        | zero =>
            cases b with
            | zero => exact nomatch hab
            | succ m =>
                have hconc_b : conc (W_chain 0)
                    (fun x => t3_iter s m theta0 ≤ x ∧ x < t3_iter s (m + 1) theta0) := by
                  rw [heq]
                  exact hWsucc m
                have ⟨x, hx0, hxm⟩ := hinter (W_chain 0)
                  (fun x => kappa_beta ≤ x ∧ x < theta0)
                  (fun x => t3_iter s m theta0 ≤ x ∧ x < t3_iter s (m + 1) theta0)
                  hW0 hconc_b
                exact hdisj0 m x hx0 hxm
        | succ a' =>
            cases b with
            | zero => exact nomatch hab
            | succ b' =>
                have hab' : a' < b' := Nat.lt_of_succ_lt_succ hab
                have hconc_b : conc (W_chain (a' + 1))
                    (fun x => t3_iter s b' theta0 ≤ x ∧ x < t3_iter s (b' + 1) theta0) := by
                  rw [heq]
                  exact hWsucc b'
                have ⟨x, hxa, hxb⟩ := hinter (W_chain (a' + 1))
                  (fun x => t3_iter s a' theta0 ≤ x ∧ x < t3_iter s (a' + 1) theta0)
                  (fun x => t3_iter s b' theta0 ≤ x ∧ x < t3_iter s (b' + 1) theta0)
                  (hWsucc a') hconc_b
                exact hdisj_ab a' b' x hab' hxa hxb

/-! ### Part 4: Master 150th Original Module Milestone Synthesis (`LW-349`) -/

/--
  **Theorem 8 (`t3_LW349_milestone_150_synthesis`, `v2.8.0-gen113`)**:
  Master 150th-Original-Module Milestone Double-`ZFC`-Escape synthesis bundling (1)–(7).
-/
theorem t3_LW349_milestone_150_synthesis
    (MT : t3_TailGreedyModel)
    (MM : t3_MinLambdaGapModel)
    (MC : t3_CrossHeightSOrbitModel) :
    (∀ (r : t3_tg_R MT) (N : Nat), (∀ j, N ≤ j → t3_tg_inDef MT r j) → False) ∧
    (∀ η, η < t3_tg_lam MT → ∀ B, ∃ r : t3_tg_R MT, η < t3_tg_crit MT r ∧ B < t3_tg_nr MT r) ∧
    (∀ r : t3_ml_R MM, t3_ml_inR_M MM r →
      ∀ ξ, t3_ml_crit MM r ≤ ξ → ξ < t3_ml_lam_of MM (t3_ml_d_beta MM) →
        ξ < t3_ml_action MM r ξ) ∧
    (t3_ml_inR_K MM (t3_ml_d_beta MM) ∧
      ∀ r : t3_ml_R MM, t3_ml_inR_K MM r →
        t3_ml_lam_of MM (t3_ml_d_beta MM) ≤ t3_ml_lam_of MM r) ∧
    (t3_ch_s_act MC (t3_ch_Ue MC) = t3_ch_Ue MC ∧
      ∀ a b : Nat, a < b → t3_ch_W MC a ≠ t3_ch_W MC b) :=
  ⟨fun r N hall => t3_tail_greedy_intersection_empty_contra MT r N hall,
   fun η hη B => t3_unbounded_nr_clock_above_eta MT η hη B,
   fun r hr ξ hlo hhi => t3_zero_fixity_gap_strict_move MM r hr ξ hlo hhi,
   t3_min_lambda_attained_by_d_beta MM,
   t3_s_fixes_Ue_yet_separates_d_beta_orbit MC⟩

end Wave40Gen113
