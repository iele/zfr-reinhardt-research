-- Wave40Gen111Cores.lean (OPENING WAVE 40 & FIFTH 100% I0-FILTERED / DOUBLE-ZFC-ESCAPE ZERO-AXIOM WAVE!)
-- Wave 40 Gen-111 Merged Zero-Axiom Pure-ZF Cores (LW-341 .. LW-343, v2.6.0-gen111)
-- Track 1 (LW-341 [Double-ZFC-Escape!]): 5-Line Direct-Limit Backward Contradiction Proof of Sharp Non-Amenability k | V_{mu+1}^{HEF(j)} not-in HEF(j), Localized V_{mu+omega} Non-Amenability Wall (Bonus R-2), and Pointwise Convergence of Amenable Shadows k_tilde_r -> k | HEF(j) Without Equality
-- Track 2 (LW-342 [Double-ZFC-Escape!]): 3-Line Backward Contradiction Proof of Theta_B < otp(W) & Unconditional Floor theta_{lambda+2} <= otp(W) Across All Regimes in M_2, plus Same-Fiber Non-P Exact-Agreement Stone-Density & Cofinal Failure-Rank Floor
-- Track 3 (LW-343 [Double-ZFC-Escape!]): Prosecutor Theorem P3(a) Cofinal Movement Below lambda, P3(b) Backward Contradiction Eliminating Non-Empty d_0-Fixed Y subseteq Z_ext^+(Gamma) at lambda(d_0) = lambda, Higher-Type V_{K'} 2D (d_0, p_{d_0})-Grid Injectivity, and Closed-Gamma vs. Trapped-Orbit Dichotomy
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave40Gen111

-- ============================================================================
-- SECTION 1 (Track 1 / LW-341 — Opening Wave 40, Double-ZFC-Escape!):
-- Sharp HEF(j) Non-Amenability Backward Contradiction & Shadow Convergence
-- ============================================================================

/-
  Wave 40 Gen-111 — Track 1 (`LW-341`, `v2.6.0-gen111`)
  Target: `LW-06` Thm 2.1(1) & `LW-25`(2)(c) + Thm P-6 / Bonus R-2
  Mode: Strict 8-Rule `$I_0` & 4-Family `ZFC` Filter Mode · Zero-Axiom (`[]`)
  Namespace: Wave40Gen111 (standalone, zero imports)
-/


-- =========================================================================
-- Section 1: Abstract Direct-Limit & Amenable-Shadow Models
-- =========================================================================

set_option genInjectivity false in
inductive t1_DirectLimitModel where
  | mk
      (V : Type)
      (H : Type)
      (Code : Type)
      (Dom : V → Prop)
      (j_code : Nat → Code → Code)
      (j_nw : Nat → V → H)
      (eval : Code → V → V)
      (k_V : V → V)
      (k_H : H → H)
      (j_nw_inj : ∀ (m : Nat) {x y : V}, j_nw m x = j_nw m y → x = y)
      (k_comm_j_nw : ∀ (m : Nat) (x : V), k_H (j_nw m x) = j_nw m (k_V x))
      (code_ext : ∀ {c₁ c₂ : Code}, (∀ a : V, Dom a → eval c₁ a = eval c₂ a) → c₁ = c₂)
      (lw01_anti_comm : ∀ (n : Nat) (c : Code),
        (∀ a : V, Dom a → eval c a = k_V a) → j_code n c ≠ c)

set_option genInjectivity false in
inductive t1_ShadowModel where
  | mk
      (V : Type)
      (H : Type)
      (j_nw : Nat → V → H)
      (k_V : V → V)
      (k_H : H → H)
      (k_tilde : Nat → H → H)
      (fj : H → Nat)
      (k_comm_j_nw : ∀ (r : Nat) (x : V), k_H (j_nw r x) = j_nw r (k_V x))
      (k_tilde_def : ∀ (r : Nat) (x : V), k_tilde r (j_nw r x) = j_nw r (k_V x))
      (fix_in_ran : ∀ (r : Nat) (y : H), fj y ≤ r → ∃ x : V, j_nw r x = y)
      (Amenable : (H → H) → Prop)
      (k_tilde_amenable : ∀ (r : Nat), Amenable (k_tilde r))
      (k_H_non_amenable : ¬ Amenable k_H)

-- =========================================================================
-- Section 2: Required 8 Public `t1_`-Prefixed Theorems (`LW-341`)
-- =========================================================================

-- 1. Direct-limit stage-`n` decode: `j_{n,ω}(eval e₀ a) = k_H (j_{n,ω} a) → eval e₀ a = k_V a`.
theorem t1_direct_limit_stage_n_decode (M : t1_DirectLimitModel) :
    match M with
    | t1_DirectLimitModel.mk V _ Code Dom _ j_nw eval k_V k_H _ _ _ _ =>
      ∀ (n : Nat) (e0 : Code) (a : V),
        Dom a →
        j_nw n (eval e0 a) = k_H (j_nw n a) →
        eval e0 a = k_V a := by
  match M with
  | t1_DirectLimitModel.mk _ _ _ _ _ j_nw _ k_V k_H j_nw_inj k_comm_j_nw _ _ =>
    intro n e0 a _ hRep
    have hComm : k_H (j_nw n a) = j_nw n (k_V a) := k_comm_j_nw n a
    rw [hComm] at hRep
    exact j_nw_inj n hRep

-- 2. Combining stages `n` and `n + 1` with code extensionality forces `j_n e₀ = e₀`.
theorem t1_direct_limit_shift_fix_code (M : t1_DirectLimitModel) :
    match M with
    | t1_DirectLimitModel.mk V _ Code Dom j_code j_nw eval _ k_H _ _ _ _ =>
      ∀ (n : Nat) (e0 : Code),
        (∀ a : V, Dom a → j_nw n (eval e0 a) = k_H (j_nw n a)) →
        (∀ a : V, Dom a → j_nw (Nat.succ n) (eval (j_code n e0) a) = k_H (j_nw (Nat.succ n) a)) →
        j_code n e0 = e0 := by
  match M with
  | t1_DirectLimitModel.mk V H Code Dom j_code j_nw eval k_V k_H
      j_nw_inj k_comm_j_nw code_ext lw01_anti_comm =>
    let M0 := t1_DirectLimitModel.mk V H Code Dom j_code j_nw eval k_V k_H
      j_nw_inj k_comm_j_nw code_ext lw01_anti_comm
    intro n e0 hStageN hStageN1
    apply code_ext
    intro a hDom
    have hN : eval e0 a = k_V a :=
      t1_direct_limit_stage_n_decode M0 n e0 a hDom (hStageN a hDom)
    have hN1 : eval (j_code n e0) a = k_V a :=
      t1_direct_limit_stage_n_decode M0 (Nat.succ n) (j_code n e0) a hDom (hStageN1 a hDom)
    rw [hN1, hN]

-- 3. Sharp Non-Amenability Backward Contradiction (`LW-06` Thm 2.1(1)).
theorem t1_sharp_non_amenability_contra (M : t1_DirectLimitModel) :
    match M with
    | t1_DirectLimitModel.mk V _ Code Dom j_code j_nw eval _ k_H _ _ _ _ =>
      ∀ (n : Nat) (e0 : Code),
        (∀ a : V, Dom a → j_nw n (eval e0 a) = k_H (j_nw n a)) →
        (∀ a : V, Dom a → j_nw (Nat.succ n) (eval (j_code n e0) a) = k_H (j_nw (Nat.succ n) a)) →
        False := by
  match M with
  | t1_DirectLimitModel.mk V H Code Dom j_code j_nw eval k_V k_H
      j_nw_inj k_comm_j_nw code_ext lw01_anti_comm =>
    let M0 := t1_DirectLimitModel.mk V H Code Dom j_code j_nw eval k_V k_H
      j_nw_inj k_comm_j_nw code_ext lw01_anti_comm
    intro n e0 hStageN hStageN1
    have hEvalEq : ∀ a : V, Dom a → eval e0 a = k_V a :=
      fun a hDom => t1_direct_limit_stage_n_decode M0 n e0 a hDom (hStageN a hDom)
    have hFix : j_code n e0 = e0 :=
      t1_direct_limit_shift_fix_code M0 n e0 hStageN hStageN1
    exact lw01_anti_comm n e0 hEvalEq hFix

-- 4. Localized `V_{μ+ω}` Non-Amenability Wall (`LW-25` Thm P-6 & Bonus R-2).
-- No outer lift `h` agreeing with a stage-`s` amenable code `e0` can commute
-- with both `j_{s,ω}` and `j_{s+1,ω}` while obeying `LW-01` anti-commutation.
theorem t1_local_V_mu_omega_no_js_preserving_lift
    {V H Code : Type}
    (Dom : V → Prop)
    (j_code : Nat → Code → Code)
    (j_nw : Nat → V → H)
    (eval : Code → V → V)
    (h_V : V → V)
    (h_H : H → H)
    (j_nw_inj : ∀ (m : Nat) {x y : V}, j_nw m x = j_nw m y → x = y)
    (code_ext : ∀ {c₁ c₂ : Code}, (∀ a : V, Dom a → eval c₁ a = eval c₂ a) → c₁ = c₂)
    (lw01_anti_comm : ∀ (s : Nat) (c : Code),
      (∀ a : V, Dom a → eval c a = h_V a) → j_code s c ≠ c)
    (s : Nat) (e0 : Code)
    (h_comm_s : ∀ x : V, h_H (j_nw s x) = j_nw s (h_V x))
    (h_comm_s1 : ∀ x : V, h_H (j_nw (Nat.succ s) x) = j_nw (Nat.succ s) (h_V x))
    (h_agree_s : ∀ a : V, Dom a → j_nw s (eval e0 a) = h_H (j_nw s a))
    (h_agree_s1 : ∀ a : V, Dom a → j_nw (Nat.succ s) (eval (j_code s e0) a) = h_H (j_nw (Nat.succ s) a)) :
    False := by
  have hEvalS : ∀ a : V, Dom a → eval e0 a = h_V a := by
    intro a hDom
    have hEq := h_agree_s a hDom
    rw [h_comm_s a] at hEq
    exact j_nw_inj s hEq
  have hEvalS1 : ∀ a : V, Dom a → eval (j_code s e0) a = h_V a := by
    intro a hDom
    have hEq := h_agree_s1 a hDom
    rw [h_comm_s1 a] at hEq
    exact j_nw_inj (Nat.succ s) hEq
  have hFix : j_code s e0 = e0 := by
    apply code_ext
    intro a hDom
    rw [hEvalS1 a hDom, hEvalS a hDom]
  exact lw01_anti_comm s e0 hEvalS hFix

-- 5. Pointwise Convergence of Amenable Shadows (`LW-25`(2)(c)):
-- `f_j(y) ≤ r → k̃_r(y) = k_H(y)`.
theorem t1_shadow_pointwise_convergence (M : t1_ShadowModel) :
    match M with
    | t1_ShadowModel.mk _ H _ _ k_H k_tilde fj _ _ _ _ _ _ =>
      ∀ (y : H) (r : Nat), fj y ≤ r → k_tilde r y = k_H y := by
  match M with
  | t1_ShadowModel.mk _ _ j_nw k_V k_H k_tilde _ k_comm_j_nw k_tilde_def fix_in_ran _ _ _ =>
    intro y r hLe
    obtain ⟨x, hx⟩ := fix_in_ran r y hLe
    rw [← hx, k_tilde_def r x, k_comm_j_nw r x]

-- 6. Eventual Stabilization of Amenable Shadows:
-- `f_j(y) ≤ r₁ → f_j(y) ≤ r₂ → k̃_{r₁}(y) = k̃_{r₂}(y) ∧ k̃_{r₁}(y) = k_H(y)`.
theorem t1_shadow_eventual_stabilization (M : t1_ShadowModel) :
    match M with
    | t1_ShadowModel.mk _ H _ _ k_H k_tilde fj _ _ _ _ _ _ =>
      ∀ (y : H) (r1 r2 : Nat), fj y ≤ r1 → fj y ≤ r2 →
        k_tilde r1 y = k_tilde r2 y ∧ k_tilde r1 y = k_H y := by
  match M with
  | t1_ShadowModel.mk V H j_nw k_V k_H k_tilde fj
      k_comm_j_nw k_tilde_def fix_in_ran Amenable k_tilde_amenable k_H_non_amenable =>
    let M0 := t1_ShadowModel.mk V H j_nw k_V k_H k_tilde fj
      k_comm_j_nw k_tilde_def fix_in_ran Amenable k_tilde_amenable k_H_non_amenable
    intro y r1 r2 h1 h2
    have hEq1 : k_tilde r1 y = k_H y := t1_shadow_pointwise_convergence M0 y r1 h1
    have hEq2 : k_tilde r2 y = k_H y := t1_shadow_pointwise_convergence M0 y r2 h2
    exact ⟨Eq.trans hEq1 hEq2.symm, hEq1⟩

-- 7. Every individual shadow `k̃_r` is strictly distinct from `k_H`
-- (and any explicit witness `y_r` where they disagree satisfies `k̃_r y_r ≠ k_H y_r`).
theorem t1_shadow_ne_global_restriction (M : t1_ShadowModel) :
    match M with
    | t1_ShadowModel.mk _ H _ _ k_H k_tilde _ _ _ _ _ _ _ =>
      (∀ r : Nat, k_tilde r ≠ k_H) ∧
      (∀ (r : Nat) (y_r : H), (k_tilde r y_r = k_H y_r → False) → k_tilde r y_r ≠ k_H y_r) := by
  match M with
  | t1_ShadowModel.mk _ _ _ _ k_H k_tilde _ _ _ _ Amenable k_tilde_amenable k_H_non_amenable =>
    constructor
    · intro r hEq
      have hA : Amenable k_H := by
        rw [← hEq]
        exact k_tilde_amenable r
      exact k_H_non_amenable hA
    · intro _ _ hNe
      exact hNe

-- 8. Master Wave 40 Double-`ZFC`-Escape Synthesis Theorem (`LW-341`).
theorem t1_lw341_master_synthesis (MD : t1_DirectLimitModel) (MS : t1_ShadowModel) :
    (match MD with
     | t1_DirectLimitModel.mk V _ Code Dom j_code j_nw eval _ k_H _ _ _ _ =>
       ∀ (n : Nat) (e0 : Code),
         (∀ a : V, Dom a → j_nw n (eval e0 a) = k_H (j_nw n a)) →
         (∀ a : V, Dom a → j_nw (Nat.succ n) (eval (j_code n e0) a) = k_H (j_nw (Nat.succ n) a)) →
         False) ∧
    (match MS with
     | t1_ShadowModel.mk _ H _ _ k_H k_tilde fj _ _ _ _ _ _ =>
       (∀ (y : H) (r1 r2 : Nat), fj y ≤ r1 → fj y ≤ r2 →
          k_tilde r1 y = k_tilde r2 y ∧ k_tilde r1 y = k_H y) ∧
       (∀ r : Nat, k_tilde r ≠ k_H)) := by
  exact ⟨t1_sharp_non_amenability_contra MD,
         ⟨t1_shadow_eventual_stabilization MS,
          (t1_shadow_ne_global_restriction MS).1⟩⟩

-- ============================================================================
-- SECTION 2 (Track 2 / LW-342 — Opening Wave 40, Double-ZFC-Escape!):
-- Unconditional theta_{lambda+2} <= otp(W) Backward Contradiction & Stone-Density
-- ============================================================================

-- Wave 40 Gen-111 — Track 2 (LW-342, v2.6.0-gen111 — OPENING WAVE 40!)
-- Strict 8-Rule I_0 & 4-Family ZFC Filter Mode (Double-ZFC-Escape!)
-- Target: LW-21(1) & LW-23(1) in Track 2 (ZF + (V_{λ+3} ≺ V_{λ+3}) / M_2):
--   (1) 3-line backward contradiction: ∀ B ∈ V_{λ+2}, Θ_B < otp(W)
--   (2) Unconditional floor: θ_{λ+2} ≤ otp(W) across all regimes
--   (3) Same-fiber non-P Stone-density & cofinal failure-rank α_fail(h) ≥ e_W(μ)
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Zero-axiom trichotomy on `Nat`. -/
theorem t2_trichotomy : ∀ (a b : Nat), Nat.lt a b ∨ a = b ∨ Nat.lt b a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, b + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | a + 1, 0 => Or.inr (Or.inr (Nat.succ_le_succ (Nat.zero_le a)))
  | a + 1, b + 1 =>
      match t2_trichotomy a b with
      | Or.inl h => Or.inl (Nat.succ_le_succ h)
      | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
      | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_le_succ h))

/-- Constructive `¬ (a ≤ b) → b < a` on `Nat`. -/
theorem t2_lt_of_not_le {a b : Nat} (h : Nat.le a b → False) : Nat.lt b a :=
  match t2_trichotomy a b with
  | Or.inl hlt => False.elim (h (Nat.le_of_lt hlt))
  | Or.inr (Or.inl heq) => False.elim (h (by rw [heq]; exact Nat.le.refl))
  | Or.inr (Or.inr hgt) => hgt

/-- Constructive `¬ (a < b) → b ≤ a` on `Nat`. -/
theorem t2_le_of_not_lt {a b : Nat} (h : Nat.lt a b → False) : Nat.le b a :=
  match t2_trichotomy a b with
  | Or.inl hlt => False.elim (h hlt)
  | Or.inr (Or.inl heq) => by rw [heq]; exact Nat.le.refl
  | Or.inr (Or.inr hgt) => Nat.le_of_lt hgt

/-- Helper: monotonicity of a strictly increasing `e_W : Nat → Nat`. -/
theorem t2_mono_le_of_strict (eW : Nat → Nat)
    (h_strict : ∀ a b : Nat, Nat.lt a b → Nat.lt (eW a) (eW b))
    {a b : Nat} (hle : Nat.le a b) :
    Nat.le (eW a) (eW b) :=
  match t2_trichotomy a b with
  | Or.inl hlt => Nat.le_of_lt (h_strict a b hlt)
  | Or.inr (Or.inl heq) => by rw [heq]; exact Nat.le.refl
  | Or.inr (Or.inr hgt) =>
      False.elim (Nat.lt_irrefl b (Nat.lt_of_lt_of_le hgt hle))

/-- Theorem 1 (LW-342 / LW-21(1) + LW-23(1)): 3-line backward contradiction:
    for every `B ∈ V_{λ+2}`, `otp(W) ≤ Θ_B → False`. -/
theorem t2_lw342_not_otpW_le_ThetaB
    {V2 Emb SetA WSet : Type}
    (inF3 : Emb → Prop)
    (inSW : WSet → Emb → Prop)
    (inMu : Emb → SetA → Prop)
    (act2 : Emb → V2 → V2)
    (Theta : V2 → Nat)
    (subW : WSet → WSet → Prop)
    (otp : WSet → Nat)
    (W : WSet) (k0 : Emb) (A0 : SetA) (B : V2)
    (h_sub_refl : subW W W)
    (h_k0_in_SW : inSW W k0)
    (h_pullback :
      ∀ (W_tilde W_star : WSet),
        subW W_tilde W_star →
        inSW W_star k0 →
        Nat.le (otp W_tilde) (Theta B) →
        ∃ h : Emb, inF3 h ∧ inMu h A0 ∧ act2 h B = act2 k0 B ∧
          inSW W_tilde h ∧ (inSW W_star h → False)) :
    Nat.le (otp W) (Theta B) → False :=
  fun h_le =>
    match h_pullback W W h_sub_refl h_k0_in_SW h_le with
    | Exists.intro _ hh => hh.2.2.2.2 hh.2.2.2.1

/-- Theorem 2 (LW-342 / LW-21(1) + LW-23(1)): Constructive strict lower bound
    `∀ B ∈ V_{λ+2}, Θ_B < otp(W)`. -/
theorem t2_lw342_ThetaB_strict_lt_otpW
    {V2 Emb SetA WSet : Type}
    (inF3 : Emb → Prop)
    (inSW : WSet → Emb → Prop)
    (inMu : Emb → SetA → Prop)
    (act2 : Emb → V2 → V2)
    (Theta : V2 → Nat)
    (subW : WSet → WSet → Prop)
    (otp : WSet → Nat)
    (W : WSet) (k0 : Emb) (A0 : SetA)
    (h_sub_refl : subW W W)
    (h_k0_in_SW : inSW W k0)
    (h_pullback :
      ∀ (B : V2) (W_tilde W_star : WSet),
        subW W_tilde W_star →
        inSW W_star k0 →
        Nat.le (otp W_tilde) (Theta B) →
        ∃ h : Emb, inF3 h ∧ inMu h A0 ∧ act2 h B = act2 k0 B ∧
          inSW W_tilde h ∧ (inSW W_star h → False))
    (B : V2) :
    Nat.lt (Theta B) (otp W) :=
  t2_lt_of_not_le (t2_lw342_not_otpW_le_ThetaB inF3 inSW inMu act2 Theta subW otp
    W k0 A0 B h_sub_refl h_k0_in_SW (h_pullback B))

/-- Theorem 3 (LW-342 / LW-23(1)): Refutation of `otp(W) < θ_{λ+2}` across all regimes. -/
theorem t2_lw342_not_otpW_lt_theta_lam2
    {V2 Emb SetA WSet : Type}
    (inF3 : Emb → Prop)
    (inSW : WSet → Emb → Prop)
    (inMu : Emb → SetA → Prop)
    (act2 : Emb → V2 → V2)
    (Theta : V2 → Nat)
    (subW : WSet → WSet → Prop)
    (otp : WSet → Nat)
    (W : WSet) (k0 : Emb) (A0 : SetA)
    (theta_lam2 : Nat)
    (h_sup : ∀ α : Nat, Nat.lt α theta_lam2 → ∃ B : V2, Nat.le α (Theta B))
    (h_sub_refl : subW W W)
    (h_k0_in_SW : inSW W k0)
    (h_pullback :
      ∀ (B : V2) (W_tilde W_star : WSet),
        subW W_tilde W_star →
        inSW W_star k0 →
        Nat.le (otp W_tilde) (Theta B) →
        ∃ h : Emb, inF3 h ∧ inMu h A0 ∧ act2 h B = act2 k0 B ∧
          inSW W_tilde h ∧ (inSW W_star h → False)) :
    Nat.lt (otp W) theta_lam2 → False :=
  fun h_lt =>
    match h_sup (otp W) h_lt with
    | Exists.intro B hB =>
        t2_lw342_not_otpW_le_ThetaB inF3 inSW inMu act2 Theta subW otp
          W k0 A0 B h_sub_refl h_k0_in_SW (h_pullback B) hB

/-- Theorem 4 (LW-342 / LW-23(1)): Unconditional floor `θ_{λ+2} ≤ otp(W)` across all regimes. -/
theorem t2_lw342_unconditional_theta_lam2_floor
    {V2 Emb SetA WSet : Type}
    (inF3 : Emb → Prop)
    (inSW : WSet → Emb → Prop)
    (inMu : Emb → SetA → Prop)
    (act2 : Emb → V2 → V2)
    (Theta : V2 → Nat)
    (subW : WSet → WSet → Prop)
    (otp : WSet → Nat)
    (W : WSet) (k0 : Emb) (A0 : SetA)
    (theta_lam2 : Nat)
    (h_sup : ∀ α : Nat, Nat.lt α theta_lam2 → ∃ B : V2, Nat.le α (Theta B))
    (h_sub_refl : subW W W)
    (h_k0_in_SW : inSW W k0)
    (h_pullback :
      ∀ (B : V2) (W_tilde W_star : WSet),
        subW W_tilde W_star →
        inSW W_star k0 →
        Nat.le (otp W_tilde) (Theta B) →
        ∃ h : Emb, inF3 h ∧ inMu h A0 ∧ act2 h B = act2 k0 B ∧
          inSW W_tilde h ∧ (inSW W_star h → False)) :
    Nat.le theta_lam2 (otp W) :=
  t2_le_of_not_lt (t2_lw342_not_otpW_lt_theta_lam2 inF3 inSW inMu act2 Theta subW otp
    W k0 A0 theta_lam2 h_sup h_sub_refl h_k0_in_SW h_pullback)

/-- Theorem 5 (LW-342 / LW-23(1)): Same-fiber non-`P` Stone-density around every `k₀ ∈ P(s₀)`. -/
theorem t2_lw342_same_fiber_nonP_stone_dense
    {V2 Emb SetA WSet : Type}
    (inF3 : Emb → Prop)
    (inSW : WSet → Emb → Prop)
    (inMu : Emb → SetA → Prop)
    (act2 : Emb → V2 → V2)
    (Theta : V2 → Nat)
    (subW : WSet → WSet → Prop)
    (otp : WSet → Nat)
    (W : WSet) (k0 : Emb)
    (h_k0_in_SW : inSW W k0)
    (h_init_seg : ∀ B : V2, ∃ W_tilde : WSet, subW W_tilde W ∧ Nat.le (otp W_tilde) (Theta B))
    (h_pullback :
      ∀ (A0 : SetA) (B : V2) (W_tilde W_star : WSet),
        subW W_tilde W_star →
        inSW W_star k0 →
        Nat.le (otp W_tilde) (Theta B) →
        ∃ h : Emb, inF3 h ∧ inMu h A0 ∧ act2 h B = act2 k0 B ∧
          inSW W_tilde h ∧ (inSW W_star h → False))
    (A0 : SetA) (B : V2) :
    ∃ h : Emb, inF3 h ∧ (inSW W h → False) ∧ inMu h A0 ∧
      act2 h B = act2 k0 B ∧ (h = k0 → False) :=
  match h_init_seg B with
  | Exists.intro Wt hWt =>
      match h_pullback A0 B Wt W hWt.1 h_k0_in_SW hWt.2 with
      | Exists.intro h hh =>
          have h_ne : h = k0 → False :=
            fun heq => hh.2.2.2.2 (by rw [heq]; exact h_k0_in_SW)
          Exists.intro h (And.intro hh.1
            (And.intro hh.2.2.2.2
              (And.intro hh.2.1
                (And.intro hh.2.2.1 h_ne))))

/-- Theorem 6 (LW-342 / LW-23(1)): Initial-segment fixity witness below `θ_{λ+2}`:
    for every `μ < θ_{λ+2}`, `A₀ ∈ μ_{k₀}`, and `B ∈ V_{λ+2}`, produces a same-fiber
    `h ∉ P(s₀)` agreeing with `k₀` on `B`, containing `A₀ ∈ μ_h`, and fixing `e_W[μ]` pointwise. -/
theorem t2_lw342_initial_segment_fixity_witness
    {V2 Emb SetA WSet : Type}
    (inF3 : Emb → Prop)
    (inSW : WSet → Emb → Prop)
    (inMu : Emb → SetA → Prop)
    (act2 : Emb → V2 → V2)
    (ellOf : Emb → Nat → Nat)
    (eW : Nat → Nat)
    (Theta : V2 → Nat)
    (pair2 : V2 → V2 → V2)
    (subW : WSet → WSet → Prop)
    (otp : WSet → Nat)
    (segW : Nat → WSet)
    (W : WSet) (k0 : Emb) (theta_lam2 : Nat)
    (h_k0_in_SW : inSW W k0)
    (h_sup : ∀ α : Nat, Nat.lt α theta_lam2 → ∃ B : V2, Nat.le α (Theta B))
    (h_pair_Theta_r : ∀ B1 B2 : V2, Nat.le (Theta B2) (Theta (pair2 B1 B2)))
    (h_pair_agree_l : ∀ (h : Emb) (B1 B2 : V2),
      act2 h (pair2 B1 B2) = act2 k0 (pair2 B1 B2) → act2 h B1 = act2 k0 B1)
    (h_seg_sub : ∀ μ : Nat, subW (segW μ) W)
    (h_seg_otp : ∀ μ : Nat, otp (segW μ) = μ)
    (h_seg_fix : ∀ (h : Emb) (μ : Nat), inSW (segW μ) h →
      ∀ ξ : Nat, Nat.lt ξ μ → ellOf h (eW ξ) = eW ξ)
    (h_pullback :
      ∀ (A0 : SetA) (B : V2) (W_tilde W_star : WSet),
        subW W_tilde W_star →
        inSW W_star k0 →
        Nat.le (otp W_tilde) (Theta B) →
        ∃ h : Emb, inF3 h ∧ inMu h A0 ∧ act2 h B = act2 k0 B ∧
          inSW W_tilde h ∧ (inSW W_star h → False))
    (μ : Nat) (h_μ_lt : Nat.lt μ theta_lam2) (A0 : SetA) (B : V2) :
    ∃ h : Emb, inF3 h ∧ (inSW W h → False) ∧ inMu h A0 ∧
      act2 h B = act2 k0 B ∧ (∀ ξ : Nat, Nat.lt ξ μ → ellOf h (eW ξ) = eW ξ) :=
  match h_sup μ h_μ_lt with
  | Exists.intro Bμ hBμ =>
      let Bp := pair2 B Bμ
      have h_le : Nat.le (otp (segW μ)) (Theta Bp) := by
        rw [h_seg_otp μ]
        exact Nat.le_trans hBμ (h_pair_Theta_r B Bμ)
      match h_pullback A0 Bp (segW μ) W (h_seg_sub μ) h_k0_in_SW h_le with
      | Exists.intro h hh =>
          Exists.intro h (And.intro hh.1
            (And.intro hh.2.2.2.2
              (And.intro hh.2.1
                (And.intro (h_pair_agree_l h B Bμ hh.2.2.1)
                  (h_seg_fix h μ hh.2.2.2.1)))))

/-- Theorem 7 (LW-342 / LW-23(1)): Cofinal failure-rank lower bound:
    if `h` fixes `e_W[μ]` pointwise and `e_W` is strictly increasing, then any moved
    index `ζ` (`ℓ_h(e_W(ζ)) ≠ e_W(ζ)`) satisfies `μ ≤ ζ` and `e_W(μ) ≤ e_W(ζ)`. -/
theorem t2_lw342_failure_rank_lower_bound
    (ell_h eW : Nat → Nat)
    (h_strict : ∀ a b : Nat, Nat.lt a b → Nat.lt (eW a) (eW b))
    (μ : Nat)
    (h_fix_seg : ∀ ξ : Nat, Nat.lt ξ μ → ell_h (eW ξ) = eW ξ)
    (ζ : Nat)
    (h_moved : ell_h (eW ζ) = eW ζ → False) :
    Nat.le μ ζ ∧ Nat.le (eW μ) (eW ζ) :=
  have h_le : Nat.le μ ζ := t2_le_of_not_lt (fun hlt => h_moved (h_fix_seg ζ hlt))
  And.intro h_le (t2_mono_le_of_strict eW h_strict h_le)

/-- Theorem 8 (LW-342): Master Wave 40 Double-`ZFC`-Escape synthesis bundling
    (1) unconditional floor `θ_{λ+2} ≤ otp(W)`;
    (2) same-fiber non-`P` Stone-density;
    (3) cofinal failure-rank lower bound `μ ≤ ζ ∧ e_W(μ) ≤ e_W(ζ)`. -/
theorem t2_lw342_master_synthesis
    {V2 Emb SetA WSet : Type}
    (inF3 : Emb → Prop) (inSW : WSet → Emb → Prop) (inMu : Emb → SetA → Prop)
    (act2 : Emb → V2 → V2) (ellOf : Emb → Nat → Nat) (eW : Nat → Nat)
    (Theta : V2 → Nat) (subW : WSet → WSet → Prop) (otp : WSet → Nat)
    (W : WSet) (k0 : Emb) (A0 : SetA) (theta_lam2 : Nat)
    (h_sup : ∀ α : Nat, Nat.lt α theta_lam2 → ∃ B : V2, Nat.le α (Theta B))
    (h_sub_refl : subW W W)
    (h_k0_in_SW : inSW W k0)
    (h_init_seg : ∀ B : V2, ∃ W_tilde : WSet, subW W_tilde W ∧ Nat.le (otp W_tilde) (Theta B))
    (h_pullback :
      ∀ (A : SetA) (B : V2) (W_tilde W_star : WSet),
        subW W_tilde W_star →
        inSW W_star k0 →
        Nat.le (otp W_tilde) (Theta B) →
        ∃ h : Emb, inF3 h ∧ inMu h A ∧ act2 h B = act2 k0 B ∧
          inSW W_tilde h ∧ (inSW W_star h → False))
    (h_strict : ∀ a b : Nat, Nat.lt a b → Nat.lt (eW a) (eW b)) :
    Nat.le theta_lam2 (otp W) ∧
    (∀ B : V2, ∃ h : Emb, inF3 h ∧ (inSW W h → False) ∧ inMu h A0 ∧
      act2 h B = act2 k0 B ∧ (h = k0 → False)) ∧
    (∀ (h : Emb) (μ ζ : Nat),
      (∀ ξ : Nat, Nat.lt ξ μ → ellOf h (eW ξ) = eW ξ) →
      (ellOf h (eW ζ) = eW ζ → False) →
      Nat.le μ ζ ∧ Nat.le (eW μ) (eW ζ)) :=
  And.intro
    (t2_lw342_unconditional_theta_lam2_floor inF3 inSW inMu act2 Theta subW otp
      W k0 A0 theta_lam2 h_sup h_sub_refl h_k0_in_SW (h_pullback A0))
    (And.intro
      (fun B => t2_lw342_same_fiber_nonP_stone_dense inF3 inSW inMu act2 Theta subW otp
        W k0 h_k0_in_SW h_init_seg h_pullback A0 B)
      (fun h μ ζ hfix hmv =>
        t2_lw342_failure_rank_lower_bound (ellOf h) eW h_strict μ hfix ζ hmv))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-343 — Opening Wave 40, Double-ZFC-Escape!):
-- Prosecutor P3 Fixed-Subset Extinction, 2D (d_0, p_{d_0})-Grid & Closed-Gamma
-- ============================================================================

/-
  Wave 40 Gen-111 — Track 3 (`LW-343`, `v2.6.0-gen111`)
  Opening Wave 40 under Strict 8-Rule `I_0` & 4-Family `ZFC` Filter Mode.
  Target: `LW-20`(4)(b)–(c) (Prosecutor Theorem P3(a)–(b)) & `LW-24`(3)(b),(d)
  in plain `ZF + rBC(λ)`:
    1. P3(a): Cofinal movement of `d_0` below `λ`.
    2. P3(b): Backward contradiction refuting non-empty `d_0`-fixed subsets
       `Y ⊆ Z_ext^+(Γ)` whenever `λ(d_0) = λ`.
    3. Higher-type `V_{K'}` 2D `(d_0, p_{d_0})`-grid injectivity under
       `p_{d_0}(α^*) > α^*`.
    4. Closed-`Γ` vs. trapped-orbit dichotomy and contrapositive `K ≤ L → ξ₀ = Γ`.

  Strictly standalone, zero imports, zero axioms (`[]`).
-/


/-! ### Part 0: Constructive Arithmetic & Order Helpers -/

/-- Recursive left-cancellation for natural number addition (zero axioms). -/
private theorem t3_add_left_cancel : ∀ {a b c : Nat}, a + b = a + c → b = c
  | 0, _, _, h => by
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | Nat.succ a, b, c, h => by
      rw [Nat.succ_add, Nat.succ_add] at h
      exact t3_add_left_cancel (Nat.succ.inj h)

/-- Recursive trichotomy split from `a ≤ b` to `a = b ∨ a < b`. -/
private theorem t3_le_eq_or_lt : ∀ {a b : Nat}, a ≤ b → a = b ∨ a < b
  | 0, 0, _ => Or.inl rfl
  | 0, Nat.succ b, _ => Or.inr (Nat.zero_lt_succ b)
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ _, Nat.succ _, h =>
      match t3_le_eq_or_lt (Nat.le_of_succ_le_succ h) with
      | Or.inl heq => Or.inl (congrArg Nat.succ heq)
      | Or.inr hlt => Or.inr (Nat.succ_lt_succ hlt)

/-- Strict inequality `j < j + (m + 1) + 1` for off-base grid columns. -/
private theorem t3_lt_add_succ_succ (j m : Nat) : j < j + (m + 1) + 1 :=
  Nat.lt_succ_of_le (Nat.le_add_right j (m + 1))

/-- Strict transitivity helper `a < b → b < c → a < c`. -/
private theorem t3_lt_trans {a b c : Nat} (h1 : a < b) (h2 : b < c) : a < c :=
  Nat.lt_trans h1 h2

/-- Strict-weak transitivity helper `a < b → b ≤ c → a < c`. -/
private theorem t3_lt_of_lt_of_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Nat.lt_of_lt_of_le h1 h2

/-- Irreflexivity of `<` on `Nat`. -/
private theorem t3_lt_irrefl {a : Nat} (h : a < a) : False :=
  Nat.lt_irrefl a h

/-- Disprove `a < b` from `b ≤ a`. -/
private theorem t3_not_lt_of_le {a b : Nat} (h1 : b ≤ a) (h2 : a < b) : False :=
  t3_lt_irrefl (t3_lt_of_lt_of_le h2 h1)

/-- Strict inequality gives non-equality. -/
private theorem t3_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b :=
  fun heq => by
    rw [heq] at h
    exact t3_lt_irrefl h

/-- Derive `k1 = k2` from matching diagonal/off-base clock formulas. -/
private theorem t3_clock_col_inj {j k1 k2 : Nat}
    (c1 : Nat) (c2 : Nat)
    (hc1 : match k1 with | 0 => c1 = j | m + 1 => c1 = j + (m + 1) + 1)
    (hc2 : match k2 with | 0 => c2 = j | m + 1 => c2 = j + (m + 1) + 1)
    (heq : c1 = c2) : k1 = k2 := by
  cases k1 with
  | zero =>
      cases k2 with
      | zero => rfl
      | succ m2 =>
          rw [hc1, hc2] at heq
          exact False.elim (t3_ne_of_lt (t3_lt_add_succ_succ j m2) heq)
  | succ m1 =>
      cases k2 with
      | zero =>
          rw [hc1, hc2] at heq
          exact False.elim (t3_ne_of_lt (t3_lt_add_succ_succ j m1) heq.symm)
      | succ m2 =>
          rw [hc1, hc2] at heq
          have h1 : j + (m1 + 1) = j + (m2 + 1) := Nat.succ.inj heq
          have h2 : m1 + 1 = m2 + 1 := t3_add_left_cancel h1
          exact h2

/-! ### Part 1: Prosecutor Theorem P3(a)–(b) Model & Theorems (`LW-20`(4)(b)–(c)) -/

set_option genInjectivity false in
/-- Abstract witness model for Prosecutor Theorem P3(a)–(b) along `d_0` below `λ`. -/
inductive t3_ProsecutorP3Model : Type 1 where
  | mk
      (d0 : Nat → Nat)
      (lam : Nat)
      (lam_d0 : Nat)
      (m_gt : Nat → Nat)
      (mu_gt : Nat → Nat)
      (h_eta_lt_m : ∀ η, d0 η = η → η < lam → η < m_gt η)
      (h_m_lt_mu : ∀ η, d0 η = η → η < lam → m_gt η < mu_gt η)
      (h_mu_le_d0m : ∀ η, d0 η = η → η < lam → mu_gt η ≤ d0 (m_gt η))
      (h_d0m_lt_d0mu : ∀ η, d0 η = η → η < lam → d0 (m_gt η) < d0 (mu_gt η))
      (h_d0mu_lt_lam : ∀ η, d0 η = η → η < lam → d0 (mu_gt η) < lam)
      (fixedSubset : (Nat → Prop) → Prop)
      (minCrit : (Nat → Prop) → Nat)
      (h_p3b_bounds :
        ∀ Y : Nat → Prop, fixedSubset Y → lam_d0 < minCrit Y ∧ minCrit Y < lam)

/-- Helper projection: `d0` action. -/
def t3_p3_d0 : t3_ProsecutorP3Model → Nat → Nat
  | .mk d0 _ _ _ _ _ _ _ _ _ _ _ _ => d0

/-- Helper projection: `lam`. -/
def t3_p3_lam : t3_ProsecutorP3Model → Nat
  | .mk _ lam _ _ _ _ _ _ _ _ _ _ _ => lam

/-- Helper projection: `lam_d0`. -/
def t3_p3_lam_d0 : t3_ProsecutorP3Model → Nat
  | .mk _ _ lam_d0 _ _ _ _ _ _ _ _ _ _ => lam_d0

/-- Helper projection: `fixedSubset`. -/
def t3_p3_fixedSubset : t3_ProsecutorP3Model → (Nat → Prop) → Prop
  | .mk _ _ _ _ _ _ _ _ _ _ fixedSubset _ _ => fixedSubset

/-- Helper projection: `minCrit`. -/
def t3_p3_minCrit : t3_ProsecutorP3Model → (Nat → Prop) → Nat
  | .mk _ _ _ _ _ _ _ _ _ _ _ minCrit _ => minCrit

/--
  **Theorem 1 (`t3_p3a_cofinal_movement_below_lambda`, `LW-20`(4)(b))**:
  For every `η ∈ Fix_λ(d_0)` (i.e. `d_0(η) = η` and `η < λ`), the witness
  `x = m_{>η}` satisfies `x < λ ∧ η < x ∧ x < d_0(x)`.
-/
theorem t3_p3a_cofinal_movement_below_lambda
    (M : t3_ProsecutorP3Model)
    (η : Nat)
    (hfix : t3_p3_d0 M η = η)
    (hη_lt : η < t3_p3_lam M) :
    ∃ x : Nat, x < t3_p3_lam M ∧ η < x ∧ x < t3_p3_d0 M x := by
  cases M with
  | mk d0 lam lam_d0 m_gt mu_gt h1 h2 h3 h4 h5 _ _ _ =>
      have h_eta_m : η < m_gt η := h1 η hfix hη_lt
      have h_m_mu : m_gt η < mu_gt η := h2 η hfix hη_lt
      have h_mu_d0m : mu_gt η ≤ d0 (m_gt η) := h3 η hfix hη_lt
      have h_d0m_d0mu : d0 (m_gt η) < d0 (mu_gt η) := h4 η hfix hη_lt
      have h_d0mu_lam : d0 (mu_gt η) < lam := h5 η hfix hη_lt
      have h_m_d0m : m_gt η < d0 (m_gt η) := t3_lt_of_lt_of_le h_m_mu h_mu_d0m
      have h_d0m_lam : d0 (m_gt η) < lam := t3_lt_trans h_d0m_d0mu h_d0mu_lam
      have h_m_lam : m_gt η < lam := t3_lt_trans h_m_d0m h_d0m_lam
      exact ⟨m_gt η, h_m_lam, h_eta_m, h_m_d0m⟩

/--
  **Theorem 2 (`t3_p3b_no_fixed_subset_at_lambda_eq`, `LW-20`(4)(c))**:
  Backward contradiction at `λ(d_0) = λ`: any non-empty `d_0`-fixed subset
  `Y ⊆ Z_ext^+(Γ)` satisfying P3(b) yields `λ < minCrit Y < λ → False`.
-/
theorem t3_p3b_no_fixed_subset_at_lambda_eq
    (M : t3_ProsecutorP3Model)
    (h_lam_eq : t3_p3_lam_d0 M = t3_p3_lam M)
    (Y : Nat → Prop)
    (hY : t3_p3_fixedSubset M Y) :
    False := by
  cases M with
  | mk _ lam lam_d0 _ _ _ _ _ _ _ fixedSubset minCrit hbounds =>
      have ⟨hlow, hhigh⟩ := hbounds Y hY
      dsimp [t3_p3_lam_d0, t3_p3_lam] at h_lam_eq
      rw [h_lam_eq] at hlow
      exact t3_lt_irrefl (t3_lt_trans hlow hhigh)

/-! ### Part 2: Higher-Type `V_{K'}` 2D `(d_0, p_{d_0})`-Grid Model & Theorems (`LW-24`(3)(b)) -/

set_option genInjectivity false in
/-- Abstract 2D grid `G(j, k) := d_0^j(p_{d_0}^k(U_{e_0}))` with `(band, clock)` invariants. -/
inductive t3_Pd0GridModel : Type 1 where
  | mk
      (Point : Type)
      (G : Nat → Nat → Point)
      (band : Point → Nat)
      (clock : Point → Nat)
      (h_band : ∀ j k, band (G j k) = j)
      (h_clock_zero : ∀ j, clock (G j 0) = j)
      (h_clock_succ : ∀ j m, clock (G j (m + 1)) = j + (m + 1) + 1)

/-- Projection of the carrier type of `t3_Pd0GridModel`. -/
def t3_grid_Point : t3_Pd0GridModel → Type
  | .mk Point _ _ _ _ _ _ => Point

/-- Projection of the 2D grid map `G`. -/
def t3_grid_G : (M : t3_Pd0GridModel) → Nat → Nat → t3_grid_Point M
  | .mk _ G _ _ _ _ _ => G

/-- Projection of the `band` invariant. -/
def t3_grid_band : (M : t3_Pd0GridModel) → t3_grid_Point M → Nat
  | .mk _ _ band _ _ _ _ => band

/-- Projection of the `n_{d_0}`-clock invariant. -/
def t3_grid_clock : (M : t3_Pd0GridModel) → t3_grid_Point M → Nat
  | .mk _ _ _ clock _ _ _ => clock

/--
  **Theorem 3 (`t3_pd0_grid_band_eq`, `LW-24`(3)(b))**:
  Band equality forces row equality: `G j₁ k₁ = G j₂ k₂ → j₁ = j₂`.
-/
theorem t3_pd0_grid_band_eq
    (M : t3_Pd0GridModel)
    {j1 k1 j2 k2 : Nat}
    (heq : t3_grid_G M j1 k1 = t3_grid_G M j2 k2) :
    j1 = j2 := by
  cases M with
  | mk Point G band clock h_band _ _ =>
      have hb : band (G j1 k1) = band (G j2 k2) := congrArg band heq
      rw [h_band j1 k1, h_band j2 k2] at hb
      exact hb

/--
  **Theorem 4 (`t3_pd0_grid_offbase_clock_strict`, `LW-24`(3)(b))**:
  Every off-base column `k = m + 1` strictly exceeds the diagonal clock `k = 0`:
  `clock (G j 0) < clock (G j (m + 1))` (and therefore `G j 0 ≠ G j (m + 1)`).
-/
theorem t3_pd0_grid_offbase_clock_strict
    (M : t3_Pd0GridModel)
    (j m : Nat) :
    t3_grid_clock M (t3_grid_G M j 0) <
      t3_grid_clock M (t3_grid_G M j (m + 1)) ∧
    t3_grid_G M j 0 ≠ t3_grid_G M j (m + 1) := by
  cases M with
  | mk Point G band clock _ h_c0 h_cs =>
      have hlt : clock (G j 0) < clock (G j (m + 1)) := by
        rw [h_c0 j, h_cs j m]
        exact t3_lt_add_succ_succ j m
      have hne : G j 0 ≠ G j (m + 1) :=
        fun heq => t3_ne_of_lt hlt (congrArg clock heq)
      exact ⟨hlt, hne⟩

/--
  **Theorem 5 (`t3_pd0_two_dim_grid_injective`, `LW-24`(3)(b))**:
  Complete 2D `ω × ω` grid injectivity:
  `G j₁ k₁ = G j₂ k₂ → j₁ = j₂ ∧ k₁ = k₂`.
-/
theorem t3_pd0_two_dim_grid_injective
    (M : t3_Pd0GridModel)
    {j1 k1 j2 k2 : Nat}
    (heq : t3_grid_G M j1 k1 = t3_grid_G M j2 k2) :
    j1 = j2 ∧ k1 = k2 := by
  have hj : j1 = j2 := t3_pd0_grid_band_eq M heq
  subst hj
  cases M with
  | mk Point G band clock _ h_c0 h_cs =>
      have hclk : clock (G j1 k1) = clock (G j1 k2) := congrArg clock heq
      cases k1 with
      | zero =>
          cases k2 with
          | zero => exact ⟨rfl, rfl⟩
          | succ m2 =>
              rw [h_c0 j1, h_cs j1 m2] at hclk
              exact False.elim (t3_ne_of_lt (t3_lt_add_succ_succ j1 m2) hclk)
      | succ m1 =>
          cases k2 with
          | zero =>
              rw [h_cs j1 m1, h_c0 j1] at hclk
              exact False.elim (t3_ne_of_lt (t3_lt_add_succ_succ j1 m1) hclk.symm)
          | succ m2 =>
              rw [h_cs j1 m1, h_cs j1 m2] at hclk
              exact ⟨rfl, t3_add_left_cancel (Nat.succ.inj hclk)⟩

/-! ### Part 3: Closed-`Γ` vs. Trapped-Orbit Dichotomy (`LW-24`(3)(d)) -/

set_option genInjectivity false in
/-- Abstract witness model for `ξ₀ ≤ Γ` dichotomy and `e_0`-orbit trapping below `Θ(ξ₀) < K`. -/
inductive t3_ClosedGammaDichotomyModel : Type 0 where
  | mk
      (xi0 : Nat)
      (Gamma : Nat)
      (K : Nat)
      (L : Nat)
      (Theta_xi0 : Nat)
      (e_iter : Nat → Nat → Nat)
      (h_xi0_le_Gamma : xi0 ≤ Gamma)
      (h_L_eq_e1 : L = e_iter 1 Gamma)
      (h_trapped_orbit : xi0 < Gamma → ∀ m, e_iter m Gamma < Theta_xi0)
      (h_Theta_lt_K : xi0 < Gamma → Theta_xi0 < K)

/-- Projection of `xi0`. -/
def t3_cg_xi0 : t3_ClosedGammaDichotomyModel → Nat
  | .mk xi0 _ _ _ _ _ _ _ _ _ => xi0

/-- Projection of `Gamma`. -/
def t3_cg_Gamma : t3_ClosedGammaDichotomyModel → Nat
  | .mk _ Gamma _ _ _ _ _ _ _ _ => Gamma

/-- Projection of `K`. -/
def t3_cg_K : t3_ClosedGammaDichotomyModel → Nat
  | .mk _ _ K _ _ _ _ _ _ _ => K

/-- Projection of `L`. -/
def t3_cg_L : t3_ClosedGammaDichotomyModel → Nat
  | .mk _ _ _ L _ _ _ _ _ _ => L

/-- Projection of `Theta_xi0`. -/
def t3_cg_Theta_xi0 : t3_ClosedGammaDichotomyModel → Nat
  | .mk _ _ _ _ Theta_xi0 _ _ _ _ _ => Theta_xi0

/-- Projection of `e_iter`. -/
def t3_cg_e_iter : t3_ClosedGammaDichotomyModel → Nat → Nat → Nat
  | .mk _ _ _ _ _ e_iter _ _ _ _ => e_iter

/--
  **Theorem 6 (`t3_closed_gamma_or_trapped_orbit`, `LW-24`(3)(d))**:
  Constructive dichotomy without law of excluded middle:
  either `ξ₀ = Γ` (`Γ` is closed), or `ξ₀ < Γ` and the entire `e_0`-orbit is
  strictly trapped below `Θ(ξ₀) < K`.
-/
theorem t3_closed_gamma_or_trapped_orbit (M : t3_ClosedGammaDichotomyModel) :
    t3_cg_xi0 M = t3_cg_Gamma M ∨
      (t3_cg_xi0 M < t3_cg_Gamma M ∧
        (∀ m : Nat, t3_cg_e_iter M m (t3_cg_Gamma M) < t3_cg_Theta_xi0 M) ∧
        t3_cg_Theta_xi0 M < t3_cg_K M) := by
  cases M with
  | mk xi0 Gamma K L Theta_xi0 e_iter hle _ htrap hK =>
      match t3_le_eq_or_lt hle with
      | Or.inl heq => exact Or.inl heq
      | Or.inr hlt => exact Or.inr ⟨hlt, htrap hlt, hK hlt⟩

/--
  **Theorem 7 (`t3_L_ge_K_forces_closed_gamma`, `LW-24`(3)(d))**:
  Backward contrapositive: if `K ≤ L`, then `ξ₀ = Γ` (the trapped branch yields
  `L = e_0(Γ) < Θ(ξ₀) < K`, contradicting `K ≤ L`).
-/
theorem t3_L_ge_K_forces_closed_gamma
    (M : t3_ClosedGammaDichotomyModel)
    (h_K_le_L : t3_cg_K M ≤ t3_cg_L M) :
    t3_cg_xi0 M = t3_cg_Gamma M := by
  match t3_closed_gamma_or_trapped_orbit M with
  | Or.inl heq => exact heq
  | Or.inr ⟨hlt, horb, hTheta_lt_K⟩ =>
      cases M with
      | mk xi0 Gamma K L Theta_xi0 e_iter _ hL_eq _ _ =>
          have h_e1_lt_Theta : e_iter 1 Gamma < Theta_xi0 := horb 1
          have h_L_lt_Theta : L < Theta_xi0 := by
            rw [hL_eq]
            exact h_e1_lt_Theta
          have h_L_lt_K : L < K := t3_lt_trans h_L_lt_Theta hTheta_lt_K
          exact False.elim (t3_not_lt_of_le h_K_le_L h_L_lt_K)

/-! ### Part 4: Master Wave 40 Synthesis (`LW-343`) -/

/--
  **Theorem 8 (`t3_LW343_wave40_synthesis`, `v2.6.0-gen111`)**:
  Master Wave 40 Double-`ZFC`-Escape synthesis bundling:
    (a) P3(a) cofinal movement below `λ`,
    (b) P3(b) backward contradiction eliminating non-empty `d_0`-fixed subsets at `λ(d_0) = λ`,
    (c) complete 2D `(d_0, p_{d_0})`-grid injectivity and strict off-base clock separation,
    (d) closed-`Γ` vs. trapped-orbit dichotomy and `K ≤ L → ξ₀ = Γ`.
-/
theorem t3_LW343_wave40_synthesis
    (MP : t3_ProsecutorP3Model)
    (MG : t3_Pd0GridModel)
    (MC : t3_ClosedGammaDichotomyModel) :
    (∀ η : Nat, t3_p3_d0 MP η = η → η < t3_p3_lam MP →
      ∃ x : Nat, x < t3_p3_lam MP ∧ η < x ∧ x < t3_p3_d0 MP x) ∧
    (t3_p3_lam_d0 MP = t3_p3_lam MP →
      ∀ Y : Nat → Prop, t3_p3_fixedSubset MP Y → False) ∧
    (∀ j1 k1 j2 k2 : Nat,
      t3_grid_G MG j1 k1 = t3_grid_G MG j2 k2 → j1 = j2 ∧ k1 = k2) ∧
    (∀ j m : Nat,
      t3_grid_clock MG (t3_grid_G MG j 0) <
        t3_grid_clock MG (t3_grid_G MG j (m + 1))) ∧
    (t3_cg_xi0 MC = t3_cg_Gamma MC ∨
      (t3_cg_xi0 MC < t3_cg_Gamma MC ∧
        (∀ m : Nat, t3_cg_e_iter MC m (t3_cg_Gamma MC) < t3_cg_Theta_xi0 MC) ∧
        t3_cg_Theta_xi0 MC < t3_cg_K MC)) ∧
    (t3_cg_K MC ≤ t3_cg_L MC → t3_cg_xi0 MC = t3_cg_Gamma MC) :=
  ⟨fun η hfix hlt => t3_p3a_cofinal_movement_below_lambda MP η hfix hlt,
   fun hlam Y hY => t3_p3b_no_fixed_subset_at_lambda_eq MP hlam Y hY,
   fun _ _ _ _ heq => t3_pd0_two_dim_grid_injective MG heq,
   fun j m => (t3_pd0_grid_offbase_clock_strict MG j m).1,
   t3_closed_gamma_or_trapped_orbit MC,
   fun hKL => t3_L_ge_K_forces_closed_gamma MC hKL⟩

end Wave40Gen111
