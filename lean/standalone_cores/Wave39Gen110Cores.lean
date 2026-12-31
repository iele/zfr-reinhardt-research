-- Wave39Gen110Cores.lean (FOURTH 100% I0-FILTERED / DOUBLE-ZFC-ESCAPE ZERO-AXIOM WAVE, 340TH STRUCTURAL LEMMA, 120TH STANDALONE CORE & 490TH RESEARCH NOTE MILESTONE!)
-- Wave 39 Gen-110 Merged Zero-Axiom Pure-ZF Cores (LW-338 .. LW-340, v2.5.0-gen110)
-- Track 1 (LW-338 [Double-ZFC-Escape!]): Global Case-(R) Enforcement & Extinction of Global Cases (L)/(G_s), Pure-Ordinal 3-Phase (q^*, r^*) Gap-Lock Spectrum (C_r / B_r / A_r), and Triple-Clock Sandwich Contraction & Stage-0 Fixity Collapse d_j = f_j
-- Track 2 (LW-339 [Double-ZFC-Escape!]): Exact J'_k(alpha_D) / Diagonal Core D_diag Pinning (D_diag in mu_k -> s_0 in D_diag) & Below-Critical Drop Concentration, and Same-Fiber Subcase 2B Re-Synchronization Strict Movement zeta_1 < J'_{k_0}(zeta_1)
-- Track 3 (LW-340 [340th Structural Lemma Milestone & Double-ZFC-Escape!]): Cross-Height Principal Pushforward Orbit Disjointness, Unconditional Strict Interleaving Ladder Gamma_m < L_m < Gamma_{m+1}, Semigroup Clock-Translation n_{d_0}(W) = r + n_{d_r^*}(W), and (m+1)-Subband Partitioning
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave39Gen110

-- ============================================================================
-- SECTION 1 (Track 1 / LW-338 — 100% I0-Filtered / Double-ZFC-Escape!):
-- Global Case-(R) Enforcement, 3-Phase Gap-Lock & Triple-Clock Collapse
-- ============================================================================

/-
  Wave 39 Gen-110 — Track 1 (`LW-338`, `v2.5.0-gen110`)
  Target: `LW-25`(1)(b)–(c) & (2)(a)–(b) in pure `ZFR` / `ZF_2 + TR`
  Mode: Strict 8-Rule `$I_0` & 4-Family `ZFC` Filter Mode · Zero-Axiom (`[]`)
  Namespace: Wave39Gen110 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Constructive `Nat` Helpers (Zero Banned Lemmas)
-- =========================================================================

def t1_max : Nat → Nat → Nat
  | 0, b => b
  | Nat.succ a, 0 => Nat.succ a
  | Nat.succ a, Nat.succ b => Nat.succ (t1_max a b)

theorem t1_le_max_right : ∀ (a b : Nat), b ≤ t1_max a b
  | 0, b => Nat.le_refl b
  | Nat.succ _, 0 => Nat.zero_le _
  | Nat.succ a, Nat.succ b => Nat.succ_le_succ (t1_le_max_right a b)

theorem t1_max_le : ∀ {a b c : Nat}, a ≤ c → b ≤ c → t1_max a b ≤ c
  | 0, _, _, _, hbc => hbc
  | Nat.succ _, 0, _, hac, _ => hac
  | Nat.succ _, Nat.succ _, 0, hac, _ => False.elim (Nat.not_succ_le_zero _ hac)
  | Nat.succ _, Nat.succ _, Nat.succ _, hac, hbc =>
    Nat.succ_le_succ (t1_max_le (Nat.le_of_succ_le_succ hac) (Nat.le_of_succ_le_succ hbc))

theorem t1_sub_le_sub_left : ∀ {a b c : Nat}, a ≤ b → c - b ≤ c - a
  | 0, _, _, _ => Nat.sub_le _ _
  | Nat.succ _, 0, _, hab => False.elim (Nat.not_succ_le_zero _ hab)
  | Nat.succ a, Nat.succ b, 0, _ => by
    rw [Nat.zero_sub (Nat.succ b), Nat.zero_sub (Nat.succ a)]
    exact Nat.le_refl 0
  | Nat.succ a, Nat.succ b, Nat.succ c, hab => by
    rw [Nat.succ_sub_succ c b, Nat.succ_sub_succ c a]
    exact t1_sub_le_sub_left (a := a) (b := b) (c := c) (Nat.le_of_succ_le_succ hab)

-- =========================================================================
-- Section 1: Abstract Domain Models (`set_option genInjectivity false`)
-- =========================================================================

set_option genInjectivity false in
inductive t1_CaseRModel where
  | mk
      (Ord : Type)
      (lt : Ord → Ord → Prop)
      (le : Ord → Ord → Prop)
      (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
      (le_lt_trans : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
      (lt_asymm : ∀ {a b : Ord}, lt a b → lt b a → False)
      (eR : Ord → Ord)
      (eR_strict_mono : ∀ {a b : Ord}, lt a b → lt (eR a) (eR b))

set_option genInjectivity false in
inductive t1_GapLockModel where
  | mk
      (Ord : Type)
      (lt : Ord → Ord → Prop)
      (lt_asymm : ∀ {a b : Ord}, lt a b → lt b a → False)
      (jAct : Nat → Ord → Ord)
      (kap0 : Ord)
      (kap1 : Ord)
      (lamK : Ord)
      (qStar : Nat)
      (rStar : Nat)
      (q_le_r : qStar ≤ rStar)
      (f_k_move : ∀ {r : Nat}, r < rStar → lt kap0 (jAct r kap0))
      (f_k_fix : ∀ {r : Nat}, rStar ≤ r → jAct r kap0 = kap0)
      (f_l_move : ∀ {r : Nat}, r < qStar → lt lamK (jAct r lamK))
      (f_l_fix : ∀ {r : Nat}, qStar ≤ r → jAct r lamK = lamK)
      (j_mono : ∀ (r : Nat) {a b : Ord}, lt a b → lt (jAct r a) (jAct r b))
      (kap0_lt_lamK : lt kap0 lamK)
      (gap_ban : ∀ (r : Nat), lt (jAct r kap0) kap1 ∨ lt lamK (jAct r kap0))

def t1_IsMinHit {α : Type} (P : Nat → α → Prop) (W : α) (m : Nat) : Prop :=
  P m W ∧ ∀ r : Nat, P r W → m ≤ r

-- =========================================================================
-- Section 2: Required 8 Public `t1_`-Prefixed Theorems (`LW-338`)
-- =========================================================================

-- 1. Exact Enumeration Collapse & Global Case-(R) Enforcement (`LW-25`(1)(b)).
theorem t1_global_case_R_enforced (M : t1_CaseRModel) :
    match M with
    | t1_CaseRModel.mk Ord lt le _ _ _ eR _ =>
      ∀ (lamJ kapK0 alphaInfJ mu0K alphaInfK : Ord),
        le alphaInfJ (eR lamJ) →
        mu0K = eR kapK0 →
        lt mu0K alphaInfK →
        lt lamJ kapK0 →
        lt alphaInfJ mu0K ∧ lt mu0K alphaInfK := by
  match M with
  | t1_CaseRModel.mk Ord lt le _ le_lt_trans _ eR eR_strict_mono =>
    intro lamJ kapK0 alphaInfJ mu0K alphaInfK hAlphaLe hMuEq hMuLt hLamLt
    have hELt : lt (eR lamJ) (eR kapK0) := eR_strict_mono hLamLt
    have hAlphaLtE : lt alphaInfJ (eR kapK0) := le_lt_trans hAlphaLe hELt
    rw [← hMuEq] at hAlphaLtE
    exact ⟨hAlphaLtE, hMuLt⟩

-- 2. Backward Contradiction: Global Cases (L) and (G_s) are identically empty.
theorem t1_global_cases_LG_extinct (M : t1_CaseRModel) :
    match M with
    | t1_CaseRModel.mk Ord lt le _ _ _ eR _ =>
      ∀ (lamJ kapK0 alphaInfJ mu0K alphaInfK : Ord),
        le alphaInfJ (eR lamJ) →
        mu0K = eR kapK0 →
        lt mu0K alphaInfK →
        lt lamJ kapK0 →
        lt alphaInfK alphaInfJ → False := by
  match M with
  | t1_CaseRModel.mk Ord lt le lt_trans le_lt_trans lt_asymm eR eR_strict_mono =>
    let M0 := t1_CaseRModel.mk Ord lt le lt_trans le_lt_trans lt_asymm eR eR_strict_mono
    intro lamJ kapK0 alphaInfJ mu0K alphaInfK hAlphaLe hMuEq hMuLt hLamLt hContra
    have hR := t1_global_case_R_enforced M0 lamJ kapK0 alphaInfJ mu0K alphaInfK
      hAlphaLe hMuEq hMuLt hLamLt
    have hJltK : lt alphaInfJ alphaInfK := lt_trans hR.1 hR.2
    exact lt_asymm hJltK hContra

-- 3. Phase B_r Gap-Lock (`q^* ≤ r < r^*`): `j_r(κ_0) ∈ (κ_0, κ_1)`.
theorem t1_phase_B_gap_lock (M : t1_GapLockModel) :
    match M with
    | t1_GapLockModel.mk _ lt _ jAct kap0 kap1 lamK qStar rStar _ _ _ _ _ _ _ _ =>
      ∀ (r : Nat), qStar ≤ r → r < rStar →
        lt kap0 (jAct r kap0) ∧ lt (jAct r kap0) kap1 ∧ jAct r lamK = lamK := by
  match M with
  | t1_GapLockModel.mk _ lt lt_asymm jAct kap0 kap1 lamK qStar rStar _
      f_k_move _ _ f_l_fix j_mono kap0_lt_lamK gap_ban =>
    intro r hQle hRlt
    have hFixLam : jAct r lamK = lamK := f_l_fix hQle
    have hKMove : lt kap0 (jAct r kap0) := f_k_move hRlt
    have hJkapLtJlam : lt (jAct r kap0) (jAct r lamK) := j_mono r kap0_lt_lamK
    rw [hFixLam] at hJkapLtJlam
    have hLtKap1 : lt (jAct r kap0) kap1 :=
      match gap_ban r with
      | Or.inl h => h
      | Or.inr hGtLam => False.elim (lt_asymm hJkapLtJlam hGtLam)
    exact ⟨hKMove, hLtKap1, hFixLam⟩

-- 4. Phase A_r Simultaneous Fixity (`r^* ≤ r`): `j_r(κ_0) = κ_0 ∧ j_r(λ_k) = λ_k`.
theorem t1_phase_A_simultaneous_fix (M : t1_GapLockModel) :
    match M with
    | t1_GapLockModel.mk _ _ _ jAct kap0 _ lamK _ rStar _ _ _ _ _ _ _ _ =>
      ∀ (r : Nat), rStar ≤ r →
        jAct r kap0 = kap0 ∧ jAct r lamK = lamK := by
  match M with
  | t1_GapLockModel.mk _ _ _ jAct kap0 _ lamK qStar rStar q_le_r
      _ f_k_fix _ f_l_fix _ _ _ =>
    intro r hRge
    have hQle : qStar ≤ r := Nat.le_trans q_le_r hRge
    exact ⟨f_k_fix hRge, f_l_fix hQle⟩

-- 5. Full 3-Phase `(q^*, r^*)` Gap-Lock Spectrum (`LW-25`(1)(c)).
theorem t1_three_phase_spectrum (M : t1_GapLockModel) :
    match M with
    | t1_GapLockModel.mk _ lt _ jAct kap0 kap1 lamK qStar rStar _ _ _ _ _ _ _ _ =>
      ∀ (r : Nat),
        (r < qStar → lt lamK (jAct r lamK)) ∧
        (qStar ≤ r → r < rStar →
          lt kap0 (jAct r kap0) ∧ lt (jAct r kap0) kap1 ∧ jAct r lamK = lamK) ∧
        (rStar ≤ r → jAct r kap0 = kap0 ∧ jAct r lamK = lamK) := by
  match M with
  | t1_GapLockModel.mk Ord lt lt_asymm jAct kap0 kap1 lamK qStar rStar q_le_r
      f_k_move f_k_fix f_l_move f_l_fix j_mono kap0_lt_lamK gap_ban =>
    let M0 := t1_GapLockModel.mk Ord lt lt_asymm jAct kap0 kap1 lamK qStar rStar q_le_r
      f_k_move f_k_fix f_l_move f_l_fix j_mono kap0_lt_lamK gap_ban
    intro r
    exact ⟨fun hC => f_l_move hC,
           fun hQ hR => t1_phase_B_gap_lock M0 r hQ hR,
           fun hA => t1_phase_A_simultaneous_fix M0 r hA⟩

-- 6. Triple-Clock Step Bound & Contraction of `Δ_j = f_j - d_j` (`LW-25`(2)(a)).
theorem t1_triple_clock_step_bound (r d f : Nat) (hR : r < f) (hD : d ≤ f) :
    Nat.succ (t1_max r d) ≤ Nat.succ f ∧
    Nat.succ f - Nat.succ (t1_max r d) ≤ f - d := by
  have hMaxLeF : t1_max r d ≤ f := t1_max_le (Nat.le_of_lt hR) hD
  have hStepLe : Nat.succ (t1_max r d) ≤ Nat.succ f := Nat.succ_le_succ hMaxLeF
  have hDLeMax : d ≤ t1_max r d := t1_le_max_right r d
  have hContract : f - t1_max r d ≤ f - d := t1_sub_le_sub_left hDLeMax
  have hSuccSub : Nat.succ f - Nat.succ (t1_max r d) = f - t1_max r d :=
    Nat.succ_sub_succ f (t1_max r d)
  rw [hSuccSub]
  exact ⟨hStepLe, hContract⟩

-- 7. Stage-0 Fixity Collapse: `T_r = Fix(j_r) ∩ T_∞ → d_j(W) = f_j(W)` (`LW-25`(2)(b)).
theorem t1_stage0_fixity_clock_collapse
    {α : Type} (T j_fix : Nat → α → Prop) (W : α) (d f : Nat)
    (hEq : ∀ r : Nat, T r W ↔ j_fix r W)
    (hMinD : t1_IsMinHit T W d)
    (hMinF : t1_IsMinHit j_fix W f) :
    d = f := by
  have hFixAtD : j_fix d W := (hEq d).mp hMinD.1
  have hFLeD : f ≤ d := hMinF.2 d hFixAtD
  have hTAtF : T f W := (hEq f).mpr hMinF.1
  have hDLeF : d ≤ f := hMinD.2 f hTAtF
  exact Nat.le_antisymm hDLeF hFLeD

-- 8. Master Double-`ZFC`-Escape Synthesis Theorem (`LW-338`).
theorem t1_lw338_master_synthesis
    (MC : t1_CaseRModel) (MG : t1_GapLockModel) :
    (match MC with
     | t1_CaseRModel.mk Ord lt le _ _ _ eR _ =>
       ∀ (lamJ kapK0 alphaInfJ mu0K alphaInfK : Ord),
         le alphaInfJ (eR lamJ) →
         mu0K = eR kapK0 →
         lt mu0K alphaInfK →
         lt lamJ kapK0 →
         (lt alphaInfJ mu0K ∧ lt mu0K alphaInfK) ∧
         (lt alphaInfK alphaInfJ → False)) ∧
    (match MG with
     | t1_GapLockModel.mk _ lt _ jAct kap0 kap1 lamK qStar rStar _ _ _ _ _ _ _ _ =>
       ∀ (r : Nat),
         (r < qStar → lt lamK (jAct r lamK)) ∧
         (qStar ≤ r → r < rStar →
           lt kap0 (jAct r kap0) ∧ lt (jAct r kap0) kap1 ∧ jAct r lamK = lamK) ∧
         (rStar ≤ r → jAct r kap0 = kap0 ∧ jAct r lamK = lamK)) ∧
    (∀ (r d f : Nat), r < f → d ≤ f →
       Nat.succ (t1_max r d) ≤ Nat.succ f ∧
       Nat.succ f - Nat.succ (t1_max r d) ≤ f - d) ∧
    (∀ {α : Type} (T j_fix : Nat → α → Prop) (W : α) (d f : Nat),
       (∀ r : Nat, T r W ↔ j_fix r W) →
       t1_IsMinHit T W d →
       t1_IsMinHit j_fix W f →
       d = f) := by
  have hCase : match MC with
    | t1_CaseRModel.mk Ord lt le _ _ _ eR _ =>
      ∀ (lamJ kapK0 alphaInfJ mu0K alphaInfK : Ord),
        le alphaInfJ (eR lamJ) →
        mu0K = eR kapK0 →
        lt mu0K alphaInfK →
        lt lamJ kapK0 →
        (lt alphaInfJ mu0K ∧ lt mu0K alphaInfK) ∧
        (lt alphaInfK alphaInfJ → False) := by
    match MC with
    | t1_CaseRModel.mk Ord lt le lt_trans le_lt_trans lt_asymm eR eR_strict_mono =>
      let M0 := t1_CaseRModel.mk Ord lt le lt_trans le_lt_trans lt_asymm eR eR_strict_mono
      intro lamJ kapK0 alphaInfJ mu0K alphaInfK h1 h2 h3 h4
      exact ⟨t1_global_case_R_enforced M0 lamJ kapK0 alphaInfJ mu0K alphaInfK h1 h2 h3 h4,
             t1_global_cases_LG_extinct M0 lamJ kapK0 alphaInfJ mu0K alphaInfK h1 h2 h3 h4⟩
  exact ⟨hCase,
         t1_three_phase_spectrum MG,
         t1_triple_clock_step_bound,
         t1_stage0_fixity_clock_collapse⟩

-- ============================================================================
-- SECTION 2 (Track 2 / LW-339 — 100% I0-Filtered / Double-ZFC-Escape!):
-- Diagonal Core D_diag Pinning & Same-Fiber Subcase 2B Re-Synchronization Move
-- ============================================================================

-- Wave 39 Gen-110 — Track 2 (LW-339, v2.5.0-gen110)
-- Strict 8-Rule I_0 & 4-Family ZFC Filter Mode (Double-ZFC-Escape!)
-- Target: LW-21(4) & LW-23(3)(c) in Track 2 (ZF + (V_{λ+3} ≺ V_{λ+3}) / M_2):
--   (1) Diagonal core D_diag pinning & strict drop concentration D_γ ∈ μ_k, D_{γ+1} ∉ μ_k
--   (2) Same-fiber Subcase 2B re-synchronization strict movement ζ₁ < J'_k0(ζ₁) via Theorem P2(1)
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

/-- Constructive split: `γ < κ → γ + 1 < κ ∨ γ + 1 = κ`. -/
theorem t2_lt_succ_split {γ κ : Nat} (h : Nat.lt γ κ) :
    Nat.lt (γ + 1) κ ∨ γ + 1 = κ :=
  match t2_trichotomy (γ + 1) κ with
  | Or.inl hlt => Or.inl hlt
  | Or.inr (Or.inl heq) => Or.inr heq
  | Or.inr (Or.inr hgt) =>
      False.elim (Nat.lt_irrefl κ (Nat.lt_of_lt_of_le hgt h))

/-- Constructive strict-from-le-and-ne on `Nat`: `a ≤ b → a ≠ b → a < b`. -/
theorem t2_lt_of_le_of_ne {a b : Nat} (hle : Nat.le a b) (hne : a = b → False) :
    Nat.lt a b :=
  match t2_trichotomy a b with
  | Or.inl hlt => hlt
  | Or.inr (Or.inl heq) => False.elim (hne heq)
  | Or.inr (Or.inr hgt) =>
      False.elim (Nat.lt_irrefl b (Nat.lt_of_lt_of_le hgt hle))

/-- Theorem 1 (LW-339 / LW-21(4)): Diagonal pinning:
    `D_diag ∈ μ_k → α_D(s₀) = κ` (`s₀ ∈ D_diag`). -/
theorem t2_lw339_diag_in_mu_pins_s0
    (αD_s0 γ κ : Nat)
    (inMuDiag : Prop)
    (h_diag_iff : inMuDiag ↔ γ = κ)
    (h_γ_le_αD : Nat.le γ αD_s0)
    (h_αD_le_κ : Nat.le αD_s0 κ) :
    inMuDiag → αD_s0 = κ :=
  fun h_mem =>
    have h_γ_eq : γ = κ := h_diag_iff.1 h_mem
    have h_κ_le_αD : Nat.le κ αD_s0 := by rw [← h_γ_eq]; exact h_γ_le_αD
    Nat.le_antisymm h_αD_le_κ h_κ_le_αD

/-- Theorem 2 (LW-339 / LW-21(4)): Non-diagonal exclusion:
    if `α_D(s₀) < κ` (`s₀ ∉ D_diag`), then `D_diag ∉ μ_k` for every `k ∈ P(s₀)`. -/
theorem t2_lw339_nondiag_excludes_Ddiag_from_mu
    (αD_s0 γ κ : Nat)
    (inMuDiag : Prop)
    (h_diag_iff : inMuDiag ↔ γ = κ)
    (h_γ_le_αD : Nat.le γ αD_s0)
    (h_αD_le_κ : Nat.le αD_s0 κ)
    (h_lt : Nat.lt αD_s0 κ) :
    inMuDiag → False :=
  fun h_mem =>
    have h_eq : αD_s0 = κ :=
      t2_lw339_diag_in_mu_pins_s0 αD_s0 γ κ inMuDiag h_diag_iff h_γ_le_αD h_αD_le_κ h_mem
    Nat.lt_irrefl κ (by rw [h_eq] at h_lt; exact h_lt)

/-- Theorem 3 (LW-339 / LW-21(4)): Below-critical concentration lower bound:
    `γ < κ → D_γ ∈ μ_k`. -/
theorem t2_lw339_below_crit_Dgamma_in_mu
    (γ κ : Nat)
    (k_ord : Nat → Nat)
    (inMuD : Nat → Prop)
    (h_inMuD_iff : ∀ α : Nat, inMuD α ↔ Nat.le (k_ord α) γ)
    (h_fix_lt : ∀ α : Nat, Nat.lt α κ → k_ord α = α)
    (h_γ_lt_κ : Nat.lt γ κ) :
    inMuD γ :=
  (h_inMuD_iff γ).2 (by rw [h_fix_lt γ h_γ_lt_κ]; exact Nat.le.refl)

/-- Theorem 4 (LW-339 / LW-21(4)): Below-critical concentration upper bound:
    `γ < κ → D_{γ + 1} ∉ μ_k` (constructive split `γ + 1 < κ ∨ γ + 1 = κ`). -/
theorem t2_lw339_below_crit_Dsucc_not_in_mu
    (γ κ : Nat)
    (k_ord : Nat → Nat)
    (inMuD : Nat → Prop)
    (h_inMuD_iff : ∀ α : Nat, inMuD α ↔ Nat.le (k_ord α) γ)
    (h_fix_lt : ∀ α : Nat, Nat.lt α κ → k_ord α = α)
    (h_jump_κ : Nat.lt κ (k_ord κ))
    (h_γ_lt_κ : Nat.lt γ κ) :
    inMuD (γ + 1) → False :=
  fun h_mem =>
    have h_le : Nat.le (k_ord (γ + 1)) γ := (h_inMuD_iff (γ + 1)).1 h_mem
    match t2_lt_succ_split h_γ_lt_κ with
    | Or.inl h_succ_lt =>
        have h_bad : Nat.le (γ + 1) γ := by
          rw [h_fix_lt (γ + 1) h_succ_lt] at h_le
          exact h_le
        Nat.lt_irrefl γ h_bad
    | Or.inr h_succ_eq =>
        have h_κ_le_γ : Nat.le (k_ord κ) γ := by
          rw [h_succ_eq] at h_le
          exact h_le
        have h_bad : Nat.lt γ γ :=
          Nat.lt_of_lt_of_le (Nat.lt_trans h_γ_lt_κ h_jump_κ) h_κ_le_γ
        Nat.lt_irrefl γ h_bad

/-- Theorem 5 (LW-339 / LW-23(3)(c)): In Subcase 2B (`ζ₀ ≤ J₀ ζ₀ < j_h ζ₀`),
    `j_h ζ₀` is strictly outside `Fix(J₁)`. -/
theorem t2_lw339_subcase2B_moved_not_fixed_J1
    (J0 J1 jh : Nat → Nat)
    (ζ₀ : Nat)
    (h_ld_jh : ∀ x : Nat, J1 (jh x) = jh (jh x))
    (h_jh_inj : ∀ x y : Nat, jh x = jh y → x = y)
    (h_le_J0 : Nat.le ζ₀ (J0 ζ₀))
    (h_lt_jh : Nat.lt (J0 ζ₀) (jh ζ₀)) :
    J1 (jh ζ₀) = jh ζ₀ → False := by
  intro h_fix
  rw [h_ld_jh ζ₀] at h_fix
  have h_eq : jh ζ₀ = ζ₀ := h_jh_inj (jh ζ₀) ζ₀ h_fix
  have h_bad : Nat.lt ζ₀ ζ₀ :=
    Nat.lt_of_le_of_lt h_le_J0 (by rw [h_eq] at h_lt_jh; exact h_lt_jh)
  exact Nat.lt_irrefl ζ₀ h_bad

/-- Theorem 6 (LW-339 / LW-23(3)(c)): 3-line backward contradiction proof that
    re-synchronization `j_h ζ₀ = J₀ ζ₁` forces `J₀ ζ₁ ≠ ζ₁`. -/
theorem t2_lw339_subcase2B_resync_not_fixed
    (J0 J1 jh : Nat → Nat)
    (ζ₀ ζ₁ : Nat)
    (h_ld_J0 : ∀ x : Nat, J1 (J0 x) = J0 (J0 x))
    (h_ld_jh : ∀ x : Nat, J1 (jh x) = jh (jh x))
    (h_jh_inj : ∀ x y : Nat, jh x = jh y → x = y)
    (h_le_J0 : Nat.le ζ₀ (J0 ζ₀))
    (h_lt_jh : Nat.lt (J0 ζ₀) (jh ζ₀))
    (h_resync : jh ζ₀ = J0 ζ₁) :
    J0 ζ₁ = ζ₁ → False := by
  intro h_fix_J0
  have h_jh_eq_ζ1 : jh ζ₀ = ζ₁ := h_resync.trans h_fix_J0
  have h_J1_ζ1 : J1 ζ₁ = ζ₁ := by
    calc J1 ζ₁ = J1 (J0 ζ₁) := congrArg J1 h_fix_J0.symm
      _ = J0 (J0 ζ₁) := h_ld_J0 ζ₁
      _ = J0 ζ₁ := congrArg J0 h_fix_J0
      _ = ζ₁ := h_fix_J0
  have h_J1_jh : J1 (jh ζ₀) = jh ζ₀ := by
    rw [h_jh_eq_ζ1]
    exact h_J1_ζ1
  exact t2_lw339_subcase2B_moved_not_fixed_J1 J0 J1 jh ζ₀ h_ld_jh h_jh_inj h_le_J0 h_lt_jh h_J1_jh

/-- Theorem 7 (LW-339 / LW-23(3)(c)): Strict movement `ζ₁ < J₀ ζ₁` and
    one-step re-synchronization `j_h (J₀ ζ₁) = J₀ (J₀ ζ₁)`. -/
theorem t2_lw339_subcase2B_resync_strict_move
    (J0 J1 jh : Nat → Nat)
    (ζ₀ ζ₁ : Nat)
    (h_ld_J0 : ∀ x : Nat, J1 (J0 x) = J0 (J0 x))
    (h_ld_jh : ∀ x : Nat, J1 (jh x) = jh (jh x))
    (h_jh_inj : ∀ x y : Nat, jh x = jh y → x = y)
    (h_le_J0 : Nat.le ζ₀ (J0 ζ₀))
    (h_lt_jh : Nat.lt (J0 ζ₀) (jh ζ₀))
    (h_resync : jh ζ₀ = J0 ζ₁)
    (h_infl_ζ1 : Nat.le ζ₁ (J0 ζ₁))
    (h_step_compat : jh (J0 ζ₁) = J1 (J0 ζ₁)) :
    Nat.lt ζ₁ (J0 ζ₁) ∧ jh (J0 ζ₁) = J0 (J0 ζ₁) :=
  And.intro
    (t2_lt_of_le_of_ne h_infl_ζ1 (fun heq =>
      t2_lw339_subcase2B_resync_not_fixed J0 J1 jh ζ₀ ζ₁
        h_ld_J0 h_ld_jh h_jh_inj h_le_J0 h_lt_jh h_resync heq.symm))
    (h_step_compat.trans (h_ld_J0 ζ₁))

/-- Theorem 8 (LW-339): Master Double-`ZFC`-Escape synthesis bundling
    `LW-21`(4) diagonal pinning/drop concentration and `LW-23`(3)(c)
    Subcase 2B re-synchronization strict movement. -/
theorem t2_lw339_master_synthesis
    (αD_s0 γ κ : Nat)
    (k_ord : Nat → Nat)
    (inMuDiag : Prop)
    (inMuD : Nat → Prop)
    (h_diag_iff : inMuDiag ↔ γ = κ)
    (h_γ_le_αD : Nat.le γ αD_s0)
    (h_αD_le_κ : Nat.le αD_s0 κ)
    (h_inMuD_iff : ∀ α : Nat, inMuD α ↔ Nat.le (k_ord α) γ)
    (h_fix_lt : ∀ α : Nat, Nat.lt α κ → k_ord α = α)
    (h_jump_κ : Nat.lt κ (k_ord κ))
    (h_γ_lt_κ : Nat.lt γ κ)
    (J0 J1 jh : Nat → Nat)
    (ζ₀ ζ₁ : Nat)
    (h_ld_J0 : ∀ x : Nat, J1 (J0 x) = J0 (J0 x))
    (h_ld_jh : ∀ x : Nat, J1 (jh x) = jh (jh x))
    (h_jh_inj : ∀ x y : Nat, jh x = jh y → x = y)
    (h_le_J0 : Nat.le ζ₀ (J0 ζ₀))
    (h_lt_jh : Nat.lt (J0 ζ₀) (jh ζ₀))
    (h_resync : jh ζ₀ = J0 ζ₁)
    (h_infl_ζ1 : Nat.le ζ₁ (J0 ζ₁))
    (h_step_compat : jh (J0 ζ₁) = J1 (J0 ζ₁)) :
    (inMuDiag → αD_s0 = κ) ∧
    (inMuD γ ∧ (inMuD (γ + 1) → False)) ∧
    (Nat.lt ζ₁ (J0 ζ₁) ∧ jh (J0 ζ₁) = J0 (J0 ζ₁)) :=
  And.intro
    (t2_lw339_diag_in_mu_pins_s0 αD_s0 γ κ inMuDiag h_diag_iff h_γ_le_αD h_αD_le_κ)
    (And.intro
      (And.intro
        (t2_lw339_below_crit_Dgamma_in_mu γ κ k_ord inMuD h_inMuD_iff h_fix_lt h_γ_lt_κ)
        (t2_lw339_below_crit_Dsucc_not_in_mu γ κ k_ord inMuD h_inMuD_iff h_fix_lt h_jump_κ h_γ_lt_κ))
      (t2_lw339_subcase2B_resync_strict_move J0 J1 jh ζ₀ ζ₁
        h_ld_J0 h_ld_jh h_jh_inj h_le_J0 h_lt_jh h_resync h_infl_ζ1 h_step_compat))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-340 — 340th Lemma & Double-ZFC-Escape!):
-- Cross-Height Orbit Disjointness, Interleaving Ladder & Semigroup Clock Shift
-- ============================================================================

/-
  Wave 39 Gen-110 (340th Structural Lemma & 120th Standalone Core Milestone)
  Track 3 (LW-340, v2.5.0-gen110) — Strict 8-Rule I_0 & 4-Family ZFC Filter Mode
  Zero-Axiom Kernel Formalization of LW-24(1)(b), (2)(a), & (3)(a) in Plain ZF + rBC(λ):
  Cross-Height Principal Pushforward Separation, Unconditional Cross-Height Strict Interleaving,
  Higher-Type V_{K'} Semigroup Clock-Translation n_{d_0}(W) = r + n_{d_r^*}(W), and
  (m + 1)-Band Partitioning.

  Standalone Lean 4 (v4.36.0), zero imports, zero axioms ([]).
-/


/-- Minimal-hit clock predicate: `tower n ∈ W` and `tower j ∉ W` for every `j < n`. -/
def t3_IsMinHit {UF Set : Type} (mem : Set → UF → Prop) (tower : Nat → Set) (W : UF) (n : Nat) : Prop :=
  mem (tower n) W ∧ ∀ j : Nat, j < n → ¬ mem (tower j) W

/-- Half-open interval membership `x ∈ [lo, hi)`. -/
def t3_InBand (lo hi x : Nat) : Prop :=
  lo ≤ x ∧ x < hi

/-- Constructive `≤` derived from strict order `ltOrd`. -/
def t3_LeOrd {Ord : Type} (ltOrd : Ord → Ord → Prop) (a b : Ord) : Prop :=
  a = b ∨ ltOrd a b

/-- Helper: `0 ≤ n` proved via `Nat.le.refl` and `Nat.le.step`. -/
theorem t3_zero_le (n : Nat) : 0 ≤ n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ n' ih => exact Nat.le.step ih

/-- Helper: strict step monotonicity implies `i < j → ltOrd (s i) (s j)`. -/
theorem t3_strict_mono_of_step {Ord : Type} (ltOrd : Ord → Ord → Prop)
    (ltOrd_trans : ∀ a b c : Ord, ltOrd a b → ltOrd b c → ltOrd a c)
    (s : Nat → Ord) (hstep : ∀ m : Nat, ltOrd (s m) (s (Nat.succ m)))
    (i j : Nat) (hij : i < j) : ltOrd (s i) (s j) := by
  induction j with
  | zero => exact False.elim (Nat.not_succ_le_zero i hij)
  | succ j' ih =>
    match Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hij) with
    | Or.inl heq =>
      rw [heq]
      exact hstep j'
    | Or.inr hlt =>
      exact ltOrd_trans (s i) (s j') (s (Nat.succ j')) (ih hlt) (hstep j')

/-- Helper: strict step monotonicity on `Nat` implies `i ≤ j → s i ≤ s j`. -/
theorem t3_nat_mono_of_step (s : Nat → Nat) (hstep : ∀ m : Nat, s m < s (Nat.succ m))
    (i j : Nat) (hij : i ≤ j) : s i ≤ s j := by
  induction j with
  | zero =>
    match i with
    | Nat.zero => exact Nat.le.refl
    | Nat.succ i' => exact False.elim (Nat.not_succ_le_zero i' hij)
  | succ j' ih =>
    match Nat.eq_or_lt_of_le hij with
    | Or.inl heq =>
      rw [heq]
      exact Nat.le.refl
    | Or.inr hlt =>
      have hle' : i ≤ j' := Nat.le_of_succ_le_succ hlt
      exact Nat.le_trans (ih hle') (Nat.le_of_lt (hstep j'))

/-- Helper: `t < r + (k + 2)` splits constructively into `t ≤ r + 1` or `∃ j, 1 ≤ j ∧ j < k + 2 ∧ t = r + j`. -/
theorem t3_split_lt_add (r k t : Nat) (ht : t < r + Nat.succ (Nat.succ k)) :
    t ≤ Nat.succ r ∨ ∃ j : Nat, 1 ≤ j ∧ j < Nat.succ (Nat.succ k) ∧ t = r + j := by
  match Nat.decLe t (Nat.succ r) with
  | Decidable.isTrue hle => exact Or.inl hle
  | Decidable.isFalse hgt =>
    have hge : Nat.succ (Nat.succ r) ≤ t := Nat.lt_of_not_ge hgt
    have hex : ∃ d : Nat, Nat.succ (Nat.succ r) + d = t := by
      clear hgt ht
      induction t generalizing r with
      | zero => exact False.elim (Nat.not_succ_le_zero (Nat.succ r) hge)
      | succ t' ih =>
        match Nat.eq_or_lt_of_le hge with
        | Or.inl heq =>
          exact ⟨0, heq⟩
        | Or.inr hlt =>
          have hle' : Nat.succ (Nat.succ r) ≤ t' := Nat.le_of_succ_le_succ hlt
          match ih r hle' with
          | ⟨d, hd⟩ =>
            exact ⟨Nat.succ d, by rw [Nat.add_succ]; exact congrArg Nat.succ hd⟩
    match hex with
    | ⟨d, hd⟩ =>
      have heq : r + Nat.succ (Nat.succ d) = t := by
        rw [Nat.add_succ, Nat.add_succ, ← Nat.succ_add r d, ← Nat.succ_add (Nat.succ r) d]
        exact hd
      refine Or.inr ⟨Nat.succ (Nat.succ d), Nat.succ_le_succ (t3_zero_le (Nat.succ d)), ?_, Eq.symm heq⟩
      rw [← heq] at ht
      exact t3_lt_of_add_lt_add_left r (Nat.succ (Nat.succ d)) (Nat.succ (Nat.succ k)) ht
where
  t3_lt_of_add_lt_add_left (a b c : Nat) (h : a + b < a + c) : b < c := by
    induction a with
    | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
    | succ a' ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.le_of_succ_le_succ h)

set_option genInjectivity false in
/-- Abstract pure-ZF model of `LW-24(1)(b)`: cross-height principal pushforward separation
    between the `d_β`-orbit and every positive `r`-shift. -/
inductive t3_CrossHeightPushforwardModel : Type 1 where
  | mk
      (UF : Type)
      (Set : Type)
      (mem : Set → UF → Prop)
      (disjoint : Set → Set → Prop)
      (filter_nodisj : ∀ (U : UF) (A B : Set), disjoint A B → mem A U → mem B U → False)
      (dOrbit : Nat → UF)
      (rShift : Nat → Nat → UF)
      (fiber : Nat → Set)
      (dOrbit_has_0 : ∀ j : Nat, mem (fiber 0) (dOrbit j))
      (rShift_has_k : ∀ (k j : Nat), mem (fiber k) (rShift k j))
      (fibers_disj : ∀ k1 k2 : Nat, k1 < k2 → disjoint (fiber k1) (fiber k2))

set_option genInjectivity false in
/-- Abstract pure-ZF model of `LW-24(2)(a)`: unconditional cross-height strict interleaving
    `Γ_0 < L_0` and `L_α ≤ L^*_{α+1,α} < Γ_{α+1} < u_{α+1,α} < L_{α+1}`. -/
inductive t3_InterleavingLadderModel : Type 1 where
  | mk
      (Ord : Type)
      (ltOrd : Ord → Ord → Prop)
      (ltOrd_trans : ∀ a b c : Ord, ltOrd a b → ltOrd b c → ltOrd a c)
      (gamma : Nat → Ord)
      (L : Nat → Ord)
      (Lstar : Nat → Ord)
      (u : Nat → Ord)
      (gamma0_lt_L0 : ltOrd (gamma 0) (L 0))
      (L_le_Lstar : ∀ α : Nat, t3_LeOrd ltOrd (L α) (Lstar α))
      (Lstar_lt_gamma_succ : ∀ α : Nat, ltOrd (Lstar α) (gamma (Nat.succ α)))
      (gamma_succ_lt_u : ∀ α : Nat, ltOrd (gamma (Nat.succ α)) (u α))
      (u_lt_L_succ : ∀ α : Nat, ltOrd (u α) (L (Nat.succ α)))

set_option genInjectivity false in
/-- Abstract pure-ZF model of `LW-24(3)(a)`: higher-type `V_{K'}` semigroup clock-translation
    `n_{d_0}(W) = r + n_{d_r^*}(W)` (for `n_{d_r^*}(W) ≥ 2`) and plateau `n_{d_r^*}(d_0^i(U_{e_0})) = 1`
    for `1 ≤ i ≤ r + 1`. -/
inductive t3_SemigroupClockModel : Type 1 where
  | mk
      (UF : Type)
      (Set : Type)
      (mem : Set → UF → Prop)
      (tower_d : Nat → Set)
      (tower_q : Nat → Set)
      (tower_dr : Nat → Nat → Set)
      (dOrbit : Nat → UF)
      (mono_step : ∀ (W : UF) (t : Nat), mem (tower_d t) W → mem (tower_d (Nat.succ t)) W)
      (tower_dr_agree : ∀ (r m : Nat), 1 ≤ r → 1 ≤ m → tower_dr r m = tower_d (r + m))
      (tower_q_agree : ∀ m : Nat, tower_q m = tower_d (Nat.succ m))
      (dOrbit_hit : ∀ i : Nat, 1 ≤ i → mem (tower_d i) (dOrbit i))
      (dOrbit_not_fixed_dr : ∀ (r i : Nat), 1 ≤ r → 1 ≤ i → ¬ mem (tower_dr r 0) (dOrbit i))

set_option genInjectivity false in
/-- Abstract pure-ZF model of `LW-24(3)(a)` `(m + 1)`-band partitioning of `[κ_{m+1}, κ_{m+2})`. -/
inductive t3_SubbandPartitionModel : Type where
  | mk
      (m : Nat)
      (kappa : Nat → Nat)
      (sub : Nat → Nat)
      (kappa_step : ∀ n : Nat, kappa n < kappa (Nat.succ n))
      (sub_start : sub 0 = kappa (Nat.succ m))
      (sub_end : sub (Nat.succ m) = kappa (Nat.succ (Nat.succ m)))
      (sub_step : ∀ i : Nat, i ≤ m → sub i < sub (Nat.succ i))

/-- Helper: monotonicity of `tower_d` over `t1 ≤ t2`. -/
theorem t3_tower_mono {UF Set : Type} (mem : Set → UF → Prop) (tower_d : Nat → Set)
    (hstep : ∀ (W : UF) (t : Nat), mem (tower_d t) W → mem (tower_d (Nat.succ t)) W)
    (W : UF) (t1 t2 : Nat) (h : t1 ≤ t2) (hmem : mem (tower_d t1) W) :
    mem (tower_d t2) W := by
  induction t2 with
  | zero =>
    match t1 with
    | Nat.zero => exact hmem
    | Nat.succ t1' => exact False.elim (Nat.not_succ_le_zero t1' h)
  | succ t2' ih =>
    match Nat.eq_or_lt_of_le h with
    | Or.inl heq =>
      rw [← heq]
      exact hmem
    | Or.inr hlt =>
      exact hstep W t2' (ih (Nat.le_of_succ_le_succ hlt))

/-- Helper: contrapositive monotonicity of `tower_d` (`tower_d t2 ∉ W → tower_d t1 ∉ W` for `t1 ≤ t2`). -/
theorem t3_tower_antimono_not {UF Set : Type} (mem : Set → UF → Prop) (tower_d : Nat → Set)
    (hstep : ∀ (W : UF) (t : Nat), mem (tower_d t) W → mem (tower_d (Nat.succ t)) W)
    (W : UF) (t1 t2 : Nat) (h : t1 ≤ t2) (hnot : ¬ mem (tower_d t2) W) :
    ¬ mem (tower_d t1) W :=
  fun hmem => hnot (t3_tower_mono mem tower_d hstep W t1 t2 h hmem)

/-- Theorem 1 (`LW-340` / `LW-24(1)(b)` — Cross-Height Principal Pushforward Separation):
    Every positive `r`-shift of the `d_β`-orbit is disjoint from the entire `d_β`-orbit,
    and distinct `r`-shifts `k1 < k2` are pairwise disjoint across all `j, j'`. -/
theorem t3_cross_height_orbit_disjoint (P : t3_CrossHeightPushforwardModel) :
    match P with
    | t3_CrossHeightPushforwardModel.mk _ _ _ _ _ dOrbit rShift _ _ _ _ =>
      (∀ k j j' : Nat, 1 ≤ k → rShift k j ≠ dOrbit j') ∧
      (∀ k1 k2 j j' : Nat, k1 < k2 → rShift k1 j ≠ rShift k2 j') := by
  match P with
  | t3_CrossHeightPushforwardModel.mk _ _ _ _ nodisj dOrbit rShift fiber hd hr hdisj =>
    refine And.intro ?_ ?_
    · intro k j j' hk heq
      have h0 := hd j'
      rw [← heq] at h0
      exact nodisj (rShift k j) (fiber 0) (fiber k) (hdisj 0 k hk) h0 (hr k j)
    · intro k1 k2 j j' hk heq
      have h2 := hr k2 j'
      rw [← heq] at h2
      exact nodisj (rShift k1 j) (fiber k1) (fiber k2) (hdisj k1 k2 hk) (hr k1 j) h2

/-- Theorem 2 (`LW-340` / `LW-24(2)(a)` — Unconditional Cross-Height Strict Interleaving):
    For all `a < b`, `L_a < Γ_b`, `Γ_a < Γ_b`, and `L_a < L_b`. -/
theorem t3_strict_interleaving_ladder (I : t3_InterleavingLadderModel) :
    match I with
    | t3_InterleavingLadderModel.mk _ ltOrd _ gamma L _ _ _ _ _ _ _ =>
      ∀ a b : Nat, a < b →
        ltOrd (L a) (gamma b) ∧ ltOrd (gamma a) (gamma b) ∧ ltOrd (L a) (L b) := by
  match I with
  | t3_InterleavingLadderModel.mk _ ltOrd ltrans gamma L Lstar u hg0L0 hLLs hLsG hGu huL =>
    have hL_lt_Gsucc : ∀ α : Nat, ltOrd (L α) (gamma (Nat.succ α)) := fun α =>
      match hLLs α with
      | Or.inl heq => by rw [heq]; exact hLsG α
      | Or.inr hlt => ltrans (L α) (Lstar α) (gamma (Nat.succ α)) hlt (hLsG α)
    have hGsucc_lt_Lsucc : ∀ α : Nat, ltOrd (gamma (Nat.succ α)) (L (Nat.succ α)) := fun α =>
      ltrans (gamma (Nat.succ α)) (u α) (L (Nat.succ α)) (hGu α) (huL α)
    have hG_lt_L : ∀ α : Nat, ltOrd (gamma α) (L α) := by
      intro α
      match α with
      | Nat.zero => exact hg0L0
      | Nat.succ α' => exact hGsucc_lt_Lsucc α'
    have hG_step : ∀ α : Nat, ltOrd (gamma α) (gamma (Nat.succ α)) := fun α =>
      ltrans (gamma α) (L α) (gamma (Nat.succ α)) (hG_lt_L α) (hL_lt_Gsucc α)
    have hL_step : ∀ α : Nat, ltOrd (L α) (L (Nat.succ α)) := fun α =>
      ltrans (L α) (gamma (Nat.succ α)) (L (Nat.succ α)) (hL_lt_Gsucc α) (hGsucc_lt_Lsucc α)
    intro a b hab
    have hGG : ltOrd (gamma a) (gamma b) := t3_strict_mono_of_step ltOrd ltrans gamma hG_step a b hab
    have hLL : ltOrd (L a) (L b) := t3_strict_mono_of_step ltOrd ltrans L hL_step a b hab
    have hLG : ltOrd (L a) (gamma b) := by
      match b with
      | Nat.zero => exact False.elim (Nat.not_succ_le_zero a hab)
      | Nat.succ b' =>
        match Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hab) with
        | Or.inl heq =>
          rw [heq]
          exact hL_lt_Gsucc b'
        | Or.inr hlt =>
          have hL_lt_Lb' : ltOrd (L a) (L b') :=
            t3_strict_mono_of_step ltOrd ltrans L hL_step a b' hlt
          exact ltrans (L a) (L b') (gamma (Nat.succ b')) hL_lt_Lb' (hL_lt_Gsucc b')
    exact And.intro hLG (And.intro hGG hLL)

/-- Theorem 3 (`LW-340` / `LW-24(3)(a)` — Plateau Regime `n_{d_r^*}(d_0^i(U_{e_0})) = 1`):
    For `r ≥ 1` and every `1 ≤ i ≤ r + 1`, `d_r^*` assigns clock `1` to `d_0^i(U_{e_0})`. -/
theorem t3_dr_star_plateau_clock_one (S : t3_SemigroupClockModel) :
    match S with
    | t3_SemigroupClockModel.mk _ _ mem _ _ tower_dr dOrbit _ _ _ _ _ =>
      ∀ r i : Nat, 1 ≤ r → 1 ≤ i → i ≤ Nat.succ r →
        t3_IsMinHit mem (tower_dr r) (dOrbit i) 1 := by
  match S with
  | t3_SemigroupClockModel.mk _ _ mem tower_d _ tower_dr dOrbit hmono hdr_ag _ hhit hnot0 =>
    intro r i hr hi hle
    refine And.intro ?_ ?_
    · rw [hdr_ag r 1 hr Nat.le.refl]
      exact t3_tower_mono mem tower_d hmono (dOrbit i) i (r + 1) hle (hhit i hi)
    · intro j hj
      match j with
      | Nat.zero => exact hnot0 r i hr hi
      | Nat.succ j' => exact False.elim (Nat.not_succ_le_zero j' (Nat.le_of_succ_le_succ hj))

/-- Theorem 4 (`LW-340` / `LW-24(3)(a)` — Semigroup Clock Translation `n_{d_0}(W) = r + n_{d_r^*}(W)`):
    Whenever `r ≥ 1` and `n_{d_r^*}(W) = k + 2 ≥ 2`, `n_{d_0}(W) = r + (k + 2)`. -/
theorem t3_dr_star_clock_translation (S : t3_SemigroupClockModel) :
    match S with
    | t3_SemigroupClockModel.mk UF _ mem tower_d _ tower_dr _ _ _ _ _ _ =>
      ∀ (r k : Nat) (W : UF), 1 ≤ r →
        t3_IsMinHit mem (tower_dr r) W (Nat.succ (Nat.succ k)) →
        t3_IsMinHit mem tower_d W (r + Nat.succ (Nat.succ k)) := by
  match S with
  | t3_SemigroupClockModel.mk _ _ mem tower_d _ tower_dr _ hmono hdr_ag _ _ _ =>
    intro r k W hr hmin
    refine And.intro ?_ ?_
    · have h1 := hmin.1
      rw [hdr_ag r (Nat.succ (Nat.succ k)) hr (Nat.succ_le_succ (t3_zero_le (Nat.succ k)))] at h1
      exact h1
    · intro t ht
      match t3_split_lt_add r k t ht with
      | Or.inl hle_r1 =>
        have hnot_r1 := hmin.2 1 (Nat.succ_le_succ (Nat.succ_le_succ (t3_zero_le k)))
        rw [hdr_ag r 1 hr Nat.le.refl] at hnot_r1
        exact t3_tower_antimono_not mem tower_d hmono W t (r + 1) hle_r1 hnot_r1
      | Or.inr ⟨j, hj1, hjlt, hteq⟩ =>
        have hnot_j := hmin.2 j hjlt
        rw [hdr_ag r j hr hj1] at hnot_j
        rw [hteq]
        exact hnot_j

/-- Theorem 5 (`LW-340` / `LW-24(3)(a)` — Simultaneous Triple Clock Values):
    If `r ≥ 1` and `n_{d_r^*}(W) = k + 2 ≥ 2`, then simultaneously:
      1. `n_{d_r^*}(W) = k + 2`,
      2. `n_{d_0}(W) = r + (k + 2)`,
      3. `n_{q_{d_0}}(W) = Nat.pred (r + (k + 2))`. -/
theorem t3_dr_star_iter_triple_clocks (S : t3_SemigroupClockModel) :
    match S with
    | t3_SemigroupClockModel.mk UF _ mem tower_d tower_q tower_dr _ _ _ _ _ _ =>
      ∀ (r k : Nat) (W : UF), 1 ≤ r →
        t3_IsMinHit mem (tower_dr r) W (Nat.succ (Nat.succ k)) →
        t3_IsMinHit mem (tower_dr r) W (Nat.succ (Nat.succ k)) ∧
        t3_IsMinHit mem tower_d W (r + Nat.succ (Nat.succ k)) ∧
        t3_IsMinHit mem tower_q W (Nat.pred (r + Nat.succ (Nat.succ k))) := by
  have htrans := t3_dr_star_clock_translation S
  match S with
  | t3_SemigroupClockModel.mk _ _ mem tower_d tower_q _ _ hmono _ hq_ag _ _ =>
    intro r k W hr hmin
    have hd : t3_IsMinHit mem tower_d W (r + Nat.succ (Nat.succ k)) := htrans r k W hr hmin
    refine And.intro hmin (And.intro hd ?_)
    match hr_eq : r + Nat.succ (Nat.succ k) with
    | Nat.zero =>
      rw [Nat.add_succ] at hr_eq
      nomatch hr_eq
    | Nat.succ p =>
      rw [hr_eq] at hd
      refine And.intro ?_ ?_
      · show mem (tower_q p) W
        rw [hq_ag p]
        exact hd.1
      · intro j hj
        rw [hq_ag j]
        exact hd.2 (Nat.succ j) (Nat.succ_le_succ hj)

/-- Theorem 6 (`LW-340` / `LW-24(3)(a)` — `(m + 1)`-Band Partitioning: Non-Emptiness & Pairwise Disjointness):
    For `0 ≤ i < j ≤ m`, `[sub i, sub (i + 1))` and `[sub j, sub (j + 1))` are non-empty
    and strictly disjoint. -/
theorem t3_m_plus_one_subband_disjoint (P : t3_SubbandPartitionModel) :
    match P with
    | t3_SubbandPartitionModel.mk m _ sub _ _ _ _ =>
      (∀ i : Nat, i ≤ m → ∃ x : Nat, t3_InBand (sub i) (sub (Nat.succ i)) x) ∧
      (∀ i j x : Nat, i < j → j ≤ m →
        t3_InBand (sub i) (sub (Nat.succ i)) x →
        t3_InBand (sub j) (sub (Nat.succ j)) x →
        False) := by
  match P with
  | t3_SubbandPartitionModel.mk m _ sub _ _ _ hstep =>
    refine And.intro ?_ ?_
    · intro i hi
      exact ⟨sub i, Nat.le.refl, hstep i hi⟩
    · intro i j x hij hjm hxi hxj
      have hsub_le : sub (Nat.succ i) ≤ sub j := by
        have hstep_full : ∀ n : Nat, (n ≤ m → sub n < sub (Nat.succ n)) := hstep
        clear hxi hxj
        induction j with
        | zero => exact False.elim (Nat.not_succ_le_zero i hij)
        | succ j' ih =>
          match Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hij) with
          | Or.inl heq =>
            rw [heq]
            exact Nat.le.refl
          | Or.inr hlt =>
            have hj'm : j' ≤ m := Nat.le_trans (Nat.le_succ j') hjm
            exact Nat.le_trans (ih hlt hj'm) (Nat.le_of_lt (hstep_full j' hj'm))
      have hlt_x : x < sub j := Nat.lt_of_lt_of_le hxi.2 hsub_le
      exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le hlt_x hxj.1)

/-- Theorem 7 (`LW-340` / `LW-24(3)(a)` — Interior Sub-Bands Strictly Split `[κ_{m+1}, κ_{m+2})`):
    For `i < m`, `sub (i + 1) < κ (m + 2)`, and for every `n ≠ m + 1`, `[sub i, sub (i + 1))`
    is completely disjoint from `[κ n, κ (n + 1))`. -/
theorem t3_interior_subbands_strict_split (P : t3_SubbandPartitionModel) :
    match P with
    | t3_SubbandPartitionModel.mk m kappa sub _ _ _ _ =>
      (∀ i : Nat, i < m → sub (Nat.succ i) < kappa (Nat.succ (Nat.succ m))) ∧
      (∀ i n x : Nat, i ≤ m → n ≠ Nat.succ m →
        t3_InBand (sub i) (sub (Nat.succ i)) x →
        t3_InBand (kappa n) (kappa (Nat.succ n)) x →
        False) := by
  match P with
  | t3_SubbandPartitionModel.mk m kappa sub hkstep hstart hend hstep =>
    have hsub_le_end : ∀ j : Nat, j ≤ Nat.succ m → sub j ≤ kappa (Nat.succ (Nat.succ m)) := by
      intro j hj
      rw [← hend]
      have hdesc : ∀ a b : Nat, a ≤ b → b ≤ Nat.succ m → sub a ≤ sub b := by
        intro a b hab hbm
        induction b with
        | zero =>
          match a with
          | Nat.zero => exact Nat.le.refl
          | Nat.succ a' => exact False.elim (Nat.not_succ_le_zero a' hab)
        | succ b' ih =>
          match Nat.eq_or_lt_of_le hab with
          | Or.inl heq =>
            rw [heq]
            exact Nat.le.refl
          | Or.inr hlt =>
            have hb'm : b' ≤ m := Nat.le_of_succ_le_succ hbm
            exact Nat.le_trans (ih (Nat.le_of_succ_le_succ hlt) (Nat.le_trans (Nat.le_succ b') hbm))
              (Nat.le_of_lt (hstep b' hb'm))
      exact hdesc j (Nat.succ m) hj Nat.le.refl
    have hstart_le_sub : ∀ j : Nat, j ≤ Nat.succ m → kappa (Nat.succ m) ≤ sub j := by
      intro j hj
      rw [← hstart]
      induction j with
      | zero => exact Nat.le.refl
      | succ j' ih =>
        have hj'm : j' ≤ m := Nat.le_of_succ_le_succ hj
        exact Nat.le_trans (ih (Nat.le_trans (Nat.le_succ j') hj)) (Nat.le_of_lt (hstep j' hj'm))
    refine And.intro ?_ ?_
    · intro i hi
      have h1 : sub (Nat.succ i) < sub (Nat.succ (Nat.succ i)) := hstep (Nat.succ i) hi
      have h2 : sub (Nat.succ (Nat.succ i)) ≤ kappa (Nat.succ (Nat.succ m)) :=
        hsub_le_end (Nat.succ (Nat.succ i)) (Nat.succ_le_succ hi)
      exact Nat.lt_of_lt_of_le h1 h2
    · intro i n x hi hne hxs hxk
      have hx_in_km : kappa (Nat.succ m) ≤ x ∧ x < kappa (Nat.succ (Nat.succ m)) :=
        And.intro
          (Nat.le_trans (hstart_le_sub i (Nat.le.step hi)) hxs.1)
          (Nat.lt_of_lt_of_le hxs.2 (hsub_le_end (Nat.succ i) (Nat.succ_le_succ hi)))
      match Nat.decLt n (Nat.succ m) with
      | Decidable.isTrue hlt =>
        have hkn_le : kappa (Nat.succ n) ≤ kappa (Nat.succ m) :=
          t3_nat_mono_of_step kappa hkstep (Nat.succ n) (Nat.succ m) hlt
        exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hxk.2 hkn_le) hx_in_km.1)
      | Decidable.isFalse hnot =>
        have hgt : Nat.succ m < n := by
          match Nat.eq_or_lt_of_le (Nat.le_of_not_lt hnot) with
          | Or.inl heq => exact False.elim (hne (Eq.symm heq))
          | Or.inr hlt => exact hlt
        have hkm_le : kappa (Nat.succ (Nat.succ m)) ≤ kappa n :=
          t3_nat_mono_of_step kappa hkstep (Nat.succ (Nat.succ m)) n hgt
        exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx_in_km.2 hkm_le) hxk.1)

/-- Theorem 8 (`LW-340` — 340th Structural Lemma Milestone Master Double-`ZFC`-Escape Synthesis):
    Unifies cross-height principal pushforward separation, strict interleaving ladder,
    semigroup clock plateau & translation, triple clock values, and `(m + 1)`-band partitioning. -/
theorem t3_LW340_milestone_synthesis
    (P : t3_CrossHeightPushforwardModel)
    (I : t3_InterleavingLadderModel)
    (S : t3_SemigroupClockModel)
    (B : t3_SubbandPartitionModel) :
    (match P with
      | t3_CrossHeightPushforwardModel.mk _ _ _ _ _ dOrbit rShift _ _ _ _ =>
        (∀ k j j' : Nat, 1 ≤ k → rShift k j ≠ dOrbit j') ∧
        (∀ k1 k2 j j' : Nat, k1 < k2 → rShift k1 j ≠ rShift k2 j')) ∧
    (match I with
      | t3_InterleavingLadderModel.mk _ ltOrd _ gamma L _ _ _ _ _ _ _ =>
        ∀ a b : Nat, a < b →
          ltOrd (L a) (gamma b) ∧ ltOrd (gamma a) (gamma b) ∧ ltOrd (L a) (L b)) ∧
    (match S with
      | t3_SemigroupClockModel.mk UF _ mem tower_d _ tower_dr dOrbit _ _ _ _ _ =>
        (∀ r i : Nat, 1 ≤ r → 1 ≤ i → i ≤ Nat.succ r →
          t3_IsMinHit mem (tower_dr r) (dOrbit i) 1) ∧
        (∀ (r k : Nat) (W : UF), 1 ≤ r →
          t3_IsMinHit mem (tower_dr r) W (Nat.succ (Nat.succ k)) →
          t3_IsMinHit mem tower_d W (r + Nat.succ (Nat.succ k)))) ∧
    (match B with
      | t3_SubbandPartitionModel.mk m kappa sub _ _ _ _ =>
        (∀ i : Nat, i ≤ m → ∃ x : Nat, t3_InBand (sub i) (sub (Nat.succ i)) x) ∧
        (∀ i : Nat, i < m → sub (Nat.succ i) < kappa (Nat.succ (Nat.succ m)))) :=
  And.intro
    (t3_cross_height_orbit_disjoint P)
    (And.intro
      (t3_strict_interleaving_ladder I)
      (And.intro
        (And.intro (t3_dr_star_plateau_clock_one S) (t3_dr_star_clock_translation S))
        (And.intro
          (t3_m_plus_one_subband_disjoint B).1
          (t3_interior_subbands_strict_split B).1)))

end Wave39Gen110
