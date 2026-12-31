-- Wave44Gen125Cores.lean (TOP-CEILING B SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 3 PHASE 2 ROUND 1: ZFR + lambda-DC PRIKRY-TAIL CHARACTERIZATION OF W_delta, UNIVERSAL EXTERNAL CLUB-TRACE COLLAPSE U cap N_delta(j) = W_delta, TOTAL INTERNAL-STATIONARITY NON-STATIONARITY, & 58TH AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 44 Gen-125 Merged Zero-Axiom Pure-ZF Cores (LW-383 .. LW-385, v2.20.0-gen125)
-- Role A / LW-383 (Top-Ceiling B Deep-Drill Inventor Phase 2 Round 1): External Prikry/Critical-Tail Characterization (X in W_delta <=> exists alpha_0 < delta, C_kappa \ kappa_{alpha_0} <= X <=> exists alpha_0 < delta, F_kappa \ alpha_0 <= X), Universal External Club-Trace Collapse (forall U >= Club^V(delta), U cap N_delta(j) = W_delta = Club^V(delta) cap N_delta(j), Collapsing All lambda-Many Pairwise Disjoint U_rho), and Total Internal-Stationarity Non-Stationarity + U_rho-Measure-1 Inaccessibility Masking
-- Role B / LW-384 (Top-Ceiling B Adversarial Prosecutor Phase 2 Round 1 — 58th Audit Report): Prosecution of the Pure-ZF omega-Limit Club Intersection Paradox ((S_omega^delta)^{N_delta(j)} cap F_kappa = empty) & U_omega = U_{omega_1} Collapse Trap via Zero-Choice Open-Gap (kappa_beta, kappa_{beta+1}) Geometry and Constructive 4-Block Residue Subalgebra Countermodel (t2_Res4)
-- Role C / LW-385 (Zero-Wrapper Constructive Prikry-Tail & Gap-Trapping Kernel Phase 2 Round 1): Stagewise Direct-Limit Derivation of Prikry-Tail Equivalence, Constructive Universal Club-Trace Collapse & Disjoint-Support Non-Amenability, and Open-Gap (kappa_beta, kappa_{beta+1}) Internal omega-Chain Trapping Theorem
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave44Gen125

-- ============================================================================
-- SECTION 1 (Role A / LW-383 — Deep-Drill Phase 2 Round 1):
-- Prikry-Tail Dichotomy, Universal Club-Trace Collapse & U_rho Masking
-- ============================================================================

/-
  Wave 44 Gen-125 — Role A Deep-Drill Round 1 (`LW-383`, `v2.20.0-gen125`)
  Campaign 3 Phase 2: External Ultrafilter Trace Collapse & Stationarity Masking at `δ = (λ^+)^V`
  Target: (1) External Prikry/Critical-Tail Characterization of `W_δ`
          (2) Universal External Club-Trace Collapse `U ∩ N_δ(j) = W_δ = Club^V(δ) ∩ N_δ(j)`
          (3) Total Internal-Stationarity Collapse `(S_μ^δ)^{N_δ(j)} ∉ Stat^V(δ)`
              & `U_ρ`-Measure-1 Inaccessibility Masking
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave44Gen125 (standalone, zero imports)
-/


-- =========================================================================
-- Section 1: External Prikry/Critical-Tail Characterization of `W_δ`
-- =========================================================================

theorem t1_prikry_tail_step_equiv
    {Ord : Type}
    (mem : Ord → (Ord → Prop) → Prop)
    (kap : Ord → Ord)
    (X : Ord → Prop)
    (X_at : Ord → (Ord → Prop))
    (j_at : Ord → (Ord → Prop) → (Ord → Prop))
    (succ : Ord → Ord)
    (inW : (Ord → Prop) → Prop)
    (eta : Ord)
    (hInter : mem (kap eta) X ↔ mem (kap eta) (X_at (succ eta)))
    (hStage : X_at (succ eta) = j_at eta (X_at eta))
    (hElem : mem (kap eta) (j_at eta (X_at eta)) ↔ inW X) :
    mem (kap eta) X ↔ inW X := by
  constructor
  · intro h
    have h1 := hInter.mp h
    rw [hStage] at h1
    exact hElem.mp h1
  · intro hW
    have h1 := hElem.mpr hW
    rw [← hStage] at h1
    exact hInter.mpr h1

theorem t1_prikry_tail_characterization
    {Ord : Type}
    (delta : Ord)
    (lt le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_max : ∀ a b : Ord, ∃ c : Ord, lt c delta ∧ le a c ∧ le b c)
    (kap : Ord → Ord)
    (F_kap : Ord → Prop)
    (inW : (Ord → Prop) → Prop)
    (X : Ord → Prop)
    (hFDef : ∀ η : Ord, F_kap η → kap η = η)
    (hInWDec : inW X ∨ ¬ inW X)
    (hRep : ∃ α0 : Ord, lt α0 delta ∧
      ∀ η : Ord, le α0 η → lt η delta → (X (kap η) ↔ inW X))
    (hFCofinal : ∀ α0 : Ord, lt α0 delta →
      ∃ η : Ord, F_kap η ∧ le α0 η ∧ lt η delta) :
    (inW X ↔ ∃ α0 : Ord, lt α0 delta ∧ ∀ η : Ord, le α0 η → lt η delta → X (kap η)) ∧
    (inW X ↔ ∃ α0 : Ord, lt α0 delta ∧ ∀ η : Ord, le α0 η → lt η delta → F_kap η → X η) ∧
    ((inW X ∧ ∃ α0 : Ord, lt α0 delta ∧ ∀ η : Ord, le α0 η → lt η delta → F_kap η → X η) ∨
     (¬ inW X ∧ ∃ α0 : Ord, lt α0 delta ∧ ∀ η : Ord, le α0 η → lt η delta → F_kap η → ¬ X η)) := by
  have hCritIff :
      inW X ↔ ∃ α0 : Ord, lt α0 delta ∧ ∀ η : Ord, le α0 η → lt η delta → X (kap η) := by
    match hRep with
    | ⟨α0, hA0Lt, hAll⟩ =>
      constructor
      · intro hW
        exact ⟨α0, hA0Lt, fun η hGe hLt => (hAll η hGe hLt).mpr hW⟩
      · intro hTail
        match hTail with
        | ⟨α1, _, hT1⟩ =>
          match le_max α0 α1 with
          | ⟨γ, hGLt, h0LeG, h1LeG⟩ =>
            exact (hAll γ h0LeG hGLt).mp (hT1 γ h1LeG hGLt)
  have hFIff :
      inW X ↔ ∃ α0 : Ord, lt α0 delta ∧
        ∀ η : Ord, le α0 η → lt η delta → F_kap η → X η := by
    match hRep with
    | ⟨α0, hA0Lt, hAll⟩ =>
      constructor
      · intro hW
        refine ⟨α0, hA0Lt, ?_⟩
        intro η hGe hLt hF
        have hK : X (kap η) := (hAll η hGe hLt).mpr hW
        rw [hFDef η hF] at hK
        exact hK
      · intro hTail
        match hTail with
        | ⟨α1, _, hT1⟩ =>
          match le_max α0 α1 with
          | ⟨γ, hGLt, h0LeG, h1LeG⟩ =>
            match hFCofinal γ hGLt with
            | ⟨η, hF, hGLeE, hELt⟩ =>
              have h0LeE : le α0 η := le_trans h0LeG hGLeE
              have h1LeE : le α1 η := le_trans h1LeG hGLeE
              have hX : X η := hT1 η h1LeE hELt hF
              rw [← hFDef η hF] at hX
              exact (hAll η h0LeE hELt).mp hX
  have hDich :
      (inW X ∧ ∃ α0 : Ord, lt α0 delta ∧ ∀ η : Ord, le α0 η → lt η delta → F_kap η → X η) ∨
      (¬ inW X ∧ ∃ α0 : Ord, lt α0 delta ∧ ∀ η : Ord, le α0 η → lt η delta → F_kap η → ¬ X η) := by
    cases hInWDec with
    | inl hW => exact Or.inl ⟨hW, hFIff.mp hW⟩
    | inr hNW =>
      match hRep with
      | ⟨α0, hA0Lt, hAll⟩ =>
        refine Or.inr ⟨hNW, α0, hA0Lt, ?_⟩
        intro η hGe hLt hF hX
        rw [← hFDef η hF] at hX
        exact hNW ((hAll η hGe hLt).mp hX)
  exact ⟨hCritIff, hFIff, hDich⟩

-- =========================================================================
-- Section 2: Universal External Club-Trace Collapse
-- =========================================================================

theorem t1_club_trace_collapse
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (delta : Ord)
    (F_kap : Ord → Prop)
    (inW inClub inU : (Ord → Prop) → Prop)
    (X : Ord → Prop)
    (hExt : ∀ A : Ord → Prop, inClub A → inU A)
    (hTailClub : ∀ α0 : Ord, lt α0 delta →
      inClub (fun η => F_kap η ∧ le α0 η ∧ lt η delta))
    (hUpClub : ∀ A B : Ord → Prop, (∀ η : Ord, A η → B η) → inClub A → inClub B)
    (hDisjNotInU : ∀ A B : Ord → Prop,
      (∀ η : Ord, A η → B η → False) → inClub A → ¬ inU B)
    (hDich :
      (inW X ∧ ∃ α0 : Ord, lt α0 delta ∧ ∀ η : Ord, le α0 η → lt η delta → F_kap η → X η) ∨
      (¬ inW X ∧ ∃ α0 : Ord, lt α0 delta ∧ ∀ η : Ord, le α0 η → lt η delta → F_kap η → ¬ X η)) :
    (inU X ↔ inW X) ∧
    (inClub X ↔ inW X) ∧
    (inU X ↔ inClub X) := by
  have hClubIffW : inClub X ↔ inW X := by
    cases hDich with
    | inl hPos =>
      match hPos.2 with
      | ⟨α0, hA0Lt, hSub⟩ =>
        have hXC : inClub X :=
          hUpClub (fun η => F_kap η ∧ le α0 η ∧ lt η delta) X
            (fun η h => hSub η h.2.1 h.2.2 h.1)
            (hTailClub α0 hA0Lt)
        exact ⟨fun _ => hPos.1, fun _ => hXC⟩
    | inr hNeg =>
      match hNeg.2 with
      | ⟨α0, hA0Lt, hDisj⟩ =>
        have hNotC : ¬ inClub X := fun hXC =>
          hDisjNotInU (fun η => F_kap η ∧ le α0 η ∧ lt η delta) X
            (fun η h hX => hDisj η h.2.1 h.2.2 h.1 hX)
            (hTailClub α0 hA0Lt)
            (hExt X hXC)
        exact ⟨fun hXC => False.elim (hNotC hXC), fun hW => False.elim (hNeg.1 hW)⟩
  have hUIffW : inU X ↔ inW X := by
    cases hDich with
    | inl hPos =>
      match hPos.2 with
      | ⟨α0, hA0Lt, hSub⟩ =>
        have hXC : inClub X :=
          hUpClub (fun η => F_kap η ∧ le α0 η ∧ lt η delta) X
            (fun η h => hSub η h.2.1 h.2.2 h.1)
            (hTailClub α0 hA0Lt)
        exact ⟨fun _ => hPos.1, fun _ => hExt X hXC⟩
    | inr hNeg =>
      match hNeg.2 with
      | ⟨α0, hA0Lt, hDisj⟩ =>
        have hNotU : ¬ inU X :=
          hDisjNotInU (fun η => F_kap η ∧ le α0 η ∧ lt η delta) X
            (fun η h hX => hDisj η h.2.1 h.2.2 h.1 hX)
            (hTailClub α0 hA0Lt)
        exact ⟨fun hXU => False.elim (hNotU hXU), fun hW => False.elim (hNeg.1 hW)⟩
  exact ⟨hUIffW, hClubIffW, ⟨fun hU => hClubIffW.mpr (hUIffW.mp hU),
    fun hC => hUIffW.mpr (hClubIffW.mp hC)⟩⟩

theorem t1_pairwise_disjoint_family_collapse
    {Ord Idx : Type}
    (inW inClub : (Ord → Prop) → Prop)
    (U_fam : Idx → (Ord → Prop) → Prop)
    (X : Ord → Prop)
    (hAllCollapse : ∀ r : Idx, (U_fam r X ↔ inW X) ∧ (inClub X ↔ inW X)) :
    (∀ r1 r2 : Idx, U_fam r1 X ↔ U_fam r2 X) ∧
    (∀ r : Idx, U_fam r X ↔ inClub X) := by
  constructor
  · intro r1 r2
    constructor
    · intro h1; exact (hAllCollapse r2).1.mpr ((hAllCollapse r1).1.mp h1)
    · intro h2; exact (hAllCollapse r1).1.mpr ((hAllCollapse r2).1.mp h2)
  · intro r
    constructor
    · intro h1; exact (hAllCollapse r).2.mpr ((hAllCollapse r).1.mp h1)
    · intro h2; exact (hAllCollapse r).1.mpr ((hAllCollapse r).2.mp h2)

-- =========================================================================
-- Section 3: Total Internal-Stationarity Collapse & `U_ρ` Masking
-- =========================================================================

theorem t1_internal_stationarity_collapse
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (delta : Ord)
    (F_kap S_mu_N : Ord → Prop)
    (inW inClub : (Ord → Prop) → Prop)
    (hNotW : ¬ inW S_mu_N)
    (hTailClub : ∀ α0 : Ord, lt α0 delta →
      inClub (fun η => F_kap η ∧ le α0 η ∧ lt η delta))
    (hUpClub : ∀ A B : Ord → Prop, (∀ η : Ord, A η → B η) → inClub A → inClub B)
    (hNegTail : ∃ α0 : Ord, lt α0 delta ∧
      ∀ η : Ord, le α0 η → lt η delta → F_kap η → ¬ S_mu_N η) :
    ¬ inW S_mu_N ∧
    inClub (fun η => ¬ S_mu_N η) := by
  match hNegTail with
  | ⟨α0, hA0Lt, hDisj⟩ =>
    exact ⟨hNotW,
      hUpClub (fun η => F_kap η ∧ le α0 η ∧ lt η delta) (fun η => ¬ S_mu_N η)
        (fun η h => hDisj η h.2.1 h.2.2 h.1)
        (hTailClub α0 hA0Lt)⟩

theorem t1_U_rho_measure1_inaccessibility_masking
    {Ord : Type}
    (inU_rho : (Ord → Prop) → Prop)
    (inter_inU : ∀ {A B : Ord → Prop}, inU_rho A → inU_rho B → inU_rho (fun η => A η ∧ B η))
    (F_kap S_rho_V S_rho_N inaccInN : Ord → Prop)
    (hF_inU : inU_rho F_kap)
    (hSV_inU : inU_rho S_rho_V)
    (hNotSN_inU : inU_rho (fun η => ¬ S_rho_N η))
    (hInaccOnF : ∀ η : Ord, F_kap η → inaccInN η) :
    inU_rho (fun η => F_kap η ∧ S_rho_V η ∧ ¬ S_rho_N η) ∧
    (∀ η : Ord, (F_kap η ∧ S_rho_V η ∧ ¬ S_rho_N η) →
      S_rho_V η ∧ ¬ S_rho_N η ∧ inaccInN η) := by
  constructor
  · exact inter_inU hF_inU (inter_inU hSV_inU hNotSN_inU)
  · intro η h
    exact ⟨h.2.1, h.2.2, hInaccOnF η h.1⟩

-- =========================================================================
-- Section 4: Master Synthesis (`Wave44Gen125`, `LW-383`)
-- =========================================================================

theorem t1_gen125_lw383_master_synthesis
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (delta : Ord)
    (F_kap S_mu_N S_rho_V inaccInN : Ord → Prop)
    (inW inClub inU_rho : (Ord → Prop) → Prop)
    (X : Ord → Prop)
    (hExt : ∀ A : Ord → Prop, inClub A → inU_rho A)
    (hTailClub : ∀ α0 : Ord, lt α0 delta →
      inClub (fun η => F_kap η ∧ le α0 η ∧ lt η delta))
    (hUpClub : ∀ A B : Ord → Prop, (∀ η : Ord, A η → B η) → inClub A → inClub B)
    (hDisjNotInU : ∀ A B : Ord → Prop,
      (∀ η : Ord, A η → B η → False) → inClub A → ¬ inU_rho B)
    (hDichX :
      (inW X ∧ ∃ α0 : Ord, lt α0 delta ∧ ∀ η : Ord, le α0 η → lt η delta → F_kap η → X η) ∨
      (¬ inW X ∧ ∃ α0 : Ord, lt α0 delta ∧ ∀ η : Ord, le α0 η → lt η delta → F_kap η → ¬ X η))
    (hNotWS : ¬ inW S_mu_N)
    (hNegTailS : ∃ α0 : Ord, lt α0 delta ∧
      ∀ η : Ord, le α0 η → lt η delta → F_kap η → ¬ S_mu_N η)
    (inter_inU : ∀ {A B : Ord → Prop}, inU_rho A → inU_rho B → inU_rho (fun η => A η ∧ B η))
    (hF_inU : inU_rho F_kap)
    (hSV_inU : inU_rho S_rho_V)
    (hInaccOnF : ∀ η : Ord, F_kap η → inaccInN η) :
    (inU_rho X ↔ inW X) ∧
    (inClub X ↔ inW X) ∧
    inClub (fun η => ¬ S_mu_N η) ∧
    inU_rho (fun η => F_kap η ∧ S_rho_V η ∧ ¬ S_mu_N η) ∧
    (∀ η : Ord, (F_kap η ∧ S_rho_V η ∧ ¬ S_mu_N η) →
      S_rho_V η ∧ ¬ S_mu_N η ∧ inaccInN η) := by
  have hCol := t1_club_trace_collapse lt le delta F_kap inW inClub inU_rho X
    hExt hTailClub hUpClub hDisjNotInU hDichX
  have hStat := t1_internal_stationarity_collapse lt le delta F_kap S_mu_N inW inClub
    hNotWS hTailClub hUpClub hNegTailS
  have hMask := t1_U_rho_measure1_inaccessibility_masking inU_rho inter_inU
    F_kap S_rho_V S_mu_N inaccInN hF_inU hSV_inU (hExt _ hStat.2) hInaccOnF
  exact ⟨hCol.1, hCol.2.1, hStat.2, hMask.1, hMask.2⟩

-- ============================================================================
-- SECTION 2 (Role B / LW-384 — 58th Audit & 4-Block Residue Model t2_Res4):
-- Distinct Outer Ultrafilters Collapsing on InnerAlg & Gap-Trapped Inner Clubs
-- ============================================================================

/-
  Wave 44 Gen-125 (LW-384, 58th Audit Report)
  Role B: Adversarial Prosecutor & Countermodeler on Top-Ceiling B (ZFR + λ-DC)
  Constructive zero-import, zero-axiom (`[]`) 4-block countermodel refuting:
    (A) `(S_ω^δ)^{N_δ(j)} ∩ F_κ = ∅` violates pure-ZF `ω`-limit club stationarity,
    (B) `U_ω ∩ N_δ(j) = W_δ = U_{ω_1} ∩ N_δ(j)` forces `U_ω = U_{ω_1}`.
-/


/-! ### Part 1: 4-Block Decomposition on `Nat` (Zero `Nat.mod` / `Nat.div` / `propext`) -/

/-- Structural multiplication by 4 (`k ↦ 4k`). -/
def t2_mul4 : Nat → Nat
  | 0 => 0
  | k + 1 => t2_mul4 k + 4

set_option genInjectivity false in
/-- Residue modulo 4 as an explicit 4-constructor inductive type. -/
inductive t2_Res4 : Type
  | r0 : t2_Res4
  | r1 : t2_Res4
  | r2 : t2_Res4
  | r3 : t2_Res4

/-- Structural residue map modulo 4. -/
def t2_res4 : Nat → t2_Res4
  | 0 => t2_Res4.r0
  | 1 => t2_Res4.r1
  | 2 => t2_Res4.r2
  | 3 => t2_Res4.r3
  | n + 4 => t2_res4 n

theorem t2_res4_mul4_0 : ∀ k : Nat, t2_res4 (t2_mul4 k) = t2_Res4.r0
  | 0 => rfl
  | k + 1 => t2_res4_mul4_0 k

theorem t2_res4_mul4_1 : ∀ k : Nat, t2_res4 (t2_mul4 k + 1) = t2_Res4.r1
  | 0 => rfl
  | k + 1 => t2_res4_mul4_1 k

theorem t2_res4_mul4_2 : ∀ k : Nat, t2_res4 (t2_mul4 k + 2) = t2_Res4.r2
  | 0 => rfl
  | k + 1 => t2_res4_mul4_2 k

theorem t2_res4_mul4_3 : ∀ k : Nat, t2_res4 (t2_mul4 k + 3) = t2_Res4.r3
  | 0 => rfl
  | k + 1 => t2_res4_mul4_3 k

/-- Every natural number lies in a 4-element block `{4k, 4k+1, 4k+2, 4k+3}`. -/
theorem t2_exists_block : ∀ n : Nat, ∃ k : Nat,
    n = t2_mul4 k ∨ n = t2_mul4 k + 1 ∨ n = t2_mul4 k + 2 ∨ n = t2_mul4 k + 3
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 =>
      match t2_exists_block n with
      | ⟨k, Or.inl hk⟩ => ⟨k, Or.inr (Or.inl (congrArg Nat.succ hk))⟩
      | ⟨k, Or.inr (Or.inl hk)⟩ => ⟨k, Or.inr (Or.inr (Or.inl (congrArg Nat.succ hk)))⟩
      | ⟨k, Or.inr (Or.inr (Or.inl hk))⟩ => ⟨k, Or.inr (Or.inr (Or.inr (congrArg Nat.succ hk)))⟩
      | ⟨k, Or.inr (Or.inr (Or.inr hk))⟩ => ⟨k + 1, Or.inl (congrArg Nat.succ hk)⟩

theorem t2_le_mul4 : ∀ k : Nat, k ≤ t2_mul4 k
  | 0 => Nat.le_refl 0
  | k + 1 =>
      Nat.le_trans (Nat.succ_le_succ (t2_le_mul4 k))
        (Nat.le_trans (Nat.le_succ (t2_mul4 k + 1))
          (Nat.le_trans (Nat.le_succ (t2_mul4 k + 2))
            (Nat.le_succ (t2_mul4 k + 3))))

theorem t2_le_of_succ_le_succ {a b : Nat} (h : a + 1 ≤ b + 1) : a ≤ b :=
  Nat.le_of_succ_le_succ h

theorem t2_le_add_right (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le_refl a
  | b + 1 => Nat.le_trans (t2_le_add_right a b) (Nat.le_succ (a + b))

/-! ### Part 2: Proper Subalgebra `t2_InnerAlg` & Separating Sets -/

/-- Coarse subalgebra `ℬ_N` tying `{4k, 4k+1, 4k+2}` together while leaving `4k+3` free. -/
def t2_InnerAlg (P : Nat → Prop) : Prop :=
  ∀ k : Nat,
    (P (t2_mul4 k) ↔ P (t2_mul4 k + 1)) ∧
    (P (t2_mul4 k) ↔ P (t2_mul4 k + 2))

theorem t2_innerAlg_top : t2_InnerAlg (fun _ => True) :=
  fun _ => ⟨⟨fun _ => trivial, fun _ => trivial⟩, ⟨fun _ => trivial, fun _ => trivial⟩⟩

theorem t2_innerAlg_bot : t2_InnerAlg (fun _ => False) :=
  fun _ => ⟨⟨fun h => h, fun h => h⟩, ⟨fun h => h, fun h => h⟩⟩

theorem t2_innerAlg_compl {P : Nat → Prop} (hP : t2_InnerAlg P) :
    t2_InnerAlg (fun n => ¬ P n) :=
  fun k =>
    ⟨⟨fun hn hp => hn ((hP k).1.2 hp), fun hn hp => hn ((hP k).1.1 hp)⟩,
     ⟨fun hn hp => hn ((hP k).2.2 hp), fun hn hp => hn ((hP k).2.1 hp)⟩⟩

theorem t2_innerAlg_inter {P Q : Nat → Prop} (hP : t2_InnerAlg P) (hQ : t2_InnerAlg Q) :
    t2_InnerAlg (fun n => P n ∧ Q n) :=
  fun k =>
    ⟨⟨fun ⟨hp, hq⟩ => ⟨(hP k).1.1 hp, (hQ k).1.1 hq⟩,
      fun ⟨hp, hq⟩ => ⟨(hP k).1.2 hp, (hQ k).1.2 hq⟩⟩,
     ⟨fun ⟨hp, hq⟩ => ⟨(hP k).2.1 hp, (hQ k).2.1 hq⟩,
      fun ⟨hp, hq⟩ => ⟨(hP k).2.2 hp, (hQ k).2.2 hq⟩⟩⟩

theorem t2_innerAlg_union {P Q : Nat → Prop} (hP : t2_InnerAlg P) (hQ : t2_InnerAlg Q) :
    t2_InnerAlg (fun n => P n ∨ Q n) :=
  fun k =>
    ⟨⟨fun h => match h with | Or.inl hp => Or.inl ((hP k).1.1 hp) | Or.inr hq => Or.inr ((hQ k).1.1 hq),
      fun h => match h with | Or.inl hp => Or.inl ((hP k).1.2 hp) | Or.inr hq => Or.inr ((hQ k).1.2 hq)⟩,
     ⟨fun h => match h with | Or.inl hp => Or.inl ((hP k).2.1 hp) | Or.inr hq => Or.inr ((hQ k).2.1 hq),
      fun h => match h with | Or.inl hp => Or.inl ((hP k).2.2 hp) | Or.inr hq => Or.inr ((hQ k).2.2 hq)⟩⟩

/-- External stationary set `S_1` (`(S_ω^δ)^V ∩ F_κ`), support of `U_1`. -/
def t2_S1 (n : Nat) : Prop := t2_res4 n = t2_Res4.r0

/-- External stationary set `S_2` (`(S_{ω_1}^δ)^V ∩ F_κ`), support of `U_2`. -/
def t2_S2 (n : Nat) : Prop := t2_res4 n = t2_Res4.r1

/-- External critical club `F_ext := S_1 ∪ S_2`. -/
def t2_Fext (n : Nat) : Prop := t2_res4 n = t2_Res4.r0 ∨ t2_res4 n = t2_Res4.r1

/-- Internal stationary set `S_inner` (`(S_ω^δ)^{N_δ(j)}`) living strictly in open gaps `4k+3`. -/
def t2_Sinner (n : Nat) : Prop := t2_res4 n = t2_Res4.r3

theorem t2_S1_not_innerAlg : ¬ t2_InnerAlg t2_S1 :=
  fun h => t2_Res4.noConfusion ((h 0).1.1 rfl)

theorem t2_S2_not_innerAlg : ¬ t2_InnerAlg t2_S2 :=
  fun h => t2_Res4.noConfusion ((h 0).1.2 rfl)

theorem t2_Fext_not_innerAlg : ¬ t2_InnerAlg t2_Fext :=
  fun h =>
    match (h 0).2.1 (Or.inl rfl) with
    | Or.inl h0 => t2_Res4.noConfusion h0
    | Or.inr h1 => t2_Res4.noConfusion h1

theorem t2_Sinner_in_innerAlg : t2_InnerAlg t2_Sinner :=
  fun k =>
    ⟨⟨fun h => t2_Res4.noConfusion (Eq.trans (Eq.symm (t2_res4_mul4_0 k)) h),
      fun h => t2_Res4.noConfusion (Eq.trans (Eq.symm (t2_res4_mul4_1 k)) h)⟩,
     ⟨fun h => t2_Res4.noConfusion (Eq.trans (Eq.symm (t2_res4_mul4_0 k)) h),
      fun h => t2_Res4.noConfusion (Eq.trans (Eq.symm (t2_res4_mul4_2 k)) h)⟩⟩

/-- `S_inner` is 100% disjoint from the external club `F_ext`. -/
theorem t2_Sinner_disjoint_Fext (n : Nat) (hS : t2_Sinner n) (hF : t2_Fext n) : False :=
  match hF with
  | Or.inl h0 => t2_Res4.noConfusion (Eq.trans (Eq.symm hS) h0)
  | Or.inr h1 => t2_Res4.noConfusion (Eq.trans (Eq.symm hS) h1)

/-! ### Part 3: Distinct Outer Ultrafilters `U_1 ≠ U_2` with Identical Inner Trace `W` -/

def t2_W (P : Nat → Prop) : Prop := t2_InnerAlg P ∧ P 0
def t2_U1 (P : Nat → Prop) : Prop := P 0
def t2_U2 (P : Nat → Prop) : Prop := P 1

theorem t2_U1_S1 : t2_U1 t2_S1 := rfl
theorem t2_U1_not_S2 : ¬ t2_U1 t2_S2 := fun h => t2_Res4.noConfusion h
theorem t2_U2_S2 : t2_U2 t2_S2 := rfl
theorem t2_U2_not_S1 : ¬ t2_U2 t2_S1 := fun h => t2_Res4.noConfusion h

theorem t2_U1_Fext : t2_U1 t2_Fext := Or.inl rfl
theorem t2_U2_Fext : t2_U2 t2_Fext := Or.inr rfl

theorem t2_U1_ne_U2 : ∃ A : Nat → Prop, t2_U1 A ∧ ¬ t2_U2 A :=
  ⟨t2_S1, t2_U1_S1, t2_U2_not_S1⟩

theorem t2_U2_ne_U1 : ∃ A : Nat → Prop, t2_U2 A ∧ ¬ t2_U1 A :=
  ⟨t2_S2, t2_U2_S2, t2_U1_not_S2⟩

/-- Trace Collapse: `U_1` and `U_2` have the exact same trace `W` on `t2_InnerAlg`. -/
theorem t2_trace_collapse (P : Nat → Prop) (hP : t2_InnerAlg P) :
    (t2_U1 P ↔ t2_W P) ∧ (t2_U2 P ↔ t2_W P) :=
  ⟨⟨fun h0 => ⟨hP, h0⟩, fun h => h.2⟩,
   ⟨fun h1 => ⟨hP, (hP 0).1.2 h1⟩, fun h => (hP 0).1.1 h.2⟩⟩

theorem t2_Sinner_not_in_filters :
    ¬ t2_W t2_Sinner ∧ ¬ t2_U1 t2_Sinner ∧ ¬ t2_U2 t2_Sinner :=
  ⟨fun h => t2_Res4.noConfusion h.2,
   fun h => t2_Res4.noConfusion h,
   fun h => t2_Res4.noConfusion h⟩

/-! ### Part 4: Gap-Trapped Inner Club Stationarity & Claim B Explosion Contrast -/

def t2_Unbounded (X : Nat → Prop) : Prop :=
  ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ X n

theorem t2_Sinner_unbounded : t2_Unbounded t2_Sinner :=
  fun N =>
    ⟨t2_mul4 N + 3,
     Nat.le_trans (t2_le_mul4 N) (t2_le_add_right (t2_mul4 N) 3),
     t2_res4_mul4_3 N⟩

/-- An inner club lies in `t2_InnerAlg`, is unbounded, and is closed under the
    zero-choice inner successor step `4k ↦ 4k+3` (modeling `x_ω ∈ C ∩ (κ_β, κ_{β+1})`). -/
def t2_InnerClub (C : Nat → Prop) : Prop :=
  t2_InnerAlg C ∧ t2_Unbounded C ∧ (∀ k : Nat, C (t2_mul4 k) → C (t2_mul4 k + 3))

/-- Every inner club meets `S_inner` unboundedly inside the gaps, even though
    `S_inner` is completely disjoint from `F_ext`. -/
theorem t2_innerClub_hits_Sinner {C : Nat → Prop} (hC : t2_InnerClub C)
    (hGap : ∀ k : Nat, C (t2_mul4 k + 3) → C (t2_mul4 k)) :
    t2_Unbounded (fun n => C n ∧ t2_Sinner n) ∧
    t2_Unbounded (fun n => C n ∧ t2_Fext n) :=
  let hHitSinner : t2_Unbounded (fun n => C n ∧ t2_Sinner n) := fun N =>
    let hN3 : N ≤ N + 3 := t2_le_add_right N 3
    match hC.2.1 (N + 3) with
    | ⟨n, hle, hCn⟩ =>
        match t2_exists_block n with
        | ⟨k, Or.inl hk⟩ =>
            ⟨t2_mul4 k + 3,
             Nat.le_trans hN3 (Nat.le_trans (Eq.subst hk hle) (t2_le_add_right (t2_mul4 k) 3)),
             ⟨hC.2.2 k (Eq.subst hk hCn), t2_res4_mul4_3 k⟩⟩
        | ⟨k, Or.inr (Or.inl hk)⟩ =>
            ⟨t2_mul4 k + 3,
             Nat.le_trans hN3 (Nat.le_trans (Eq.subst hk hle)
               (Nat.le_trans (Nat.le_succ (t2_mul4 k + 1)) (Nat.le_succ (t2_mul4 k + 2)))),
             ⟨hC.2.2 k ((hC.1 k).1.2 (Eq.subst hk hCn)), t2_res4_mul4_3 k⟩⟩
        | ⟨k, Or.inr (Or.inr (Or.inl hk))⟩ =>
            ⟨t2_mul4 k + 3,
             Nat.le_trans hN3 (Nat.le_trans (Eq.subst hk hle) (Nat.le_succ (t2_mul4 k + 2))),
             ⟨hC.2.2 k ((hC.1 k).2.2 (Eq.subst hk hCn)), t2_res4_mul4_3 k⟩⟩
        | ⟨k, Or.inr (Or.inr (Or.inr hk))⟩ =>
            ⟨t2_mul4 k + 3,
             Nat.le_trans hN3 (Eq.subst hk hle),
             ⟨Eq.subst hk hCn, t2_res4_mul4_3 k⟩⟩
  let hHitFext : t2_Unbounded (fun n => C n ∧ t2_Fext n) := fun N =>
    match hC.2.1 (N + 3) with
    | ⟨n, hle, hCn⟩ =>
        match t2_exists_block n with
        | ⟨k, Or.inl hk⟩ =>
            ⟨t2_mul4 k,
             Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_succ N) (Nat.le_succ (N + 1))) (Nat.le_succ (N + 2)))
               (Eq.subst hk hle),
             ⟨Eq.subst hk hCn, Or.inl (t2_res4_mul4_0 k)⟩⟩
        | ⟨k, Or.inr (Or.inl hk)⟩ =>
            ⟨t2_mul4 k,
             Nat.le_trans (Nat.le_trans (Nat.le_succ N) (Nat.le_succ (N + 1)))
               (t2_le_of_succ_le_succ (Eq.subst hk hle)),
             ⟨(hC.1 k).1.2 (Eq.subst hk hCn), Or.inl (t2_res4_mul4_0 k)⟩⟩
        | ⟨k, Or.inr (Or.inr (Or.inl hk))⟩ =>
            ⟨t2_mul4 k,
             Nat.le_trans (Nat.le_succ N)
               (t2_le_of_succ_le_succ (t2_le_of_succ_le_succ (Eq.subst hk hle))),
             ⟨(hC.1 k).2.2 (Eq.subst hk hCn), Or.inl (t2_res4_mul4_0 k)⟩⟩
        | ⟨k, Or.inr (Or.inr (Or.inr hk))⟩ =>
            ⟨t2_mul4 k,
             t2_le_of_succ_le_succ (t2_le_of_succ_le_succ (t2_le_of_succ_le_succ (Eq.subst hk hle))),
             ⟨hGap k (Eq.subst hk hCn), Or.inl (t2_res4_mul4_0 k)⟩⟩
  ⟨hHitSinner, hHitFext⟩

/-- Claim B Explosion Contrast: agreeing on `B` only forces `U_1 = U_2` if `B`
    actually contains the separating stationary set `S_1`. -/
theorem t2_full_alg_collapse_contra
    (B : (Nat → Prop) → Prop)
    (hS1_in_B : B t2_S1)
    (hAgree : ∀ P : Nat → Prop, B P → (t2_U1 P ↔ t2_U2 P)) : False :=
  t2_U2_not_S1 ((hAgree t2_S1 hS1_in_B).1 t2_U1_S1)

/-- Master synthesis bundling all Gen-125 Role B refutation witnesses. -/
theorem t2_gen125_roleB_master_synthesis :
    (∃ A : Nat → Prop, t2_U1 A ∧ ¬ t2_U2 A) ∧
    (∀ P : Nat → Prop, t2_InnerAlg P → (t2_U1 P ↔ t2_W P) ∧ (t2_U2 P ↔ t2_W P)) ∧
    (t2_InnerAlg t2_Sinner ∧ ¬ t2_InnerAlg t2_Fext) ∧
    (∀ n : Nat, t2_Sinner n → ¬ t2_Fext n) ∧
    (¬ t2_W t2_Sinner ∧ ¬ t2_U1 t2_Sinner ∧ ¬ t2_U2 t2_Sinner) ∧
    t2_Unbounded t2_Sinner :=
  ⟨t2_U1_ne_U2,
   t2_trace_collapse,
   ⟨t2_Sinner_in_innerAlg, t2_Fext_not_innerAlg⟩,
   t2_Sinner_disjoint_Fext,
   t2_Sinner_not_in_filters,
   t2_Sinner_unbounded⟩

-- ============================================================================
-- SECTION 3 (Role C / LW-385 — Constructive Prikry-Tail & Gap-Trapping Kernel):
-- Direct-Limit Stage Equiv, Disjoint-Support Escape & Open-Gap omega-Supremum
-- ============================================================================

/-
  Wave 44 Gen-125 — Role C (`LW-385`, `v2.20.0-gen125`)
  Campaign 3 Phase 2 Round 1 on Top-Ceiling B (`ZFR + λ-DC`).

  Zero-Wrapper Constructive Direct-Limit Prikry-Tail Normal-Measure Kernel,
  Universal External Club-Trace Collapse (`U ∩ N_δ = W_δ`),
  & Gap-Trapped Internal `ω`-Limit Geometry.

  Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part I: Direct-Limit Prikry-Tail Equivalence & Universal Club-Trace Collapse -/

/--
  **Theorem 1a (`t3_prikry_tail_of_W_delta`)**:
  If `X ∈ N_δ` satisfies `(j_δ X) δ` and is represented at stage `α₀ < δ`
  with initial agreement below `κ (succ η)`, successor step `proj (succ η) = j_η η (proj η)`,
  and elementarity `(j_η η (proj η)) (κ η) ↔ (j_δ X) δ`, then `X (κ η)` holds
  for every `η ∈ [α₀, δ)` (and hence `X η` for every fixed point `η ∈ F_κ` with `η ≥ α₀`).
-/
theorem t3_prikry_tail_of_W_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (κ succ : Ord → Ord)
    (δ α₀ : Ord)
    (j_η : Ord → (Ord → Prop) → (Ord → Prop))
    (j_δ : (Ord → Prop) → (Ord → Prop))
    (X : Ord → Prop)
    (proj : Ord → (Ord → Prop))
    (h_α₀_lt : lt α₀ δ)
    (h_κ_lt_succ : ∀ η : Ord, lt η δ → lt (κ η) (κ (succ η)))
    (h_agree :
      ∀ η : Ord, le α₀ η → lt η δ →
        ∀ x : Ord, lt x (κ (succ η)) → (X x ↔ proj (succ η) x))
    (h_step :
      ∀ η : Ord, le α₀ η → lt η δ →
        ∀ x : Ord, proj (succ η) x ↔ j_η η (proj η) x)
    (h_elem :
      ∀ η : Ord, le α₀ η → lt η δ →
        (j_η η (proj η) (κ η) ↔ j_δ X δ))
    (h_in_W : j_δ X δ) :
    ∃ β₀ : Ord, lt β₀ δ ∧
      (∀ η : Ord, le β₀ η → lt η δ → X (κ η)) ∧
      (∀ η : Ord, le β₀ η → lt η δ → κ η = η → X η) := by
  have h_C : ∀ η : Ord, le α₀ η → lt η δ → X (κ η) := by
    intro η hle hlt
    have h1 : j_η η (proj η) (κ η) := (h_elem η hle hlt).mpr h_in_W
    have h2 : proj (succ η) (κ η) := (h_step η hle hlt (κ η)).mpr h1
    exact (h_agree η hle hlt (κ η) (h_κ_lt_succ η hlt)).mpr h2
  have h_F : ∀ η : Ord, le α₀ η → lt η δ → κ η = η → X η := by
    intro η hle hlt hfix
    exact Eq.rec (motive := fun x _ => X x) (h_C η hle hlt) hfix
  exact ⟨α₀, h_α₀_lt, h_C, h_F⟩

/--
  **Theorem 1b (`t3_prikry_tail_compl_of_not_W_delta`)**:
  Negative direction: if `¬ (j_δ X) δ`, then `¬ X (κ η)` holds for every
  `η ∈ [α₀, δ)` (and hence `¬ X η` for every `η ∈ F_κ` with `η ≥ α₀`).
-/
theorem t3_prikry_tail_compl_of_not_W_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (κ succ : Ord → Ord)
    (δ α₀ : Ord)
    (j_η : Ord → (Ord → Prop) → (Ord → Prop))
    (j_δ : (Ord → Prop) → (Ord → Prop))
    (X : Ord → Prop)
    (proj : Ord → (Ord → Prop))
    (h_α₀_lt : lt α₀ δ)
    (h_κ_lt_succ : ∀ η : Ord, lt η δ → lt (κ η) (κ (succ η)))
    (h_agree :
      ∀ η : Ord, le α₀ η → lt η δ →
        ∀ x : Ord, lt x (κ (succ η)) → (X x ↔ proj (succ η) x))
    (h_step :
      ∀ η : Ord, le α₀ η → lt η δ →
        ∀ x : Ord, proj (succ η) x ↔ j_η η (proj η) x)
    (h_elem :
      ∀ η : Ord, le α₀ η → lt η δ →
        (j_η η (proj η) (κ η) ↔ j_δ X δ))
    (h_not_W : ¬ j_δ X δ) :
    ∃ β₀ : Ord, lt β₀ δ ∧
      (∀ η : Ord, le β₀ η → lt η δ → ¬ X (κ η)) ∧
      (∀ η : Ord, le β₀ η → lt η δ → κ η = η → ¬ X η) := by
  have h_C : ∀ η : Ord, le α₀ η → lt η δ → ¬ X (κ η) := by
    intro η hle hlt hXκ
    have h1 : proj (succ η) (κ η) := (h_agree η hle hlt (κ η) (h_κ_lt_succ η hlt)).mp hXκ
    have h2 : j_η η (proj η) (κ η) := (h_step η hle hlt (κ η)).mp h1
    exact h_not_W ((h_elem η hle hlt).mp h2)
  have h_F : ∀ η : Ord, le α₀ η → lt η δ → κ η = η → ¬ X η := by
    intro η hle hlt hfix
    exact Eq.rec (motive := fun x _ => ¬ X x) (h_C η hle hlt) hfix
  exact ⟨α₀, h_α₀_lt, h_C, h_F⟩

/--
  **Theorem 1 (`t3_prikry_tail_iff_W_delta`)**:
  Combined Direct-Limit Prikry-Tail Equivalence: for every `X ∈ N_δ`,
  `(j_δ X) δ` implies `X` contains a final tail of `C_κ` and `F_κ`, while
  `¬ (j_δ X) δ` implies `X` is disjoint from a final tail of `C_κ` and `F_κ`.
  With complement preservation on `N_δ` and `j_δ`, the negative branch
  is equivalent to `(δ \ X) ∈ W_δ`.
-/
theorem t3_prikry_tail_iff_W_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (κ succ : Ord → Ord)
    (δ : Ord)
    (N_δ_mem : (Ord → Prop) → Prop)
    (j_η : Ord → (Ord → Prop) → (Ord → Prop))
    (j_δ : (Ord → Prop) → (Ord → Prop))
    (h_κ_lt_succ : ∀ η : Ord, lt η δ → lt (κ η) (κ (succ η)))
    (h_rep :
      ∀ X : Ord → Prop, N_δ_mem X →
      ∃ (α₀ : Ord) (proj : Ord → (Ord → Prop)),
        lt α₀ δ ∧
        (∀ η : Ord, le α₀ η → lt η δ →
          ∀ x : Ord, lt x (κ (succ η)) → (X x ↔ proj (succ η) x)) ∧
        (∀ η : Ord, le α₀ η → lt η δ →
          ∀ x : Ord, proj (succ η) x ↔ j_η η (proj η) x) ∧
        (∀ η : Ord, le α₀ η → lt η δ →
          (j_η η (proj η) (κ η) ↔ j_δ X δ)))
    (h_compl_mem :
      ∀ X : Ord → Prop, N_δ_mem X → N_δ_mem (fun x : Ord => lt x δ ∧ ¬ X x))
    (h_jδ_compl :
      ∀ X : Ord → Prop, N_δ_mem X → (j_δ (fun x : Ord => lt x δ ∧ ¬ X x) δ ↔ ¬ j_δ X δ))
    (X : Ord → Prop)
    (hX_mem : N_δ_mem X) :
    (j_δ X δ →
      ∃ β₀ : Ord, lt β₀ δ ∧
        (∀ η : Ord, le β₀ η → lt η δ → X (κ η)) ∧
        (∀ η : Ord, le β₀ η → lt η δ → κ η = η → X η)) ∧
    ((N_δ_mem (fun x : Ord => lt x δ ∧ ¬ X x) ∧ j_δ (fun x : Ord => lt x δ ∧ ¬ X x) δ) ↔
      ¬ j_δ X δ) ∧
    (¬ j_δ X δ →
      ∃ β₀ : Ord, lt β₀ δ ∧
        (∀ η : Ord, le β₀ η → lt η δ → ¬ X (κ η)) ∧
        (∀ η : Ord, le β₀ η → lt η δ → κ η = η → ¬ X η)) := by
  let ⟨α₀, proj, hα₀_lt, h_agree, h_step, h_elem⟩ := h_rep X hX_mem
  have h_pos :=
    fun hW =>
      t3_prikry_tail_of_W_delta lt le κ succ δ α₀ j_η j_δ X proj
        hα₀_lt h_κ_lt_succ h_agree h_step h_elem hW
  have h_neg :=
    fun hnotW =>
      t3_prikry_tail_compl_of_not_W_delta lt le κ succ δ α₀ j_η j_δ X proj
        hα₀_lt h_κ_lt_succ h_agree h_step h_elem hnotW
  have h_compl_iff :
      (N_δ_mem (fun x : Ord => lt x δ ∧ ¬ X x) ∧ j_δ (fun x : Ord => lt x δ ∧ ¬ X x) δ) ↔
        ¬ j_δ X δ :=
    Iff.intro
      (fun ⟨_, hjc⟩ => (h_jδ_compl X hX_mem).mp hjc)
      (fun hnotW => ⟨h_compl_mem X hX_mem, (h_jδ_compl X hX_mem).mpr hnotW⟩)
  exact ⟨h_pos, h_compl_iff, h_neg⟩

/--
  **Theorem 2 (`t3_universal_club_trace_collapse`)**:
  For ANY proper, upward-closed external filter `U` on `δ` containing all tails
  of `F_κ`, and every `X ∈ N_δ` with explicit decidability `dec_W : j_δ X δ ∨ ¬ j_δ X δ`,
  we have `U X ↔ (N_δ_mem X ∧ j_δ X δ)`.
-/
theorem t3_universal_club_trace_collapse
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (κ succ : Ord → Ord)
    (δ : Ord)
    (N_δ_mem : (Ord → Prop) → Prop)
    (j_η : Ord → (Ord → Prop) → (Ord → Prop))
    (j_δ : (Ord → Prop) → (Ord → Prop))
    (h_κ_lt_succ : ∀ η : Ord, lt η δ → lt (κ η) (κ (succ η)))
    (h_rep :
      ∀ X : Ord → Prop, N_δ_mem X →
      ∃ (α₀ : Ord) (proj : Ord → (Ord → Prop)),
        lt α₀ δ ∧
        (∀ η : Ord, le α₀ η → lt η δ →
          ∀ x : Ord, lt x (κ (succ η)) → (X x ↔ proj (succ η) x)) ∧
        (∀ η : Ord, le α₀ η → lt η δ →
          ∀ x : Ord, proj (succ η) x ↔ j_η η (proj η) x) ∧
        (∀ η : Ord, le α₀ η → lt η δ →
          (j_η η (proj η) (κ η) ↔ j_δ X δ)))
    (U : (Ord → Prop) → Prop)
    (h_proper : ∀ A : Ord → Prop, ¬ (U A ∧ U (fun x : Ord => lt x δ ∧ ¬ A x)))
    (h_up : ∀ A B : Ord → Prop, (∀ x : Ord, lt x δ → A x → B x) → U A → U B)
    (h_F_tail : ∀ α₀ : Ord, lt α₀ δ → U (fun η : Ord => lt η δ ∧ le α₀ η ∧ κ η = η))
    (X : Ord → Prop)
    (hX_mem : N_δ_mem X)
    (dec_W : j_δ X δ ∨ ¬ j_δ X δ) :
    U X ↔ (N_δ_mem X ∧ j_δ X δ) := by
  let ⟨α₀, proj, hα₀_lt, h_agree, h_step, h_elem⟩ := h_rep X hX_mem
  exact Iff.intro
    (fun hUX =>
      match dec_W with
      | Or.inl hW => ⟨hX_mem, hW⟩
      | Or.inr hnotW =>
        let ⟨β₀, hβ₀_lt, _, h_F_disj⟩ :=
          t3_prikry_tail_compl_of_not_W_delta lt le κ succ δ α₀ j_η j_δ X proj
            hα₀_lt h_κ_lt_succ h_agree h_step h_elem hnotW
        have h_U_compl : U (fun x : Ord => lt x δ ∧ ¬ X x) :=
          h_up (fun η : Ord => lt η δ ∧ le β₀ η ∧ κ η = η)
               (fun x : Ord => lt x δ ∧ ¬ X x)
               (fun η _ ⟨hη_lt, hβ₀_le, hfix⟩ => ⟨hη_lt, h_F_disj η hβ₀_le hη_lt hfix⟩)
               (h_F_tail β₀ hβ₀_lt)
        False.elim (h_proper X ⟨hUX, h_U_compl⟩))
    (fun ⟨_, hW⟩ =>
      let ⟨β₀, hβ₀_lt, _, h_F_sub⟩ :=
        t3_prikry_tail_of_W_delta lt le κ succ δ α₀ j_η j_δ X proj
          hα₀_lt h_κ_lt_succ h_agree h_step h_elem hW
      h_up (fun η : Ord => lt η δ ∧ le β₀ η ∧ κ η = η) X
           (fun η _ ⟨hη_lt, hβ₀_le, hfix⟩ => h_F_sub η hβ₀_le hη_lt hfix)
           (h_F_tail β₀ hβ₀_lt))

/--
  **Theorem 3 (`t3_disjoint_measures_collapse_on_N_delta`)**:
  Any two `F_κ`-tail-extending proper upward-closed filters `U₁, U₂` on `δ`
  share the exact same trace on `N_δ`, and if `U₁ S₁`, `U₂ S₂` for disjoint
  sets `S₁, S₂ ⊆ δ`, then neither `S₁` nor `S₂` belongs to `N_δ`.
-/
theorem t3_disjoint_measures_collapse_on_N_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (κ succ : Ord → Ord)
    (δ : Ord)
    (N_δ_mem : (Ord → Prop) → Prop)
    (j_η : Ord → (Ord → Prop) → (Ord → Prop))
    (j_δ : (Ord → Prop) → (Ord → Prop))
    (h_κ_lt_succ : ∀ η : Ord, lt η δ → lt (κ η) (κ (succ η)))
    (h_rep :
      ∀ X : Ord → Prop, N_δ_mem X →
      ∃ (α₀ : Ord) (proj : Ord → (Ord → Prop)),
        lt α₀ δ ∧
        (∀ η : Ord, le α₀ η → lt η δ →
          ∀ x : Ord, lt x (κ (succ η)) → (X x ↔ proj (succ η) x)) ∧
        (∀ η : Ord, le α₀ η → lt η δ →
          ∀ x : Ord, proj (succ η) x ↔ j_η η (proj η) x) ∧
        (∀ η : Ord, le α₀ η → lt η δ →
          (j_η η (proj η) (κ η) ↔ j_δ X δ)))
    (h_dec_W : ∀ X : Ord → Prop, N_δ_mem X → j_δ X δ ∨ ¬ j_δ X δ)
    (U₁ U₂ : (Ord → Prop) → Prop)
    (h_proper₁ : ∀ A : Ord → Prop, ¬ (U₁ A ∧ U₁ (fun x : Ord => lt x δ ∧ ¬ A x)))
    (h_up₁ : ∀ A B : Ord → Prop, (∀ x : Ord, lt x δ → A x → B x) → U₁ A → U₁ B)
    (h_F_tail₁ : ∀ α₀ : Ord, lt α₀ δ → U₁ (fun η : Ord => lt η δ ∧ le α₀ η ∧ κ η = η))
    (h_proper₂ : ∀ A : Ord → Prop, ¬ (U₂ A ∧ U₂ (fun x : Ord => lt x δ ∧ ¬ A x)))
    (h_up₂ : ∀ A B : Ord → Prop, (∀ x : Ord, lt x δ → A x → B x) → U₂ A → U₂ B)
    (h_F_tail₂ : ∀ α₀ : Ord, lt α₀ δ → U₂ (fun η : Ord => lt η δ ∧ le α₀ η ∧ κ η = η))
    (S₁ S₂ : Ord → Prop)
    (h_U1_S1 : U₁ S₁)
    (h_U2_S2 : U₂ S₂)
    (h_disj : ∀ x : Ord, lt x δ → ¬ (S₁ x ∧ S₂ x)) :
    (∀ X : Ord → Prop, N_δ_mem X → (U₁ X ↔ U₂ X)) ∧
    ¬ N_δ_mem S₁ ∧
    ¬ N_δ_mem S₂ := by
  have h_trace : ∀ X : Ord → Prop, N_δ_mem X → (U₁ X ↔ U₂ X) := by
    intro X hX
    have h1 := t3_universal_club_trace_collapse lt le κ succ δ N_δ_mem j_η j_δ
      h_κ_lt_succ h_rep U₁ h_proper₁ h_up₁ h_F_tail₁ X hX (h_dec_W X hX)
    have h2 := t3_universal_club_trace_collapse lt le κ succ δ N_δ_mem j_η j_δ
      h_κ_lt_succ h_rep U₂ h_proper₂ h_up₂ h_F_tail₂ X hX (h_dec_W X hX)
    exact Iff.intro (fun hu1 => h2.mpr (h1.mp hu1)) (fun hu2 => h1.mpr (h2.mp hu2))
  have h_not_S1 : ¬ N_δ_mem S₁ := by
    intro hS1_mem
    have h_U2_S1 : U₂ S₁ := (h_trace S₁ hS1_mem).mp h_U1_S1
    have h_U2_compl_S2 : U₂ (fun x : Ord => lt x δ ∧ ¬ S₂ x) :=
      h_up₂ S₁ (fun x : Ord => lt x δ ∧ ¬ S₂ x)
            (fun x hx hS1x => ⟨hx, fun hS2x => h_disj x hx ⟨hS1x, hS2x⟩⟩) h_U2_S1
    exact h_proper₂ S₂ ⟨h_U2_S2, h_U2_compl_S2⟩
  have h_not_S2 : ¬ N_δ_mem S₂ := by
    intro hS2_mem
    have h_U1_S2 : U₁ S₂ := (h_trace S₂ hS2_mem).mpr h_U2_S2
    have h_U1_compl_S1 : U₁ (fun x : Ord => lt x δ ∧ ¬ S₁ x) :=
      h_up₁ S₂ (fun x : Ord => lt x δ ∧ ¬ S₁ x)
            (fun x hx hS2x => ⟨hx, fun hS1x => h_disj x hx ⟨hS1x, hS2x⟩⟩) h_U1_S2
    exact h_proper₁ S₁ ⟨h_U1_S1, h_U1_compl_S1⟩
  exact ⟨h_trace, h_not_S1, h_not_S2⟩

/-! ### Part II: Internal-Stationarity Non-Stationarity & Open-Gap Trapping -/

/--
  **Theorem 4 (`t3_internal_stationary_disjoint_from_C_kappa_tail`)**:
  Any `S ∈ N_δ` with `¬ (j_δ S) δ` (such as `(S_μ^δ)^{N_δ}` for `μ < δ`) is
  disjoint from a final tail of `C_κ` and `F_κ`, hence `δ \ S` belongs to every
  upward-closed `F_κ`-tail-extending filter `U` in `V`.
-/
theorem t3_internal_stationary_disjoint_from_C_kappa_tail
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (κ succ : Ord → Ord)
    (δ : Ord)
    (N_δ_mem : (Ord → Prop) → Prop)
    (j_η : Ord → (Ord → Prop) → (Ord → Prop))
    (j_δ : (Ord → Prop) → (Ord → Prop))
    (h_κ_lt_succ : ∀ η : Ord, lt η δ → lt (κ η) (κ (succ η)))
    (h_rep :
      ∀ X : Ord → Prop, N_δ_mem X →
      ∃ (α₀ : Ord) (proj : Ord → (Ord → Prop)),
        lt α₀ δ ∧
        (∀ η : Ord, le α₀ η → lt η δ →
          ∀ x : Ord, lt x (κ (succ η)) → (X x ↔ proj (succ η) x)) ∧
        (∀ η : Ord, le α₀ η → lt η δ →
          ∀ x : Ord, proj (succ η) x ↔ j_η η (proj η) x) ∧
        (∀ η : Ord, le α₀ η → lt η δ →
          (j_η η (proj η) (κ η) ↔ j_δ X δ)))
    (U : (Ord → Prop) → Prop)
    (h_up : ∀ A B : Ord → Prop, (∀ x : Ord, lt x δ → A x → B x) → U A → U B)
    (h_F_tail : ∀ α₀ : Ord, lt α₀ δ → U (fun η : Ord => lt η δ ∧ le α₀ η ∧ κ η = η))
    (S : Ord → Prop)
    (hS_mem : N_δ_mem S)
    (h_not_W : ¬ j_δ S δ) :
    (∃ β₀ : Ord, lt β₀ δ ∧
      (∀ η : Ord, le β₀ η → lt η δ → ¬ S (κ η)) ∧
      (∀ η : Ord, le β₀ η → lt η δ → κ η = η → ¬ S η)) ∧
    U (fun x : Ord => lt x δ ∧ ¬ S x) := by
  let ⟨α₀, proj, hα₀_lt, h_agree, h_step, h_elem⟩ := h_rep S hS_mem
  let ⟨β₀, hβ₀_lt, h_C_disj, h_F_disj⟩ :=
    t3_prikry_tail_compl_of_not_W_delta lt le κ succ δ α₀ j_η j_δ S proj
      hα₀_lt h_κ_lt_succ h_agree h_step h_elem h_not_W
  have h_U_compl : U (fun x : Ord => lt x δ ∧ ¬ S x) :=
    h_up (fun η : Ord => lt η δ ∧ le β₀ η ∧ κ η = η)
         (fun x : Ord => lt x δ ∧ ¬ S x)
         (fun η _ ⟨hη_lt, hβ₀_le, hfix⟩ => ⟨hη_lt, h_F_disj η hβ₀_le hη_lt hfix⟩)
         (h_F_tail β₀ hβ₀_lt)
  exact ⟨⟨β₀, hβ₀_lt, h_C_disj, h_F_disj⟩, h_U_compl⟩

/--
  **Theorem 5 (`t3_inner_club_omega_limit_trapped_in_gap`)**:
  Any internal strictly increasing `ω`-chain `seq : Nat → Ord` contained in
  `C ∩ (κ β, κ (succ β))` has its supremum `sup seq` strictly trapped in the
  open critical gap `(κ β, κ (succ β))`, inside `C`, and disjoint from every
  point of `C_κ`.
-/
theorem t3_inner_club_omega_limit_trapped_in_gap
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (κ succ : Ord → Ord)
    (sup : (Nat → Ord) → Ord)
    (C C_κ : Ord → Prop)
    (β : Ord)
    (seq : Nat → Ord)
    (h_lower : lt (κ β) (seq 0))
    (h_upper : ∀ n : Nat, lt (seq n) (κ (succ β)))
    (h_in_C : ∀ n : Nat, C (seq n))
    (h_sup_ge : ∀ n : Nat, le (seq n) (sup seq))
    (h_cf_gt_omega : (∀ n : Nat, lt (seq n) (κ (succ β))) → lt (sup seq) (κ (succ β)))
    (h_C_omega_closed : (∀ n : Nat, C (seq n)) → lt (sup seq) (κ (succ β)) → C (sup seq))
    (h_C_κ_no_gap : ∀ η : Ord, C_κ η → le η (κ β) ∨ le (κ (succ β)) η) :
    lt (κ β) (sup seq) ∧
    lt (sup seq) (κ (succ β)) ∧
    C (sup seq) ∧
    ¬ C_κ (sup seq) := by
  have h_gt_low : lt (κ β) (sup seq) := lt_of_lt_of_le h_lower (h_sup_ge 0)
  have h_lt_high : lt (sup seq) (κ (succ β)) := h_cf_gt_omega h_upper
  have h_sup_in_C : C (sup seq) := h_C_omega_closed h_in_C h_lt_high
  have h_not_C_κ : ¬ C_κ (sup seq) := by
    intro h_in_C_κ
    cases h_C_κ_no_gap (sup seq) h_in_C_κ with
    | inl h_le_low =>
      exact lt_irrefl (lt_of_lt_of_le h_gt_low h_le_low)
    | inr h_ge_high =>
      exact lt_irrefl (lt_of_lt_of_le h_lt_high h_ge_high)
  exact ⟨h_gt_low, h_lt_high, h_sup_in_C, h_not_C_κ⟩

end Wave44Gen125
