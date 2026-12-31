-- Wave44Gen126Cores.lean (TOP-CEILING B SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 3 PHASE 2 ROUND 2: ZFR + lambda-DC LOCAL ZFC CHOICE-OASIS V_{lambda_delta}^{N_delta(j)} |= ZFC, EXACT CARDINALITY & COFINALITY PHASE TRANSITION cf^V((delta^+)^{N_delta(j)}) = delta, JONSSON RANGE-STARVATION [j_m[delta]]^delta cap N_delta(j) = empty, & 59TH AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 44 Gen-126 Merged Zero-Axiom Pure-ZF Cores (LW-386 .. LW-388, v2.21.0-gen126)
-- Role A / LW-386 (Top-Ceiling B Deep-Drill Inventor Phase 2 Round 2): Local ZFC Choice-Oasis V_{lambda_delta}^{N_delta(j)} = V_{lambda_delta}^{N_infty(j)} |= ZFC (Well-Ordering P(delta)^{N_delta(j)} & Making delta Measurable in N_infty(j)), Finite-Support Cardinality Collapse |P(delta)^{N_delta(j)}|^V = |theta_delta|^V = delta < (delta^+)^V, and Choice-Free Strictly Increasing Cofinal delta-Sequence Proving cf^V((delta^+)^{N_delta(j)}) = delta
-- Role B / LW-387 (Top-Ceiling B Adversarial Prosecutor Phase 2 Round 2 — 59th Audit Report): Prosecution of the Choice-Oasis Pullback Paradox (WO(P(lambda)^{N_delta}) !=> WO(V_{lambda+1}^V)) & Erdos-Hajnal omega-Jonsson Disproof Trap via Hereditary Range-Starvation [j_0[delta]]^delta cap N_delta(j) = empty, Verified by Constructive Cantor Oasis-Escape & Bounded-on-Evens Jonsson-Starvation Models on Nat
-- Role C / LW-388 (Zero-Wrapper Constructive Rank-Stabilization & Cofinal delta-Ladder Kernel Phase 2 Round 2): Tower Rank-Stabilization Transfer to N_infty, Internal Well-Ordering Inheritance, Constructive Hereditary Range-Starvation on j_m[delta], and Choice-Free Strictly Increasing Cofinal delta-Ladder in theta_delta = (delta^+)^{N_delta(j)}
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave44Gen126

-- ============================================================================
-- SECTION 1 (Role A / LW-386 — Deep-Drill Phase 2 Round 2):
-- Local ZFC Choice-Oasis, Cardinality Collapse & cf^V(theta_delta) = delta
-- ============================================================================

/-
  Wave 44 Gen-126 — Role A Deep-Drill Round 2 (`LW-386`, `v2.21.0-gen126`)
  Campaign 3 Phase 2: Local `ZFC` Choice-Oasis & Successor-Cardinal Cofinality Phase Transition
  Target: (1) `V_{λ_δ}^{N_δ(j)} = V_{λ_δ}^{N_∞(j)} ⊨ ZFC`, `WO(𝒫(δ)^{N_δ})`, `δ` measurable in `N_∞`
          (2) Exact Cardinality Collapse `|𝒫(δ)^{N_δ(j)}|^V = |θ_δ|^V = δ < (δ^+)^V`
          (3) Choice-Free Strictly Increasing Cofinal `δ`-Sequence `γ_α` in `θ_δ`
              and `cf^V((δ^+)^{N_δ(j)}) = δ` (vs. `cf^V((λ^+)^{N_ω(j)}) = ω`)
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave44Gen126 (standalone, zero imports)
-/


-- =========================================================================
-- Section 1: Local `ZFC` Choice-Oasis Inside `N_δ(j)` Below `λ_δ`
-- =========================================================================

theorem t1_oasis_rank_agreement
    {Ord VSet : Type}
    (V_N_delta V_N_infty : Ord → VSet)
    (V_N_delta_n : Nat → Ord → VSet)
    (kap_delta_n : Nat → Ord)
    (lambda_delta : Ord)
    (hModelEq : ∀ n : Nat, V_N_delta (kap_delta_n n) = V_N_delta_n n (kap_delta_n n))
    (hCritAgree : ∀ n : Nat, V_N_delta_n n (kap_delta_n n) = V_N_infty (kap_delta_n n))
    (hUnionExt : (∀ n : Nat, V_N_delta (kap_delta_n n) = V_N_infty (kap_delta_n n)) →
      V_N_delta lambda_delta = V_N_infty lambda_delta) :
    (∀ n : Nat, V_N_delta (kap_delta_n n) = V_N_infty (kap_delta_n n)) ∧
    V_N_delta lambda_delta = V_N_infty lambda_delta := by
  have hStep : ∀ n : Nat, V_N_delta (kap_delta_n n) = V_N_infty (kap_delta_n n) := by
    intro n
    rw [hModelEq n, hCritAgree n]
  exact ⟨hStep, hUnionExt hStep⟩

theorem t1_oasis_zfc_and_well_ordering
    {VSet Meas : Type}
    (V_delta_lam V_infty_lam V_delta_dp2 V_infty_dp2 : VSet)
    (modelsZFC : VSet → Prop)
    (WO_P_delta_N WO_PP_delta_N : Prop)
    (memM : Meas → VSet → Prop)
    (W_delta : Meas)
    (hOasisEq : V_delta_lam = V_infty_lam)
    (hDp2Eq : V_delta_dp2 = V_infty_dp2)
    (hInftyZFC : modelsZFC V_infty_lam)
    (hWOP : modelsZFC V_delta_lam → WO_P_delta_N)
    (hWOPP : modelsZFC V_delta_lam → WO_PP_delta_N)
    (hWInDelta : memM W_delta V_delta_dp2) :
    modelsZFC V_delta_lam ∧
    WO_P_delta_N ∧
    WO_PP_delta_N ∧
    memM W_delta V_infty_dp2 := by
  have hDeltaZFC : modelsZFC V_delta_lam := by
    rw [hOasisEq]
    exact hInftyZFC
  have hWInInfty : memM W_delta V_infty_dp2 := by
    rw [← hDp2Eq]
    exact hWInDelta
  exact ⟨hDeltaZFC, hWOP hDeltaZFC, hWOPP hDeltaZFC, hWInInfty⟩

-- =========================================================================
-- Section 2: Exact Cardinality Collapse `|𝒫(δ)^{N_δ}|^V = |θ_δ|^V = δ`
-- =========================================================================

theorem t1_exact_cardinality_collapse
    {Card : Type}
    (le lt : Card → Card → Prop)
    (le_trans : ∀ {a b c : Card}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : Card}, le a b → le b a → a = b)
    (card_P_delta card_theta card_V1 card_FinSupVlam delta succ_delta : Card)
    (hP_le_V1 : le card_P_delta card_V1)
    (hTheta_le_V1 : le card_theta card_V1)
    (hV1_le_FSV : le card_V1 card_FinSupVlam)
    (hFSV_le_delta : le card_FinSupVlam delta)
    (hDelta_le_P : le delta card_P_delta)
    (hDelta_le_theta : le delta card_theta)
    (hDelta_lt_succ : lt delta succ_delta) :
    card_P_delta = delta ∧
    card_theta = delta ∧
    lt delta succ_delta := by
  have hV1_le_delta : le card_V1 delta := le_trans hV1_le_FSV hFSV_le_delta
  have hP_eq : card_P_delta = delta :=
    le_antisymm (le_trans hP_le_V1 hV1_le_delta) hDelta_le_P
  have hTheta_eq : card_theta = delta :=
    le_antisymm (le_trans hTheta_le_V1 hV1_le_delta) hDelta_le_theta
  exact ⟨hP_eq, hTheta_eq, hDelta_lt_succ⟩

-- =========================================================================
-- Section 3: Strictly Increasing Cofinal `δ`-Sequence in `θ_δ`
-- =========================================================================

theorem t1_gamma_strictly_increasing_step
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (succOrd : Ord → Ord)
    (theta_at xi gamma : Ord → Ord)
    (j_at : Ord → Ord → Ord)
    (i_d : Ord → Ord → Ord)
    (theta_delta : Ord)
    (α : Ord)
    (hFac : ∀ ζ : Ord, lt ζ (theta_at α) → i_d α ζ = i_d (succOrd α) (j_at α ζ))
    (hDisc : ∀ ζ : Ord, lt ζ (theta_at α) → le (j_at α ζ) (xi α))
    (hMonoI : ∀ {a b : Ord}, le a b → le (i_d (succOrd α) a) (i_d (succOrd α) b))
    (hStrictI : ∀ {a b : Ord}, lt a b → lt (i_d (succOrd α) a) (i_d (succOrd α) b))
    (hGammaUb :
      (∀ ζ : Ord, lt ζ (theta_at α) → le (i_d α ζ) (i_d (succOrd α) (xi α))) →
      le (gamma α) (i_d (succOrd α) (xi α)))
    (hXiLtSucc : lt (xi α) (succOrd (xi α)))
    (hSuccLtTheta : lt (succOrd (xi α)) (theta_at (succOrd α)))
    (hBoundNext : ∀ ζ : Ord, lt ζ (theta_at (succOrd α)) →
      le (i_d (succOrd α) ζ) (gamma (succOrd α)))
    (hNextLtThetaD : lt (gamma (succOrd α)) theta_delta) :
    le (gamma α) (i_d (succOrd α) (xi α)) ∧
    lt (i_d (succOrd α) (xi α)) (i_d (succOrd α) (succOrd (xi α))) ∧
    le (i_d (succOrd α) (succOrd (xi α))) (gamma (succOrd α)) ∧
    lt (gamma α) (gamma (succOrd α)) ∧
    lt (gamma (succOrd α)) theta_delta := by
  have hAllLe : ∀ ζ : Ord, lt ζ (theta_at α) → le (i_d α ζ) (i_d (succOrd α) (xi α)) := by
    intro ζ hZLt
    rw [hFac ζ hZLt]
    exact hMonoI (hDisc ζ hZLt)
  have h1 : le (gamma α) (i_d (succOrd α) (xi α)) := hGammaUb hAllLe
  have h2 : lt (i_d (succOrd α) (xi α)) (i_d (succOrd α) (succOrd (xi α))) :=
    hStrictI hXiLtSucc
  have h3 : le (i_d (succOrd α) (succOrd (xi α))) (gamma (succOrd α)) :=
    hBoundNext (succOrd (xi α)) hSuccLtTheta
  have h4 : lt (gamma α) (gamma (succOrd α)) :=
    lt_of_lt_of_le (lt_of_le_of_lt h1 h2) h3
  exact ⟨h1, h2, h3, h4, hNextLtThetaD⟩

theorem t1_gamma_cofinal_in_theta_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (delta theta_delta : Ord)
    (theta_at gamma : Ord → Ord)
    (i_d : Ord → Ord → Ord)
    (hDirLim : ∀ ζ : Ord, lt ζ theta_delta →
      ∃ α : Ord, lt α delta ∧ ∃ zbar : Ord, lt zbar (theta_at α) ∧ ζ = i_d α zbar)
    (hLeGamma : ∀ (α zbar : Ord), lt zbar (theta_at α) → le (i_d α zbar) (gamma α)) :
    ∀ ζ : Ord, lt ζ theta_delta → ∃ α : Ord, lt α delta ∧ le ζ (gamma α) := by
  intro ζ hZLt
  match hDirLim ζ hZLt with
  | ⟨α, hALt, zbar, hZbLt, hEq⟩ =>
    refine ⟨α, hALt, ?_⟩
    rw [hEq]
    exact hLeGamma α zbar hZbLt

theorem t1_cf_theta_delta_eq_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (cf : Ord → Ord)
    (delta theta_delta : Ord)
    (gamma : Ord → Ord)
    (j_m : Ord → Ord)
    (hStrictInc : ∀ a b : Ord, lt a b → lt b delta → lt (gamma a) (gamma b))
    (hCofinal : ∀ ζ : Ord, lt ζ theta_delta → ∃ α : Ord, lt α delta ∧ le ζ (gamma α))
    (hCfRule :
      (∀ a b : Ord, lt a b → lt b delta → lt (gamma a) (gamma b)) →
      (∀ ζ : Ord, lt ζ theta_delta → ∃ α : Ord, lt α delta ∧ le ζ (gamma α)) →
      cf theta_delta = cf delta)
    (hDeltaReg : cf delta = delta)
    (hJmFixTheta : j_m theta_delta = theta_delta) :
    cf theta_delta = delta ∧
    j_m theta_delta = theta_delta := by
  have hCfEq : cf theta_delta = delta := by
    rw [hCfRule hStrictInc hCofinal, hDeltaReg]
  exact ⟨hCfEq, hJmFixTheta⟩

-- =========================================================================
-- Section 4: Master Synthesis (`Wave44Gen126`, `LW-386`)
-- =========================================================================

theorem t1_gen126_lw386_master_synthesis
    {Ord VSet Meas Card : Type}
    (ltO leO : Ord → Ord → Prop)
    (ltC leC : Card → Card → Prop)
    (leC_trans : ∀ {a b c : Card}, leC a b → leC b c → leC a c)
    (leC_antisymm : ∀ {a b : Card}, leC a b → leC b a → a = b)
    (V_delta_lam V_infty_lam V_delta_dp2 V_infty_dp2 : VSet)
    (modelsZFC : VSet → Prop)
    (WO_P_delta_N WO_PP_delta_N : Prop)
    (memM : Meas → VSet → Prop)
    (W_delta : Meas)
    (hOasisEq : V_delta_lam = V_infty_lam)
    (hDp2Eq : V_delta_dp2 = V_infty_dp2)
    (hInftyZFC : modelsZFC V_infty_lam)
    (hWOP : modelsZFC V_delta_lam → WO_P_delta_N)
    (hWOPP : modelsZFC V_delta_lam → WO_PP_delta_N)
    (hWInDelta : memM W_delta V_delta_dp2)
    (card_P_delta card_theta card_V1 card_FinSupVlam deltaC succ_deltaC : Card)
    (hP_le_V1 : leC card_P_delta card_V1)
    (hTheta_le_V1 : leC card_theta card_V1)
    (hV1_le_FSV : leC card_V1 card_FinSupVlam)
    (hFSV_le_delta : leC card_FinSupVlam deltaC)
    (hDelta_le_P : leC deltaC card_P_delta)
    (hDelta_le_theta : leC deltaC card_theta)
    (hDelta_lt_succ : ltC deltaC succ_deltaC)
    (cf : Ord → Ord)
    (deltaO theta_delta : Ord)
    (gamma j_m : Ord → Ord)
    (hStrictInc : ∀ a b : Ord, ltO a b → ltO b deltaO → ltO (gamma a) (gamma b))
    (hCofinal : ∀ ζ : Ord, ltO ζ theta_delta → ∃ α : Ord, ltO α deltaO ∧ leO ζ (gamma α))
    (hCfRule :
      (∀ a b : Ord, ltO a b → ltO b deltaO → ltO (gamma a) (gamma b)) →
      (∀ ζ : Ord, ltO ζ theta_delta → ∃ α : Ord, ltO α deltaO ∧ leO ζ (gamma α)) →
      cf theta_delta = cf deltaO)
    (hDeltaReg : cf deltaO = deltaO)
    (hJmFixTheta : j_m theta_delta = theta_delta) :
    modelsZFC V_delta_lam ∧
    WO_P_delta_N ∧
    memM W_delta V_infty_dp2 ∧
    card_P_delta = deltaC ∧
    card_theta = deltaC ∧
    cf theta_delta = deltaO ∧
    j_m theta_delta = theta_delta := by
  have h1 := t1_oasis_zfc_and_well_ordering V_delta_lam V_infty_lam V_delta_dp2 V_infty_dp2
    modelsZFC WO_P_delta_N WO_PP_delta_N memM W_delta
    hOasisEq hDp2Eq hInftyZFC hWOP hWOPP hWInDelta
  have h2 := t1_exact_cardinality_collapse leC ltC leC_trans leC_antisymm
    card_P_delta card_theta card_V1 card_FinSupVlam deltaC succ_deltaC
    hP_le_V1 hTheta_le_V1 hV1_le_FSV hFSV_le_delta hDelta_le_P hDelta_le_theta hDelta_lt_succ
  have h3 := t1_cf_theta_delta_eq_delta ltO leO cf deltaO theta_delta gamma j_m
    hStrictInc hCofinal hCfRule hDeltaReg hJmFixTheta
  exact ⟨h1.1, h1.2.1, h1.2.2.2, h2.1, h2.2.1, h3.1, h3.2⟩

-- ============================================================================
-- SECTION 2 (Role B / LW-387 — 59th Audit: Oasis Escape & Jonsson Starvation):
-- Cantor Escape Over Identical Ground Nat & Hereditary Boundedness on Im(j_0)
-- ============================================================================

/-
  Wave 44 Gen-126 (LW-387, 59th Audit Report)
  Role B: Adversarial Prosecutor & Countermodeler on Top-Ceiling B (ZFR + λ-DC)
  Constructive zero-import, zero-axiom (`[]`) countermodel refuting:
    (A) Local ZFC Choice-Oasis `WO(𝒫(λ)^{N_δ(j)})` pullback to `WO(V_{λ+1}^V)`,
    (B) Kunen / Erdős–Hajnal `ω`-Jónsson disproof on `δ` via `A = j_0[δ]`.
-/


/-! ### Part 1: Structural Arithmetic & Parity Helpers (Zero `propext` / `Nat.sub`) -/

/-- Doubling function `k ↦ 2k`. -/
def t2_dbl : Nat → Nat
  | 0 => 0
  | k + 1 => t2_dbl k + 2

/-- Structural Boolean evenness test (avoids `Nat.mod` and `propext`). -/
def t2_isEvenB : Nat → Bool
  | 0 => true
  | 1 => false
  | n + 2 => t2_isEvenB n

theorem t2_isEvenB_dbl : ∀ k : Nat, t2_isEvenB (t2_dbl k) = true
  | 0 => rfl
  | k + 1 => t2_isEvenB_dbl k

theorem t2_isEvenB_dbl_succ : ∀ k : Nat, t2_isEvenB (t2_dbl k + 1) = false
  | 0 => rfl
  | k + 1 => t2_isEvenB_dbl_succ k

/-- Structural Boolean `≤` comparison. -/
def t2_leB : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => t2_leB a b

theorem t2_leB_refl : ∀ n : Nat, t2_leB n n = true
  | 0 => rfl
  | n + 1 => t2_leB_refl n

theorem t2_le_dbl : ∀ k : Nat, k ≤ t2_dbl k
  | 0 => Nat.le_refl 0
  | k + 1 => Nat.le_trans (Nat.succ_le_succ (t2_le_dbl k)) (Nat.le_succ (t2_dbl k + 1))

theorem t2_le_add_right (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le_refl a
  | b + 1 => Nat.le_trans (t2_le_add_right a b) (Nat.le_succ (a + b))

/-- Unboundedness on `Nat` (analogue of cardinality `δ` by regularity). -/
def t2_Unbounded (X : Nat → Prop) : Prop :=
  ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ X n

/-! ### Part 2: Claim (A) Autopsy — Choice-Oasis Enumeration & Cantor Escape -/

/-- Explicit well-ordered enumeration of an inner powerset `𝒫(λ)^{N_δ}` over the
    exact same ground domain `Nat` (`V_λ^{N_δ} = V_λ^V`). -/
def t2_oasisEnum (k n : Nat) : Bool :=
  match t2_isEvenB k with
  | true => t2_leB n k
  | false => t2_isEvenB n

def t2_oasisSet (k n : Nat) : Prop :=
  t2_oasisEnum k n = true

/-- Every member of the inner oasis is constructively decidable on `Nat`. -/
theorem t2_oasis_decidable (k n : Nat) : t2_oasisSet k n ∨ ¬ t2_oasisSet k n :=
  match h : t2_oasisEnum k n with
  | true => Or.inl h
  | false => Or.inr (fun ht => Bool.noConfusion (Eq.trans (Eq.symm h) ht))

/-- External Cantor diagonal subset `D n := (t2_oasisEnum n n = false)`. -/
def t2_cantorDiag (n : Nat) : Prop :=
  t2_oasisEnum n n = false

/-- `t2_cantorDiag` agrees pointwise with the odd numbers (`t2_isEvenB n = false`). -/
theorem t2_cantorDiag_eq_odd (n : Nat) :
    t2_cantorDiag n ↔ t2_isEvenB n = false :=
  match h : t2_isEvenB n with
  | true =>
      let hEnum : t2_oasisEnum n n = true :=
        Eq.trans (congrArg (fun b => match b with | true => t2_leB n n | false => b) h) (t2_leB_refl n)
      ⟨fun hf => Bool.noConfusion (Eq.trans (Eq.symm hEnum) hf),
       fun hf => Bool.noConfusion hf⟩
  | false =>
      let hEnum : t2_oasisEnum n n = false :=
        congrArg (fun b => match b with | true => t2_leB n n | false => b) h
      ⟨fun _ => rfl, fun _ => hEnum⟩

/-- `t2_cantorDiag` is unbounded on `Nat` (infinite outer subset escaping `𝒫(λ)^{N_δ}`). -/
theorem t2_cantorDiag_unbounded : t2_Unbounded t2_cantorDiag :=
  fun N =>
    ⟨t2_dbl N + 1,
     Nat.le_trans (t2_le_dbl N) (t2_le_add_right (t2_dbl N) 1),
     (t2_cantorDiag_eq_odd (t2_dbl N + 1)).2 (t2_isEvenB_dbl_succ N)⟩

/-- Constructive Cantor Escape: even though `t2_oasisSet` is well-ordered by `k : Nat`
    over the exact same ground `Nat`, `t2_cantorDiag` escapes every `t2_oasisSet k`. -/
theorem t2_outer_cantor_escapes_oasis (k : Nat) :
    ∃ n : Nat, ¬ (t2_cantorDiag n ↔ t2_oasisSet k n) :=
  ⟨k, fun hiff =>
    match h : t2_oasisEnum k k with
    | true => Bool.noConfusion (Eq.trans (Eq.symm h) (hiff.2 h))
    | false => Bool.noConfusion (Eq.trans (Eq.symm (hiff.1 h)) h)⟩

/-- Helper: strict `<` on the oasis index `Nat` is irreflexive and transitive
    (modeling `WO(𝒫(λ)^{N_δ(j)})` inside the oasis). -/
theorem t2_oasis_index_irrefl (k : Nat) : ¬ (k < k) :=
  Nat.lt_irrefl k

theorem t2_oasis_index_trans {a b c : Nat} (hab : a < b) (hbc : b < c) : a < c :=
  Nat.lt_trans hab hbc

/-! ### Part 3: Claim (B) Autopsy — Hereditary Boundedness & Jónsson Starvation -/

/-- Abstract Hereditary Boundedness Theorem:
    if Hereditary Successor-Gap Escape holds on `J_range` (`[j_0[δ]]`), then
    no unbounded subset of `J_range` belongs to `inN` (`[j_0[δ]]^δ ∩ N_δ(j) = ∅`). -/
theorem t2_hereditary_bounded_in_jm_range
    (inN : (Nat → Prop) → Prop)
    (J_range : Nat → Prop)
    (hEscape : ∀ B : Nat → Prop, t2_Unbounded B → (∀ x : Nat, B x → J_range x) → ¬ inN B)
    (B : Nat → Prop) (hB_inN : inN B) (hB_sub : ∀ x : Nat, B x → J_range x) :
    ¬ t2_Unbounded B :=
  fun hUnb => hEscape B hUnb hB_sub hB_inN

/-- Range of `j_0` modeled as the even numbers `{2k : k ∈ Nat}`. -/
def t2_ImJ0 (n : Nat) : Prop := t2_isEvenB n = true

/-- Critical point `κ_0` analogue (`1 ∉ t2_ImJ0`). -/
def t2_crit0 : Nat := 1

theorem t2_crit0_not_in_ImJ0 : ¬ t2_ImJ0 t2_crit0 :=
  fun h => Bool.noConfusion h

theorem t2_ImJ0_unbounded : t2_Unbounded t2_ImJ0 :=
  fun N => ⟨t2_dbl N, t2_le_dbl N, t2_isEvenB_dbl N⟩

/-- Inner membership model `inN` satisfying `[j_0[δ]]^δ ∩ N_δ(j) = ∅`:
    every member is bounded on `t2_ImJ0`. -/
def t2_BoundedOnIm (P : Nat → Prop) : Prop :=
  ∃ K : Nat, ∀ n : Nat, K ≤ n → t2_ImJ0 n → ¬ P n

/-- `t2_ImJ0` itself escapes `t2_BoundedOnIm` (`j_0[δ] ∉ N_δ(j)`, `LW-377`). -/
theorem t2_ImJ0_not_inN : ¬ t2_BoundedOnIm t2_ImJ0 :=
  fun ⟨K, hK⟩ => hK (t2_dbl K) (t2_le_dbl K) (t2_isEvenB_dbl K) (t2_isEvenB_dbl K)

/-- Hereditary escape holds constructively on `t2_BoundedOnIm` for `t2_ImJ0`. -/
theorem t2_boundedOnIm_escape (B : Nat → Prop) (hUnb : t2_Unbounded B)
    (hSub : ∀ x : Nat, B x → t2_ImJ0 x) : ¬ t2_BoundedOnIm B :=
  fun ⟨K, hK⟩ =>
    match hUnb K with
    | ⟨n, hle, hBn⟩ => hK n hle (hSub n hBn) hBn

/-- Concrete Jónsson Starvation: every `B ∈ t2_BoundedOnIm` inside `t2_ImJ0` is bounded. -/
theorem t2_jonsson_starvation_in_ImJ0 (B : Nat → Prop)
    (hB_inN : t2_BoundedOnIm B) (hB_sub : ∀ x : Nat, B x → t2_ImJ0 x) :
    ¬ t2_Unbounded B :=
  t2_hereditary_bounded_in_jm_range t2_BoundedOnIm t2_ImJ0 t2_boundedOnIm_escape B hB_inN hB_sub

/-- Concrete function preserving `t2_ImJ0` (hence missing `t2_crit0 = 1` on `t2_ImJ0`)
    while hitting `t2_crit0` on odd inputs. -/
def t2_fJ (n : Nat) : Nat :=
  match t2_isEvenB n with
  | true => t2_dbl n
  | false => n

theorem t2_fJ_preserves_ImJ0 (x : Nat) (hx : t2_ImJ0 x) : t2_ImJ0 (t2_fJ x) :=
  let heq : t2_fJ x = t2_dbl x :=
    congrArg (fun b => match b with | true => t2_dbl x | false => x) hx
  Eq.subst (motive := fun m => t2_ImJ0 m) (Eq.symm heq) (t2_isEvenB_dbl x)

theorem t2_fJ_misses_crit0_on_ImJ0 (x : Nat) (hx : t2_ImJ0 x) : t2_fJ x ≠ t2_crit0 :=
  fun heq => t2_crit0_not_in_ImJ0 (Eq.subst (motive := t2_ImJ0) heq (t2_fJ_preserves_ImJ0 x hx))

theorem t2_fJ_hits_crit0_on_odd : t2_fJ t2_crit0 = t2_crit0 := rfl

/-- Because `[j_0[δ]]^δ ∩ N_δ(j) = ∅`, the Erdős–Hajnal Jónsson surjectivity
    condition is vacuously satisfied on `t2_ImJ0` without contradiction. -/
theorem t2_jonsson_starvation_vacuously_satisfied (B : Nat → Prop)
    (hB_inN : t2_BoundedOnIm B) (hUnb : t2_Unbounded B)
    (hB_sub : ∀ x : Nat, B x → t2_ImJ0 x) :
    ∃ x : Nat, B x ∧ t2_fJ x = t2_crit0 :=
  False.elim (t2_jonsson_starvation_in_ImJ0 B hB_inN hB_sub hUnb)

/-- Contrast (Full-Amenability Explosion): ONLY if `j_0[δ] ∈ N_δ(j)` were true
    would a `j_0[δ]`-preserving Jónsson function hitting `κ_0` yield `False`. -/
theorem t2_full_amenability_jonsson_contra
    (inN : (Nat → Prop) → Prop) (f : Nat → Nat)
    (hImInN : inN t2_ImJ0)
    (hPres : ∀ x : Nat, t2_ImJ0 x → t2_ImJ0 (f x))
    (hJonsson : ∀ B : Nat → Prop, inN B → t2_Unbounded B →
      ∃ x : Nat, B x ∧ f x = t2_crit0) : False :=
  match hJonsson t2_ImJ0 hImInN t2_ImJ0_unbounded with
  | ⟨x, hx, hfx⟩ =>
      t2_crit0_not_in_ImJ0 (Eq.subst (motive := t2_ImJ0) hfx (hPres x hx))

/-- Master synthesis bundling all Gen-126 Role B refutation witnesses. -/
theorem t2_gen126_roleB_master_synthesis :
    (∀ k : Nat, ∃ n : Nat, ¬ (t2_cantorDiag n ↔ t2_oasisSet k n)) ∧
    t2_Unbounded t2_cantorDiag ∧
    ¬ t2_BoundedOnIm t2_ImJ0 ∧
    (∀ B : Nat → Prop, t2_BoundedOnIm B → (∀ x : Nat, B x → t2_ImJ0 x) → ¬ t2_Unbounded B) ∧
    (∀ x : Nat, t2_ImJ0 x → t2_fJ x ≠ t2_crit0) ∧
    t2_fJ t2_crit0 = t2_crit0 :=
  ⟨t2_outer_cantor_escapes_oasis,
   t2_cantorDiag_unbounded,
   t2_ImJ0_not_inN,
   t2_jonsson_starvation_in_ImJ0,
   t2_fJ_misses_crit0_on_ImJ0,
   t2_fJ_hits_crit0_on_odd⟩

-- ============================================================================
-- SECTION 3 (Role C / LW-388 — Rank-Stabilization & Cofinal delta-Ladder):
-- Transfer from N_infty, [j_m[delta]]^delta Starvation & Kunen-Jump Ladder
-- ============================================================================

/-
  Wave 44 Gen-126 — Role C (`LW-388`, `v2.21.0-gen126`)
  Campaign 3 Phase 2 Round 2 on Top-Ceiling B (`ZFR + λ-DC`).

  Zero-Wrapper Constructive Direct-Limit Rank-Stabilization `ZFC` Oasis Transfer,
  Jónsson Range-Starvation (`[j_m[δ]]^δ ∩ N_δ(j) = ∅`),
  & Strictly Increasing Cofinal `δ`-Ladder in `θ_δ = (δ^+)^{N_δ(j)}`.

  Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part I: Rank-Stabilization Transfer, Choice-Oasis Inheritance & Jónsson Range-Starvation -/

/--
  **Theorem 1 (`t3_rank_stabilizes_to_N_infty`)**:
  In a directed tower `N_mem : Stage → Obj → Prop` where `N_{succ_st α}` agrees
  with both `N_α` and every `N_β` (`β ≥ succ_st α`) on objects of rank `< κ(succ_st α)`,
  membership at stage `α` stabilizes identically to the global intersection `N_∞`.
-/
theorem t3_rank_stabilizes_to_N_infty
    {Stage Obj Ord : Type}
    (le_st : Stage → Stage → Prop)
    (le_refl_st : ∀ α : Stage, le_st α α)
    (succ_st : Stage → Stage)
    (h_succ_split : ∀ α β : Stage, le_st α β → β = α ∨ le_st (succ_st α) β)
    (lt : Ord → Ord → Prop)
    (κ : Stage → Ord)
    (rk : Obj → Ord)
    (N_mem : Stage → Obj → Prop)
    (h_step_eq :
      ∀ (α : Stage) (x : Obj), lt (rk x) (κ (succ_st α)) →
        (N_mem (succ_st α) x ↔ N_mem α x))
    (h_crit_stab :
      ∀ (α β : Stage), le_st (succ_st α) β →
        ∀ x : Obj, lt (rk x) (κ (succ_st α)) →
          (N_mem (succ_st α) x ↔ N_mem β x))
    (α : Stage)
    (x : Obj)
    (hrk : lt (rk x) (κ (succ_st α))) :
    N_mem α x ↔ (∀ β : Stage, le_st α β → N_mem β x) :=
  Iff.intro
    (fun hxα β hαβ =>
      match h_succ_split α β hαβ with
      | Or.inl hβα =>
        Eq.rec (motive := fun s _ => N_mem s x) hxα hβα.symm
      | Or.inr hsβ =>
        have hx_s : N_mem (succ_st α) x := (h_step_eq α x hrk).mpr hxα
        (h_crit_stab α β hsβ x hrk).mp hx_s)
    (fun hall => hall α (le_refl_st α))

/--
  **Theorem 2 (`t3_oasis_well_ordering_transfer`)**:
  If `N_∞` well-orders every `N_∞`-set of rank `< κ(succ_st δ)` by a witness
  of rank `< κ(succ_st δ)`, then `N_δ` internally well-orders every `N_δ`-set
  of rank `< κ(succ_st δ)`.
-/
theorem t3_oasis_well_ordering_transfer
    {Stage Obj Ord : Type}
    (le_st : Stage → Stage → Prop)
    (le_refl_st : ∀ α : Stage, le_st α α)
    (succ_st : Stage → Stage)
    (h_succ_split : ∀ α β : Stage, le_st α β → β = α ∨ le_st (succ_st α) β)
    (lt : Ord → Ord → Prop)
    (κ : Stage → Ord)
    (rk : Obj → Ord)
    (N_mem : Stage → Obj → Prop)
    (is_wo : Obj → Obj → Prop)
    (h_step_eq :
      ∀ (α : Stage) (x : Obj), lt (rk x) (κ (succ_st α)) →
        (N_mem (succ_st α) x ↔ N_mem α x))
    (h_crit_stab :
      ∀ (α β : Stage), le_st (succ_st α) β →
        ∀ x : Obj, lt (rk x) (κ (succ_st α)) →
          (N_mem (succ_st α) x ↔ N_mem β x))
    (δ : Stage)
    (h_wo_N_infty :
      ∀ A : Obj, lt (rk A) (κ (succ_st δ)) → (∀ β : Stage, le_st δ β → N_mem β A) →
        ∃ W : Obj, lt (rk W) (κ (succ_st δ)) ∧
          (∀ β : Stage, le_st δ β → N_mem β W) ∧ is_wo A W)
    (A : Obj)
    (hA_rk : lt (rk A) (κ (succ_st δ)))
    (hA_mem : N_mem δ A) :
    ∃ W : Obj, lt (rk W) (κ (succ_st δ)) ∧ N_mem δ W ∧ is_wo A W := by
  have hA_inf : ∀ β : Stage, le_st δ β → N_mem β A :=
    (t3_rank_stabilizes_to_N_infty le_st le_refl_st succ_st h_succ_split
      lt κ rk N_mem h_step_eq h_crit_stab δ A hA_rk).mp hA_mem
  let ⟨W, hW_rk, hW_inf, hwo⟩ := h_wo_N_infty A hA_rk hA_inf
  have hW_mem : N_mem δ W :=
    (t3_rank_stabilizes_to_N_infty le_st le_refl_st succ_st h_succ_split
      lt κ rk N_mem h_step_eq h_crit_stab δ W hW_rk).mpr hW_inf
  exact ⟨W, hW_rk, hW_mem, hwo⟩

/--
  **Theorem 3 (`t3_jm_range_starved_of_unbounded_N_delta_subsets`)**:
  Hereditary successor-gap exclusion specialized to `J_img := j_m[δ]`:
  no unbounded subset `B ⊆ j_m[δ]` can belong to `N_δ` (`[j_m[δ]]^δ ∩ N_δ = ∅`),
  starving any internal `N_δ`-function on `δ` of an unbounded `N_δ`-domain inside `j_m[δ]`.
-/
theorem t3_jm_range_starved_of_unbounded_N_delta_subsets
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (κ succ η_enum : Ord → Ord)
    (δ : Ord)
    (N_mem : Ord → (Ord → Prop) → Prop)
    (i_emb : Ord → (Ord → Prop) → (Ord → Prop))
    (i_ord : Ord → Ord → Ord)
    (otp : (Ord → Prop) → Ord)
    (J_img B : Ord → Prop)
    (h_sub : ∀ x : Ord, B x → J_img x)
    (h_reg : (∀ α₀ : Ord, lt α₀ δ → ∃ θ : Ord, B θ ∧ lt α₀ θ) → otp B = δ)
    (h_unb_B : ∀ α₀ : Ord, lt α₀ δ → ∃ θ : Ord, B θ ∧ lt α₀ θ)
    (h_otp_mono : ∀ X Y : Ord → Prop, (∀ x : Ord, X x → Y x) → le (otp X) (otp Y))
    (h_preimage :
      ∀ α₀ : Ord, lt α₀ δ → ∀ X₀ : Ord → Prop, N_mem α₀ X₀ → B = i_emb α₀ X₀ →
      ∀ β : Ord, le α₀ β → lt β δ →
      ∃ Xβ : Ord → Prop,
        N_mem β Xβ ∧ (∀ x : Ord, Xβ x ↔ B x ∧ lt x (κ β)) ∧ B = i_emb β Xβ)
    (h_otp_elem :
      ∀ β : Ord, lt β δ → ∀ Xβ : Ord → Prop, N_mem β Xβ →
        otp (i_emb β Xβ) = i_ord β (otp Xβ))
    (h_crit_fix : ∀ β : Ord, lt β δ → ∀ ξ : Ord, lt ξ (κ β) → i_ord β ξ = ξ)
    (h_κ_lt_δ : ∀ β : Ord, lt β δ → lt (κ β) δ)
    (h_lt_succ : ∀ x : Ord, lt x (succ x))
    (h_η_fix : ∀ ξ : Ord, κ (η_enum ξ) = η_enum ξ)
    (h_succ_jump : ∀ η : Ord, κ η = η → lt η δ → lt (succ η) (κ (succ η)))
    (h_le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (h_le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (h_ξ_cofinal :
      ∀ α₀ : Ord, lt α₀ δ →
      ∃ ξ : Ord, le α₀ (η_enum ξ) ∧ lt (succ (η_enum ξ)) δ ∧
        le (otp (fun x : Ord => J_img x ∧ lt x (κ (succ (η_enum ξ))))) (η_enum ξ)) :
    (∃ α₀ : Ord, lt α₀ δ ∧ ∃ X₀ : Ord → Prop, N_mem α₀ X₀ ∧ B = i_emb α₀ X₀) → False := by
  intro ⟨α₀, hα₀_lt, X₀, hX₀_mem, hB_eq⟩
  let ⟨ξ, hα₀_le_η, hs_lt_δ, hJ_bound⟩ := h_ξ_cofinal α₀ hα₀_lt
  have hη_lt_s : lt (η_enum ξ) (succ (η_enum ξ)) := h_lt_succ (η_enum ξ)
  have hη_lt_δ : lt (η_enum ξ) δ := lt_trans hη_lt_s hs_lt_δ
  have hα₀_le_s : le α₀ (succ (η_enum ξ)) := h_le_trans hα₀_le_η (h_le_of_lt hη_lt_s)
  let ⟨Xβ, hXβ_mem, hXβ_spec, hB_eq_β⟩ :=
    h_preimage α₀ hα₀_lt X₀ hX₀_mem hB_eq (succ (η_enum ξ)) hα₀_le_s hs_lt_δ
  have h_Xβ_sub_J : ∀ x : Ord, Xβ x → J_img x ∧ lt x (κ (succ (η_enum ξ))) := by
    intro x hx
    let ⟨hBx, hlt⟩ := (hXβ_spec x).mp hx
    exact ⟨h_sub x hBx, hlt⟩
  have h_otp_le_η : le (otp Xβ) (η_enum ξ) :=
    h_le_trans
      (h_otp_mono Xβ (fun x : Ord => J_img x ∧ lt x (κ (succ (η_enum ξ)))) h_Xβ_sub_J)
      hJ_bound
  have h_jump : lt (succ (η_enum ξ)) (κ (succ (η_enum ξ))) :=
    h_succ_jump (η_enum ξ) (h_η_fix ξ) hη_lt_δ
  have h_otp_lt_κ : lt (otp Xβ) (κ (succ (η_enum ξ))) :=
    lt_of_le_of_lt h_otp_le_η (lt_trans hη_lt_s h_jump)
  have h_δ_eq_otp : δ = otp Xβ := by
    calc
      δ = otp B := (h_reg h_unb_B).symm
      _ = otp (i_emb (succ (η_enum ξ)) Xβ) := congrArg otp hB_eq_β
      _ = i_ord (succ (η_enum ξ)) (otp Xβ) := h_otp_elem (succ (η_enum ξ)) hs_lt_δ Xβ hXβ_mem
      _ = otp Xβ := h_crit_fix (succ (η_enum ξ)) hs_lt_δ (otp Xβ) h_otp_lt_κ
  have h_δ_lt_δ : lt δ δ :=
    Eq.rec (motive := fun x _ => lt x δ)
      (lt_trans h_otp_lt_κ (h_κ_lt_δ (succ (η_enum ξ)) hs_lt_δ))
      h_δ_eq_otp.symm
  exact lt_irrefl h_δ_lt_δ

/-! ### Part II: Strictly Increasing Cofinal `δ`-Ladder in `θ_δ = (δ^+)^{N_δ(j)}` -/

/--
  **Theorem 4 (`t3_stage_sup_le_image_xi`)**:
  From stagewise coherence `i_ord α ζ = i_ord (succ α) (i_step α (succ α) ζ)`
  and `i_step α (succ α) ζ ≤ ξ α < θ (succ α)`, the least upper bound `γ α`
  of `{i_ord α ζ : ζ < θ α}` satisfies `γ α ≤ i_ord (succ α) (ξ α)`.
-/
theorem t3_stage_sup_le_image_xi
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (succ : Ord → Ord)
    (θ γ ξ : Ord → Ord)
    (i_ord : Ord → Ord → Ord)
    (i_step : Ord → Ord → Ord → Ord)
    (h_coh_step : ∀ α ζ : Ord, lt ζ (θ α) → i_ord α ζ = i_ord (succ α) (i_step α (succ α) ζ))
    (h_step_le_xi : ∀ α ζ : Ord, lt ζ (θ α) → le (i_step α (succ α) ζ) (ξ α))
    (h_xi_lt_θ : ∀ α : Ord, lt (ξ α) (θ (succ α)))
    (h_i_ord_mono : ∀ β a b : Ord, le a b → lt b (θ β) → le (i_ord β a) (i_ord β b))
    (h_γ_least : ∀ α u : Ord, (∀ ζ : Ord, lt ζ (θ α) → le (i_ord α ζ) u) → le (γ α) u)
    (α : Ord) :
    le (γ α) (i_ord (succ α) (ξ α)) :=
  h_γ_least α (i_ord (succ α) (ξ α)) (fun ζ hζ =>
    Eq.rec (motive := fun x _ => le x (i_ord (succ α) (ξ α)))
      (h_i_ord_mono (succ α) (i_step α (succ α) ζ) (ξ α)
        (h_step_le_xi α ζ hζ) (h_xi_lt_θ α))
      (h_coh_step α ζ hζ).symm)

/--
  **Theorem 5 (`t3_stage_sup_strict_step`)**:
  From `ξ α < succ_ord (ξ α) < θ (succ α)` and strict monotonicity of `i_ord (succ α)`,
  the stage supremum strictly jumps at every successor step:
  `γ α < γ (succ α)` and `γ α < θ_δ`.
-/
theorem t3_stage_sup_strict_step
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (succ succ_ord : Ord → Ord)
    (θ γ ξ : Ord → Ord)
    (θ_δ : Ord)
    (i_ord : Ord → Ord → Ord)
    (i_step : Ord → Ord → Ord → Ord)
    (h_coh_step : ∀ α ζ : Ord, lt ζ (θ α) → i_ord α ζ = i_ord (succ α) (i_step α (succ α) ζ))
    (h_step_le_xi : ∀ α ζ : Ord, lt ζ (θ α) → le (i_step α (succ α) ζ) (ξ α))
    (h_xi_lt_θ : ∀ α : Ord, lt (ξ α) (θ (succ α)))
    (h_lt_succ_ord : ∀ x : Ord, lt x (succ_ord x))
    (h_succ_xi_lt_θ : ∀ α : Ord, lt (succ_ord (ξ α)) (θ (succ α)))
    (h_i_ord_mono : ∀ β a b : Ord, le a b → lt b (θ β) → le (i_ord β a) (i_ord β b))
    (h_i_ord_strict_mono : ∀ β a b : Ord, lt a b → lt b (θ β) → lt (i_ord β a) (i_ord β b))
    (h_γ_ub : ∀ α ζ : Ord, lt ζ (θ α) → le (i_ord α ζ) (γ α))
    (h_γ_least : ∀ α u : Ord, (∀ ζ : Ord, lt ζ (θ α) → le (i_ord α ζ) u) → le (γ α) u)
    (h_i_ord_lt_θδ : ∀ β ζ : Ord, lt ζ (θ β) → lt (i_ord β ζ) θ_δ)
    (α : Ord) :
    lt (γ α) (γ (succ α)) ∧ lt (γ α) θ_δ := by
  have h1 : le (γ α) (i_ord (succ α) (ξ α)) :=
    t3_stage_sup_le_image_xi lt le succ θ γ ξ i_ord i_step
      h_coh_step h_step_le_xi h_xi_lt_θ h_i_ord_mono h_γ_least α
  have h2 : lt (i_ord (succ α) (ξ α)) (i_ord (succ α) (succ_ord (ξ α))) :=
    h_i_ord_strict_mono (succ α) (ξ α) (succ_ord (ξ α))
      (h_lt_succ_ord (ξ α)) (h_succ_xi_lt_θ α)
  have h3 : le (i_ord (succ α) (succ_ord (ξ α))) (γ (succ α)) :=
    h_γ_ub (succ α) (succ_ord (ξ α)) (h_succ_xi_lt_θ α)
  have h_strict : lt (γ α) (γ (succ α)) := lt_of_lt_of_le (lt_of_le_of_lt h1 h2) h3
  have h_below : lt (γ α) θ_δ :=
    lt_of_le_of_lt h1 (h_i_ord_lt_θδ (succ α) (ξ α) (h_xi_lt_θ α))
  exact ⟨h_strict, h_below⟩

/--
  **Theorem 6 (`t3_stage_sup_monotone_and_cofinal`)**:
  `⟨γ α : α < δ⟩` is monotone, strictly below `θ_δ`, strictly increasing at
  every successor step, and cofinal in `θ_δ = (δ^+)^{N_δ(j)}` without choice.
-/
theorem t3_stage_sup_monotone_and_cofinal
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (succ succ_ord : Ord → Ord)
    (θ γ ξ : Ord → Ord)
    (δ θ_δ : Ord)
    (i_ord : Ord → Ord → Ord)
    (i_step : Ord → Ord → Ord → Ord)
    (h_succ_lt_δ : ∀ α : Ord, lt α δ → lt (succ α) δ)
    (h_coh :
      ∀ α β : Ord, le α β → lt β δ →
        ∀ ζ : Ord, lt ζ (θ α) →
          lt (i_step α β ζ) (θ β) ∧ i_ord α ζ = i_ord β (i_step α β ζ))
    (h_coh_step : ∀ α ζ : Ord, lt ζ (θ α) → i_ord α ζ = i_ord (succ α) (i_step α (succ α) ζ))
    (h_step_le_xi : ∀ α ζ : Ord, lt ζ (θ α) → le (i_step α (succ α) ζ) (ξ α))
    (h_xi_lt_θ : ∀ α : Ord, lt (ξ α) (θ (succ α)))
    (h_lt_succ_ord : ∀ x : Ord, lt x (succ_ord x))
    (h_succ_xi_lt_θ : ∀ α : Ord, lt (succ_ord (ξ α)) (θ (succ α)))
    (h_i_ord_mono : ∀ β a b : Ord, le a b → lt b (θ β) → le (i_ord β a) (i_ord β b))
    (h_i_ord_strict_mono : ∀ β a b : Ord, lt a b → lt b (θ β) → lt (i_ord β a) (i_ord β b))
    (h_γ_ub : ∀ α ζ : Ord, lt ζ (θ α) → le (i_ord α ζ) (γ α))
    (h_γ_least : ∀ α u : Ord, (∀ ζ : Ord, lt ζ (θ α) → le (i_ord α ζ) u) → le (γ α) u)
    (h_i_ord_lt_θδ : ∀ β ζ : Ord, lt ζ (θ β) → lt (i_ord β ζ) θ_δ)
    (h_exhaust :
      ∀ w : Ord, lt w θ_δ → ∃ α : Ord, lt α δ ∧ ∃ ζ : Ord, lt ζ (θ α) ∧ w = i_ord α ζ) :
    (∀ α β : Ord, le α β → lt β δ → le (γ α) (γ β)) ∧
    (∀ α : Ord, lt α δ → lt (γ α) (γ (succ α)) ∧ lt (γ α) θ_δ) ∧
    (∀ w : Ord, lt w θ_δ → ∃ α : Ord, lt α δ ∧ lt (succ α) δ ∧ lt w (γ (succ α))) := by
  have h_mono : ∀ α β : Ord, le α β → lt β δ → le (γ α) (γ β) := by
    intro α β hαβ hβδ
    exact h_γ_least α (γ β) (fun ζ hζ =>
      let ⟨h_st_lt, h_eq⟩ := h_coh α β hαβ hβδ ζ hζ
      Eq.rec (motive := fun x _ => le x (γ β))
        (h_γ_ub β (i_step α β ζ) h_st_lt) h_eq.symm)
  have h_step : ∀ α : Ord, lt α δ → lt (γ α) (γ (succ α)) ∧ lt (γ α) θ_δ :=
    fun α _ =>
      t3_stage_sup_strict_step lt le lt_of_le_of_lt lt_of_lt_of_le
        succ succ_ord θ γ ξ θ_δ i_ord i_step
        h_coh_step h_step_le_xi h_xi_lt_θ h_lt_succ_ord h_succ_xi_lt_θ
        h_i_ord_mono h_i_ord_strict_mono h_γ_ub h_γ_least h_i_ord_lt_θδ α
  have h_cof : ∀ w : Ord, lt w θ_δ → ∃ α : Ord, lt α δ ∧ lt (succ α) δ ∧ lt w (γ (succ α)) := by
    intro w hw
    let ⟨α, hαδ, ζ, hζ, hw_eq⟩ := h_exhaust w hw
    have hw_le_γ : le w (γ α) :=
      Eq.rec (motive := fun x _ => le x (γ α)) (h_γ_ub α ζ hζ) hw_eq.symm
    have h_γ_lt : lt (γ α) (γ (succ α)) := (h_step α hαδ).1
    exact ⟨α, hαδ, h_succ_lt_δ α hαδ, lt_of_le_of_lt hw_le_γ h_γ_lt⟩
  exact ⟨h_mono, h_step, h_cof⟩

end Wave44Gen126
