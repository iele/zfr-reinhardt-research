-- Wave47Gen139Cores.lean (TOP-CEILING C SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 4 PHASE 3 ROUND 5: LocalRows/TwoMaps +1-SHIFT FINITE-PREFIX FinLocalRow STRICT ESCALATION eta < x_1(eta) < x_2(eta) < ... < delta, PAIRWISE MINIMAL-WITNESS-POOL DISJOINTNESS, CONSTRUCTIVE PIGEONHOLE EXCLUSION, & 72ND ADVERSARIAL AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 47 Gen-139 Merged Zero-Axiom Pure-ZF Cores (LW-425 .. LW-427, v2.34.0-gen139)
-- Role A / LW-425 (Top-Ceiling C Deep-Drill Inventor Phase 3 Round 5): TwoMaps.lean:82 +1-Shift Protection Law, Strict Finite-Prefix FinLocalRow Escalation eta < x_1(eta) < x_2(eta) < ... < delta (N >= 1), Pairwise Disjointness of Minimal-Witness Pools W_M(eta) cap W_K(eta) = empty, Finite-Stabilization Refutation (|- False), and All-Pass Strict Ladder-Jump Bound
-- Role B / LW-426 (Top-Ceiling C Adversarial Prosecutor Phase 3 Round 5 — 72nd Audit Report): Constructive N = 0 Off-By-One Boundary Model (x_0 = x_1 Allowed While x_1 < x_2 < ... Forced) and Acc-Verified omega^2 Transfinite Iterated FinLocalRow Ladder Model Refuting False Floor-Supremum Collapses Under cf^V(delta) > omega
-- Role C / LW-427 (Zero-Wrapper Constructive FinLocalRow Escalation & Zero-Axiom Finite-List Pigeonhole Kernel Phase 3 Round 5): Pure Intuitionistic Finite-List Pigeonhole Theorem (Zero propext, Zero Classical) & Finite-Cover Refutation of {x_{i+1}(eta) : i in Nat} (|- False)
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave47Gen139

-- ============================================================================
-- SECTION 1 (Role A / LW-425 — Campaign 4 Phase 3 Round 5):
-- +1-Shift Protection, FinLocalRow Strict Escalation & Witness Disjointness
-- ============================================================================

/-
  Wave 47 Gen-139 — Role A Deep-Drill Round 5 (`LW-425`, `v2.34.0-gen139`)
  Campaign 4 Phase 3: `FinLocalRow` Strict Escalation & `TwoMaps.lean:82` `+1`-Shift Law
  Target: (1) Explicit `TwoMaps` `+1`-Shift Protection Law (`d ↾ δ = e ↾ δ`, `e` injective,
              `liftE t (e x) = e (act t x)` ⇒ `FinGood t ∧ PassFin (M + 1) t ⇒ act t (x_M) = x_M`)
          (2) Strict Finite-Prefix `FinLocalRow` Escalation (`η < x_1(η) < x_2(η) < ... < δ`)
              & Pairwise Disjointness of Minimal-Witness Pools (`1 ≤ M < K`)
          (3) Finite-Prefix Stabilization Refutations (`⊢ False`) & All-Pass Map Ladder-Jump
              Bound (`∀ N ≥ 1, x_N(η) < x_∞(η)`)
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave47Gen139 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Structural Nesting Helper (Zero Axiom Leakage)
-- =========================================================================

theorem t1_pass_mono
    {Map : Type}
    (PassFin : Nat → Map → Prop)
    (hNest : ∀ (N : Nat) (t : Map), PassFin (N + 1) t → PassFin N t)
    {M N : Nat} (hLe : M ≤ N) {t : Map} (hP : PassFin N t) :
    PassFin M t := by
  induction hLe with
  | refl => exact hP
  | step _ ih => exact ih (hNest _ t hP)

-- =========================================================================
-- Section 1: `TwoMaps` `+1`-Shift Protection & Strict `FinLocalRow` Escalation
-- =========================================================================

theorem t1_plus_one_shift_protection
    {Ord Map : Type}
    (lt : Ord → Ord → Prop)
    (δ : Ord)
    (d e : Ord → Ord)
    (hAgreeDelta : ∀ x : Ord, lt x δ → d x = e x)
    (hEInj : ∀ {a b : Ord}, e a = e b → a = b)
    (act : Map → Ord → Ord)
    (liftE : Map → Ord → Ord)
    (hLiftComm : ∀ (t : Map) (x : Ord), liftE t (e x) = e (act t x))
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (xSeq : Nat → Ord)
    (hXSeqLt : ∀ M : Nat, lt (xSeq M) δ)
    (hLiftFix : ∀ (M : Nat) (t : Map),
      1 ≤ M → FinGood t → PassFin (M + 1) t → liftE t (d (xSeq M)) = d (xSeq M))
    {M : Nat} (hPos : 1 ≤ M) {t : Map}
    (hGood : FinGood t) (hPass : PassFin (M + 1) t) :
    act t (xSeq M) = xSeq M := by
  apply hEInj
  have hDE : d (xSeq M) = e (xSeq M) := hAgreeDelta (xSeq M) (hXSeqLt M)
  calc e (act t (xSeq M))
      = liftE t (e (xSeq M)) := (hLiftComm t (xSeq M)).symm
    _ = liftE t (d (xSeq M)) := congrArg (liftE t) hDE.symm
    _ = d (xSeq M) := hLiftFix M t hPos hGood hPass
    _ = e (xSeq M) := hDE

theorem t1_fin_row_monotone
    {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (δ η : Ord)
    (act : Map → Ord → Ord)
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (hNest : ∀ (N : Nat) (t : Map), PassFin (N + 1) t → PassFin N t)
    (xSeq : Nat → Ord)
    (hAttain : ∀ N : Nat,
      ∃ t : Map, FinGood t ∧ PassFin N t ∧ lt η (xSeq N) ∧ lt (xSeq N) δ ∧
        act t (xSeq N) ≠ xSeq N)
    (hMin : ∀ (N : Nat) (t : Map) (x : Ord),
      FinGood t → PassFin N t → lt η x → act t x ≠ x → le (xSeq N) x)
    (N : Nat) :
    le (xSeq N) (xSeq (N + 1)) := by
  match hAttain (N + 1) with
  | ⟨t, hGood, hPassNext, hEtaLt, _, hMoves⟩ =>
    exact hMin N t (xSeq (N + 1)) hGood (hNest N t hPassNext) hEtaLt hMoves

theorem t1_fin_row_le_of_le
    {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (le_refl : ∀ a : Ord, le a a)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (δ η : Ord)
    (act : Map → Ord → Ord)
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (hNest : ∀ (N : Nat) (t : Map), PassFin (N + 1) t → PassFin N t)
    (xSeq : Nat → Ord)
    (hAttain : ∀ N : Nat,
      ∃ t : Map, FinGood t ∧ PassFin N t ∧ lt η (xSeq N) ∧ lt (xSeq N) δ ∧
        act t (xSeq N) ≠ xSeq N)
    (hMin : ∀ (N : Nat) (t : Map) (x : Ord),
      FinGood t → PassFin N t → lt η x → act t x ≠ x → le (xSeq N) x)
    {M K : Nat} (hLe : M ≤ K) :
    le (xSeq M) (xSeq K) := by
  induction hLe with
  | refl => exact le_refl (xSeq M)
  | step _ ih =>
    exact le_trans ih (t1_fin_row_monotone lt le δ η act FinGood PassFin hNest xSeq hAttain hMin _)

theorem t1_witness_fixes_all_earlier_pos_rows
    {Ord Map : Type}
    (lt : Ord → Ord → Prop)
    (δ : Ord)
    (d e : Ord → Ord)
    (hAgreeDelta : ∀ x : Ord, lt x δ → d x = e x)
    (hEInj : ∀ {a b : Ord}, e a = e b → a = b)
    (act : Map → Ord → Ord)
    (liftE : Map → Ord → Ord)
    (hLiftComm : ∀ (t : Map) (x : Ord), liftE t (e x) = e (act t x))
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (hNest : ∀ (N : Nat) (t : Map), PassFin (N + 1) t → PassFin N t)
    (xSeq : Nat → Ord)
    (hXSeqLt : ∀ M : Nat, lt (xSeq M) δ)
    (hLiftFix : ∀ (M : Nat) (t : Map),
      1 ≤ M → FinGood t → PassFin (M + 1) t → liftE t (d (xSeq M)) = d (xSeq M))
    {M N : Nat} (hPos : 1 ≤ M) (hLe : M ≤ N) {t : Map}
    (hGood : FinGood t) (hPass : PassFin (N + 1) t) :
    act t (xSeq M) = xSeq M := by
  have hPassM1 : PassFin (M + 1) t :=
    t1_pass_mono PassFin hNest (Nat.succ_le_succ hLe) hPass
  exact t1_plus_one_shift_protection lt δ d e hAgreeDelta hEInj act liftE hLiftComm
    FinGood PassFin xSeq hXSeqLt hLiftFix hPos hGood hPassM1

theorem t1_fin_row_strict_step
    {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (δ η : Ord)
    (d e : Ord → Ord)
    (hAgreeDelta : ∀ x : Ord, lt x δ → d x = e x)
    (hEInj : ∀ {a b : Ord}, e a = e b → a = b)
    (act : Map → Ord → Ord)
    (liftE : Map → Ord → Ord)
    (hLiftComm : ∀ (t : Map) (x : Ord), liftE t (e x) = e (act t x))
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (hNest : ∀ (N : Nat) (t : Map), PassFin (N + 1) t → PassFin N t)
    (xSeq : Nat → Ord)
    (hAttain : ∀ N : Nat,
      ∃ t : Map, FinGood t ∧ PassFin N t ∧ lt η (xSeq N) ∧ lt (xSeq N) δ ∧
        act t (xSeq N) ≠ xSeq N)
    (hMin : ∀ (N : Nat) (t : Map) (x : Ord),
      FinGood t → PassFin N t → lt η x → act t x ≠ x → le (xSeq N) x)
    (hXSeqLt : ∀ M : Nat, lt (xSeq M) δ)
    (hLiftFix : ∀ (M : Nat) (t : Map),
      1 ≤ M → FinGood t → PassFin (M + 1) t → liftE t (d (xSeq M)) = d (xSeq M))
    {N : Nat} (hPos : 1 ≤ N) :
    lt (xSeq N) (xSeq (N + 1)) := by
  have hLe : le (xSeq N) (xSeq (N + 1)) :=
    t1_fin_row_monotone lt le δ η act FinGood PassFin hNest xSeq hAttain hMin N
  cases lt_or_eq_of_le hLe with
  | inl hLt => exact hLt
  | inr hEq =>
    match hAttain (N + 1) with
    | ⟨t, hGood, hPassNext, _, _, hMoves⟩ =>
      have hFixN : act t (xSeq N) = xSeq N :=
        t1_plus_one_shift_protection lt δ d e hAgreeDelta hEInj act liftE hLiftComm
          FinGood PassFin xSeq hXSeqLt hLiftFix hPos hGood hPassNext
      have hFixNext : act t (xSeq (N + 1)) = xSeq (N + 1) := by
        rw [← hEq]
        exact hFixN
      exact False.elim (hMoves hFixNext)

theorem t1_fin_row_strict_escalation
    {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (δ η : Ord)
    (d e : Ord → Ord)
    (hAgreeDelta : ∀ x : Ord, lt x δ → d x = e x)
    (hEInj : ∀ {a b : Ord}, e a = e b → a = b)
    (act : Map → Ord → Ord)
    (liftE : Map → Ord → Ord)
    (hLiftComm : ∀ (t : Map) (x : Ord), liftE t (e x) = e (act t x))
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (hNest : ∀ (N : Nat) (t : Map), PassFin (N + 1) t → PassFin N t)
    (xSeq : Nat → Ord)
    (hAttain : ∀ N : Nat,
      ∃ t : Map, FinGood t ∧ PassFin N t ∧ lt η (xSeq N) ∧ lt (xSeq N) δ ∧
        act t (xSeq N) ≠ xSeq N)
    (hMin : ∀ (N : Nat) (t : Map) (x : Ord),
      FinGood t → PassFin N t → lt η x → act t x ≠ x → le (xSeq N) x)
    (hXSeqLt : ∀ M : Nat, lt (xSeq M) δ)
    (hLiftFix : ∀ (M : Nat) (t : Map),
      1 ≤ M → FinGood t → PassFin (M + 1) t → liftE t (d (xSeq M)) = d (xSeq M))
    {M K : Nat} (hPos : 1 ≤ M) (hLtMK : M < K) :
    lt (xSeq M) (xSeq K) := by
  induction hLtMK with
  | refl =>
    exact t1_fin_row_strict_step lt le lt_or_eq_of_le δ η d e hAgreeDelta hEInj
      act liftE hLiftComm FinGood PassFin hNest xSeq hAttain hMin hXSeqLt hLiftFix hPos
  | @step K' hLe ih =>
    have hPosK' : 1 ≤ K' := Nat.le_trans hPos (Nat.le_of_lt hLe)
    have hStep : lt (xSeq K') (xSeq (K' + 1)) :=
      t1_fin_row_strict_step lt le lt_or_eq_of_le δ η d e hAgreeDelta hEInj
        act liftE hLiftComm FinGood PassFin hNest xSeq hAttain hMin hXSeqLt hLiftFix hPosK'
    exact lt_trans ih hStep

def t1_MinWitness {Ord Map : Type}
    (act : Map → Ord → Ord)
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (xSeq : Nat → Ord)
    (N : Nat) (t : Map) : Prop :=
  FinGood t ∧ PassFin N t ∧ act t (xSeq N) ≠ xSeq N

theorem t1_minimal_witness_pools_disjoint
    {Ord Map : Type}
    (lt : Ord → Ord → Prop)
    (δ : Ord)
    (d e : Ord → Ord)
    (hAgreeDelta : ∀ x : Ord, lt x δ → d x = e x)
    (hEInj : ∀ {a b : Ord}, e a = e b → a = b)
    (act : Map → Ord → Ord)
    (liftE : Map → Ord → Ord)
    (hLiftComm : ∀ (t : Map) (x : Ord), liftE t (e x) = e (act t x))
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (hNest : ∀ (N : Nat) (t : Map), PassFin (N + 1) t → PassFin N t)
    (xSeq : Nat → Ord)
    (hXSeqLt : ∀ M : Nat, lt (xSeq M) δ)
    (hLiftFix : ∀ (M : Nat) (t : Map),
      1 ≤ M → FinGood t → PassFin (M + 1) t → liftE t (d (xSeq M)) = d (xSeq M))
    {M K : Nat} (hPos : 1 ≤ M) (hLtMK : M < K) (t : Map) :
    ¬ (t1_MinWitness act FinGood PassFin xSeq M t ∧
       t1_MinWitness act FinGood PassFin xSeq K t) := by
  intro hBoth
  have hPassM1 : PassFin (M + 1) t :=
    t1_pass_mono PassFin hNest hLtMK hBoth.2.2.1
  have hFixM : act t (xSeq M) = xSeq M :=
    t1_plus_one_shift_protection lt δ d e hAgreeDelta hEInj act liftE hLiftComm
      FinGood PassFin xSeq hXSeqLt hLiftFix hPos hBoth.1.1 hPassM1
  exact hBoth.1.2.2 hFixM

-- =========================================================================
-- Section 2: Stabilization Refutations & All-Pass Ladder-Jump Bound
-- =========================================================================

theorem t1_fin_row_stabilization_refutation
    {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (δ η : Ord)
    (d e : Ord → Ord)
    (hAgreeDelta : ∀ x : Ord, lt x δ → d x = e x)
    (hEInj : ∀ {a b : Ord}, e a = e b → a = b)
    (act : Map → Ord → Ord)
    (liftE : Map → Ord → Ord)
    (hLiftComm : ∀ (t : Map) (x : Ord), liftE t (e x) = e (act t x))
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (hNest : ∀ (N : Nat) (t : Map), PassFin (N + 1) t → PassFin N t)
    (xSeq : Nat → Ord)
    (hAttain : ∀ N : Nat,
      ∃ t : Map, FinGood t ∧ PassFin N t ∧ lt η (xSeq N) ∧ lt (xSeq N) δ ∧
        act t (xSeq N) ≠ xSeq N)
    (hMin : ∀ (N : Nat) (t : Map) (x : Ord),
      FinGood t → PassFin N t → lt η x → act t x ≠ x → le (xSeq N) x)
    (hXSeqLt : ∀ M : Nat, lt (xSeq M) δ)
    (hLiftFix : ∀ (M : Nat) (t : Map),
      1 ≤ M → FinGood t → PassFin (M + 1) t → liftE t (d (xSeq M)) = d (xSeq M))
    {M K : Nat} (hPos : 1 ≤ M) (hLtMK : M < K)
    (hLeKM : le (xSeq K) (xSeq M)) :
    False := by
  have hLtMK_ord : lt (xSeq M) (xSeq K) :=
    t1_fin_row_strict_escalation lt le lt_trans lt_or_eq_of_le δ η d e hAgreeDelta hEInj
      act liftE hLiftComm FinGood PassFin hNest xSeq hAttain hMin hXSeqLt hLiftFix hPos hLtMK
  exact lt_irrefl (lt_of_lt_of_le hLtMK_ord hLeKM)

theorem t1_all_pass_map_fixes_entire_pos_fin_row_ladder
    {Ord Map : Type}
    (lt : Ord → Ord → Prop)
    (δ : Ord)
    (d e : Ord → Ord)
    (hAgreeDelta : ∀ x : Ord, lt x δ → d x = e x)
    (hEInj : ∀ {a b : Ord}, e a = e b → a = b)
    (act : Map → Ord → Ord)
    (liftE : Map → Ord → Ord)
    (hLiftComm : ∀ (t : Map) (x : Ord), liftE t (e x) = e (act t x))
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (xSeq : Nat → Ord)
    (hXSeqLt : ∀ M : Nat, lt (xSeq M) δ)
    (hLiftFix : ∀ (M : Nat) (t : Map),
      1 ≤ M → FinGood t → PassFin (M + 1) t → liftE t (d (xSeq M)) = d (xSeq M))
    {t : Map} (hGood : FinGood t) (hAllPass : ∀ N : Nat, PassFin N t) :
    ∀ N : Nat, 1 ≤ N → act t (xSeq N) = xSeq N := by
  intro N hPos
  exact t1_plus_one_shift_protection lt δ d e hAgreeDelta hEInj act liftE hLiftComm
    FinGood PassFin xSeq hXSeqLt hLiftFix hPos hGood (hAllPass (N + 1))

theorem t1_all_pass_moved_point_strictly_above_ladder
    {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (δ η : Ord)
    (d e : Ord → Ord)
    (hAgreeDelta : ∀ x : Ord, lt x δ → d x = e x)
    (hEInj : ∀ {a b : Ord}, e a = e b → a = b)
    (act : Map → Ord → Ord)
    (liftE : Map → Ord → Ord)
    (hLiftComm : ∀ (t : Map) (x : Ord), liftE t (e x) = e (act t x))
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (xSeq : Nat → Ord)
    (hMin : ∀ (N : Nat) (t : Map) (x : Ord),
      FinGood t → PassFin N t → lt η x → act t x ≠ x → le (xSeq N) x)
    (hXSeqLt : ∀ M : Nat, lt (xSeq M) δ)
    (hLiftFix : ∀ (M : Nat) (t : Map),
      1 ≤ M → FinGood t → PassFin (M + 1) t → liftE t (d (xSeq M)) = d (xSeq M))
    {t : Map} {x_inf : Ord}
    (hGood : FinGood t)
    (hAllPass : ∀ N : Nat, PassFin N t)
    (hEtaLt : lt η x_inf)
    (hMoves : act t x_inf ≠ x_inf) :
    ∀ N : Nat, 1 ≤ N → lt (xSeq N) x_inf := by
  intro N hPos
  have hLe : le (xSeq N) x_inf := hMin N t x_inf hGood (hAllPass N) hEtaLt hMoves
  cases lt_or_eq_of_le hLe with
  | inl hLt => exact hLt
  | inr hEq =>
    have hFixN : act t (xSeq N) = xSeq N :=
      t1_all_pass_map_fixes_entire_pos_fin_row_ladder lt δ d e hAgreeDelta hEInj
        act liftE hLiftComm FinGood PassFin xSeq hXSeqLt hLiftFix hGood hAllPass N hPos
    have hFixInf : act t x_inf = x_inf := by
      rw [← hEq]
      exact hFixN
    exact False.elim (hMoves hFixInf)

-- ============================================================================
-- SECTION 2 (Role B / LW-426 — 72nd Audit Report):
-- N = 0 Off-By-One Sharpness & omega^2 Transfinite Iterated Ladder Escape
-- ============================================================================

/-!
  Wave 47 Gen-139 (`v2.34.0-gen139`, `LW-426` — 72nd Adversarial Audit Report).
  Role B: Adversarial Prosecutor & Countermodeler on Top-Ceiling C (`ZF + rBC(δ) (+ UA_wf / DC_ω)`).

  Zero imports, zero axioms (`[]` across `env.constants.map₁` and `env.constants.map₂`),
  all declarations `t2_`-prefixed.
-/

-- ============================================================================
-- Helper Nat utilities (zero axioms, propext-free)
-- ============================================================================

theorem t2_nat_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a :=
  match Nat.lt_or_ge a b with
  | Or.inl h => Or.inl h
  | Or.inr h => Or.inr h

theorem t2_nat_add_lt_add_left (c : Nat) {a b : Nat} (h : a < b) : c + a < c + b :=
  let rec go : ∀ n : Nat, n + a < n + b
    | 0 =>
        Eq.subst (motive := fun m => m < 0 + b) (Eq.symm (Nat.zero_add a))
          (Eq.subst (motive := fun m => a < m) (Eq.symm (Nat.zero_add b)) h)
    | n' + 1 =>
        Eq.subst (motive := fun m => m < (n' + 1) + b) (Eq.symm (Nat.succ_add n' a))
          (Eq.subst (motive := fun m => (n' + a) + 1 < m) (Eq.symm (Nat.succ_add n' b))
            (Nat.succ_lt_succ (go n')))
  go c

theorem t2_nat_lt_add_of_pos (a : Nat) {n : Nat} (hn : 0 < n) : a < a + n :=
  Eq.subst (motive := fun m => m < a + n) (Nat.add_zero a) (t2_nat_add_lt_add_left a hn)

theorem t2_nat_not_lt_of_ge {a b : Nat} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => Nat.lt_irrefl b (Nat.lt_of_le_of_lt h hlt)

/-- Elementary threshold shift on `Nat`: fixes `< r`, shifts `≥ r` by `+1`. -/
def t2_shiftNat (r a : Nat) : Nat :=
  if a < r then a else a + 1

theorem t2_shiftNat_lt_eq {r a : Nat} (h : a < r) : t2_shiftNat r a = a :=
  if_pos h

theorem t2_shiftNat_ge_eq {r a : Nat} (h : r ≤ a) : t2_shiftNat r a = a + 1 :=
  if_neg (t2_nat_not_lt_of_ge h)

-- ============================================================================
-- Part 1: Audit Target 1 — Off-By-One `N = 0` Boundary (`x_0 = x_1 < x_2 < ...`)
-- ============================================================================

/-- Natural-number `FinLocalRow` sequence for floor `η`: `x_0 = η + 1`, `x_N = η + N` (`N ≥ 1`). -/
def t2_natX (η : Nat) : Nat → Nat
  | 0 => η + 1
  | N + 1 => η + (N + 1)

/-- `FinGood` maps fix `[0, η]` pointwise and move some ordinal above `η`. -/
def t2_NatFinGood (η : Nat) (t : Nat → Nat) : Prop :=
  (∀ z : Nat, z ≤ η → t z = z) ∧ ∃ z : Nat, η < z ∧ t z ≠ z

/-- `PassFin` predicate modeling `TwoMaps.lean:70–82`:
    `N = 0` is vacuous; `N ≥ 1` protects `{η + 1, ..., η + (N - 1)}`. -/
def t2_NatPassFin (η N : Nat) (t : Nat → Nat) : Prop :=
  match N with
  | 0 => True
  | N' + 1 => ∀ k : Nat, 1 ≤ k → k ≤ N' → t (η + k) = η + k

/-- Exact canonical witness map for prefix `N`: fixes `< t2_natX η N`, shifts `≥` by `+1`. -/
def t2_natWitness (η N : Nat) (z : Nat) : Nat :=
  t2_shiftNat (t2_natX η N) z

theorem t2_natX_zero_eq_one (η : Nat) : t2_natX η 0 = t2_natX η 1 := rfl

theorem t2_natX_gt_floor (η N : Nat) : η < t2_natX η N :=
  match N with
  | 0 => Nat.lt_succ_self η
  | N' + 1 => t2_nat_lt_add_of_pos η (Nat.zero_lt_succ N')

theorem t2_natX_strict_from_one (η : Nat) {N : Nat} (hN : 1 ≤ N) :
    t2_natX η N < t2_natX η (N + 1) :=
  match N with
  | 0 => False.elim (Nat.not_lt_zero 0 hN)
  | N' + 1 => Nat.lt_succ_self (η + (N' + 1))

theorem t2_natPassFin_nested (η N : Nat) {t : Nat → Nat}
    (ht : t2_NatPassFin η (N + 1) t) : t2_NatPassFin η N t :=
  match N with
  | 0 => True.intro
  | N' + 1 =>
      fun k hk1 hk2 =>
        ht k hk1 (Nat.le_trans hk2 (Nat.le_succ N'))

theorem t2_natWitness_finGood (η N : Nat) : t2_NatFinGood η (t2_natWitness η N) :=
  ⟨fun _ hz => t2_shiftNat_lt_eq (Nat.lt_of_le_of_lt hz (t2_natX_gt_floor η N)),
   ⟨t2_natX η N, t2_natX_gt_floor η N,
    fun heq =>
      have hlt : t2_natX η N < t2_shiftNat (t2_natX η N) (t2_natX η N) :=
        Eq.subst (motive := fun m => t2_natX η N < m)
          (Eq.symm (t2_shiftNat_ge_eq (Nat.le_refl _))) (Nat.lt_succ_self _)
      Nat.lt_irrefl _ (Eq.subst (motive := fun m => t2_natX η N < m) heq hlt)⟩⟩

theorem t2_natWitness_passFin (η N : Nat) : t2_NatPassFin η N (t2_natWitness η N) :=
  match N with
  | 0 => True.intro
  | N' + 1 =>
      fun k _ hk2 =>
        have hlt : k < N' + 1 := Nat.lt_of_le_of_lt hk2 (Nat.lt_succ_self N')
        t2_shiftNat_lt_eq (t2_nat_add_lt_add_left η hlt)

theorem t2_natWitness_moves_x (η N : Nat) :
    t2_natWitness η N (t2_natX η N) ≠ t2_natX η N :=
  fun heq =>
    have hlt : t2_natX η N < t2_shiftNat (t2_natX η N) (t2_natX η N) :=
      Eq.subst (motive := fun m => t2_natX η N < m)
        (Eq.symm (t2_shiftNat_ge_eq (Nat.le_refl _))) (Nat.lt_succ_self _)
    Nat.lt_irrefl _ (Eq.subst (motive := fun m => t2_natX η N < m) heq hlt)

/-- `+1`-shift protection for `M ≥ 1`: every `PassFin (M + 1)` map fixes `t2_natX η M`. -/
theorem t2_natPassFin_succ_fixes_x (η : Nat) {M : Nat} (hM : 1 ≤ M) {t : Nat → Nat}
    (ht : t2_NatPassFin η (M + 1) t) : t (t2_natX η M) = t2_natX η M :=
  match M with
  | 0 => False.elim (Nat.not_lt_zero 0 hM)
  | M' + 1 =>
      ht (M' + 1) (Nat.zero_lt_succ M') (Nat.le_refl (M' + 1))

/-- Audit Target 1 summary: `x_0 = x_1` can occur while `x_1 < x_2 < x_3 < ...` is strictly forced. -/
theorem t2_n0_off_by_one_sharpness (η : Nat) :
    t2_natX η 0 = t2_natX η 1 ∧
    (∀ N : Nat, 1 ≤ N → t2_natX η N < t2_natX η (N + 1)) ∧
    (∀ N : Nat, t2_NatFinGood η (t2_natWitness η N) ∧ t2_natWitness η N (t2_natX η N) ≠ t2_natX η N) :=
  ⟨t2_natX_zero_eq_one η,
   fun _ hN => t2_natX_strict_from_one η hN,
   fun N => ⟨t2_natWitness_finGood η N, t2_natWitness_moves_x η N⟩⟩

-- ============================================================================
-- Part 2: Audit Target 2 — Transfinite `FinLocalRow` Ladder Escape on `ω²`
-- ============================================================================

/-- Ordinal domain representing `[0, δ)` with `δ = ω²` (`cf(δ) > ω`-analog for countable ladders). -/
def t2_Dom : Type := Nat × Nat

/-- Strict lexicographic order on `t2_Dom`. -/
def t2_lexLt (x y : t2_Dom) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

/-- Weak lexicographic order on `t2_Dom`. -/
def t2_lexLe (x y : t2_Dom) : Prop :=
  x = y ∨ t2_lexLt x y

theorem t2_lexLt_irrefl (x : t2_Dom) : ¬ t2_lexLt x x :=
  fun h => match h with
  | Or.inl h1 => Nat.lt_irrefl x.1 h1
  | Or.inr ⟨_, h2⟩ => Nat.lt_irrefl x.2 h2

theorem t2_lexLt_trans {x y z : t2_Dom} (h1 : t2_lexLt x y) (h2 : t2_lexLt y z) :
    t2_lexLt x z :=
  match h1, h2 with
  | Or.inl h1a, Or.inl h2a => Or.inl (Nat.lt_trans h1a h2a)
  | Or.inl h1a, Or.inr ⟨h2a, _⟩ => Or.inl (Eq.subst (motive := fun m => x.1 < m) h2a h1a)
  | Or.inr ⟨h1a, _⟩, Or.inl h2a => Or.inl (Eq.subst (motive := fun m => m < z.1) (Eq.symm h1a) h2a)
  | Or.inr ⟨h1a, h1b⟩, Or.inr ⟨h2a, h2b⟩ => Or.inr ⟨Eq.trans h1a h2a, Nat.lt_trans h1b h2b⟩

theorem t2_lexLt_acc_inner (a : Nat)
    (ih_a : ∀ a' : Nat, a' < a → ∀ b' : Nat, Acc t2_lexLt (a', b')) :
    ∀ b : Nat, Acc t2_lexLt (a, b) :=
  fun b =>
    let rec go : ∀ m b0 : Nat, b0 < m → Acc t2_lexLt (a, b0)
      | 0, _, h => False.elim (Nat.not_lt_zero _ h)
      | m' + 1, b0, h =>
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
          | Or.inl heq =>
              Acc.intro (a, b0) (fun y hy =>
                match hy with
                | Or.inl h1 => ih_a y.1 h1 y.2
                | Or.inr ⟨h1eq, h2lt⟩ =>
                    have hlt_m : y.2 < m' := Eq.subst (motive := fun k => y.2 < k) heq h2lt
                    Eq.subst (motive := fun k => Acc t2_lexLt (k, y.2)) (Eq.symm h1eq) (go m' y.2 hlt_m))
          | Or.inr hlt => go m' b0 hlt
    go (b + 1) b (Nat.lt_succ_self b)

/-- Genuine zero-axiom well-foundedness: `∀ x : t2_Dom, Acc t2_lexLt x`. -/
theorem t2_lexLt_acc (x : t2_Dom) : Acc t2_lexLt x :=
  let rec go : ∀ n a : Nat, a < n → ∀ b : Nat, Acc t2_lexLt (a, b)
    | 0, _, h, _ => False.elim (Nat.not_lt_zero _ h)
    | n' + 1, a, h, b =>
        match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
        | Or.inl heq =>
            t2_lexLt_acc_inner a
              (fun a' ha' b' =>
                go n' a' (Eq.subst (motive := fun k => a' < k) heq ha') b')
              b
        | Or.inr hlt => go n' a hlt b
  go (x.1 + 1) x.1 (Nat.lt_succ_self x.1) x.2

/-- Parameterized `FinLocalRow` sequence on `t2_Dom = ω²` for any floor `η = (a, b)`. -/
def t2_xSeq (η : t2_Dom) : Nat → t2_Dom
  | 0 => (η.1, η.2 + 1)
  | N + 1 => (η.1, η.2 + (N + 1))

/-- Explicit witness map family for floor `η` and prefix `N` (propext-free). -/
def t2_mapFam (η : t2_Dom) (N : Nat) (z : t2_Dom) : t2_Dom :=
  if z.1 < (t2_xSeq η N).1 then z
  else if z.1 = (t2_xSeq η N).1 then
    (if z.2 < (t2_xSeq η N).2 then z else (z.1, z.2 + 1))
  else (z.1, z.2 + 1)

/-- Strict ceiling `t2_ladderSup η = (η.1 + 1, 0) < δ = ω²` above the entire ladder of `η`. -/
def t2_ladderSup (η : t2_Dom) : t2_Dom := (η.1 + 1, 0)

theorem t2_xSeq_zero_eq_one (η : t2_Dom) : t2_xSeq η 0 = t2_xSeq η 1 := rfl

theorem t2_xSeq_gt_floor (η : t2_Dom) (N : Nat) : t2_lexLt η (t2_xSeq η N) :=
  match N with
  | 0 => Or.inr ⟨rfl, Nat.lt_succ_self η.2⟩
  | N' + 1 => Or.inr ⟨rfl, t2_nat_lt_add_of_pos η.2 (Nat.zero_lt_succ N')⟩

theorem t2_xSeq_strict_from_one (η : t2_Dom) {N : Nat} (hN : 1 ≤ N) :
    t2_lexLt (t2_xSeq η N) (t2_xSeq η (N + 1)) :=
  match N with
  | 0 => False.elim (Nat.not_lt_zero 0 hN)
  | N' + 1 => Or.inr ⟨rfl, Nat.lt_succ_self (η.2 + (N' + 1))⟩

theorem t2_xSeq_lt_of_lt (η : t2_Dom) {K N : Nat} (h1 : 1 ≤ K) (h2 : K < N) :
    t2_lexLt (t2_xSeq η K) (t2_xSeq η N) :=
  match K, N with
  | 0, _ => False.elim (Nat.not_lt_zero 0 h1)
  | _ + 1, 0 => False.elim (Nat.not_lt_zero _ h2)
  | _ + 1, _ + 1 => Or.inr ⟨rfl, t2_nat_add_lt_add_left η.2 h2⟩

theorem t2_mapFam_fixes_below (η : t2_Dom) (N : Nat) {z : t2_Dom} (hz : t2_lexLt z (t2_xSeq η N)) :
    t2_mapFam η N z = z :=
  match hz with
  | Or.inl hlt1 => if_pos hlt1
  | Or.inr ⟨heq1, hlt2⟩ =>
      have hnl : ¬ (z.1 < (t2_xSeq η N).1) :=
        fun h => Nat.lt_irrefl (t2_xSeq η N).1 (Eq.subst (motive := fun m => m < (t2_xSeq η N).1) heq1 h)
      Eq.trans (if_neg hnl)
        (Eq.trans (if_pos heq1) (if_pos hlt2))

theorem t2_mapFam_fixes_floor_le (η : t2_Dom) (N : Nat) {z : t2_Dom} (hz : t2_lexLe z η) :
    t2_mapFam η N z = z :=
  match hz with
  | Or.inl heq =>
      Eq.subst (motive := fun w => t2_mapFam η N w = w) (Eq.symm heq)
        (t2_mapFam_fixes_below η N (t2_xSeq_gt_floor η N))
  | Or.inr hlt =>
      t2_mapFam_fixes_below η N (t2_lexLt_trans hlt (t2_xSeq_gt_floor η N))

theorem t2_mapFam_moves_x (η : t2_Dom) (N : Nat) :
    t2_lexLt (t2_xSeq η N) (t2_mapFam η N (t2_xSeq η N)) :=
  have heq : t2_mapFam η N (t2_xSeq η N) = ((t2_xSeq η N).1, (t2_xSeq η N).2 + 1) :=
    Eq.trans (if_neg (Nat.lt_irrefl (t2_xSeq η N).1))
      (Eq.trans (if_pos rfl) (if_neg (Nat.lt_irrefl (t2_xSeq η N).2)))
  Eq.subst (motive := fun w => t2_lexLt (t2_xSeq η N) w) (Eq.symm heq)
    (Or.inr ⟨rfl, Nat.lt_succ_self (t2_xSeq η N).2⟩)

/-- Minimal-witness pool `W_M(η)`: maps that move `x_M(η)` and fix all `x_K(η)` for `1 ≤ K < M`. -/
def t2_InPool (η : t2_Dom) (M : Nat) (t : t2_Dom → t2_Dom) : Prop :=
  t (t2_xSeq η M) ≠ t2_xSeq η M ∧
  (∀ K : Nat, 1 ≤ K → K < M → t (t2_xSeq η K) = t2_xSeq η K)

theorem t2_mapFam_in_pool (η : t2_Dom) (M : Nat) : t2_InPool η M (t2_mapFam η M) :=
  ⟨fun heq => t2_lexLt_irrefl _ (Eq.subst (motive := fun w => t2_lexLt (t2_xSeq η M) w) heq (t2_mapFam_moves_x η M)),
   fun _ h1 h2 => t2_mapFam_fixes_below η M (t2_xSeq_lt_of_lt η h1 h2)⟩

/-- Pairwise disjoint minimal-witness pools: `W_M(η) ∩ W_K(η) = ∅` for all `1 ≤ M < K`. -/
theorem t2_pools_disjoint (η : t2_Dom) {M K : Nat} (h1 : 1 ≤ M) (h2 : M < K)
    (t : t2_Dom → t2_Dom) : ¬ (t2_InPool η M t ∧ t2_InPool η K t) :=
  fun ⟨hM, hK⟩ => hM.1 (hK.2 M h1 h2)

/-- Every ladder is strictly bounded below `t2_ladderSup η = (η.1 + 1, 0) < δ = ω²`. -/
theorem t2_ladder_bounded_by_sup (η : t2_Dom) (N : Nat) :
    t2_lexLt (t2_xSeq η N) (t2_ladderSup η) :=
  match N with
  | 0 => Or.inl (Nat.lt_succ_self η.1)
  | _ + 1 => Or.inl (Nat.lt_succ_self η.1)

/-- Iterating `t2_ladderSup` any `m : Nat` times yields pairwise disjoint higher ladders below `ω²`. -/
def t2_supIter (η : t2_Dom) (m : Nat) : t2_Dom := (η.1 + m, 0)

theorem t2_xSeq_fst (η : t2_Dom) : ∀ N : Nat, (t2_xSeq η N).1 = η.1
  | 0 => rfl
  | _ + 1 => rfl

theorem t2_iterated_ladders_disjoint (η : t2_Dom) {m1 m2 : Nat} (hm : m1 < m2) (N1 N2 : Nat) :
    t2_lexLt (t2_xSeq (t2_supIter η m1) N1) (t2_xSeq (t2_supIter η m2) N2) :=
  Or.inl
    (Eq.subst (motive := fun k => k < (t2_xSeq (t2_supIter η m2) N2).1)
      (Eq.symm (t2_xSeq_fst (t2_supIter η m1) N1))
      (Eq.subst (motive := fun k => (t2_supIter η m1).1 < k)
        (Eq.symm (t2_xSeq_fst (t2_supIter η m2) N2))
        (t2_nat_add_lt_add_left η.1 hm)))

/-- Master Synthesis Theorem for `LW-426` (72nd Adversarial Audit Report). -/
theorem t2_gen139_roleB_master_synthesis :
    (∀ η : Nat, t2_natX η 0 = t2_natX η 1 ∧
      (∀ N : Nat, 1 ≤ N → t2_natX η N < t2_natX η (N + 1))) ∧
    (∀ x : t2_Dom, Acc t2_lexLt x) ∧
    (∀ η : t2_Dom, ∀ N : Nat, t2_lexLt (t2_xSeq η N) (t2_ladderSup η)) ∧
    (∀ η : t2_Dom, ∀ M K : Nat, 1 ≤ M → M < K →
      ∀ t : t2_Dom → t2_Dom, ¬ (t2_InPool η M t ∧ t2_InPool η K t)) ∧
    (∀ η : t2_Dom, ∀ m1 m2 : Nat, m1 < m2 → ∀ N1 N2 : Nat,
      t2_lexLt (t2_xSeq (t2_supIter η m1) N1) (t2_xSeq (t2_supIter η m2) N2)) :=
  ⟨fun η => ⟨t2_natX_zero_eq_one η, fun _ hN => t2_natX_strict_from_one η hN⟩,
   t2_lexLt_acc,
   t2_ladder_bounded_by_sup,
   fun η _ _ h1 h2 t => t2_pools_disjoint η h1 h2 t,
   fun η _ _ hm N1 N2 => t2_iterated_ladders_disjoint η hm N1 N2⟩

-- ============================================================================
-- SECTION 3 (Role C / LW-427 — Constructive Escalation & Pigeonhole Kernel):
-- All-Pass Ladder Jump & Zero-Axiom Finite-List Pigeonhole Refutation
-- ============================================================================

/-
  Wave 47 Gen-139 — Role C (`LW-427`, `v2.34.0-gen139`)
  Campaign 4 Phase 3 Round 5 on Top-Ceiling C (`ZF + rBC(δ) (+ UA_wf / DC_ω)`).

  Zero-Wrapper Constructive `FinLocalRow` `+1`-Shift Escalation,
  Pairwise Witness-Pool Disjointness, All-Pass Ladder Jump,
  & Zero-Axiom Constructive Finite-List Pigeonhole Exclusion Kernel (`⊢ False`).

  Strictly standalone, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part 0: Pure Constructive `Nat` Order, Boolean & List Helpers (Zero Axioms) -/

private theorem t3_nat_exists_add_of_le :
    ∀ {r s : Nat}, Nat.le r s → ∃ d : Nat, s = Nat.add r d
  | _, _, Nat.le.refl => ⟨0, rfl⟩
  | _, _, Nat.le.step h =>
    let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
    ⟨Nat.succ d, congrArg Nat.succ hd⟩

private theorem t3_nat_le_add_right (a : Nat) :
    ∀ d : Nat, Nat.le a (Nat.add a d)
  | 0 => Nat.le.refl
  | Nat.succ d => Nat.le.step (t3_nat_le_add_right a d)

private theorem t3_nat_le_trans {a b c : Nat} (h1 : Nat.le a b) (h2 : Nat.le b c) :
    Nat.le a c :=
  let ⟨d1, hd1⟩ := t3_nat_exists_add_of_le h1
  let ⟨d2, hd2⟩ := t3_nat_exists_add_of_le h2
  have h_eq : c = Nat.add a (Nat.add d1 d2) :=
    hd2.trans ((congrArg (fun x => Nat.add x d2) hd1).trans (Nat.add_assoc a d1 d2))
  Eq.rec (motive := fun x _ => Nat.le a x) (t3_nat_le_add_right a (Nat.add d1 d2)) h_eq.symm

private theorem t3_nat_lt_of_succ_le_succ {a b : Nat} (h : Nat.le (Nat.succ a) (Nat.succ b)) :
    Nat.le a b :=
  let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
  have h_eq : b = Nat.add a d := Nat.succ.inj (hd.trans (Nat.succ_add a d))
  Eq.rec (motive := fun x _ => Nat.le a x) (t3_nat_le_add_right a d) h_eq.symm

private theorem t3_nat_succ_le_succ {a b : Nat} (h : Nat.le a b) :
    Nat.le (Nat.succ a) (Nat.succ b) :=
  let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
  have h_eq : Nat.succ b = Nat.add (Nat.succ a) d :=
    (congrArg Nat.succ hd).trans (Nat.succ_add a d).symm
  Eq.rec (motive := fun x _ => Nat.le (Nat.succ a) x) (t3_nat_le_add_right (Nat.succ a) d) h_eq.symm

private theorem t3_nat_lt_or_eq_of_lt_succ {j n : Nat} (h : Nat.lt j (Nat.succ n)) :
    Nat.lt j n ∨ j = n := by
  let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
  have h_eq : n = Nat.add j d := Nat.succ.inj (hd.trans (Nat.succ_add j d))
  match d with
  | 0 => exact Or.inr h_eq.symm
  | Nat.succ d' =>
    have h_eq' : n = Nat.add (Nat.succ j) d' :=
      h_eq.trans (Nat.succ_add j d').symm
    exact Or.inl (Eq.rec (motive := fun m _ => Nat.le (Nat.succ j) m)
      (t3_nat_le_add_right (Nat.succ j) d') h_eq'.symm)

private theorem t3_nat_ne_of_lt {a b : Nat} (h : Nat.lt a b) : a ≠ b := by
  intro heq
  let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
  have h_eq : a = Nat.add (Nat.succ a) d := heq.symm ▸ hd
  have h_eq' : a = Nat.add a (Nat.succ d) := h_eq.trans (Nat.succ_add a d)
  have h_zero : 0 = Nat.succ d :=
    let rec cancel : ∀ k : Nat, k = Nat.add k (Nat.succ d) → 0 = Nat.succ d
      | 0, hk => hk.trans (Nat.zero_add (Nat.succ d))
      | Nat.succ k, hk => cancel k (Nat.succ.inj (hk.trans (Nat.succ_add k (Nat.succ d))))
    cancel a h_eq'
  exact Nat.noConfusion h_zero

private theorem t3_nat_lt_irrefl {a : Nat} (h : Nat.lt a a) : False :=
  t3_nat_ne_of_lt h rfl

private theorem t3_nat_lt_trans {a b c : Nat} (h1 : Nat.lt a b) (h2 : Nat.lt b c) :
    Nat.lt a c :=
  t3_nat_le_trans h1 (t3_nat_le_trans (Nat.le.step Nat.le.refl) h2)

private def t3_natLtBool : Nat → Nat → Bool
  | _, 0 => false
  | 0, Nat.succ _ => true
  | Nat.succ a, Nat.succ b => t3_natLtBool a b

private theorem t3_lt_of_natLtBool_true :
    ∀ {a b : Nat}, t3_natLtBool a b = true → Nat.lt a b
  | 0, 0, h => nomatch h
  | Nat.succ _, 0, h => nomatch h
  | 0, Nat.succ b, _ => t3_nat_succ_le_succ (Nat.zero_le b)
  | Nat.succ _, Nat.succ _, h => t3_nat_succ_le_succ (t3_lt_of_natLtBool_true h)

private theorem t3_le_of_natLtBool_false :
    ∀ {a b : Nat}, t3_natLtBool a b = false → Nat.le b a
  | a, 0, _ => Nat.zero_le a
  | 0, Nat.succ _, h => nomatch h
  | Nat.succ _, Nat.succ _, h => t3_nat_succ_le_succ (t3_le_of_natLtBool_false h)

/-- Pure structural list membership predicate (`Prop`). -/
def t3_mem {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ t3_mem x ys

/-- Pure structural list length. -/
def t3_len {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => Nat.succ (t3_len xs)

/-! ### Part I: Constructive `+1`-Shift `FinLocalRow` Escalation & Witness-Pool Disjointness -/

/-- Minimal witness predicate for row `n`. -/
def t3_MinWitness {α Map : Type}
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (act : Map → α → α)
    (xSeq : Nat → α)
    (n : Nat) (t : Map) : Prop :=
  FinGood t ∧ PassFin n t ∧ act t (xSeq n) ≠ xSeq n

/--
  **Lemma 1a (`t3_passFin_antitone`)**:
  Antitonicity of `PassFin` along `Nat.le`.
-/
theorem t3_passFin_antitone {Map : Type}
    (PassFin : Nat → Map → Prop)
    (h_step : ∀ (n : Nat) (t : Map), PassFin (Nat.succ n) t → PassFin n t)
    {m n : Nat} (h_le : Nat.le m n) {t : Map} (hp : PassFin n t) :
    PassFin m t := by
  let ⟨d, hd⟩ := t3_nat_exists_add_of_le h_le
  have h_add : ∀ k : Nat, PassFin (Nat.add m k) t → PassFin m t := by
    intro k
    induction k with
    | zero => exact fun h => h
    | succ k ih => exact fun h => ih (h_step (Nat.add m k) t h)
  exact h_add d (Eq.rec (motive := fun x _ => PassFin x t) hp hd)

/--
  **Theorem 1b (`t3_fin_row_monotone_le`)**:
  Monotonicity `Nat.le m n → le (xSeq m) (xSeq n)`.
-/
theorem t3_fin_row_monotone_le {α Map : Type}
    (lt le : α → α → Prop)
    (act : Map → α → α)
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (η δ : α)
    (xSeq : Nat → α)
    (h_pass_step : ∀ (n : Nat) (t : Map), PassFin (Nat.succ n) t → PassFin n t)
    (h_attain : ∀ n : Nat, ∃ t : Map, FinGood t ∧ PassFin n t ∧
      lt η (xSeq n) ∧ lt (xSeq n) δ ∧ act t (xSeq n) ≠ xSeq n)
    (h_min : ∀ (n : Nat) (t : Map) (x : α), FinGood t → PassFin n t →
      lt η x → act t x ≠ x → le (xSeq n) x)
    {m n : Nat} (h_le : Nat.le m n) :
    le (xSeq m) (xSeq n) := by
  let ⟨t, hgood, hpass_n, hη_lt, _, hne⟩ := h_attain n
  have hpass_m : PassFin m t := t3_passFin_antitone PassFin h_pass_step h_le hpass_n
  exact h_min m t (xSeq n) hgood hpass_m hη_lt hne

/--
  **Theorem 1c (`t3_fin_row_strict_escalation`)**:
  For all `m k : Nat` with `Nat.le 1 m` and `Nat.lt m k`, `lt (xSeq m) (xSeq k)`
  (`x_1 < x_2 < x_3 < ...`).
-/
theorem t3_fin_row_strict_escalation {α Map : Type}
    (lt le : α → α → Prop)
    (lt_of_le_of_ne : ∀ {a b : α}, le a b → a ≠ b → lt a b)
    (act : Map → α → α)
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (η δ : α)
    (xSeq : Nat → α)
    (h_pass_step : ∀ (n : Nat) (t : Map), PassFin (Nat.succ n) t → PassFin n t)
    (h_attain : ∀ n : Nat, ∃ t : Map, FinGood t ∧ PassFin n t ∧
      lt η (xSeq n) ∧ lt (xSeq n) δ ∧ act t (xSeq n) ≠ xSeq n)
    (h_min : ∀ (n : Nat) (t : Map) (x : α), FinGood t → PassFin n t →
      lt η x → act t x ≠ x → le (xSeq n) x)
    (h_shift_prot : ∀ (m : Nat) (t : Map), Nat.le 1 m → FinGood t →
      PassFin (Nat.succ m) t → act t (xSeq m) = xSeq m)
    {m k : Nat} (hm1 : Nat.le 1 m) (hmk : Nat.lt m k) :
    lt (xSeq m) (xSeq k) := by
  have h_le : le (xSeq m) (xSeq k) :=
    t3_fin_row_monotone_le lt le act FinGood PassFin η δ xSeq h_pass_step h_attain h_min
      (t3_nat_le_trans (Nat.le.step Nat.le.refl) hmk)
  have h_ne : xSeq m ≠ xSeq k := by
    intro heq
    let ⟨t, hgood, hpass_k, _, _, ht_ne_k⟩ := h_attain k
    have hpass_succ : PassFin (Nat.succ m) t :=
      t3_passFin_antitone PassFin h_pass_step hmk hpass_k
    have ht_fix_m : act t (xSeq m) = xSeq m := h_shift_prot m t hm1 hgood hpass_succ
    exact ht_ne_k (Eq.rec (motive := fun z _ => act t z = z) ht_fix_m heq)
  exact lt_of_le_of_ne h_le h_ne

/--
  **Theorem 1d (`t3_fin_row_witness_pools_disjoint`)**:
  For all `m k : Nat` with `Nat.le 1 m` and `Nat.lt m k`, no map `t` can be a
  minimal witness for both row `m` and row `k`.
-/
theorem t3_fin_row_witness_pools_disjoint {α Map : Type}
    (act : Map → α → α)
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (xSeq : Nat → α)
    (h_pass_step : ∀ (n : Nat) (t : Map), PassFin (Nat.succ n) t → PassFin n t)
    (h_shift_prot : ∀ (m : Nat) (t : Map), Nat.le 1 m → FinGood t →
      PassFin (Nat.succ m) t → act t (xSeq m) = xSeq m)
    {m k : Nat} (hm1 : Nat.le 1 m) (hmk : Nat.lt m k) (t : Map) :
    ¬ (t3_MinWitness FinGood PassFin act xSeq m t ∧
       t3_MinWitness FinGood PassFin act xSeq k t) := by
  intro ⟨⟨hgood, _, hne_m⟩, ⟨_, hpass_k, _⟩⟩
  have hpass_succ : PassFin (Nat.succ m) t :=
    t3_passFin_antitone PassFin h_pass_step hmk hpass_k
  exact hne_m (h_shift_prot m t hm1 hgood hpass_succ)

/--
  **Theorem 1e (`t3_all_pass_jumps_above_entire_ladder`)**:
  Any `t_inf : Map` passing ALL finite levels `∀ n, PassFin n t_inf` and moving
  `x_inf > η` fixes every `xSeq m` (`m ≥ 1`) and satisfies `lt (xSeq m) x_inf`.
-/
theorem t3_all_pass_jumps_above_entire_ladder {α Map : Type}
    (lt le : α → α → Prop)
    (lt_of_le_of_ne : ∀ {a b : α}, le a b → a ≠ b → lt a b)
    (act : Map → α → α)
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (η : α)
    (xSeq : Nat → α)
    (h_min : ∀ (n : Nat) (t : Map) (x : α), FinGood t → PassFin n t →
      lt η x → act t x ≠ x → le (xSeq n) x)
    (h_shift_prot : ∀ (m : Nat) (t : Map), Nat.le 1 m → FinGood t →
      PassFin (Nat.succ m) t → act t (xSeq m) = xSeq m)
    (t_inf : Map) (x_inf : α)
    (h_good : FinGood t_inf)
    (h_all_pass : ∀ n : Nat, PassFin n t_inf)
    (h_η_lt : lt η x_inf)
    (h_moved : act t_inf x_inf ≠ x_inf) :
    ∀ m : Nat, Nat.le 1 m → act t_inf (xSeq m) = xSeq m ∧ lt (xSeq m) x_inf := by
  intro m hm1
  have h_fix : act t_inf (xSeq m) = xSeq m :=
    h_shift_prot m t_inf hm1 h_good (h_all_pass (Nat.succ m))
  have h_le : le (xSeq m) x_inf :=
    h_min m t_inf x_inf h_good (h_all_pass m) h_η_lt h_moved
  have h_ne : xSeq m ≠ x_inf := fun heq =>
    h_moved (Eq.rec (motive := fun z _ => act t_inf z = z) h_fix heq)
  exact ⟨h_fix, lt_of_le_of_ne h_le h_ne⟩

/-! ### Part II: Zero-Axiom Constructive Finite-List Pigeonhole Refutation Kernel -/

private theorem t3_find_hit {α : Type}
    (eq_or_ne : ∀ a b : α, a = b ∨ a ≠ b)
    (g : Nat → α) (a : α) :
    ∀ m : Nat, (∃ i : Nat, Nat.lt i m ∧ g i = a) ∨ (∀ i : Nat, Nat.lt i m → g i ≠ a)
  | 0 => Or.inr (fun i hi =>
      let ⟨d, hd⟩ := t3_nat_exists_add_of_le hi
      Nat.noConfusion (hd.trans (Nat.succ_add i d)))
  | Nat.succ m =>
    match t3_find_hit eq_or_ne g a m with
    | Or.inl ⟨i, hi, heq⟩ => Or.inl ⟨i, Nat.le.step hi, heq⟩
    | Or.inr hnone =>
      match eq_or_ne (g m) a with
      | Or.inl heq => Or.inl ⟨m, Nat.le.refl, heq⟩
      | Or.inr hne => Or.inr (fun i hi =>
          match t3_nat_lt_or_eq_of_lt_succ hi with
          | Or.inl hlt => hnone i hlt
          | Or.inr heq => Eq.rec (motive := fun x _ => g x ≠ a) hne heq.symm)

/--
  **Theorem 2a (`t3_no_inj_into_shorter_list`)**:
  Pure constructive zero-axiom finite-list pigeonhole theorem: no map `g : Nat → α`
  injective on `[0, m)` can send all `i < m` into a list `L` with `t3_len L < m`.
-/
theorem t3_no_inj_into_shorter_list {α : Type}
    (eq_or_ne : ∀ a b : α, a = b ∨ a ≠ b) :
    ∀ (L : List α) (m : Nat) (g : Nat → α),
      Nat.lt (t3_len L) m →
      (∀ i j : Nat, Nat.lt i m → Nat.lt j m → g i = g j → i = j) →
      ¬ (∀ i : Nat, Nat.lt i m → t3_mem (g i) L)
  | [], m, g, hlen, _, hmem =>
    hmem 0 hlen
  | a :: rest, 0, _, hlen, _, _ =>
    let ⟨d, hd⟩ := t3_nat_exists_add_of_le hlen
    Nat.noConfusion (hd.trans (Nat.succ_add (Nat.succ (t3_len rest)) d))
  | a :: rest, Nat.succ m', g, hlen, hinj, hmem => by
    have hlen' : Nat.lt (t3_len rest) m' := t3_nat_lt_of_succ_le_succ hlen
    match t3_find_hit eq_or_ne g a (Nat.succ m') with
    | Or.inr hnone =>
      have hmem' : ∀ i : Nat, Nat.lt i m' → t3_mem (g i) rest := fun i hi =>
        match hmem i (Nat.le.step hi) with
        | Or.inl heq => False.elim (hnone i (Nat.le.step hi) heq)
        | Or.inr hr => hr
      have hinj' : ∀ i j : Nat, Nat.lt i m' → Nat.lt j m' → g i = g j → i = j :=
        fun i j hi hj heq => hinj i j (Nat.le.step hi) (Nat.le.step hj) heq
      exact t3_no_inj_into_shorter_list eq_or_ne rest m' g hlen' hinj' hmem'
    | Or.inl ⟨i0, hi0_lt, hi0_eq⟩ =>
      let g' : Nat → α := fun j =>
        match t3_natLtBool j i0 with
        | true  => g j
        | false => g (Nat.succ j)
      have hmem' : ∀ j : Nat, Nat.lt j m' → t3_mem (g' j) rest := fun j hj => by
        cases hcmp : t3_natLtBool j i0 with
        | true =>
          have hj_lt_i0 : Nat.lt j i0 := t3_lt_of_natLtBool_true hcmp
          have hj_lt_m : Nat.lt j (Nat.succ m') := Nat.le.step hj
          have hne_a : g j ≠ a := fun heq =>
            t3_nat_ne_of_lt hj_lt_i0 (hinj j i0 hj_lt_m hi0_lt (heq.trans hi0_eq.symm))
          have hmem_j : t3_mem (g j) (a :: rest) := hmem j hj_lt_m
          exact match hmem_j with
            | Or.inl heq => False.elim (hne_a heq)
            | Or.inr hr => by dsimp only [g']; rw [hcmp]; exact hr
        | false =>
          have hi0_le_j : Nat.le i0 j := t3_le_of_natLtBool_false hcmp
          have hi0_lt_sj : Nat.lt i0 (Nat.succ j) := t3_nat_succ_le_succ hi0_le_j
          have hsj_lt_m : Nat.lt (Nat.succ j) (Nat.succ m') := t3_nat_succ_le_succ hj
          have hne_a : g (Nat.succ j) ≠ a := fun heq =>
            t3_nat_ne_of_lt hi0_lt_sj (hinj i0 (Nat.succ j) hi0_lt hsj_lt_m (hi0_eq.trans heq.symm))
          have hmem_sj : t3_mem (g (Nat.succ j)) (a :: rest) := hmem (Nat.succ j) hsj_lt_m
          exact match hmem_sj with
            | Or.inl heq => False.elim (hne_a heq)
            | Or.inr hr => by dsimp only [g']; rw [hcmp]; exact hr
      have hinj' : ∀ j1 j2 : Nat, Nat.lt j1 m' → Nat.lt j2 m' → g' j1 = g' j2 → j1 = j2 :=
        fun j1 j2 hj1 hj2 heq => by
          cases h1 : t3_natLtBool j1 i0 <;> cases h2 : t3_natLtBool j2 i0
          · have heq' : g (Nat.succ j1) = g (Nat.succ j2) := by
              dsimp only [g'] at heq
              rw [h1, h2] at heq
              exact heq
            exact Nat.succ.inj (hinj (Nat.succ j1) (Nat.succ j2)
              (t3_nat_succ_le_succ hj1) (t3_nat_succ_le_succ hj2) heq')
          · have hj1_ge : Nat.le i0 j1 := t3_le_of_natLtBool_false h1
            have hj2_lt : Nat.lt j2 i0 := t3_lt_of_natLtBool_true h2
            have heq' : g (Nat.succ j1) = g j2 := by
              dsimp only [g'] at heq
              rw [h1, h2] at heq
              exact heq
            have hidx : Nat.succ j1 = j2 :=
              hinj (Nat.succ j1) j2 (t3_nat_succ_le_succ hj1) (Nat.le.step hj2) heq'
            have hbad : Nat.lt j2 j2 :=
              t3_nat_lt_trans hj2_lt (Eq.rec (motive := fun x _ => Nat.lt i0 x)
                (t3_nat_succ_le_succ hj1_ge) hidx)
            exact False.elim (t3_nat_lt_irrefl hbad)
          · have hj1_lt : Nat.lt j1 i0 := t3_lt_of_natLtBool_true h1
            have hj2_ge : Nat.le i0 j2 := t3_le_of_natLtBool_false h2
            have heq' : g j1 = g (Nat.succ j2) := by
              dsimp only [g'] at heq
              rw [h1, h2] at heq
              exact heq
            have hidx : j1 = Nat.succ j2 :=
              hinj j1 (Nat.succ j2) (Nat.le.step hj1) (t3_nat_succ_le_succ hj2) heq'
            have hbad : Nat.lt j1 j1 :=
              t3_nat_lt_trans hj1_lt (Eq.rec (motive := fun x _ => Nat.lt i0 x)
                (t3_nat_succ_le_succ hj2_ge) hidx.symm)
            exact False.elim (t3_nat_lt_irrefl hbad)
          · have heq' : g j1 = g j2 := by
              dsimp only [g'] at heq
              rw [h1, h2] at heq
              exact heq
            exact hinj j1 j2 (Nat.le.step hj1) (Nat.le.step hj2) heq'
      exact t3_no_inj_into_shorter_list eq_or_ne rest m' g' hlen' hinj' hmem'

/--
  **Theorem 2b (`t3_fin_row_no_finite_cover_refutation`)**:
  No finite list `L : List α` can cover `{xSeq (Nat.succ i) : i ∈ Nat}`.
-/
theorem t3_fin_row_no_finite_cover_refutation {α Map : Type}
    (lt le : α → α → Prop)
    (lt_irrefl : ∀ {a : α}, lt a a → False)
    (lt_trich : ∀ a b : α, lt a b ∨ a = b ∨ lt b a)
    (lt_of_le_of_ne : ∀ {a b : α}, le a b → a ≠ b → lt a b)
    (act : Map → α → α)
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (η δ : α)
    (xSeq : Nat → α)
    (h_pass_step : ∀ (n : Nat) (t : Map), PassFin (Nat.succ n) t → PassFin n t)
    (h_attain : ∀ n : Nat, ∃ t : Map, FinGood t ∧ PassFin n t ∧
      lt η (xSeq n) ∧ lt (xSeq n) δ ∧ act t (xSeq n) ≠ xSeq n)
    (h_min : ∀ (n : Nat) (t : Map) (x : α), FinGood t → PassFin n t →
      lt η x → act t x ≠ x → le (xSeq n) x)
    (h_shift_prot : ∀ (m : Nat) (t : Map), Nat.le 1 m → FinGood t →
      PassFin (Nat.succ m) t → act t (xSeq m) = xSeq m)
    (L : List α) :
    ¬ (∀ i : Nat, t3_mem (xSeq (Nat.succ i)) L) := by
  intro hcov
  have eq_or_ne : ∀ a b : α, a = b ∨ a ≠ b := fun a b =>
    match lt_trich a b with
    | Or.inl hlt => Or.inr (fun heq => lt_irrefl (Eq.rec (motive := fun z _ => lt a z) hlt heq.symm))
    | Or.inr (Or.inl heq) => Or.inl heq
    | Or.inr (Or.inr hgt) => Or.inr (fun heq => lt_irrefl (Eq.rec (motive := fun z _ => lt z a) hgt heq.symm))
  let g : Nat → α := fun i => xSeq (Nat.succ i)
  have h_esc : ∀ m k : Nat, Nat.le 1 m → Nat.lt m k → lt (xSeq m) (xSeq k) :=
    fun _ _ hm1 hmk =>
      t3_fin_row_strict_escalation lt le lt_of_le_of_ne act FinGood PassFin η δ xSeq
        h_pass_step h_attain h_min h_shift_prot hm1 hmk
  have hinj : ∀ i j : Nat,
      Nat.lt i (Nat.succ (t3_len L)) →
      Nat.lt j (Nat.succ (t3_len L)) →
      g i = g j → i = j := fun i j _ _ heq => by
    match t3_nat_lt_or_eq_of_lt_succ (Nat.le.refl : Nat.lt i (Nat.succ i)) with
    | Or.inr _ =>
      let rec cmp : ∀ a b : Nat, Nat.lt a b ∨ a = b ∨ Nat.lt b a
        | 0, 0 => Or.inr (Or.inl rfl)
        | 0, Nat.succ b => Or.inl (t3_nat_succ_le_succ (Nat.zero_le b))
        | Nat.succ a, 0 => Or.inr (Or.inr (t3_nat_succ_le_succ (Nat.zero_le a)))
        | Nat.succ a, Nat.succ b =>
          match cmp a b with
          | Or.inl h => Or.inl (t3_nat_succ_le_succ h)
          | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
          | Or.inr (Or.inr h) => Or.inr (Or.inr (t3_nat_succ_le_succ h))
      match cmp i j with
      | Or.inl hlt =>
        have h_lt_x : lt (xSeq (Nat.succ i)) (xSeq (Nat.succ j)) :=
          h_esc (Nat.succ i) (Nat.succ j) (t3_nat_succ_le_succ (Nat.zero_le i)) (t3_nat_succ_le_succ hlt)
        exact False.elim (lt_irrefl (Eq.rec (motive := fun z _ => lt (g i) z) h_lt_x heq.symm))
      | Or.inr (Or.inl h) => exact h
      | Or.inr (Or.inr hgt) =>
        have h_lt_x : lt (xSeq (Nat.succ j)) (xSeq (Nat.succ i)) :=
          h_esc (Nat.succ j) (Nat.succ i) (t3_nat_succ_le_succ (Nat.zero_le j)) (t3_nat_succ_le_succ hgt)
        exact False.elim (lt_irrefl (Eq.rec (motive := fun z _ => lt (g j) z) h_lt_x heq))
    | Or.inl h => exact False.elim (t3_nat_lt_irrefl h)
  exact t3_no_inj_into_shorter_list eq_or_ne L (Nat.succ (t3_len L)) g Nat.le.refl hinj
    (fun i _ => hcov i)

/-! ### Part III: Master Synthesis Kernel (`LW-427`) -/

/--
  **Theorem 3 (`t3_lw427_gen139_master_kernel`)**:
  Unified zero-axiom synthesis packaging:
  (i) strict escalation `x_1 < x_2 < ...`,
  (ii) pairwise witness-pool disjointness,
  (iii) all-pass jump strictly above the entire ladder,
  (iv) finite-list cover refutation (`⊢ False`).
-/
theorem t3_lw427_gen139_master_kernel {α Map : Type}
    (lt le : α → α → Prop)
    (lt_irrefl : ∀ {a : α}, lt a a → False)
    (lt_trich : ∀ a b : α, lt a b ∨ a = b ∨ lt b a)
    (lt_of_le_of_ne : ∀ {a b : α}, le a b → a ≠ b → lt a b)
    (act : Map → α → α)
    (FinGood : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (η δ : α)
    (xSeq : Nat → α)
    (h_pass_step : ∀ (n : Nat) (t : Map), PassFin (Nat.succ n) t → PassFin n t)
    (h_attain : ∀ n : Nat, ∃ t : Map, FinGood t ∧ PassFin n t ∧
      lt η (xSeq n) ∧ lt (xSeq n) δ ∧ act t (xSeq n) ≠ xSeq n)
    (h_min : ∀ (n : Nat) (t : Map) (x : α), FinGood t → PassFin n t →
      lt η x → act t x ≠ x → le (xSeq n) x)
    (h_shift_prot : ∀ (m : Nat) (t : Map), Nat.le 1 m → FinGood t →
      PassFin (Nat.succ m) t → act t (xSeq m) = xSeq m) :
    (∀ m k : Nat, Nat.le 1 m → Nat.lt m k → lt (xSeq m) (xSeq k)) ∧
    (∀ m k : Nat, Nat.le 1 m → Nat.lt m k → ∀ t : Map,
      ¬ (t3_MinWitness FinGood PassFin act xSeq m t ∧
         t3_MinWitness FinGood PassFin act xSeq k t)) ∧
    (∀ (t_inf : Map) (x_inf : α),
      FinGood t_inf → (∀ n : Nat, PassFin n t_inf) → lt η x_inf → act t_inf x_inf ≠ x_inf →
      ∀ m : Nat, Nat.le 1 m → act t_inf (xSeq m) = xSeq m ∧ lt (xSeq m) x_inf) ∧
    (∀ L : List α, ¬ (∀ i : Nat, t3_mem (xSeq (Nat.succ i)) L)) :=
  ⟨fun _ _ hm1 hmk =>
    t3_fin_row_strict_escalation lt le lt_of_le_of_ne act FinGood PassFin η δ xSeq
      h_pass_step h_attain h_min h_shift_prot hm1 hmk,
   fun _ _ hm1 hmk t =>
    t3_fin_row_witness_pools_disjoint act FinGood PassFin xSeq h_pass_step h_shift_prot hm1 hmk t,
   fun t_inf x_inf hg hall hη hmv =>
    t3_all_pass_jumps_above_entire_ladder lt le lt_of_le_of_ne act FinGood PassFin η xSeq
      h_min h_shift_prot t_inf x_inf hg hall hη hmv,
   fun L =>
    t3_fin_row_no_finite_cover_refutation lt le lt_irrefl lt_trich lt_of_le_of_ne
      act FinGood PassFin η δ xSeq h_pass_step h_attain h_min h_shift_prot L⟩

end Wave47Gen139
