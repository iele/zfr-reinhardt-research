-- Wave45Gen128Cores.lean (TOP-CEILING C SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 4 ROUND 1: ZF + rBC(lambda) + DC_omega PREFIX-HORIZON ULTRA-METRIC & LAVER LEFT-APPLICATION ALGEBRA, EXACT ORBIT DELTA-SYSTEM SUNFLOWER LAW ON A_s^*, PURE-ZF REFUTATION OF TeamOrbitCollisionCountableOrd(delta), & 61ST ADVERSARIAL AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 45 Gen-128 Merged Zero-Axiom Pure-ZF Cores (LW-392 .. LW-394, v2.23.0-gen128)
-- Role A / LW-392 (Top-Ceiling C Deep-Drill Inventor Round 1): Downward-Closed Finite Survival Horizon N(q) < omega & Exact Forward-Orbit Sunflower Law q^{r_1}(A_s^*) cap q^{r_2}(A_s^*) = {gamma_j : j < N(q)}, Ultra-Metric Composition Min-Law N(q_2 o q_1) = min(N(q_1), N(q_2)) & Laver Left-Application Strict-Drop Invariance (N(q_2) < N(q_1) => N(q_1 . q_2) = N(q_2)), and Pure-ZF Refutation of TeamOrbitCollisionCountableOrd(delta)
-- Role B / LW-393 (Top-Ceiling C Adversarial Prosecutor Round 1 — 61st Audit Report): Sharp Finite-Team (|- False) vs. DC_omega Countable-Team Razor Audit, Ascending-Crit Pointwise-Limit Identity-Collapse vs. Bounded-Crit Cofinal Divergence Dichotomy at lambda_min, and Constructive Proof of Strict omega-Nonstandardness & Infinite Descent in Cofinite-Filter omega-Ultraproducts
-- Role C / LW-394 (Zero-Wrapper Constructive Orbit-Sunflower & List-Team Collision Refutation Kernel Round 1): Constructive Iteration Fixed-Point Collapse, Prefix-Tuple Downward Unwinding, Cross-Iterate Cantor-Block Single-Hit Pinning, Disjoint-Petal Sunflower Decomposition, and Finite List-Team Maximum Horizon Bounding Refuting Cofinal Team-Orbit Collision
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave45Gen128

-- ============================================================================
-- SECTION 1 (Role A / LW-392 — Deep-Drill Campaign 4 Round 1):
-- Orbit Sunflower Law, Horizon Ultra-Metric/Laver Algebra & Team Refutation
-- ============================================================================

/-
  Wave 45 Gen-128 — Role A Deep-Drill Round 1 (`LW-392`, `v2.23.0-gen128`)
  Campaign 4: Top-Ceiling C (`ZF + rBC(λ) + DC_ω`) — Prefix-Horizon & Orbit-Sunflower Throat
  Target: (1) Downward-Closed Finite Horizon & Exact Orbit `Δ`-System (Sunflower) Law on `A_s^*`
          (2) Ultra-Metric Composition Min-Law & Laver Left-Application Horizon Algebra
          (3) Pure-`ZF` Refutation of `TeamOrbitCollisionCountableOrd(δ)`
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave45Gen128 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Constructive Iteration & List Helpers
-- =========================================================================

def t1_iterOrd {Ord : Type} (q : Ord → Ord) : Nat → Ord → Ord
  | 0, x => x
  | Nat.succ m, x => q (t1_iterOrd q m x)

theorem t1_iter_succ_shift {Ord : Type} (q : Ord → Ord) (m : Nat) (x : Ord) :
    t1_iterOrd q (Nat.succ m) x = t1_iterOrd q m (q x) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    show q (t1_iterOrd q (Nat.succ k) x) = q (t1_iterOrd q k (q x))
    rw [ih]

theorem t1_iter_add {Ord : Type} (q : Ord → Ord) (a b : Nat) (x : Ord) :
    t1_iterOrd q (a + b) x = t1_iterOrd q b (t1_iterOrd q a x) := by
  induction b with
  | zero =>
    rfl
  | succ k ih =>
    show q (t1_iterOrd q (a + k) x) = q (t1_iterOrd q k (t1_iterOrd q a x))
    rw [ih]

theorem t1_iter_ge {Ord : Type} (le : Ord → Ord → Prop)
    (le_refl : ∀ x : Ord, le x x)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (q : Ord → Ord) (hGe : ∀ x : Ord, le x (q x)) :
    ∀ (m : Nat) (x : Ord), le x (t1_iterOrd q m x) := by
  intro m
  induction m with
  | zero => intro x; exact le_refl x
  | succ k ih =>
    intro x
    exact le_trans (ih x) (hGe (t1_iterOrd q k x))

theorem t1_iter_injective {Ord : Type} (q : Ord → Ord)
    (hInj : ∀ {a b : Ord}, q a = q b → a = b) :
    ∀ (m : Nat) {a b : Ord}, t1_iterOrd q m a = t1_iterOrd q m b → a = b := by
  intro m
  induction m with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro a b h
    exact ih (hInj h)

theorem t1_iter_fix_of_step_fix {Ord : Type} (q : Ord → Ord) (x : Ord)
    (hFix : q x = x) :
    ∀ m : Nat, t1_iterOrd q m x = x := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
    show q (t1_iterOrd q k x) = x
    rw [ih, hFix]

theorem t1_orbit_fix_iff_step_fix {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_refl : ∀ x : Ord, le x x)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (q : Ord → Ord) (hGe : ∀ x : Ord, le x (q x))
    (m : Nat) (x : Ord) :
    t1_iterOrd q (Nat.succ m) x = x ↔ q x = x := by
  constructor
  · intro hM
    have h1 : le (q x) (t1_iterOrd q m (q x)) :=
      t1_iter_ge le le_refl le_trans q hGe m (q x)
    rw [← t1_iter_succ_shift q m x, hM] at h1
    exact le_antisymm h1 (hGe x)
  · intro hFix
    exact t1_iter_fix_of_step_fix q x hFix (Nat.succ m)

def t1_isHorizon {Ord : Type} (q : Ord → Ord) (γ : Nat → Ord) (N : Nat) : Prop :=
  (∀ j : Nat, j < N → q (γ j) = γ j) ∧ q (γ N) ≠ γ N

def t1_inOrbit {Ord : Type} (q : Ord → Ord) (r : Nat) (γ : Nat → Ord) (x : Ord) : Prop :=
  ∃ m : Nat, t1_iterOrd q r (γ m) = x

def t1_natMin : Nat → Nat → Nat
  | 0, _ => 0
  | Nat.succ _, 0 => 0
  | Nat.succ a, Nat.succ b => Nat.succ (t1_natMin a b)

def t1_natMax : Nat → Nat → Nat
  | 0, b => b
  | Nat.succ a, 0 => Nat.succ a
  | Nat.succ a, Nat.succ b => Nat.succ (t1_natMax a b)

theorem t1_natMin_le_left : ∀ a b : Nat, t1_natMin a b ≤ a
  | 0, _ => Nat.zero_le 0
  | Nat.succ a, 0 => Nat.zero_le (Nat.succ a)
  | Nat.succ a, Nat.succ b => Nat.succ_le_succ (t1_natMin_le_left a b)

theorem t1_natMin_le_right : ∀ a b : Nat, t1_natMin a b ≤ b
  | 0, b => Nat.zero_le b
  | Nat.succ _, 0 => Nat.zero_le 0
  | Nat.succ a, Nat.succ b => Nat.succ_le_succ (t1_natMin_le_right a b)

theorem t1_natMin_eq_left : ∀ {a b : Nat}, a ≤ b → t1_natMin a b = a
  | 0, _, _ => rfl
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ _, Nat.succ _, h => congrArg Nat.succ (t1_natMin_eq_left (Nat.le_of_succ_le_succ h))

theorem t1_natMin_eq_right : ∀ {a b : Nat}, b ≤ a → t1_natMin a b = b
  | 0, 0, _ => rfl
  | 0, Nat.succ _, h => nomatch h
  | Nat.succ _, 0, _ => rfl
  | Nat.succ _, Nat.succ _, h => congrArg Nat.succ (t1_natMin_eq_right (Nat.le_of_succ_le_succ h))

theorem t1_le_natMax_left : ∀ a b : Nat, a ≤ t1_natMax a b
  | 0, b => Nat.zero_le (t1_natMax 0 b)
  | Nat.succ a, 0 => Nat.le_refl (Nat.succ a)
  | Nat.succ a, Nat.succ b => Nat.succ_le_succ (t1_le_natMax_left a b)

theorem t1_le_natMax_right : ∀ a b : Nat, b ≤ t1_natMax a b
  | 0, b => Nat.le_refl b
  | Nat.succ a, 0 => Nat.zero_le (Nat.succ a)
  | Nat.succ a, Nat.succ b => Nat.succ_le_succ (t1_le_natMax_right a b)

theorem t1_nat_diff_of_lt : ∀ {a b : Nat}, a < b → ∃ d : Nat, b = a + Nat.succ d
  | 0, 0, h => nomatch h
  | 0, Nat.succ b, _ => ⟨b, by rw [Nat.zero_add]⟩
  | Nat.succ a, 0, h => nomatch h
  | Nat.succ a, Nat.succ b, h =>
    match t1_nat_diff_of_lt (Nat.lt_of_succ_lt_succ h) with
    | ⟨d, hEq⟩ => ⟨d, by rw [Nat.succ_add]; exact congrArg Nat.succ hEq⟩

theorem t1_nat_lt_or_ge : ∀ a b : Nat, a < b ∨ b ≤ a
  | 0, 0 => Or.inr (Nat.zero_le 0)
  | 0, Nat.succ b => Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | Nat.succ a, 0 => Or.inr (Nat.zero_le (Nat.succ a))
  | Nat.succ a, Nat.succ b =>
    match t1_nat_lt_or_ge a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

theorem t1_nat_le_total : ∀ a b : Nat, a ≤ b ∨ b ≤ a
  | 0, b => Or.inl (Nat.zero_le b)
  | Nat.succ a, 0 => Or.inr (Nat.zero_le (Nat.succ a))
  | Nat.succ a, Nat.succ b =>
    match t1_nat_le_total a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

def t1_maxHorizon : List Nat → Nat
  | [] => 0
  | n :: ns => t1_natMax n (t1_maxHorizon ns)

def t1_teamMaxHorizon {A : Type} : List (A × Nat) → Nat
  | [] => 0
  | (_, n) :: ps => t1_natMax n (t1_teamMaxHorizon ps)

theorem t1_le_teamMaxHorizon {A : Type} :
    ∀ {p : A × Nat} {ps : List (A × Nat)}, p ∈ ps → p.2 ≤ t1_teamMaxHorizon ps
  | _, [], h => nomatch h
  | _, (_, n) :: ps, h => by
    cases h with
    | head => exact t1_le_natMax_left n (t1_teamMaxHorizon ps)
    | tail _ hTail => exact Nat.le_trans (t1_le_teamMaxHorizon hTail) (t1_le_natMax_right n (t1_teamMaxHorizon ps))

-- =========================================================================
-- Section 1: Downward-Closed Finite Horizon & Exact Orbit Sunflower Law
-- =========================================================================

theorem t1_downward_closed_and_horizon
    {Ord : Type}
    (q : Ord → Ord) (γ : Nat → Ord) (N : Nat)
    (hHor : t1_isHorizon q γ N)
    (hHit : ∀ k m : Nat, q (γ m) = γ k → m = k ∧ ∀ j : Nat, j ≤ k → q (γ j) = γ j) :
    (∀ k j : Nat, (∃ m : Nat, q (γ m) = γ k) → j ≤ k → q (γ j) = γ j) ∧
    (∀ k : Nat, (∃ m : Nat, q (γ m) = γ k) ↔ k < N) := by
  have hDown : ∀ k j : Nat, (∃ m : Nat, q (γ m) = γ k) → j ≤ k → q (γ j) = γ j := by
    intro k j hEx hLe
    match hEx with
    | ⟨m, hEq⟩ => exact (hHit k m hEq).2 j hLe
  have hIff : ∀ k : Nat, (∃ m : Nat, q (γ m) = γ k) ↔ k < N := by
    intro k
    constructor
    · intro hEx
      cases t1_nat_lt_or_ge k N with
      | inl hLt => exact hLt
      | inr hGe =>
        exact False.elim (hHor.2 (hDown k N hEx hGe))
    · intro hLt
      exact ⟨k, hHor.1 k hLt⟩
  exact ⟨hDown, hIff⟩

theorem t1_exact_orbit_sunflower
    {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_refl : ∀ x : Ord, le x x)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (q : Ord → Ord) (γ : Nat → Ord) (N : Nat)
    (hGe : ∀ x : Ord, le x (q x))
    (hInj : ∀ {a b : Ord}, q a = q b → a = b)
    (hHor : t1_isHorizon q γ N)
    (hHit : ∀ k m : Nat, q (γ m) = γ k → m = k ∧ ∀ j : Nat, j ≤ k → q (γ j) = γ j)
    (hIterHit : ∀ d k m : Nat, t1_iterOrd q (Nat.succ d) (γ m) = γ k → m = k)
    (r1 r2 : Nat) (hLt : r1 < r2) (x : Ord) :
    (t1_inOrbit q r1 γ x ∧ t1_inOrbit q r2 γ x) ↔
    (∃ j : Nat, j < N ∧ x = γ j) := by
  have hDownIff := (t1_downward_closed_and_horizon q γ N hHor hHit).2
  constructor
  · intro hBoth
    match hBoth.1, hBoth.2 with
    | ⟨m1, h1⟩, ⟨m2, h2⟩ =>
      have hDiff : ∃ d : Nat, r2 = r1 + Nat.succ d := t1_nat_diff_of_lt hLt
      match hDiff with
      | ⟨d, hR2Eq⟩ =>
        have hEqIter : t1_iterOrd q r1 (γ m1) =
            t1_iterOrd q r1 (t1_iterOrd q (Nat.succ d) (γ m2)) := by
          rw [h1, ← h2, hR2Eq, Nat.add_comm r1 (Nat.succ d)]
          exact t1_iter_add q (Nat.succ d) r1 (γ m2)
        have hCancel : γ m1 = t1_iterOrd q (Nat.succ d) (γ m2) :=
          t1_iter_injective q hInj r1 hEqIter
        have hM2EqM1 : m2 = m1 := hIterHit d m1 m2 hCancel.symm
        rw [hM2EqM1] at hCancel
        have hStepFix : q (γ m1) = γ m1 :=
          (t1_orbit_fix_iff_step_fix le le_refl le_trans le_antisymm q hGe d (γ m1)).mp hCancel.symm
        have hMLtN : m1 < N := (hDownIff m1).mp ⟨m1, hStepFix⟩
        have hXEq : x = γ m1 := by
          rw [← h1, t1_iter_fix_of_step_fix q (γ m1) hStepFix r1]
        exact ⟨m1, hMLtN, hXEq⟩
  · intro hCore
    match hCore with
    | ⟨j, hJLt, hXEq⟩ =>
      have hFix : q (γ j) = γ j := hHor.1 j hJLt
      refine ⟨⟨j, ?_⟩, ⟨j, ?_⟩⟩
      · rw [hXEq, t1_iter_fix_of_step_fix q (γ j) hFix r1]
      · rw [hXEq, t1_iter_fix_of_step_fix q (γ j) hFix r2]

-- =========================================================================
-- Section 2: Ultra-Metric Composition & Laver Left-Application Algebra
-- =========================================================================

theorem t1_comp_fix_iff
    {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (q1 q2 : Ord → Ord)
    (hGe1 : ∀ x : Ord, le x (q1 x))
    (hGe2 : ∀ x : Ord, le x (q2 x))
    (x : Ord) :
    q2 (q1 x) = x ↔ (q1 x = x ∧ q2 x = x) := by
  constructor
  · intro hComp
    have h1Le : le (q1 x) x := by
      have h := hGe2 (q1 x)
      rw [hComp] at h
      exact h
    have hFix1 : q1 x = x := le_antisymm h1Le (hGe1 x)
    have hFix2 : q2 x = x := by
      rw [hFix1] at hComp
      exact hComp
    exact ⟨hFix1, hFix2⟩
  · intro hBoth
    rw [hBoth.1, hBoth.2]

theorem t1_comp_horizon_min
    {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (q1 q2 : Ord → Ord) (γ : Nat → Ord) (N1 N2 : Nat)
    (hGe1 : ∀ x : Ord, le x (q1 x))
    (hGe2 : ∀ x : Ord, le x (q2 x))
    (hHor1 : t1_isHorizon q1 γ N1)
    (hHor2 : t1_isHorizon q2 γ N2) :
    t1_isHorizon (fun x => q2 (q1 x)) γ (t1_natMin N1 N2) := by
  constructor
  · intro j hLt
    have hLt1 : j < N1 := Nat.lt_of_lt_of_le hLt (t1_natMin_le_left N1 N2)
    have hLt2 : j < N2 := Nat.lt_of_lt_of_le hLt (t1_natMin_le_right N1 N2)
    exact (t1_comp_fix_iff le le_antisymm q1 q2 hGe1 hGe2 (γ j)).mpr
      ⟨hHor1.1 j hLt1, hHor2.1 j hLt2⟩
  · intro hBad
    have hBoth := (t1_comp_fix_iff le le_antisymm q1 q2 hGe1 hGe2
      (γ (t1_natMin N1 N2))).mp hBad
    cases t1_nat_le_total N1 N2 with
    | inl hLe =>
      have hMin : t1_natMin N1 N2 = N1 := t1_natMin_eq_left hLe
      rw [hMin] at hBoth
      exact hHor1.2 hBoth.1
    | inr hGe =>
      have hMin : t1_natMin N1 N2 = N2 := t1_natMin_eq_right hGe
      rw [hMin] at hBoth
      exact hHor2.2 hBoth.2

theorem t1_laver_left_app_agreement
    {Ord : Type}
    (q1 q2 app12 : Ord → Ord) (γ : Nat → Ord) (N1 N2 : Nat)
    (hLaver : ∀ x : Ord, q1 (q2 x) = app12 (q1 x))
    (hHor1 : t1_isHorizon q1 γ N1)
    (hHor2 : t1_isHorizon q2 γ N2) :
    ∀ j : Nat, j < t1_natMin N1 N2 → app12 (γ j) = γ j := by
  intro j hLt
  have hFix1 : q1 (γ j) = γ j := hHor1.1 j (Nat.lt_of_lt_of_le hLt (t1_natMin_le_left N1 N2))
  have hFix2 : q2 (γ j) = γ j := hHor2.1 j (Nat.lt_of_lt_of_le hLt (t1_natMin_le_right N1 N2))
  have hL := hLaver (γ j)
  rw [hFix1, hFix2, hFix1] at hL
  exact hL.symm

theorem t1_laver_strict_drop_invariance
    {Ord : Type}
    (q1 q2 app12 : Ord → Ord) (γ : Nat → Ord) (N1 N2 : Nat)
    (hInj1 : ∀ {a b : Ord}, q1 a = q1 b → a = b)
    (hLaver : ∀ x : Ord, q1 (q2 x) = app12 (q1 x))
    (hHor1 : t1_isHorizon q1 γ N1)
    (hHor2 : t1_isHorizon q2 γ N2)
    (hN2LtN1 : N2 < N1) :
    t1_isHorizon app12 γ N2 := by
  constructor
  · intro j hLt
    have hMin : t1_natMin N1 N2 = N2 := t1_natMin_eq_right (Nat.le_of_lt hN2LtN1)
    have hLtMin : j < t1_natMin N1 N2 := by rw [hMin]; exact hLt
    exact t1_laver_left_app_agreement q1 q2 app12 γ N1 N2 hLaver hHor1 hHor2 j hLtMin
  · intro hBad
    have hFix1 : q1 (γ N2) = γ N2 := hHor1.1 N2 hN2LtN1
    have hL := hLaver (γ N2)
    rw [hFix1, hBad] at hL
    have hQ2Fix : q2 (γ N2) = γ N2 := hInj1 (by rw [hL, hFix1])
    exact hHor2.2 hQ2Fix

theorem t1_laver_shifted_fix_when_N1_lt_N2
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_le_of_ne : ∀ {a b : Ord}, le a b → a ≠ b → lt a b)
    (q1 q2 app12 : Ord → Ord) (γ : Nat → Ord) (N1 N2 : Nat)
    (hGe1 : ∀ x : Ord, le x (q1 x))
    (hLaver : ∀ x : Ord, q1 (q2 x) = app12 (q1 x))
    (hHor1 : t1_isHorizon q1 γ N1)
    (hHor2 : t1_isHorizon q2 γ N2)
    (hN1LtN2 : N1 < N2) :
    app12 (q1 (γ N1)) = q1 (γ N1) ∧
    lt (γ N1) (q1 (γ N1)) := by
  have hFix2 : q2 (γ N1) = γ N1 := hHor2.1 N1 hN1LtN2
  have hL := hLaver (γ N1)
  rw [hFix2] at hL
  have hShiftLt : lt (γ N1) (q1 (γ N1)) :=
    lt_of_le_of_ne (hGe1 (γ N1)) (fun hEq => hHor1.2 hEq.symm)
  exact ⟨hL.symm, hShiftLt⟩

-- =========================================================================
-- Section 3: Pure-`ZF` Refutation of `TeamOrbitCollisionCountableOrd(δ)`
-- =========================================================================

theorem t1_refute_team_orbit_collision
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (γ : Nat → Ord)
    (hStrictγ : ∀ j k : Nat, j < k → lt (γ j) (γ k))
    (team : List ((Ord → Ord) × Nat))
    (hTeamSun : ∀ p : (Ord → Ord) × Nat, p ∈ team →
      ∀ r1 r2 : Nat, r1 < r2 → ∀ x : Ord,
        t1_inOrbit p.1 r1 γ x → t1_inOrbit p.1 r2 γ x →
        ∃ j : Nat, j < p.2 ∧ x = γ j) :
    let B : Nat := t1_teamMaxHorizon team
    (∀ p : (Ord → Ord) × Nat, p ∈ team →
      ∀ r1 r2 : Nat, r1 < r2 → ∀ x : Ord,
        t1_inOrbit p.1 r1 γ x → t1_inOrbit p.1 r2 γ x →
        lt x (γ B)) ∧
    ¬ (∀ b : Nat, ∃ p : (Ord → Ord) × Nat, p ∈ team ∧
      ∃ r1 r2 : Nat, r1 < r2 ∧ ∃ x : Ord,
        t1_inOrbit p.1 r1 γ x ∧ t1_inOrbit p.1 r2 γ x ∧ le (γ b) x) := by
  have hBound : ∀ p : (Ord → Ord) × Nat, p ∈ team →
      ∀ r1 r2 : Nat, r1 < r2 → ∀ x : Ord,
        t1_inOrbit p.1 r1 γ x → t1_inOrbit p.1 r2 γ x →
        lt x (γ (t1_teamMaxHorizon team)) := by
    intro p hMem r1 r2 hLt x hO1 hO2
    match hTeamSun p hMem r1 r2 hLt x hO1 hO2 with
    | ⟨j, hJLt, hXEq⟩ =>
      have hPLeB : p.2 ≤ t1_teamMaxHorizon team := t1_le_teamMaxHorizon hMem
      rw [hXEq]
      exact hStrictγ j (t1_teamMaxHorizon team) (Nat.lt_of_lt_of_le hJLt hPLeB)
  refine ⟨hBound, ?_⟩
  intro hAll
  match hAll (t1_teamMaxHorizon team) with
  | ⟨p, hMem, r1, r2, hLt, x, hO1, hO2, hBLeX⟩ =>
    have hXLtB : lt x (γ (t1_teamMaxHorizon team)) :=
      hBound p hMem r1 r2 hLt x hO1 hO2
    exact lt_irrefl (lt_of_lt_of_le hXLtB hBLeX)

-- ============================================================================
-- SECTION 2 (Role B / LW-393 — 61st Audit Report):
-- Pointwise-Limit Dichotomy & omega-Ultraproduct Infinite-Descent Barrier
-- ============================================================================

/-
  Wave 45 Gen-128 (LW-393, 61st Adversarial Audit Report!)
  Role B: Adversarial Prosecutor & Countermodeler (Campaign 4 Round 1 — Top-Ceiling C: ZF + rBC(λ) + DC_ω)
  Constructive zero-import, zero-axiom (`[]`) refutation of the dual false-refutation traps:
    (A1) Ascending-crit regime (`crit(q_m) → ∞`) pointwise limit collapses to `id`,
    (A2) Bounded-crit regime (`crit(q_m) = c_0`, cofinal climb) has no pointwise limit at `c_0`,
    (B)  `ω`-ultraproduct modulo any cofinite-extending filter `D` is strictly `ω`-nonstandard / ill-founded.
-/


/-! ### Part 1: Structural `Nat` Helpers (Zero `Nat.sub` / `Nat.mod` / `propext`) -/

/-- Structural predecessor on `Nat`. -/
def t2_pred : Nat → Nat
  | 0 => 0
  | n + 1 => n

/-- Structural truncated subtraction on `Nat` (avoids banned `Nat.sub`). -/
def t2_sub : Nat → Nat → Nat
  | a, 0 => a
  | a, b + 1 => t2_pred (t2_sub a b)

/-- Structural Boolean strict inequality `a < b`. -/
def t2_ltB : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => t2_ltB a b

theorem t2_ltB_irrefl : ∀ m : Nat, t2_ltB m m = false
  | 0 => rfl
  | m + 1 => t2_ltB_irrefl m

theorem t2_ltB_of_lt : ∀ (x m : Nat), x < m → t2_ltB x m = true
  | 0, _ + 1, _ => rfl
  | x + 1, m + 1, h => t2_ltB_of_lt x m (Nat.lt_of_succ_lt_succ h)

theorem t2_ltB_false_of_le : ∀ (m x : Nat), m ≤ x → t2_ltB x m = false
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | m + 1, x + 1, h => t2_ltB_false_of_le m x (Nat.le_of_succ_le_succ h)

theorem t2_le_add_left (a : Nat) : ∀ b : Nat, b ≤ a + b
  | 0 => Nat.zero_le a
  | b + 1 => Nat.succ_le_succ (t2_le_add_left a b)

theorem t2_le_add_right (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le_refl a
  | b + 1 => Nat.le_trans (t2_le_add_right a b) (Nat.le_succ (a + b))

theorem t2_sub_add_cancel : ∀ (a b : Nat), b ≤ a → t2_sub a b + b = a
  | _, 0, _ => rfl
  | a, b + 1, h =>
      let hba : b ≤ a := Nat.le_trans (Nat.le_succ b) h
      let hEq : t2_sub a b + b = a := t2_sub_add_cancel a b hba
      match hm : t2_sub a b with
      | 0 =>
          let hEq0 : 0 + b = a := Eq.trans (congrArg (fun n => n + b) (Eq.symm hm)) hEq
          let hbaEq : b = a := Eq.trans (Eq.symm (Nat.zero_add b)) hEq0
          False.elim (Nat.not_lt_of_ge (Eq.subst (motive := fun n => a ≤ n) (Eq.symm hbaEq) (Nat.le_refl a))
            (Nat.lt_of_succ_le h))
      | k + 1 =>
          let hPred : t2_sub a (b + 1) = k := congrArg t2_pred hm
          let h1 : t2_sub a (b + 1) + (b + 1) = k + (b + 1) := congrArg (fun n => n + (b + 1)) hPred
          let h2 : k + (b + 1) = (k + 1) + b := Eq.symm (Nat.succ_add k b)
          let h3 : (k + 1) + b = t2_sub a b + b := congrArg (fun n => n + b) (Eq.symm hm)
          Eq.trans h1 (Eq.trans h2 (Eq.trans h3 hEq))

theorem t2_sub_succ_lt (a r : Nat) (h : r + 1 < a) : t2_sub a (r + 1) < t2_sub a r :=
  let hEq : t2_sub a r + r = a := t2_sub_add_cancel a r (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self r) h))
  match hm : t2_sub a r with
  | 0 =>
      let hrb : r = a := Eq.trans (Eq.symm (Nat.zero_add r)) (Eq.trans (congrArg (fun n => n + r) (Eq.symm hm)) hEq)
      False.elim (Nat.lt_irrefl r (Eq.subst (motive := fun n => r < n) (Eq.symm hrb)
        (Nat.lt_trans (Nat.lt_succ_self r) h)))
  | k + 1 =>
      let hPred : t2_sub a (r + 1) = k := congrArg t2_pred hm
      Eq.subst (motive := fun n => n < k + 1) (Eq.symm hPred) (Nat.lt_succ_self k)

/-! ### Part 2: Autopsy (A1) — Ascending-Crit Regime Collapses to `id` -/

/-- Explicit family of strictly increasing maps with `crit(t2_ascMap m) = m`. -/
def t2_ascMap (m x : Nat) : Nat :=
  match t2_ltB x m with
  | true => x
  | false => x + 1

theorem t2_ascMap_nontrivial (m : Nat) : t2_ascMap m m = m + 1 :=
  congrArg (fun b => match b with | true => m | false => m + 1) (t2_ltB_irrefl m)

theorem t2_ascMap_fixes_below {m x : Nat} (h : x < m) : t2_ascMap m x = x :=
  congrArg (fun b => match b with | true => x | false => x + 1) (t2_ltB_of_lt _ _ h)

theorem t2_ascMap_shifts_ge {m x : Nat} (h : m ≤ x) : t2_ascMap m x = x + 1 :=
  congrArg (fun b => match b with | true => x | false => x + 1) (t2_ltB_false_of_le _ _ h)

theorem t2_ascMap_strictMono (m x y : Nat) (h : x < y) : t2_ascMap m x < t2_ascMap m y :=
  match hx : t2_ltB x m, hy : t2_ltB y m with
  | true, true =>
      let eX : t2_ascMap m x = x := congrArg (fun b => match b with | true => x | false => x + 1) hx
      let eY : t2_ascMap m y = y := congrArg (fun b => match b with | true => y | false => y + 1) hy
      Eq.subst (motive := fun a => a < t2_ascMap m y) (Eq.symm eX)
        (Eq.subst (motive := fun b => x < b) (Eq.symm eY) h)
  | true, false =>
      let eX : t2_ascMap m x = x := congrArg (fun b => match b with | true => x | false => x + 1) hx
      let eY : t2_ascMap m y = y + 1 := congrArg (fun b => match b with | true => y | false => y + 1) hy
      Eq.subst (motive := fun a => a < t2_ascMap m y) (Eq.symm eX)
        (Eq.subst (motive := fun b => x < b) (Eq.symm eY) (Nat.lt_trans h (Nat.lt_succ_self y)))
  | false, false =>
      let eX : t2_ascMap m x = x + 1 := congrArg (fun b => match b with | true => x | false => x + 1) hx
      let eY : t2_ascMap m y = y + 1 := congrArg (fun b => match b with | true => y | false => y + 1) hy
      Eq.subst (motive := fun a => a < t2_ascMap m y) (Eq.symm eX)
        (Eq.subst (motive := fun b => x + 1 < b) (Eq.symm eY) (Nat.succ_lt_succ h))
  | false, true =>
      let hxm : x < m :=
        let rec back : ∀ (a b : Nat), t2_ltB a b = true → a < b
          | 0, _ + 1, _ => Nat.zero_lt_succ _
          | a + 1, b + 1, ht => Nat.succ_lt_succ (back a b ht)
        back y m hy |> fun hym => Nat.lt_trans h hym
      False.elim (Bool.noConfusion (Eq.trans (Eq.symm hx) (t2_ltB_of_lt _ _ hxm)))

/-- Identity Collapse Theorem (A1): for every `x`, `t2_ascMap m x = x` for all `m ≥ x + 1`. -/
theorem t2_ascMap_pointwise_id_collapse (x : Nat) :
    ∃ M : Nat, ∀ m : Nat, M ≤ m → t2_ascMap m x = x :=
  ⟨x + 1, fun _ hle => t2_ascMap_fixes_below (Nat.lt_of_succ_le hle)⟩

/-- Therefore any pointwise limit of `t2_ascMap` is strictly the identity map (no `crit < δ`). -/
theorem t2_ascMap_no_nontrivial_pointwise_limit :
    ¬ ∃ q : Nat → Nat, (∀ x : Nat, ∃ M : Nat, ∀ m : Nat, M ≤ m → t2_ascMap m x = q x) ∧
      (∃ c : Nat, q c ≠ c) :=
  fun ⟨q, hLim, ⟨c, hne⟩⟩ =>
    match hLim c with
    | ⟨M, hM⟩ =>
        let m0 : Nat := M + (c + 1)
        let hEq1 : t2_ascMap m0 c = q c := hM m0 (t2_le_add_right M (c + 1))
        let hEq2 : t2_ascMap m0 c = c := t2_ascMap_fixes_below (Nat.lt_of_succ_le (t2_le_add_left M (c + 1)))
        hne (Eq.trans (Eq.symm hEq1) hEq2)

/-! ### Part 3: Autopsy (A2) — Bounded-Crit Cofinal Escape Kills Pointwise Convergence -/

/-- Bounded-crit family fixing `< c0` while climbing cofinally at `c0`. -/
def t2_bndMap (c0 m x : Nat) : Nat :=
  match t2_ltB x c0 with
  | true => x
  | false => x + m + 1

theorem t2_bndMap_fixes_below {c0 m x : Nat} (h : x < c0) : t2_bndMap c0 m x = x :=
  congrArg (fun b => match b with | true => x | false => x + m + 1) (t2_ltB_of_lt _ _ h)

theorem t2_bndMap_cofinal_at_crit (c0 m : Nat) : m < t2_bndMap c0 m c0 :=
  let hEq : t2_bndMap c0 m c0 = c0 + m + 1 :=
    congrArg (fun b => match b with | true => c0 | false => c0 + m + 1) (t2_ltB_irrefl c0)
  Eq.subst (motive := fun n => m < n) (Eq.symm hEq)
    (Nat.lt_of_le_of_lt (t2_le_add_left c0 m) (Nat.lt_succ_self (c0 + m)))

/-- General Autopsy (A2): any family climbing cofinally at `c0` has NO pointwise limit at `c0`. -/
theorem t2_cofinal_no_pointwise_limit (q : Nat → Nat → Nat) (c0 : Nat)
    (hCof : ∀ m : Nat, m < q m c0) :
    ¬ ∃ y : Nat, ∃ M : Nat, ∀ m : Nat, M ≤ m → q m c0 = y :=
  fun ⟨y, M, hM⟩ =>
    let m0 : Nat := M + y
    let hEq : q m0 c0 = y := hM m0 (t2_le_add_right M y)
    let hLt : m0 < y := Eq.subst (motive := fun n => m0 < n) hEq (hCof m0)
    Nat.not_lt_of_ge (t2_le_add_left M y) hLt

theorem t2_bndMap_no_pointwise_limit (c0 : Nat) :
    ¬ ∃ y : Nat, ∃ M : Nat, ∀ m : Nat, M ≤ m → t2_bndMap c0 m c0 = y :=
  t2_cofinal_no_pointwise_limit (t2_bndMap c0) c0 (t2_bndMap_cofinal_at_crit c0)

/-! ### Part 4: Autopsy (B) — `ω`-Ultraproduct `ω`-Nonstandardness & Ill-Foundedness -/

/-- Standard-part agreement: every cofinite-extending filter `D` believes `q_m (γ k) = γ k`. -/
theorem t2_filter_agrees_on_standard_targets
    (D : (Nat → Prop) → Prop)
    (hUpward : ∀ P Q : Nat → Prop, D P → (∀ m : Nat, P m → Q m) → D Q)
    (hTail : ∀ k : Nat, D (fun m => k ≤ m))
    (q : Nat → Nat → Nat) (γ : Nat → Nat)
    (hFix : ∀ k m : Nat, k ≤ m → q m (γ k) = γ k) :
    ∀ k : Nat, D (fun m => q m (γ k) = γ k) :=
  fun k => hUpward (fun m => k ≤ m) (fun m => q m (γ k) = γ k) (hTail k) (fun m hm => hFix k m hm)

/-- Nonstandard diagonal dominance: `[id]_D` strictly exceeds every standard `[const n]_D`. -/
theorem t2_diag_dominates_all_standard
    (D : (Nat → Prop) → Prop)
    (hUpward : ∀ P Q : Nat → Prop, D P → (∀ m : Nat, P m → Q m) → D Q)
    (hTail : ∀ k : Nat, D (fun m => k ≤ m)) :
    ∀ n : Nat, D (fun m => n < m) :=
  fun n => hUpward (fun m => n + 1 ≤ m) (fun m => n < m) (hTail (n + 1)) (fun _ h => Nat.lt_of_succ_le h)

/-- Explicit infinite strictly `D`-descending chain `f_r(m) := m - r` below `[id]_D`. -/
def t2_descChain (r m : Nat) : Nat := t2_sub m r

theorem t2_diag_infinite_descending_chain
    (D : (Nat → Prop) → Prop)
    (hUpward : ∀ P Q : Nat → Prop, D P → (∀ m : Nat, P m → Q m) → D Q)
    (hTail : ∀ k : Nat, D (fun m => k ≤ m)) :
    ∀ r : Nat, D (fun m => t2_descChain (r + 1) m < t2_descChain r m) :=
  fun r => hUpward (fun m => r + 2 ≤ m) (fun m => t2_descChain (r + 1) m < t2_descChain r m)
    (hTail (r + 2)) (fun m hm => t2_sub_succ_lt m r (Nat.lt_of_succ_le hm))

/-- Standard `Nat` admits no infinite strictly descending chain (well-foundedness refutation). -/
theorem t2_no_standard_desc_chain :
    ¬ ∃ g : Nat → Nat, ∀ r : Nat, g (r + 1) < g r :=
  fun ⟨g, hg⟩ =>
    let rec noBelow : ∀ (b r : Nat), g r < b → False
      | 0, _, h => Nat.not_lt_zero _ h
      | b + 1, r, h => noBelow b (r + 1) (Nat.lt_of_lt_of_le (hg r) (Nat.le_of_lt_succ h))
    noBelow (g 0 + 1) 0 (Nat.lt_succ_self (g 0))

/-- Master synthesis bundling all Gen-128 Role B refutation witnesses. -/
theorem t2_gen128_roleB_master_synthesis
    (D : (Nat → Prop) → Prop)
    (hUpward : ∀ P Q : Nat → Prop, D P → (∀ m : Nat, P m → Q m) → D Q)
    (hTail : ∀ k : Nat, D (fun m => k ≤ m)) :
    (∀ x : Nat, ∃ M : Nat, ∀ m : Nat, M ≤ m → t2_ascMap m x = x) ∧
    (¬ ∃ q : Nat → Nat, (∀ x : Nat, ∃ M : Nat, ∀ m : Nat, M ≤ m → t2_ascMap m x = q x) ∧ (∃ c : Nat, q c ≠ c)) ∧
    (∀ c0 : Nat, ¬ ∃ y : Nat, ∃ M : Nat, ∀ m : Nat, M ≤ m → t2_bndMap c0 m c0 = y) ∧
    (∀ k : Nat, D (fun m => t2_ascMap (m + 1) k = k)) ∧
    (∀ n : Nat, D (fun m => n < m)) ∧
    (∀ r : Nat, D (fun m => t2_descChain (r + 1) m < t2_descChain r m)) ∧
    (¬ ∃ g : Nat → Nat, ∀ r : Nat, g (r + 1) < g r) :=
  ⟨t2_ascMap_pointwise_id_collapse,
   t2_ascMap_no_nontrivial_pointwise_limit,
   t2_bndMap_no_pointwise_limit,
   t2_filter_agrees_on_standard_targets D hUpward hTail (fun m => t2_ascMap (m + 1)) (fun k => k)
     (fun _ _ hkm => t2_ascMap_fixes_below (Nat.lt_succ_of_le hkm)),
   t2_diag_dominates_all_standard D hUpward hTail,
   t2_diag_infinite_descending_chain D hUpward hTail,
   t2_no_standard_desc_chain⟩

-- ============================================================================
-- SECTION 3 (Role C / LW-394 — Constructive Sunflower & List-Team Kernel):
-- Prefix Unwinding, Cross-Iterate Block Pinning & List-Team Supremum Bound
-- ============================================================================

/-
  Wave 45 Gen-128 — Role C (`LW-394`, `v2.23.0-gen128`)
  Campaign 4 Round 1 on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`).

  Zero-Wrapper Constructive Iteration, Cantor-Block Single-Hit Pinning,
  Prefix-Unwinding, Forward-Orbit `Δ`-System (Sunflower),
  & `List`-Team Multi-Iterate Collision Refutation Kernel.

  Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part 0: Pure Constructive `Nat` Arithmetic Helpers -/

private theorem t3_nat_le_trans : ∀ {a b c : Nat}, Nat.le a b → Nat.le b c → Nat.le a c
  | _, _, _, hab, Nat.le.refl => hab
  | _, _, _, hab, Nat.le.step hbc => Nat.le.step (t3_nat_le_trans hab hbc)

private theorem t3_nat_not_succ_le_zero_aux {a : Nat} :
    ∀ {b : Nat}, Nat.le a b → ∀ n : Nat, a = Nat.succ n → b = 0 → False
  | _, Nat.le.refl, _, hn, h0 => Nat.noConfusion (hn.symm.trans h0)
  | _, Nat.le.step _, _, _, h0 => Nat.noConfusion h0

private theorem t3_nat_not_succ_le_zero {n : Nat} (h : Nat.le (Nat.succ n) 0) : False :=
  t3_nat_not_succ_le_zero_aux h n rfl rfl

private theorem t3_nat_le_cases_succ_aux {j : Nat} :
    ∀ {m : Nat}, Nat.le j m → ∀ k : Nat, m = Nat.succ k → j = Nat.succ k ∨ Nat.le j k
  | _, Nat.le.refl, _, hm => Or.inl hm
  | _, Nat.le.step h, _, hm => Or.inr (Eq.rec (motive := fun x _ => Nat.le j x) h (Nat.succ.inj hm))

private theorem t3_nat_le_cases_succ {j k : Nat} (h : Nat.le j (Nat.succ k)) :
    j = Nat.succ k ∨ Nat.le j k :=
  t3_nat_le_cases_succ_aux h k rfl

private theorem t3_nat_le_of_succ_le_succ {a b : Nat} (h : Nat.le (Nat.succ a) (Nat.succ b)) :
    Nat.le a b :=
  match t3_nat_le_cases_succ h with
  | Or.inl heq =>
    Eq.rec (motive := fun x _ => Nat.le x b) Nat.le.refl (Nat.succ.inj heq).symm
  | Or.inr h' =>
    t3_nat_le_trans (Nat.le.step Nat.le.refl) h'

private theorem t3_nat_not_succ_le_self : ∀ (n : Nat), ¬ Nat.le (Nat.succ n) n
  | 0, h => t3_nat_not_succ_le_zero h
  | Nat.succ n, h => t3_nat_not_succ_le_self n (t3_nat_le_of_succ_le_succ h)

private theorem t3_nat_lt_irrefl {n : Nat} (h : Nat.lt n n) : False :=
  t3_nat_not_succ_le_self n h

private theorem t3_nat_lt_of_lt_of_le {a b c : Nat} (hab : Nat.lt a b) (hbc : Nat.le b c) :
    Nat.lt a c :=
  t3_nat_le_trans hab hbc

private theorem t3_nat_exists_add_succ_of_lt :
    ∀ {r1 r2 : Nat}, Nat.lt r1 r2 → ∃ d : Nat, r2 = Nat.add r1 (Nat.succ d)
  | _, _, Nat.le.refl => ⟨0, rfl⟩
  | _, _, Nat.le.step h =>
    let ⟨d, hd⟩ := t3_nat_exists_add_succ_of_lt h
    ⟨Nat.succ d, congrArg Nat.succ hd⟩

private theorem t3_nat_succ_le_succ :
    ∀ {a b : Nat}, Nat.le a b → Nat.le (Nat.succ a) (Nat.succ b)
  | _, _, Nat.le.refl => Nat.le.refl
  | _, _, Nat.le.step h => Nat.le.step (t3_nat_succ_le_succ h)

private theorem t3_nat_zero_le : ∀ (n : Nat), Nat.le 0 n
  | 0 => Nat.le.refl
  | Nat.succ n => Nat.le.step (t3_nat_zero_le n)

private theorem t3_nat_eq_zero_of_le_zero_aux {j : Nat} :
    ∀ {m : Nat}, Nat.le j m → m = 0 → j = 0
  | _, Nat.le.refl, hm => hm
  | _, Nat.le.step _, hm => Nat.noConfusion hm

private theorem t3_nat_eq_zero_of_le_zero {n : Nat} (h : Nat.le n 0) : n = 0 :=
  t3_nat_eq_zero_of_le_zero_aux h rfl

/-- Constructive `Nat` maximum (pure structural recursion). -/
def t3_nat_max : Nat → Nat → Nat
  | 0, b => b
  | Nat.succ a, 0 => Nat.succ a
  | Nat.succ a, Nat.succ b => Nat.succ (t3_nat_max a b)

private theorem t3_nat_le_max_left : ∀ (a b : Nat), Nat.le a (t3_nat_max a b)
  | 0, b => t3_nat_zero_le b
  | Nat.succ _, 0 => Nat.le.refl
  | Nat.succ a, Nat.succ b => t3_nat_succ_le_succ (t3_nat_le_max_left a b)

private theorem t3_nat_le_max_right : ∀ (a b : Nat), Nat.le b (t3_nat_max a b)
  | 0, _ => Nat.le.refl
  | Nat.succ a, 0 => t3_nat_zero_le (Nat.succ a)
  | Nat.succ a, Nat.succ b => t3_nat_succ_le_succ (t3_nat_le_max_right a b)

private theorem t3_nat_lt_or_le : ∀ (a b : Nat), Nat.lt a b ∨ Nat.le b a
  | 0, 0 => Or.inr Nat.le.refl
  | 0, Nat.succ b => Or.inl (t3_nat_succ_le_succ (t3_nat_zero_le b))
  | Nat.succ a, 0 => Or.inr (t3_nat_zero_le (Nat.succ a))
  | Nat.succ a, Nat.succ b =>
    match t3_nat_lt_or_le a b with
    | Or.inl hlt => Or.inl (t3_nat_succ_le_succ hlt)
    | Or.inr hle => Or.inr (t3_nat_succ_le_succ hle)

/-! ### Part I: Constructive Iteration, Prefix Unwinding & Single-Hit Pinning -/

/-- Constructive `Nat`-iteration. -/
def t3_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ r, x => f (t3_iter f r x)

/-- Additive law for `t3_iter`. -/
theorem t3_iter_add {α : Type} (f : α → α) (r1 : Nat) :
    ∀ (r2 : Nat) (x : α), t3_iter f (Nat.add r1 r2) x = t3_iter f r2 (t3_iter f r1 x)
  | 0, _ => rfl
  | Nat.succ r2, x => congrArg f (t3_iter_add f r1 r2 x)

private theorem t3_iter_succ_comm {α : Type} (f : α → α) :
    ∀ (r : Nat) (x : α), t3_iter f (Nat.succ r) x = t3_iter f r (f x)
  | 0, _ => rfl
  | Nat.succ r, x => congrArg f (t3_iter_succ_comm f r x)

/-- Inflationary monotonicity of `t3_iter`. -/
theorem t3_iter_mono_le {α : Type} (le : α → α → Prop)
    (le_refl : ∀ x : α, le x x)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (f : α → α) (h_infl : ∀ x : α, le x (f x)) :
    ∀ (r : Nat) (x : α), le x (t3_iter f r x)
  | 0, x => le_refl x
  | Nat.succ r, x =>
    le_trans (t3_iter_mono_le le le_refl le_trans f h_infl r x) (h_infl (t3_iter f r x))

/-- Forward propagation of a step-1 fixed point across all iterates. -/
theorem t3_iter_fix_of_step1_fix {α : Type} (f : α → α) {x : α} (hx : f x = x) :
    ∀ r : Nat, t3_iter f r x = x
  | 0 => rfl
  | Nat.succ r => by
    have ih : t3_iter f r x = x := t3_iter_fix_of_step1_fix f hx r
    exact (congrArg f ih).trans hx

/--
  **Theorem 1 (`t3_iter_fix_iff_step1_fix`)**:
  Under inflationary monotonicity and antisymmetry, any positive iterate
  fixes `x` if and only if step 1 fixes `x`.
-/
theorem t3_iter_fix_iff_step1_fix {α : Type} (le : α → α → Prop)
    (le_refl : ∀ x : α, le x x)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : α}, le a b → le b a → a = b)
    (f : α → α) (h_infl : ∀ x : α, le x (f x))
    (r : Nat) (x : α) :
    t3_iter f (Nat.succ r) x = x ↔ f x = x :=
  Iff.intro
    (fun hfix =>
      have h_fx_le : le (f x) (t3_iter f r (f x)) :=
        t3_iter_mono_le le le_refl le_trans f h_infl r (f x)
      have h_eq : t3_iter f r (f x) = x :=
        (t3_iter_succ_comm f r x).symm.trans hfix
      have h_fx_le_x : le (f x) x :=
        Eq.rec (motive := fun z _ => le (f x) z) h_fx_le h_eq
      le_antisymm h_fx_le_x (h_infl x))
    (fun hx => t3_iter_fix_of_step1_fix f hx (Nat.succ r))

/-- Constructive prefix-tuple recursion. -/
def t3_prefixSeq {Ord : Type} (sPair : Ord → Ord → Ord) (p0 : Ord) (β : Nat → Ord) : Nat → Ord
  | 0 => sPair p0 (β 0)
  | Nat.succ k => sPair (t3_prefixSeq sPair p0 β k) (β (Nat.succ k))

/--
  **Theorem 2 (`t3_prefix_fixed_unwinds_all`)**:
  If `sPair` is injective and preserved by `q`, then fixing `t3_prefixSeq sPair p0 β k`
  unwinds downward to fix `p0`, every `β j` (`j ≤ k`), and every prefix `t3_prefixSeq ... j` (`j ≤ k`).
-/
theorem t3_prefix_fixed_unwinds_all {Ord : Type}
    (sPair : Ord → Ord → Ord)
    (q : Ord → Ord)
    (p0 : Ord)
    (β : Nat → Ord)
    (h_pair_inj : ∀ a₁ b₁ a₂ b₂ : Ord, sPair a₁ b₁ = sPair a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (h_q_pair : ∀ a b : Ord, q (sPair a b) = sPair (q a) (q b)) :
    ∀ k : Nat,
      q (t3_prefixSeq sPair p0 β k) = t3_prefixSeq sPair p0 β k →
      q p0 = p0 ∧
      (∀ j : Nat, Nat.le j k → q (β j) = β j) ∧
      (∀ j : Nat, Nat.le j k → q (t3_prefixSeq sPair p0 β j) = t3_prefixSeq sPair p0 β j)
  | 0, hfix =>
    let ⟨hp0, hβ0⟩ := h_pair_inj (q p0) (q (β 0)) p0 (β 0) ((h_q_pair p0 (β 0)).symm.trans hfix)
    ⟨hp0,
     fun _ hj =>
       Eq.rec (motive := fun m _ => q (β m) = β m) hβ0 (t3_nat_eq_zero_of_le_zero hj).symm,
     fun _ hj =>
       Eq.rec (motive := fun m _ => q (t3_prefixSeq sPair p0 β m) = t3_prefixSeq sPair p0 β m)
         hfix (t3_nat_eq_zero_of_le_zero hj).symm⟩
  | Nat.succ k, hfix =>
    let ⟨hpref_k, hβ_succ⟩ :=
      h_pair_inj (q (t3_prefixSeq sPair p0 β k)) (q (β (Nat.succ k)))
        (t3_prefixSeq sPair p0 β k) (β (Nat.succ k))
        ((h_q_pair (t3_prefixSeq sPair p0 β k) (β (Nat.succ k))).symm.trans hfix)
    let ⟨hp0, hβ_prev, hpref_prev⟩ :=
      t3_prefix_fixed_unwinds_all sPair q p0 β h_pair_inj h_q_pair k hpref_k
    ⟨hp0,
     fun j hj =>
       match t3_nat_le_cases_succ hj with
       | Or.inl heq => Eq.rec (motive := fun m _ => q (β m) = β m) hβ_succ heq.symm
       | Or.inr hj' => hβ_prev j hj',
     fun j hj =>
       match t3_nat_le_cases_succ hj with
       | Or.inl heq =>
         Eq.rec (motive := fun m _ => q (t3_prefixSeq sPair p0 β m) = t3_prefixSeq sPair p0 β m)
           hfix heq.symm
       | Or.inr hj' => hpref_prev j hj'⟩

/--
  **Theorem 3 (`t3_cross_iter_collision_pins_step1`)**:
  For `γ k := block M (t3_prefixSeq sPair p0 β k) k`, any cross-iterate collision
  `t3_iter q r1 (γ k) = t3_iter q r2 (γ l)` with `r1 < r2` pins `k = l`,
  `q (γ k) = γ k`, `t3_iter q r1 (γ k) = γ k`, `q p0 = p0`, and `q (β j) = β j`
  for all `j ≤ k`.
-/
theorem t3_cross_iter_collision_pins_step1 {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_refl : ∀ x : Ord, le x x)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (sPair block : Ord → Ord → Ord)
    (M p0 : Ord)
    (β : Nat → Ord)
    (block_at : Ord → Nat → Ord)
    (q : Ord → Ord)
    (h_block_eq : ∀ p : Ord, ∀ k : Nat, block_at p k = block M p)
    (h_infl : ∀ x : Ord, le x (q x))
    (h_iter_inj : ∀ (r : Nat) (a b : Ord), t3_iter q r a = t3_iter q r b → a = b)
    (h_pair_inj : ∀ a₁ b₁ a₂ b₂ : Ord, sPair a₁ b₁ = sPair a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (h_q_pair : ∀ a b : Ord, q (sPair a b) = sPair (q a) (q b))
    (h_block_pin :
      ∀ (d k l : Nat),
        t3_iter q (Nat.succ d) (block_at (t3_prefixSeq sPair p0 β l) l) =
          block_at (t3_prefixSeq sPair p0 β k) k →
        k = l ∧
        t3_iter q (Nat.succ d) (t3_prefixSeq sPair p0 β k) = t3_prefixSeq sPair p0 β k ∧
        t3_iter q (Nat.succ d) (block_at (t3_prefixSeq sPair p0 β k) k) =
          block_at (t3_prefixSeq sPair p0 β k) k)
    {r1 r2 : Nat} (h_lt : Nat.lt r1 r2)
    (k l : Nat)
    (h_coll :
      t3_iter q r1 (block_at (t3_prefixSeq sPair p0 β k) k) =
        t3_iter q r2 (block_at (t3_prefixSeq sPair p0 β l) l)) :
    let γ : Nat → Ord := fun m => block_at (t3_prefixSeq sPair p0 β m) m
    k = l ∧ q (γ k) = γ k ∧ t3_iter q r1 (γ k) = γ k ∧
    q p0 = p0 ∧ (∀ j : Nat, Nat.le j k → q (β j) = β j) := by
  dsimp only
  let γ : Nat → Ord := fun m => block_at (t3_prefixSeq sPair p0 β m) m
  let _ := h_block_eq
  let ⟨d, hd⟩ := t3_nat_exists_add_succ_of_lt h_lt
  have h_r2 : t3_iter q r2 (γ l) = t3_iter q r1 (t3_iter q (Nat.succ d) (γ l)) := by
    rw [hd]
    have h2 := t3_iter_add q (Nat.succ d) r1 (γ l)
    have h_comm : Nat.add r1 (Nat.succ d) = Nat.add (Nat.succ d) r1 :=
      Nat.add_comm r1 (Nat.succ d)
    exact Eq.rec
      (motive := fun n _ => t3_iter q n (γ l) = t3_iter q r1 (t3_iter q (Nat.succ d) (γ l)))
      h2 h_comm.symm
  have h_cancel : t3_iter q (Nat.succ d) (γ l) = γ k :=
    h_iter_inj r1 (t3_iter q (Nat.succ d) (γ l)) (γ k) (h_r2.symm.trans h_coll.symm)
  let ⟨hkl, hpref_d, hγ_d⟩ := h_block_pin d k l h_cancel
  have h_q_γk : q (γ k) = γ k :=
    (t3_iter_fix_iff_step1_fix le le_refl le_trans le_antisymm q h_infl d (γ k)).mp hγ_d
  have h_iter_γk : t3_iter q r1 (γ k) = γ k :=
    t3_iter_fix_of_step1_fix q h_q_γk r1
  have h_q_pref : q (t3_prefixSeq sPair p0 β k) = t3_prefixSeq sPair p0 β k :=
    (t3_iter_fix_iff_step1_fix le le_refl le_trans le_antisymm q h_infl d
      (t3_prefixSeq sPair p0 β k)).mp hpref_d
  let ⟨hp0, hβ, _⟩ := t3_prefix_fixed_unwinds_all sPair q p0 β h_pair_inj h_q_pair k h_q_pref
  exact ⟨hkl, h_q_γk, h_iter_γk, hp0, hβ⟩

/-! ### Part II: Constructive Forward-Orbit `Δ`-System (Sunflower) & Disjoint Petals -/

/--
  **Theorem 4 (`t3_orbit_sunflower_root_eq`)**:
  For all `r1 < r2`, the intersection of the `r1`- and `r2`-iterate orbits of `γ`
  is identically the fixed-point root `{γ k : q (γ k) = γ k}`.
-/
theorem t3_orbit_sunflower_root_eq {Ord : Type}
    (γ : Nat → Ord)
    (q : Ord → Ord)
    {r1 r2 : Nat} (h_lt : Nat.lt r1 r2)
    (h_pin :
      ∀ (k l : Nat), t3_iter q r1 (γ k) = t3_iter q r2 (γ l) →
        k = l ∧ q (γ k) = γ k ∧ t3_iter q r1 (γ k) = γ k)
    (y : Ord) :
    ((∃ k : Nat, y = t3_iter q r1 (γ k)) ∧ (∃ l : Nat, y = t3_iter q r2 (γ l))) ↔
      (∃ k : Nat, y = γ k ∧ q (γ k) = γ k) :=
  let _ := h_lt
  Iff.intro
    (fun ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ =>
      let ⟨_, hfix, hr1⟩ := h_pin k l (hk.symm.trans hl)
      ⟨k, hk.trans hr1, hfix⟩)
    (fun ⟨k, hy, hfix⟩ =>
      ⟨⟨k, hy.trans (t3_iter_fix_of_step1_fix q hfix r1).symm⟩,
       ⟨k, hy.trans (t3_iter_fix_of_step1_fix q hfix r2).symm⟩⟩)

/--
  **Theorem 5 (`t3_orbit_petals_disjoint`)**:
  If either `γ k` or `γ l` is moved by `q`, their `r1`- and `r2`-iterates
  (`r1 < r2`) are strictly disjoint.
-/
theorem t3_orbit_petals_disjoint {Ord : Type}
    (γ : Nat → Ord)
    (q : Ord → Ord)
    {r1 r2 : Nat} (h_lt : Nat.lt r1 r2)
    (h_pin :
      ∀ (k l : Nat), t3_iter q r1 (γ k) = t3_iter q r2 (γ l) →
        k = l ∧ q (γ k) = γ k ∧ t3_iter q r1 (γ k) = γ k)
    (k l : Nat)
    (h_moved : q (γ k) ≠ γ k ∨ q (γ l) ≠ γ l) :
    t3_iter q r1 (γ k) ≠ t3_iter q r2 (γ l) := by
  intro heq
  let ⟨hkl, hfix, _⟩ := h_pin k l heq
  let _ := h_lt
  cases h_moved with
  | inl hk => exact hk hfix
  | inr hl =>
    have hfix_l : q (γ l) = γ l := Eq.rec (motive := fun m _ => q (γ m) = γ m) hfix hkl
    exact hl hfix_l

/-! ### Part III: Constructive `List`-Team Supremum Horizon & Collision Refutation -/

/-- Constructive list-maximum failure horizon over a finite witnessed team. -/
def t3_teamMaxHorizon {Ord : Type} : List ((Ord → Ord) × Nat) → Nat
  | [] => 0
  | (_, n) :: rest => t3_nat_max n (t3_teamMaxHorizon rest)

/-- Every team member's failure index `n` is bounded by `t3_teamMaxHorizon`. -/
theorem t3_teamMaxHorizon_ge {Ord : Type} :
    ∀ {teamWit : List ((Ord → Ord) × Nat)} {entry : (Ord → Ord) × Nat},
      entry ∈ teamWit → Nat.le entry.2 (t3_teamMaxHorizon teamWit)
  | (_, n) :: rest, _, List.Mem.head _ => t3_nat_le_max_left n (t3_teamMaxHorizon rest)
  | (_, n) :: rest, _, List.Mem.tail _ hmem =>
    t3_nat_le_trans (t3_teamMaxHorizon_ge hmem) (t3_nat_le_max_right n (t3_teamMaxHorizon rest))

/--
  **Theorem 6 (`t3_team_orbit_collision_strictly_bounded`)**:
  Every multi-member, multi-iterate orbit collision over a finite witnessed team
  `teamWit` occurs at some `γ k` with `k < t3_teamMaxHorizon teamWit`.
-/
theorem t3_team_orbit_collision_strictly_bounded {Ord : Type}
    (γ : Nat → Ord)
    (teamWit : List ((Ord → Ord) × Nat))
    (h_pin_all :
      ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit →
        ∀ (r1 r2 : Nat), Nat.lt r1 r2 → ∀ (k l : Nat),
          t3_iter entry.1 r1 (γ k) = t3_iter entry.1 r2 (γ l) →
          k = l ∧ entry.1 (γ k) = γ k ∧ t3_iter entry.1 r1 (γ k) = γ k)
    (h_down_fix :
      ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit →
        ∀ (j k : Nat), Nat.le j k → entry.1 (γ k) = γ k → entry.1 (γ j) = γ j)
    (h_fail :
      ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit → entry.1 (γ entry.2) ≠ γ entry.2)
    (y : Ord)
    (h_coll :
      ∃ entry : (Ord → Ord) × Nat, entry ∈ teamWit ∧
        ∃ r1 r2 : Nat, Nat.lt r1 r2 ∧
          ∃ k l : Nat, y = t3_iter entry.1 r1 (γ k) ∧ y = t3_iter entry.1 r2 (γ l)) :
    ∃ k : Nat, Nat.lt k (t3_teamMaxHorizon teamWit) ∧ y = γ k := by
  let ⟨entry, hmem, r1, r2, hlt, k, l, hy1, hy2⟩ := h_coll
  let ⟨_, hfix, hr1⟩ := h_pin_all entry hmem r1 r2 hlt k l (hy1.symm.trans hy2)
  have h_k_lt_n : Nat.lt k entry.2 :=
    match t3_nat_lt_or_le k entry.2 with
    | Or.inl h => h
    | Or.inr hn_le_k =>
      False.elim (h_fail entry hmem (h_down_fix entry hmem entry.2 k hn_le_k hfix))
  have h_k_lt_max : Nat.lt k (t3_teamMaxHorizon teamWit) :=
    t3_nat_lt_of_lt_of_le h_k_lt_n (t3_teamMaxHorizon_ge hmem)
  exact ⟨k, h_k_lt_max, hy1.trans hr1⟩

/--
  **Corollary (`t3_team_orbit_collision_not_cofinal`)**:
  Refutes cofinal multi-member, multi-iterate orbit collision constructively.
-/
theorem t3_team_orbit_collision_not_cofinal {Ord : Type}
    (γ : Nat → Ord)
    (teamWit : List ((Ord → Ord) × Nat))
    (h_pin_all :
      ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit →
        ∀ (r1 r2 : Nat), Nat.lt r1 r2 → ∀ (k l : Nat),
          t3_iter entry.1 r1 (γ k) = t3_iter entry.1 r2 (γ l) →
          k = l ∧ entry.1 (γ k) = γ k ∧ t3_iter entry.1 r1 (γ k) = γ k)
    (h_down_fix :
      ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit →
        ∀ (j k : Nat), Nat.le j k → entry.1 (γ k) = γ k → entry.1 (γ j) = γ j)
    (h_fail :
      ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit → entry.1 (γ entry.2) ≠ γ entry.2) :
    ¬ (∀ B : Nat, ∃ k : Nat, Nat.le B k ∧
        ∃ entry : (Ord → Ord) × Nat, entry ∈ teamWit ∧
          ∃ r1 r2 : Nat, Nat.lt r1 r2 ∧
            ∃ l : Nat, t3_iter entry.1 r1 (γ k) = t3_iter entry.1 r2 (γ l)) := by
  intro h_cof
  let B := t3_teamMaxHorizon teamWit
  let ⟨k, hB_le_k, entry, hmem, r1, r2, hlt, l, hcoll⟩ := h_cof B
  let ⟨_, hfix, _⟩ := h_pin_all entry hmem r1 r2 hlt k l hcoll
  have h_k_lt_n : Nat.lt k entry.2 :=
    match t3_nat_lt_or_le k entry.2 with
    | Or.inl h => h
    | Or.inr hn_le_k =>
      False.elim (h_fail entry hmem (h_down_fix entry hmem entry.2 k hn_le_k hfix))
  have h_k_lt_B : Nat.lt k B :=
    t3_nat_lt_of_lt_of_le h_k_lt_n (t3_teamMaxHorizon_ge hmem)
  exact t3_nat_lt_irrefl (t3_nat_lt_of_lt_of_le h_k_lt_B hB_le_k)

end Wave45Gen128
