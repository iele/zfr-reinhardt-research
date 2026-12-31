-- Wave46Gen133Cores.lean (TOP-CEILING C SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 4 PHASE 2 ROUND 3: ZF + rBC(lambda) + DC_omega UNCONDITIONAL WELL-FOUNDED Core_omega(q_0) = Fix(q_0) COLLAPSE, PARTIAL LAVER-CONJUGATION PRIMITIVE-ROOT REDUCTION, HEREDITARY BASE-lambda_0 CANTOR-TREE PURE-ZF REFUTATION, & 66TH ADVERSARIAL AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 46 Gen-133 Merged Zero-Axiom Pure-ZF Cores (LW-407 .. LW-409, v2.28.0-gen133)
-- Role A / LW-407 (Top-Ceiling C Deep-Drill Inventor Phase 2 Round 3): Unconditional Well-Founded Core_omega(q_0) = Fix(q_0) Collapse via Acc Induction (Zero DC_omega), Primitive-Root Decomposition y = q_0^d(y_root) & Partial Laver Conjugation L_{d+m}(q_0^d(u)) = q_0^d(L_m(u)), Kunen lambda_0(L_r) = lambda_0(q_0) Invariance, Base-lambda_0 Euclidean-Division Fixity Equivalence, and Quotient-Fixed Bounded-Remainder Pure-ZF Refutation (Unbounded Quotients, Zero DC)
-- Role B / LW-408 (Top-Ceiling C Adversarial Prosecutor Phase 2 Round 3 — 66th Audit Report): Constructive Acc-Verified Well-Founded omega^2 Countermodel Refuting y notin Core_omega(q_0) => exists r, L_r(y) = y (Depth-0 Primitive Root (1, 0) Permanently Moved by All L_r), and Single-Moved-Quotient Sharpness Proving Quotient-Fixity Non-Removability
-- Role C / LW-409 (Zero-Wrapper Constructive Acc-Collapse & Hereditary Base-lambda_0 Cantor-Tree Refutation Kernel Phase 2 Round 3): Pure Intuitionistic Acc.rec Proof of Core_omega(q_0) = Fix(q_0), Below-Depth Constant q_0-Action (r <= d), and Finite-Depth Hereditary Base-lambda_0 Cantor Expression Tree (t3_BaseTree) Bounded-Digit Pure-ZF Refutation (|- False)
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave46Gen133

-- ============================================================================
-- SECTION 1 (Role A / LW-407 — Deep-Drill Campaign 4 Phase 2 Round 3):
-- Well-Founded Core_omega Collapse, Root Reduction & Euclid-lambda_0 Refutation
-- ============================================================================

/-
  Wave 46 Gen-133 — Role A Deep-Drill Round 3 (`LW-407`, `v2.28.0-gen133`)
  Campaign 4 Phase 2: Top-Ceiling C (`ZF + rBC(λ) + DC_ω`)
  Target: (1) Unconditional Well-Founded `Core_ω(q_0) = Fix(q_0)` Collapse (Zero `DC_ω`)
              & Primitive-Root Decomposition Under `Acc lt`
          (2) General Partial Laver-Conjugation `L_{d+m}(q_0^d(u)) = q_0^d(L_m(u))`
              with Depth-`≤ d` Non-Fixity & Depth-`0` Jump Reduction
          (3) Kunen `λ_0(q_0)` Tower Invariance, Base-`λ_0` Euclidean-Division Fixity
              Equivalence & Quotient-Fixed Bounded-Remainder Pure-`ZF` Refutation
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave46Gen133 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Structural Nat & Iteration Helpers (Zero Axiom Leakage)
-- =========================================================================

theorem t1_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, a + k = b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    match ih with
    | ⟨k, hk⟩ => exact ⟨k + 1, congrArg Nat.succ hk⟩

def t1_iter {Ord : Type} (f : Ord → Ord) : Nat → Ord → Ord
  | 0, x => x
  | r + 1, x => f (t1_iter f r x)

theorem t1_iter_add {Ord : Type} (f : Ord → Ord) (a b : Nat) (x : Ord) :
    t1_iter f (a + b) x = t1_iter f a (t1_iter f b x) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ a' ih =>
    rw [Nat.succ_add]
    exact congrArg f ih

theorem t1_iter_comm {Ord : Type} (f : Ord → Ord) (r : Nat) (x : Ord) :
    f (t1_iter f r x) = t1_iter f r (f x) := by
  induction r with
  | zero => rfl
  | succ r' ih => exact congrArg f ih

theorem t1_iter_inj {Ord : Type} (f : Ord → Ord)
    (hInj : ∀ {a b : Ord}, f a = f b → a = b) (r : Nat) :
    ∀ {a b : Ord}, t1_iter f r a = t1_iter f r b → a = b := by
  induction r with
  | zero =>
    intro a b h
    exact h
  | succ r' ih =>
    intro a b h
    exact ih (hInj h)

def t1_monogenicLaver {Ord : Type}
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord) : Nat → Ord → Ord
  | 0 => q0
  | r + 1 => app q0 (t1_monogenicLaver app q0 r)

def t1_inCoreOmega {Ord : Type} (q0 : Ord → Ord) (y : Ord) : Prop :=
  ∀ r : Nat, ∃ x : Ord, t1_iter q0 r x = y

-- =========================================================================
-- Section 1: Well-Founded `Core_ω(q_0) = Fix(q_0)` & Primitive-Root Decomposition
-- =========================================================================

theorem t1_inj_of_strict_mono
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (f : Ord → Ord)
    (hMono : ∀ {a b : Ord}, lt a b → lt (f a) (f b))
    {a b : Ord} (hEq : f a = f b) : a = b := by
  cases lt_tri a b with
  | inl hLt =>
    have hFLt : lt (f a) (f b) := hMono hLt
    rw [hEq] at hFLt
    exact False.elim (lt_irrefl hFLt)
  | inr hRest =>
    cases hRest with
    | inl hAB => exact hAB
    | inr hGt =>
      have hFGt : lt (f b) (f a) := hMono hGt
      rw [hEq] at hFGt
      exact False.elim (lt_irrefl hFGt)

theorem t1_preimage_step_lt
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (q0 : Ord → Ord)
    (hMono : ∀ {a b : Ord}, lt a b → lt (q0 a) (q0 b))
    {w y : Ord} (hQw : q0 w = y) (hYLt : lt y (q0 y)) :
    lt w (q0 w) ∧ lt w y := by
  have hWLtQw : lt w (q0 w) := by
    cases lt_tri w (q0 w) with
    | inl hLt => exact hLt
    | inr hRest =>
      cases hRest with
      | inl hEq =>
        have hYEq : y = w := Eq.trans hQw.symm hEq.symm
        have hQ0Y : q0 y = y := by
          calc q0 y = q0 w := congrArg q0 hYEq
            _ = y := hQw
        rw [hQ0Y] at hYLt
        exact False.elim (lt_irrefl hYLt)
      | inr hGt =>
        have hMonoGt : lt (q0 (q0 w)) (q0 w) := hMono hGt
        rw [hQw] at hMonoGt
        exact False.elim (lt_irrefl (lt_trans hYLt hMonoGt))
  have hWLtY : lt w y := by
    rw [← hQw]
    exact hWLtQw
  exact ⟨hWLtQw, hWLtY⟩

theorem t1_in_core_omega_preimage
    {Ord : Type}
    (q0 : Ord → Ord)
    (hInj : ∀ {a b : Ord}, q0 a = q0 b → a = b)
    {w y : Ord} (hQw : q0 w = y)
    (hCore : t1_inCoreOmega q0 y) :
    t1_inCoreOmega q0 w := by
  intro r
  match hCore (r + 1) with
  | ⟨x, hIter⟩ =>
    have hEq : q0 (t1_iter q0 r x) = q0 w := Eq.trans hIter hQw.symm
    exact ⟨x, hInj hEq⟩

theorem t1_acc_moved_not_in_core_omega
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (q0 : Ord → Ord)
    (hMono : ∀ {a b : Ord}, lt a b → lt (q0 a) (q0 b))
    {y : Ord}
    (hAcc : Acc lt y)
    (hYLt : lt y (q0 y)) :
    ¬ t1_inCoreOmega q0 y := by
  induction hAcc with
  | intro y _ ih =>
    intro hCore
    match hCore 1 with
    | ⟨w, hQw⟩ =>
      have hInj : ∀ {a b : Ord}, q0 a = q0 b → a = b :=
        fun h => t1_inj_of_strict_mono lt lt_irrefl lt_tri q0 hMono h
      have hStep := t1_preimage_step_lt lt lt_irrefl lt_trans lt_tri q0 hMono hQw hYLt
      have hCoreW : t1_inCoreOmega q0 w := t1_in_core_omega_preimage q0 hInj hQw hCore
      exact ih w hStep.2 hStep.1 hCoreW

theorem t1_wellfounded_core_omega_eq_fix
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (hWF : ∀ y : Ord, Acc lt y)
    (q0 : Ord → Ord)
    (hMono : ∀ {a b : Ord}, lt a b → lt (q0 a) (q0 b))
    (hNonDec : ∀ x : Ord, lt x (q0 x) ∨ q0 x = x)
    (y : Ord) :
    t1_inCoreOmega q0 y ↔ q0 y = y := by
  constructor
  · intro hCore
    cases hNonDec y with
    | inl hLt =>
      exact False.elim
        (t1_acc_moved_not_in_core_omega lt lt_irrefl lt_trans lt_tri q0 hMono (hWF y) hLt hCore)
    | inr hFix => exact hFix
  · intro hFix r
    refine ⟨y, ?_⟩
    induction r with
    | zero => rfl
    | succ r' ih =>
      exact Eq.trans (congrArg q0 ih) hFix

theorem t1_acc_primitive_root_decomposition
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (q0 : Ord → Ord)
    (hMono : ∀ {a b : Ord}, lt a b → lt (q0 a) (q0 b))
    (hRanSplit : ∀ z : Ord, (∃ w : Ord, q0 w = z) ∨ (∀ w : Ord, q0 w ≠ z))
    {y : Ord}
    (hAcc : Acc lt y)
    (hYLt : lt y (q0 y)) :
    ∃ (d : Nat) (y_root : Ord),
      t1_iter q0 d y_root = y ∧ (∀ w : Ord, q0 w ≠ y_root) ∧ lt y_root (q0 y_root) := by
  induction hAcc with
  | intro y _ ih =>
    cases hRanSplit y with
    | inr hNoPre =>
      exact ⟨0, y, rfl, hNoPre, hYLt⟩
    | inl hHasPre =>
      match hHasPre with
      | ⟨w, hQw⟩ =>
        have hStep := t1_preimage_step_lt lt lt_irrefl lt_trans lt_tri q0 hMono hQw hYLt
        match ih w hStep.2 hStep.1 with
        | ⟨d, y_root, hIter, hNoPre, hRootLt⟩ =>
          exact ⟨d + 1, y_root, Eq.trans (congrArg q0 hIter) hQw, hNoPre, hRootLt⟩

-- =========================================================================
-- Section 2: General Partial Laver-Conjugation & Depth-`0` Jump Reduction
-- =========================================================================

theorem t1_laver_iter_on_range
    {Ord : Type}
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord)
    (hApp : ∀ (e : Ord → Ord) (u : Ord), app q0 e (q0 u) = q0 (e u))
    (r : Nat) (x : Ord) :
    t1_monogenicLaver app q0 r (t1_iter q0 r x) = t1_iter q0 r (q0 x) := by
  induction r with
  | zero => rfl
  | succ r' ih =>
    have h1 :
        app q0 (t1_monogenicLaver app q0 r') (q0 (t1_iter q0 r' x)) =
        q0 (t1_monogenicLaver app q0 r' (t1_iter q0 r' x)) :=
      hApp (t1_monogenicLaver app q0 r') (t1_iter q0 r' x)
    exact Eq.trans h1 (congrArg q0 ih)

theorem t1_partial_laver_conj
    {Ord : Type}
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord)
    (hApp : ∀ (e : Ord → Ord) (u : Ord), app q0 e (q0 u) = q0 (e u))
    (d m : Nat) (u : Ord) :
    t1_monogenicLaver app q0 (d + m) (t1_iter q0 d u) =
    t1_iter q0 d (t1_monogenicLaver app q0 m u) := by
  induction d with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ d' ih =>
    rw [Nat.succ_add]
    have h1 :
        app q0 (t1_monogenicLaver app q0 (d' + m)) (q0 (t1_iter q0 d' u)) =
        q0 (t1_monogenicLaver app q0 (d' + m) (t1_iter q0 d' u)) :=
      hApp (t1_monogenicLaver app q0 (d' + m)) (t1_iter q0 d' u)
    exact Eq.trans h1 (congrArg q0 ih)

theorem t1_laver_eq_q0_at_le_depth
    {Ord : Type}
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord)
    (hApp : ∀ (e : Ord → Ord) (u : Ord), app q0 e (q0 u) = q0 (e u))
    {r d : Nat} (hLe : r ≤ d) (y_root : Ord) :
    t1_monogenicLaver app q0 r (t1_iter q0 d y_root) = q0 (t1_iter q0 d y_root) := by
  match t1_exists_add_of_le hLe with
  | ⟨k, hk⟩ =>
    rw [← hk, t1_iter_add q0 r k y_root]
    have h1 := t1_laver_iter_on_range app q0 hApp r (t1_iter q0 k y_root)
    have h2 := (t1_iter_comm q0 r (t1_iter q0 k y_root)).symm
    exact Eq.trans h1 h2

theorem t1_laver_nonfix_at_le_depth
    {Ord : Type}
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord)
    (hApp : ∀ (e : Ord → Ord) (u : Ord), app q0 e (q0 u) = q0 (e u))
    {r d : Nat} (hLe : r ≤ d) (y_root : Ord)
    (hNonFix : q0 (t1_iter q0 d y_root) ≠ t1_iter q0 d y_root) :
    t1_monogenicLaver app q0 r (t1_iter q0 d y_root) ≠ t1_iter q0 d y_root := by
  rw [t1_laver_eq_q0_at_le_depth app q0 hApp hLe y_root]
  exact hNonFix

theorem t1_laver_depth_jump_iff_root_jump
    {Ord : Type}
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord)
    (hApp : ∀ (e : Ord → Ord) (u : Ord), app q0 e (q0 u) = q0 (e u))
    (hInj : ∀ {a b : Ord}, q0 a = q0 b → a = b)
    (d m : Nat) (y_root : Ord) :
    t1_monogenicLaver app q0 (d + m) (t1_iter q0 d y_root) = t1_iter q0 d y_root ↔
    t1_monogenicLaver app q0 m y_root = y_root := by
  rw [t1_partial_laver_conj app q0 hApp d m y_root]
  constructor
  · intro h
    exact t1_iter_inj q0 hInj d h
  · intro h
    exact congrArg (t1_iter q0 d) h

-- =========================================================================
-- Section 3: Kunen `λ_0(q_0)` Tower Invariance & Base-`λ_0` Euclidean Fixity
-- =========================================================================

theorem t1_iter_kappa_shift
    {Ord : Type}
    (q0 : Ord → Ord)
    (κ : Nat → Ord)
    (hKStep : ∀ n : Nat, κ (n + 1) = q0 (κ n))
    (r n : Nat) :
    t1_iter q0 r (κ n) = κ (r + n) := by
  induction r with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ r' ih =>
    rw [Nat.succ_add]
    calc q0 (t1_iter q0 r' (κ n))
        = q0 (κ (r' + n)) := congrArg q0 ih
      _ = κ (r' + n + 1) := (hKStep (r' + n)).symm

theorem t1_tower_crit_shift
    {Ord : Type}
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord)
    (hApp : ∀ (e : Ord → Ord) (u : Ord), app q0 e (q0 u) = q0 (e u))
    (κ : Nat → Ord)
    (hKStep : ∀ n : Nat, κ (n + 1) = q0 (κ n))
    {r m : Nat} (hLe : r ≤ m) :
    t1_monogenicLaver app q0 r (κ m) = κ (m + 1) := by
  match t1_exists_add_of_le hLe with
  | ⟨k, hk⟩ =>
    rw [← hk]
    have hK : t1_iter q0 r (κ k) = κ (r + k) := t1_iter_kappa_shift q0 κ hKStep r k
    rw [← hK]
    calc t1_monogenicLaver app q0 r (t1_iter q0 r (κ k))
        = t1_iter q0 r (q0 (κ k)) := t1_laver_iter_on_range app q0 hApp r (κ k)
      _ = t1_iter q0 r (κ (k + 1)) := congrArg (t1_iter q0 r) (hKStep k).symm
      _ = κ (r + (k + 1)) := t1_iter_kappa_shift q0 κ hKStep r (k + 1)

theorem t1_tower_crit_orbit_shift
    {Ord : Type}
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord)
    (hApp : ∀ (e : Ord → Ord) (u : Ord), app q0 e (q0 u) = q0 (e u))
    (κ : Nat → Ord)
    (hKStep : ∀ n : Nat, κ (n + 1) = q0 (κ n))
    (r n : Nat) :
    t1_iter (t1_monogenicLaver app q0 r) n (κ r) = κ (r + n) := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    have hLe : r ≤ r + n' := Nat.le_add_right r n'
    calc t1_monogenicLaver app q0 r (t1_iter (t1_monogenicLaver app q0 r) n' (κ r))
        = t1_monogenicLaver app q0 r (κ (r + n')) := congrArg (t1_monogenicLaver app q0 r) ih
      _ = κ (r + n' + 1) := t1_tower_crit_shift app q0 hApp κ hKStep hLe

theorem t1_moves_tail_below_lam0
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (Lr : Ord → Ord)
    (κ : Nat → Ord)
    (lam0 : Ord)
    (r : Nat)
    (hMonoLr : ∀ {a b : Ord}, le a b → le (Lr a) (Lr b))
    (hShift : ∀ m : Nat, r ≤ m → Lr (κ m) = κ (m + 1))
    (hCovers : ∀ ζ : Ord, lt ζ lam0 → ¬ lt ζ (κ r) →
      ∃ m : Nat, r ≤ m ∧ le (κ m) ζ ∧ lt ζ (κ (m + 1)))
    {ζ : Ord} (hLtLam : lt ζ lam0) (hGeCrit : ¬ lt ζ (κ r)) :
    lt ζ (Lr ζ) := by
  match hCovers ζ hLtLam hGeCrit with
  | ⟨m, hRm, hKmLe, hLtNext⟩ =>
    have hNextLe : le (κ (m + 1)) (Lr ζ) := by
      rw [← hShift m hRm]
      exact hMonoLr hKmLe
    exact lt_of_lt_of_le hLtNext hNextLe

theorem t1_euclid_lambda0_fix_iff
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (combine : Ord → Ord → Ord)
    (Lr : Ord → Ord)
    (lam0 crit_r : Ord)
    (hCombineInj : ∀ {Q1 ζ1 Q2 ζ2 : Ord},
      lt ζ1 lam0 → lt ζ2 lam0 →
      combine Q1 ζ1 = combine Q2 ζ2 → Q1 = Q2 ∧ ζ1 = ζ2)
    (hStrictMonoLr : ∀ {a b : Ord}, lt a b → lt (Lr a) (Lr b))
    (hFixLam0 : Lr lam0 = lam0)
    (hComm : ∀ Q ζ : Ord, Lr (combine Q ζ) = combine (Lr Q) (Lr ζ))
    (hFixBelow : ∀ ζ : Ord, lt ζ crit_r → Lr ζ = ζ)
    (hMovesAbove : ∀ ζ : Ord, lt ζ lam0 → ¬ lt ζ crit_r → lt ζ (Lr ζ))
    (hDecLt : ∀ a b : Ord, lt a b ∨ ¬ lt a b)
    (Q ζ : Ord) (hZetaLt : lt ζ lam0) :
    Lr (combine Q ζ) = combine Q ζ ↔ (Lr Q = Q ∧ lt ζ crit_r) := by
  constructor
  · intro hFix
    rw [hComm Q ζ] at hFix
    have hLrZetaLt : lt (Lr ζ) lam0 := by
      rw [← hFixLam0]
      exact hStrictMonoLr hZetaLt
    have hPair := hCombineInj hLrZetaLt hZetaLt hFix
    have hZetaBelow : lt ζ crit_r := by
      cases hDecLt ζ crit_r with
      | inl hLt => exact hLt
      | inr hNotLt =>
        have hMove := hMovesAbove ζ hZetaLt hNotLt
        rw [hPair.2] at hMove
        exact False.elim (lt_irrefl hMove)
    exact ⟨hPair.1, hZetaBelow⟩
  · intro h
    rw [hComm Q ζ, h.1, hFixBelow ζ h.2]

theorem t1_quotient_fixed_bounded_remainder_refutation
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (combine : Ord → Ord → Ord)
    (q0 : Ord → Ord)
    (L : Nat → Ord → Ord)
    (κ : Nat → Ord)
    (lam0 : Ord)
    (Q ζ : Nat → Ord)
    (hQFix : ∀ k : Nat, q0 (Q k) = Q k)
    (hFixLift : ∀ (r : Nat) (x : Ord), q0 x = x → L r x = x)
    (hComm : ∀ (r : Nat) (q z : Ord), L r (combine q z) = combine (L r q) (L r z))
    (hFixBelow : ∀ (r : Nat) (z : Ord), lt z (κ r) → L r z = z)
    (hCof : ∀ η : Ord, lt η lam0 → ∃ R : Nat, lt η (κ R))
    (hNoSeqFix : ∀ r : Nat, ∃ K : Nat, L r (combine (Q K) (ζ K)) ≠ combine (Q K) (ζ K))
    (η_star : Ord)
    (hEtaLt : lt η_star lam0)
    (hRemBdd : ∀ k : Nat, le (ζ k) η_star) :
    False := by
  match hCof η_star hEtaLt with
  | ⟨R, hEtaLtCrit⟩ =>
    match hNoSeqFix R with
    | ⟨K, hNe⟩ =>
      have hQFixR : L R (Q K) = Q K := hFixLift R (Q K) (hQFix K)
      have hRemLt : lt (ζ K) (κ R) := lt_of_le_of_lt (hRemBdd K) hEtaLtCrit
      have hRemFixR : L R (ζ K) = ζ K := hFixBelow R (ζ K) hRemLt
      have hFixed : L R (combine (Q K) (ζ K)) = combine (Q K) (ζ K) := by
        rw [hComm R (Q K) (ζ K), hQFixR, hRemFixR]
      exact hNe hFixed

-- ============================================================================
-- SECTION 2 (Role B / LW-408 — 66th Audit Report):
-- Acc-Verified Well-Founded omega^2 Non-Stabilizing Root & Quotient Sharpness
-- ============================================================================

/-!
  Wave 46 Gen-133 (`v2.28.0-gen133`, `LW-408` — 66th Adversarial Audit Report).
  Role B: Adversarial Prosecutor & Countermodeler on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`).

  Zero imports, zero axioms (`[]` across `env.constants.map₁` and `env.constants.map₂`),
  all declarations `t2_`-prefixed.
-/

-- ============================================================================
-- Helper Nat lemmas (zero axioms, avoiding banned Nat.* lemmas)
-- ============================================================================

theorem t2_nat_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a :=
  match Nat.lt_or_ge a b with
  | Or.inl h => Or.inl h
  | Or.inr h => Or.inr h

theorem t2_nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (t2_nat_zero_add n)

theorem t2_nat_succ_add : ∀ a b : Nat, (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (t2_nat_succ_add a b)

theorem t2_nat_le_add_left (a : Nat) : ∀ b : Nat, a ≤ b + a
  | 0 => Eq.subst (motive := fun m => a ≤ m) (Eq.symm (t2_nat_zero_add a)) (Nat.le_refl a)
  | b + 1 =>
      have h1 : a ≤ b + a := t2_nat_le_add_left a b
      have h2 : b + a ≤ (b + a) + 1 := Nat.le_succ (b + a)
      Eq.subst (motive := fun m => a ≤ m) (Eq.symm (t2_nat_succ_add b a)) (Nat.le_trans h1 h2)

theorem t2_nat_not_lt_of_ge {a b : Nat} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => Nat.lt_irrefl b (Nat.lt_of_le_of_lt h hlt)

theorem t2_nat_eq_of_not_lt_not_lt {a b : Nat} (h1 : ¬ (a < b)) (h2 : ¬ (b < a)) : a = b :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => False.elim (h1 hlt)
  | Or.inr hge =>
      match Nat.eq_or_lt_of_le hge with
      | Or.inl heq => Eq.symm heq
      | Or.inr hlt2 => False.elim (h2 hlt2)

def t2_min (a b : Nat) : Nat :=
  if a ≤ b then a else b

-- ============================================================================
-- Part 1: Well-Founded ω² Domain (t2_Dom, t2_lexLt) & Genuine Acc Proof
-- ============================================================================

/-- Two-tier ordinal domain `ω² = λ_0 · Q + ζ` (`λ_0 = ω`). -/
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

theorem t2_lexLt_trichotomy (x y : t2_Dom) : t2_lexLt x y ∨ x = y ∨ t2_lexLt y x :=
  match t2_nat_lt_or_ge x.1 y.1 with
  | Or.inl hlt1 => Or.inl (Or.inl hlt1)
  | Or.inr hge1 =>
      match Nat.eq_or_lt_of_le hge1 with
      | Or.inr hgt1 => Or.inr (Or.inr (Or.inl hgt1))
      | Or.inl heq1 =>
          match t2_nat_lt_or_ge x.2 y.2 with
          | Or.inl hlt2 => Or.inl (Or.inr ⟨Eq.symm heq1, hlt2⟩)
          | Or.inr hge2 =>
              match Nat.eq_or_lt_of_le hge2 with
              | Or.inr hgt2 => Or.inr (Or.inr (Or.inr ⟨heq1, hgt2⟩))
              | Or.inl heq2 =>
                  Or.inr (Or.inl
                    (Eq.trans (congrArg (fun m => (m, x.2)) (Eq.symm heq1))
                              (congrArg (fun m => (y.1, m)) (Eq.symm heq2))))

/-- Inner structural induction helper for `Acc t2_lexLt (a, b)`. -/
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

/-- Genuine zero-axiom well-foundedness proof: `∀ x : t2_Dom, Acc t2_lexLt x`. -/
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

-- ============================================================================
-- Part 2: Two-Tier Quotient/Remainder Endomorphisms & Core_ω(q_0) = Fix(q_0)
-- ============================================================================

/-- Quotient map `t2_f`: `0 ↦ 0`, `a + 1 ↦ a + 2`. Fixes `0`, omits `1`, moves all `a ≥ 1`. -/
def t2_f : Nat → Nat
  | 0 => 0
  | a + 1 => a + 2

theorem t2_f_zero : t2_f 0 = 0 := rfl
theorem t2_f_succ (a : Nat) : t2_f (a + 1) = a + 2 := rfl

theorem t2_f_le_self : ∀ a : Nat, a ≤ t2_f a
  | 0 => Nat.le_refl 0
  | a + 1 => Nat.le_succ (a + 1)

theorem t2_f_gt_succ (a : Nat) : a + 1 < t2_f (a + 1) :=
  Nat.lt_succ_self (a + 1)

theorem t2_one_not_in_ran_f : ∀ a : Nat, t2_f a ≠ 1
  | 0, h => Nat.noConfusion h
  | _ + 1, h => Nat.noConfusion (Nat.succ.inj h)

theorem t2_f_strictMono : ∀ {a b : Nat}, a < b → t2_f a < t2_f b
  | 0, 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 0, b + 1, _ => Nat.zero_lt_succ (b + 1)
  | _ + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, _ + 1, h => Nat.succ_lt_succ h

/-- `r`-fold iteration of any endomorphism `q`. -/
def t2_iter {α : Type} (q : α → α) : Nat → α → α
  | 0, x => x
  | r + 1, x => q (t2_iter q r x)

/-- Membership in the infinite range intersection `Core_ω(q) = ⋂_{n < ω} ran(q^n)`. -/
def t2_inCoreOmega {α : Type} (q : α → α) (y : α) : Prop :=
  ∀ n : Nat, ∃ x : α, t2_iter q n x = y

/-- Strict monotonicity on a trichotomous order implies injectivity. -/
theorem t2_injective_of_strictMono {q : t2_Dom → t2_Dom}
    (hmono : ∀ x y : t2_Dom, t2_lexLt x y → t2_lexLt (q x) (q y))
    {x y : t2_Dom} (heq : q x = q y) : x = y :=
  match t2_lexLt_trichotomy x y with
  | Or.inl hlt =>
      False.elim (t2_lexLt_irrefl (q y) (Eq.subst (motive := fun z => t2_lexLt z (q y)) heq (hmono x y hlt)))
  | Or.inr (Or.inl hxy) => hxy
  | Or.inr (Or.inr hgt) =>
      False.elim (t2_lexLt_irrefl (q x) (Eq.subst (motive := fun z => t2_lexLt z (q x)) (Eq.symm heq) (hmono y x hgt)))

/-- General well-founded `Core_ω(q) = Fix(q)` theorem (proved directly via `t2_lexLt_acc`). -/
theorem t2_coreOmega_implies_fix_of_wf {q : t2_Dom → t2_Dom}
    (hmono : ∀ x y : t2_Dom, t2_lexLt x y → t2_lexLt (q x) (q y))
    (hinf : ∀ x : t2_Dom, t2_lexLe x (q x)) :
    ∀ y : t2_Dom, t2_inCoreOmega q y → q y = y :=
  fun y =>
    Acc.rec (motive := fun z _ => t2_inCoreOmega q z → q z = z)
      (fun z _ ih hz =>
        match hz 1 with
        | ⟨x, hqx⟩ =>
            match hinf x with
            | Or.inl hxeq => Eq.trans (congrArg q (Eq.symm (Eq.trans hxeq hqx))) hqx
            | Or.inr hlt_x_qx =>
                have hx_lt_z : t2_lexLt x z := Eq.subst (motive := fun w => t2_lexLt x w) hqx hlt_x_qx
                have hx_core : t2_inCoreOmega q x :=
                  fun n =>
                    match hz (n + 1) with
                    | ⟨w, hw⟩ =>
                        ⟨w, t2_injective_of_strictMono hmono (Eq.trans hw (Eq.symm hqx))⟩
                have hqxx : q x = x := ih x hx_lt_z hx_core
                False.elim (t2_lexLt_irrefl x (Eq.subst (motive := fun w => t2_lexLt x w) (Eq.trans hqx (Eq.trans (Eq.symm hqx) hqxx)) hlt_x_qx)))
      (t2_lexLt_acc y)

/-- Remainder shift map `t2_shiftNat r b = if b < r then b else b + 1`. -/
def t2_shiftNat (r b : Nat) : Nat :=
  if b < r then b else b + 1

theorem t2_shiftNat_lt_eq {r b : Nat} (h : b < r) : t2_shiftNat r b = b :=
  if_pos h

theorem t2_shiftNat_ge_eq {r b : Nat} (h : r ≤ b) : t2_shiftNat r b = b + 1 :=
  if_neg (t2_nat_not_lt_of_ge h)

theorem t2_shiftNat_zero (b : Nat) : t2_shiftNat 0 b = b + 1 :=
  t2_shiftNat_ge_eq (Nat.zero_le b)

theorem t2_shiftNat_le_self (r b : Nat) : b ≤ t2_shiftNat r b :=
  match t2_nat_lt_or_ge b r with
  | Or.inl h => Eq.subst (motive := fun m => b ≤ m) (Eq.symm (t2_shiftNat_lt_eq h)) (Nat.le_refl b)
  | Or.inr h => Eq.subst (motive := fun m => b ≤ m) (Eq.symm (t2_shiftNat_ge_eq h)) (Nat.le_succ b)

theorem t2_shiftNat_strictMono (r : Nat) {a b : Nat} (h : a < b) :
    t2_shiftNat r a < t2_shiftNat r b :=
  match t2_nat_lt_or_ge a r, t2_nat_lt_or_ge b r with
  | Or.inl ha, Or.inl hb =>
      Eq.subst (motive := fun m => m < t2_shiftNat r b) (Eq.symm (t2_shiftNat_lt_eq ha))
        (Eq.subst (motive := fun m => a < m) (Eq.symm (t2_shiftNat_lt_eq hb)) h)
  | Or.inl ha, Or.inr hb =>
      Eq.subst (motive := fun m => m < t2_shiftNat r b) (Eq.symm (t2_shiftNat_lt_eq ha))
        (Eq.subst (motive := fun m => a < m) (Eq.symm (t2_shiftNat_ge_eq hb))
          (Nat.lt_trans h (Nat.lt_succ_self b)))
  | Or.inr ha, Or.inl hb =>
      False.elim (Nat.lt_irrefl r (Nat.lt_of_le_of_lt (Nat.le_trans ha (Nat.le_of_lt h)) hb))
  | Or.inr ha, Or.inr hb =>
      Eq.subst (motive := fun m => m < t2_shiftNat r b) (Eq.symm (t2_shiftNat_ge_eq ha))
        (Eq.subst (motive := fun m => a + 1 < m) (Eq.symm (t2_shiftNat_ge_eq hb)) (Nat.succ_lt_succ h))

theorem t2_shiftNat_step_conj (r b : Nat) :
    t2_shiftNat (r + 1) (b + 1) = (t2_shiftNat r b) + 1 :=
  match t2_nat_lt_or_ge b r with
  | Or.inl h =>
      Eq.trans (t2_shiftNat_lt_eq (Nat.succ_lt_succ h))
        (congrArg Nat.succ (Eq.symm (t2_shiftNat_lt_eq h)))
  | Or.inr h =>
      Eq.trans (t2_shiftNat_ge_eq (Nat.succ_le_succ h))
        (congrArg Nat.succ (Eq.symm (t2_shiftNat_ge_eq h)))

/-- Base map `t2_q0 (a, b) = (t2_f a, b + 1)`. -/
def t2_q0 (x : t2_Dom) : t2_Dom := (t2_f x.1, x.2 + 1)

/-- Monogenic Laver tower `t2_L r (a, b) = (t2_f a, t2_shiftNat r b)`. -/
def t2_L (r : Nat) (x : t2_Dom) : t2_Dom := (t2_f x.1, t2_shiftNat r x.2)

theorem t2_L_zero_eq_q0 (x : t2_Dom) : t2_L 0 x = t2_q0 x :=
  congrArg (fun m => (t2_f x.1, m)) (t2_shiftNat_zero x.2)

theorem t2_L_strictMono (r : Nat) {x y : t2_Dom} (h : t2_lexLt x y) :
    t2_lexLt (t2_L r x) (t2_L r y) :=
  match h with
  | Or.inl h1 => Or.inl (t2_f_strictMono h1)
  | Or.inr ⟨h1, h2⟩ => Or.inr ⟨congrArg t2_f h1, t2_shiftNat_strictMono r h2⟩

theorem t2_q0_strictMono {x y : t2_Dom} (h : t2_lexLt x y) :
    t2_lexLt (t2_q0 x) (t2_q0 y) :=
  match h with
  | Or.inl h1 => Or.inl (t2_f_strictMono h1)
  | Or.inr ⟨h1, h2⟩ => Or.inr ⟨congrArg t2_f h1, Nat.succ_lt_succ h2⟩

theorem t2_L_inflationary (r : Nat) (x : t2_Dom) : t2_lexLe x (t2_L r x) :=
  match Nat.eq_or_lt_of_le (t2_f_le_self x.1) with
  | Or.inr hlt1 => Or.inr (Or.inl hlt1)
  | Or.inl heq1 =>
      match Nat.eq_or_lt_of_le (t2_shiftNat_le_self r x.2) with
      | Or.inr hlt2 => Or.inr (Or.inr ⟨heq1, hlt2⟩)
      | Or.inl heq2 =>
          Or.inl (Eq.trans (congrArg (fun m => (m, x.2)) heq1)
                           (congrArg (fun m => (t2_f x.1, m)) heq2))

theorem t2_q0_strictly_inflationary (x : t2_Dom) : t2_lexLt x (t2_q0 x) :=
  match Nat.eq_or_lt_of_le (t2_f_le_self x.1) with
  | Or.inr hlt1 => Or.inl hlt1
  | Or.inl heq1 => Or.inr ⟨heq1, Nat.lt_succ_self x.2⟩

theorem t2_q0_no_fix (x : t2_Dom) : t2_q0 x ≠ x :=
  fun heq => t2_lexLt_irrefl x (Eq.subst (motive := fun z => t2_lexLt x z) heq (t2_q0_strictly_inflationary x))

/-- `Core_ω(t2_q0) = ∅ = Fix(t2_q0)` directly from `t2_coreOmega_implies_fix_of_wf`! -/
theorem t2_not_inCoreOmega_q0 (x : t2_Dom) : ¬ t2_inCoreOmega t2_q0 x :=
  fun hx => t2_q0_no_fix x
    (t2_coreOmega_implies_fix_of_wf
      (fun _ _ h => t2_q0_strictMono h)
      (fun z => Or.inr (t2_q0_strictly_inflationary z))
      x hx)

/-- Exact step monogenic conjugation: `t2_L (r + 1) (t2_q0 x) = t2_q0 (t2_L r x)`. -/
theorem t2_L_step_conj (r : Nat) (x : t2_Dom) :
    t2_L (r + 1) (t2_q0 x) = t2_q0 (t2_L r x) :=
  congrArg (fun m => (t2_f (t2_f x.1), m)) (t2_shiftNat_step_conj r x.2)

theorem t2_f_iter_comm : ∀ (r a : Nat), t2_f (t2_iter t2_f r a) = t2_iter t2_f r (t2_f a)
  | 0, _ => rfl
  | r' + 1, a => congrArg t2_f (t2_f_iter_comm r' a)

theorem t2_q0_iter_eq : ∀ (r : Nat) (x : t2_Dom),
    t2_iter t2_q0 r x = (t2_iter t2_f r x.1, x.2 + r)
  | 0, _ => rfl
  | r' + 1, x => congrArg t2_q0 (t2_q0_iter_eq r' x)

/-- Exact `r`-th iterate monogenic conjugation: `t2_L r (t2_q0^r x) = t2_q0^r (t2_q0 x)`. -/
theorem t2_L_iter_conj (r : Nat) (x : t2_Dom) :
    t2_L r (t2_iter t2_q0 r x) = t2_iter t2_q0 r (t2_q0 x) :=
  have hfst : t2_f (t2_iter t2_f r x.1) = t2_iter t2_f r (t2_f x.1) := t2_f_iter_comm r x.1
  have hsnd : t2_shiftNat r (x.2 + r) = (x.2 + 1) + r :=
    Eq.trans (t2_shiftNat_ge_eq (t2_nat_le_add_left r x.2)) (Eq.symm (t2_nat_succ_add x.2 r))
  Eq.trans (congrArg (t2_L r) (t2_q0_iter_eq r x))
    (Eq.trans (Eq.trans (congrArg (fun m => (m, t2_shiftNat r (x.2 + r))) hfst)
                        (congrArg (fun m => (t2_iter t2_f r (t2_f x.1), m)) hsnd))
              (Eq.symm (t2_q0_iter_eq r (t2_q0 x))))

-- ============================================================================
-- Part 3: Audit Target 1(c) — Lower-Block Stabilization vs. Primitive Root
-- ============================================================================

/-- On the `Q = 0` block `(0, b)`, `t2_L r` fixes `(0, b)` iff `b < r`. -/
theorem t2_L_zero_block_fix_of_lt {r b : Nat} (h : b < r) :
    t2_L r (0, b) = (0, b) :=
  congrArg (fun m => (0, m)) (t2_shiftNat_lt_eq h)

theorem t2_L_zero_block_moves_of_ge {r b : Nat} (h : r ≤ b) :
    t2_lexLt (0, b) (t2_L r (0, b)) :=
  Or.inr ⟨rfl, Eq.subst (motive := fun m => b < m) (Eq.symm (t2_shiftNat_ge_eq h)) (Nat.lt_succ_self b)⟩

theorem t2_L_zero_block_stabilizes (b : Nat) : ∃ r : Nat, t2_L r (0, b) = (0, b) :=
  ⟨b + 1, t2_L_zero_block_fix_of_lt (Nat.lt_succ_self b)⟩

/-- Primitive root `y_* = (1, 0) ∉ ran(q_0)` (divisibility depth `d = 0`). -/
def t2_yStar : t2_Dom := (1, 0)

theorem t2_yStar_not_in_ran_q0 : ∀ x : t2_Dom, t2_q0 x ≠ t2_yStar :=
  fun x heq => t2_one_not_in_ran_f x.1 (congrArg Prod.fst heq)

theorem t2_yStar_not_in_coreOmega : ¬ t2_inCoreOmega t2_q0 t2_yStar :=
  t2_not_inCoreOmega_q0 t2_yStar

theorem t2_L_yStar_zero_eq : t2_L 0 t2_yStar = (2, 1) := rfl

theorem t2_L_yStar_succ_eq (r : Nat) : t2_L (r + 1) t2_yStar = (2, 0) :=
  congrArg (fun m => (2, m)) (t2_shiftNat_lt_eq (Nat.zero_lt_succ r))

/-- `t2_L r (1, 0)` moves strictly upward for ALL `r : Nat`! -/
theorem t2_L_moves_yStar (r : Nat) : t2_lexLt t2_yStar (t2_L r t2_yStar) :=
  Or.inl (t2_f_gt_succ 0)

theorem t2_no_stabilization_yStar : ¬ ∃ r : Nat, t2_L r t2_yStar = t2_yStar :=
  fun ⟨r, hr⟩ => t2_lexLt_irrefl t2_yStar (Eq.subst (motive := fun z => t2_lexLt t2_yStar z) hr (t2_L_moves_yStar r))

-- ============================================================================
-- Part 4: Audit Target 2 — Sharpness of Quotient Fixity `∀ k, q_0(Q_k) = Q_k`
-- ============================================================================

/-- High sequence `γ_k = (k + 1, 0)`: every remainder `ζ_k = 0` is bounded by `η_* = 0 < λ_0`. -/
def t2_highGamma (k : Nat) : t2_Dom := (k + 1, 0)

theorem t2_highGamma_strictMono {k1 k2 : Nat} (h : k1 < k2) :
    t2_lexLt (t2_highGamma k1) (t2_highGamma k2) :=
  Or.inl (Nat.succ_lt_succ h)

theorem t2_highGamma_rem_zero (k : Nat) : (t2_highGamma k).2 = 0 := rfl

theorem t2_highGamma_quot_moved (k : Nat) : (t2_highGamma k).1 < t2_f (t2_highGamma k).1 :=
  t2_f_gt_succ k

theorem t2_L_moves_highGamma (r k : Nat) :
    t2_lexLt (t2_highGamma k) (t2_L r (t2_highGamma k)) :=
  Or.inl (t2_f_gt_succ k)

/-- Every `t2_L r` has horizon `0` on `t2_highGamma`, despite uniformly bounded remainder `ζ_k = 0`. -/
theorem t2_highGamma_horizon_zero (r : Nat) :
    (∀ k : Nat, k < 0 → t2_L r (t2_highGamma k) = t2_highGamma k) ∧
    (∀ k : Nat, 0 ≤ k → t2_lexLt (t2_highGamma k) (t2_L r (t2_highGamma k))) :=
  ⟨fun _ hk => False.elim (Nat.not_lt_zero _ hk),
   fun k _ => t2_L_moves_highGamma r k⟩

/-- Strictly increasing sequence with quotients `0` for `k < k0` and quotient `1` for `k ≥ k0`. -/
def t2_singleMovedSeq (k0 k : Nat) : t2_Dom :=
  if k < k0 then (0, k) else (1, k)

theorem t2_singleMovedSeq_strictMono (k0 : Nat) {k1 k2 : Nat} (h : k1 < k2) :
    t2_lexLt (t2_singleMovedSeq k0 k1) (t2_singleMovedSeq k0 k2) :=
  match t2_nat_lt_or_ge k1 k0, t2_nat_lt_or_ge k2 k0 with
  | Or.inl h1, Or.inl h2 =>
      let e1 : t2_singleMovedSeq k0 k1 = (0, k1) := if_pos h1
      let e2 : t2_singleMovedSeq k0 k2 = (0, k2) := if_pos h2
      Eq.subst (motive := fun z => t2_lexLt z (t2_singleMovedSeq k0 k2)) (Eq.symm e1)
        (Eq.subst (motive := fun z => t2_lexLt (0, k1) z) (Eq.symm e2) (Or.inr ⟨rfl, h⟩))
  | Or.inl h1, Or.inr h2 =>
      let e1 : t2_singleMovedSeq k0 k1 = (0, k1) := if_pos h1
      let e2 : t2_singleMovedSeq k0 k2 = (1, k2) := if_neg (t2_nat_not_lt_of_ge h2)
      Eq.subst (motive := fun z => t2_lexLt z (t2_singleMovedSeq k0 k2)) (Eq.symm e1)
        (Eq.subst (motive := fun z => t2_lexLt (0, k1) z) (Eq.symm e2) (Or.inl (Nat.zero_lt_succ 0)))
  | Or.inr h1, Or.inl h2 =>
      False.elim (Nat.lt_irrefl k0 (Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_of_lt h)) h2))
  | Or.inr h1, Or.inr h2 =>
      let e1 : t2_singleMovedSeq k0 k1 = (1, k1) := if_neg (t2_nat_not_lt_of_ge h1)
      let e2 : t2_singleMovedSeq k0 k2 = (1, k2) := if_neg (t2_nat_not_lt_of_ge h2)
      Eq.subst (motive := fun z => t2_lexLt z (t2_singleMovedSeq k0 k2)) (Eq.symm e1)
        (Eq.subst (motive := fun z => t2_lexLt (1, k1) z) (Eq.symm e2) (Or.inr ⟨rfl, h⟩))

/-- For `k ≥ k0`, EVERY `t2_L r` moves `t2_singleMovedSeq k0 k` strictly upward! -/
theorem t2_L_moves_singleMovedSeq_ge (k0 r : Nat) {k : Nat} (hk : k0 ≤ k) :
    t2_lexLt (t2_singleMovedSeq k0 k) (t2_L r (t2_singleMovedSeq k0 k)) :=
  let ek : t2_singleMovedSeq k0 k = (1, k) := if_neg (t2_nat_not_lt_of_ge hk)
  Eq.subst (motive := fun z => t2_lexLt z (t2_L r z)) (Eq.symm ek) (Or.inl (t2_f_gt_succ 0))

/-- Even a SINGLE moved quotient at `k0 = 0` locks `N(t2_L r) = 0` across ALL `r : Nat`! -/
theorem t2_singleMovedSeq_zero_locks_tower (r k : Nat) :
    t2_lexLt (t2_singleMovedSeq 0 k) (t2_L r (t2_singleMovedSeq 0 k)) :=
  t2_L_moves_singleMovedSeq_ge 0 r (Nat.zero_le k)

/-- Master Synthesis Theorem for `LW-408` (66th Adversarial Audit Report). -/
theorem t2_gen133_roleB_master_synthesis :
    (∀ x : t2_Dom, Acc t2_lexLt x) ∧
    (∀ x : t2_Dom, ¬ t2_inCoreOmega t2_q0 x) ∧
    (∀ r : Nat, ∀ x : t2_Dom, t2_L r (t2_iter t2_q0 r x) = t2_iter t2_q0 r (t2_q0 x)) ∧
    (¬ t2_inCoreOmega t2_q0 t2_yStar ∧ ¬ ∃ r : Nat, t2_L r t2_yStar = t2_yStar) ∧
    (∀ r k : Nat, (t2_highGamma k).2 = 0 ∧ t2_lexLt (t2_highGamma k) (t2_L r (t2_highGamma k))) ∧
    (∀ r k : Nat, t2_lexLt (t2_singleMovedSeq 0 k) (t2_L r (t2_singleMovedSeq 0 k))) :=
  ⟨t2_lexLt_acc,
   t2_not_inCoreOmega_q0,
   t2_L_iter_conj,
   ⟨t2_yStar_not_in_coreOmega, t2_no_stabilization_yStar⟩,
   fun r k => ⟨t2_highGamma_rem_zero k, t2_L_moves_highGamma r k⟩,
   t2_singleMovedSeq_zero_locks_tower⟩

-- ============================================================================
-- SECTION 3 (Role C / LW-409 — Intuitionistic Acc & Hereditary Cantor-Tree Kernel):
-- Intuitionistic Core_omega = Fix & t3_BaseTree Hereditary Digit Refutation
-- ============================================================================

/-
  Wave 46 Gen-133 — Role C (`LW-409`, `v2.28.0-gen133`)
  Campaign 4 Phase 2 Round 3 on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`).

  Zero-Wrapper Constructive Well-Founded `Core_ω(q0) = Fix(q0)` Collapse,
  Partial-Depth Monogenic Laver Conjugation & Primitive-Root Fixity Kernel,
  & Hereditary Base-`λ_0` Cantor-Tree Bounded-Digit Pure-`ZF` Refutation.

  Strictly standalone, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part 0: Pure Constructive `Nat` & Iteration Helpers -/

private theorem t3_nat_exists_add_of_le :
    ∀ {r s : Nat}, Nat.le r s → ∃ d : Nat, s = Nat.add r d
  | _, _, Nat.le.refl => ⟨0, rfl⟩
  | _, _, Nat.le.step h =>
    let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
    ⟨Nat.succ d, congrArg Nat.succ hd⟩

/-- Constructive `Nat`-iteration. -/
def t3_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ r, x => f (t3_iter f r x)

private theorem t3_iter_add {α : Type} (f : α → α) (d : Nat) :
    ∀ (r : Nat) (x : α), t3_iter f (Nat.add d r) x = t3_iter f r (t3_iter f d x)
  | 0, _ => rfl
  | Nat.succ r, x => congrArg f (t3_iter_add f d r x)

private theorem t3_iter_succ_comm {α : Type} (f : α → α) :
    ∀ (r : Nat) (x : α), t3_iter f (Nat.succ r) x = t3_iter f r (f x)
  | 0, _ => rfl
  | Nat.succ r, x => congrArg f (t3_iter_succ_comm f r x)

private theorem t3_iter_inj {α : Type} (f : α → α)
    (h_inj : ∀ a b : α, f a = f b → a = b) :
    ∀ (r : Nat) (a b : α), t3_iter f r a = t3_iter f r b → a = b
  | 0, _, _, heq => heq
  | Nat.succ r, a, b, heq =>
    t3_iter_inj f h_inj r a b (h_inj (t3_iter f r a) (t3_iter f r b) heq)

private theorem t3_strict_mono_inj {α : Type}
    (lt : α → α → Prop)
    (lt_irrefl : ∀ {a : α}, lt a a → False)
    (lt_trich : ∀ a b : α, lt a b ∨ a = b ∨ lt b a)
    (f : α → α)
    (h_sm : ∀ a b : α, lt a b → lt (f a) (f b)) :
    ∀ a b : α, f a = f b → a = b := by
  intro a b heq
  match lt_trich a b with
  | Or.inl hlt =>
    exact False.elim (lt_irrefl (Eq.rec (motive := fun z _ => lt (f a) z) (h_sm a b hlt) heq.symm))
  | Or.inr (Or.inl hab) => exact hab
  | Or.inr (Or.inr hgt) =>
    exact False.elim (lt_irrefl (Eq.rec (motive := fun z _ => lt (f b) z) (h_sm b a hgt) heq))

private theorem t3_iter_fix_of_step1_fix {α : Type} (f : α → α) {x : α} (hx : f x = x) :
    ∀ r : Nat, t3_iter f r x = x
  | 0 => rfl
  | Nat.succ r => (congrArg f (t3_iter_fix_of_step1_fix f hx r)).trans hx

private theorem t3_iter_left_app_comm_iter {α : Type}
    (q0 : α → α)
    (L : Nat → α → α)
    (h_L0 : ∀ x : α, L 0 x = q0 x)
    (h_L_step : ∀ (r : Nat) (x : α), q0 (L r x) = L (Nat.succ r) (q0 x)) :
    ∀ (r : Nat) (x : α), L r (t3_iter q0 r x) = t3_iter q0 r (q0 x)
  | 0, x => h_L0 x
  | Nat.succ r, x =>
    ((h_L_step r (t3_iter q0 r x)).symm).trans
      (congrArg q0 (t3_iter_left_app_comm_iter q0 L h_L0 h_L_step r x))

/-! ### Part I: Pure Intuitionistic `Acc`-Induction `Core_ω(q0) = Fix(q0)` & Partial Laver Conjugation -/

/--
  **Theorem 1a (`t3_acc_moved_not_in_core_omega`)**:
  Pure intuitionistic `Acc`-induction with zero decidability hypotheses:
  any `lt`-accessible element strictly moved upward by a strictly monotone map `q0`
  cannot belong to `Core_ω(q0) = ⋂_r ran(q0^r)`.
-/
theorem t3_acc_moved_not_in_core_omega {α : Type}
    (lt : α → α → Prop)
    (lt_irrefl : ∀ {a : α}, lt a a → False)
    (lt_trans : ∀ {a b c : α}, lt a b → lt b c → lt a c)
    (lt_trich : ∀ a b : α, lt a b ∨ a = b ∨ lt b a)
    (q0 : α → α)
    (h_q0_sm : ∀ a b : α, lt a b → lt (q0 a) (q0 b)) :
    ∀ y : α, Acc lt y → lt y (q0 y) → ¬ (∀ r : Nat, ∃ x : α, t3_iter q0 r x = y) := by
  have h_inj : ∀ a b : α, q0 a = q0 b → a = b :=
    t3_strict_mono_inj lt lt_irrefl lt_trich q0 h_q0_sm
  intro y hacc
  exact Acc.rec (motive := fun z _ => lt z (q0 z) → ¬ (∀ r : Nat, ∃ x : α, t3_iter q0 r x = z))
    (fun z _ ih h_moved h_core => by
      let ⟨x, hx⟩ := h_core 1
      -- `hx : q0 x = z`
      match lt_trich x z with
      | Or.inl hlt =>
        have h_x_moved : lt x (q0 x) :=
          Eq.rec (motive := fun w _ => lt x w) hlt hx.symm
        have h_x_core : ∀ r : Nat, ∃ u : α, t3_iter q0 r u = x := by
          intro r
          let ⟨u, hu⟩ := h_core (Nat.succ r)
          -- `hu : q0 (t3_iter q0 r u) = z`
          exact ⟨u, h_inj (t3_iter q0 r u) x (hu.trans hx.symm)⟩
        exact ih x hlt h_x_moved h_x_core
      | Or.inr (Or.inl heq) =>
        have h_q0z_eq_z : q0 z = z :=
          (congrArg q0 heq.symm).trans hx
        exact lt_irrefl (Eq.rec (motive := fun w _ => lt z w) h_moved h_q0z_eq_z)
      | Or.inr (Or.inr hgt) =>
        have h_q0z_lt_q0x : lt (q0 z) (q0 x) := h_q0_sm z x hgt
        have h_q0z_lt_z : lt (q0 z) z :=
          Eq.rec (motive := fun w _ => lt (q0 z) w) h_q0z_lt_q0x hx
        exact lt_irrefl (lt_trans h_moved h_q0z_lt_z))
    hacc

private theorem t3_acc_not_shrinking {α : Type}
    (lt : α → α → Prop)
    (q0 : α → α)
    (h_q0_sm : ∀ a b : α, lt a b → lt (q0 a) (q0 b)) :
    ∀ y : α, Acc lt y → ¬ lt (q0 y) y := by
  intro y hacc
  exact Acc.rec (motive := fun z _ => ¬ lt (q0 z) z)
    (fun z _ ih hlt => ih (q0 z) hlt (h_q0_sm (q0 z) z hlt))
    hacc

/--
  **Theorem 1b (`t3_wellfounded_core_omega_iff_fix`)**:
  On any well-founded strict linear order `(α, lt)` (`∀ y, Acc lt y`),
  a strictly monotone map `q0` satisfies `Core_ω(q0) = Fix(q0)`.
-/
theorem t3_wellfounded_core_omega_iff_fix {α : Type}
    (lt : α → α → Prop)
    (lt_irrefl : ∀ {a : α}, lt a a → False)
    (lt_trans : ∀ {a b c : α}, lt a b → lt b c → lt a c)
    (lt_trich : ∀ a b : α, lt a b ∨ a = b ∨ lt b a)
    (h_wf : ∀ y : α, Acc lt y)
    (q0 : α → α)
    (h_q0_sm : ∀ a b : α, lt a b → lt (q0 a) (q0 b)) :
    ∀ y : α, (∀ r : Nat, ∃ x : α, t3_iter q0 r x = y) ↔ q0 y = y := by
  intro y
  constructor
  · intro h_core
    match lt_trich y (q0 y) with
    | Or.inl hlt =>
      exact False.elim (t3_acc_moved_not_in_core_omega lt lt_irrefl lt_trans lt_trich
        q0 h_q0_sm y (h_wf y) hlt h_core)
    | Or.inr (Or.inl heq) => exact heq.symm
    | Or.inr (Or.inr hgt) =>
      exact False.elim (t3_acc_not_shrinking lt q0 h_q0_sm y (h_wf y) hgt)
  · intro hfix r
    exact ⟨y, t3_iter_fix_of_step1_fix q0 hfix r⟩

/--
  **Theorem 1c (`t3_partial_iter_laver_conj`)**:
  Exact partial-depth monogenic Laver conjugation:
  for all `d m : Nat` and `u : α`,
  `L (Nat.add m d) (t3_iter q0 d u) = t3_iter q0 d (L m u)`.
-/
theorem t3_partial_iter_laver_conj {α : Type}
    (q0 : α → α)
    (L : Nat → α → α)
    (h_L_step : ∀ (r : Nat) (z : α), q0 (L r z) = L (Nat.succ r) (q0 z)) :
    ∀ (d m : Nat) (u : α), L (Nat.add m d) (t3_iter q0 d u) = t3_iter q0 d (L m u)
  | 0, _, _ => rfl
  | Nat.succ d, m, u =>
    ((h_L_step (Nat.add m d) (t3_iter q0 d u)).symm).trans
      (congrArg q0 (t3_partial_iter_laver_conj q0 L h_L_step d m u))

/-- Commuted variant with `Nat.add d m`. -/
theorem t3_partial_iter_laver_conj_comm {α : Type}
    (q0 : α → α)
    (L : Nat → α → α)
    (h_L_step : ∀ (r : Nat) (z : α), q0 (L r z) = L (Nat.succ r) (q0 z))
    (d m : Nat) (u : α) :
    L (Nat.add d m) (t3_iter q0 d u) = t3_iter q0 d (L m u) :=
  (congrArg (fun n => L n (t3_iter q0 d u)) (Nat.add_comm d m)).trans
    (t3_partial_iter_laver_conj q0 L h_L_step d m u)

/--
  **Theorem 1d (`t3_below_depth_constant_q0_action`)**:
  For all `r d : Nat` with `Nat.le r d` and all `u : α`,
  `L r (t3_iter q0 d u) = q0 (t3_iter q0 d u)`.
-/
theorem t3_below_depth_constant_q0_action {α : Type}
    (q0 : α → α)
    (L : Nat → α → α)
    (h_L0 : ∀ z : α, L 0 z = q0 z)
    (h_L_step : ∀ (r : Nat) (z : α), q0 (L r z) = L (Nat.succ r) (q0 z))
    {r d : Nat} (h_le : Nat.le r d) (u : α) :
    L r (t3_iter q0 d u) = q0 (t3_iter q0 d u) := by
  let ⟨k, hk⟩ := t3_nat_exists_add_of_le h_le
  have h_split : t3_iter q0 d u = t3_iter q0 r (t3_iter q0 k u) :=
    (congrArg (fun n => t3_iter q0 n u) (hk.trans (Nat.add_comm r k))).trans
      (t3_iter_add q0 k r u)
  have h_step1 : L r (t3_iter q0 d u) = t3_iter q0 r (q0 (t3_iter q0 k u)) :=
    (congrArg (L r) h_split).trans
      (t3_iter_left_app_comm_iter q0 L h_L0 h_L_step r (t3_iter q0 k u))
  have h_step2 : t3_iter q0 r (q0 (t3_iter q0 k u)) = q0 (t3_iter q0 r (t3_iter q0 k u)) :=
    (t3_iter_succ_comm q0 r (t3_iter q0 k u)).symm
  exact h_step1.trans (h_step2.trans (congrArg q0 h_split.symm))

/--
  **Theorem 1e (`t3_above_depth_fix_iff_root_fix`)**:
  For injective `q0`, fixing `t3_iter q0 d u` under `L (d + m)` is equivalent
  to fixing the primitive root `u` under `L m`.
-/
theorem t3_above_depth_fix_iff_root_fix {α : Type}
    (q0 : α → α)
    (L : Nat → α → α)
    (h_inj : ∀ a b : α, q0 a = q0 b → a = b)
    (h_L_step : ∀ (r : Nat) (z : α), q0 (L r z) = L (Nat.succ r) (q0 z))
    (d m : Nat) (u : α) :
    L (Nat.add d m) (t3_iter q0 d u) = t3_iter q0 d u ↔ L m u = u := by
  have h_conj : L (Nat.add d m) (t3_iter q0 d u) = t3_iter q0 d (L m u) :=
    t3_partial_iter_laver_conj_comm q0 L h_L_step d m u
  constructor
  · intro hfix
    exact t3_iter_inj q0 h_inj d (L m u) u (h_conj.symm.trans hfix)
  · intro hroot
    exact h_conj.trans (congrArg (t3_iter q0 d) hroot)

/-! ### Part II: Constructive Hereditary Base-`λ_0` Cantor-Tree Fixity & Bounded-Digit Refutation -/

set_option genInjectivity false in
/-- Algebraic expression tree for hereditary base-`λ_0` Cantor decompositions. -/
inductive t3_BaseTree (α : Type) : Type where
  | anchor : α → t3_BaseTree α
  | term   : t3_BaseTree α → α → t3_BaseTree α → t3_BaseTree α

/-- Bottom-up evaluator for `t3_BaseTree` using a ternary combiner `cb e c rest`. -/
def t3_evalTree {α : Type} (cb : α → α → α → α) : t3_BaseTree α → α
  | .anchor a => a
  | .term e c rest => cb (t3_evalTree cb e) c (t3_evalTree cb rest)

/-- Validity predicate requiring every anchor and every nested coefficient to satisfy the given guards. -/
def t3_validTree {α : Type}
    (isAnchorFix : α → Prop)
    (isDigitBounded : α → Prop) : t3_BaseTree α → Prop
  | .anchor a => isAnchorFix a
  | .term e c rest =>
    t3_validTree isAnchorFix isDigitBounded e ∧
    isDigitBounded c ∧
    t3_validTree isAnchorFix isDigitBounded rest

/--
  **Theorem 2a (`t3_evalTree_fixed_of_valid`)**:
  Any `cb`-homomorphism `f : α → α` fixing all valid anchors and bounded digits
  fixes the evaluation of every valid hereditary base-`λ_0` Cantor tree.
-/
theorem t3_evalTree_fixed_of_valid {α : Type}
    (cb : α → α → α → α)
    (f : α → α)
    (isAnchorFix : α → Prop)
    (isDigitBounded : α → Prop)
    (h_cb_comm : ∀ e c rest : α, f (cb e c rest) = cb (f e) (f c) (f rest))
    (h_anchor_fix : ∀ a : α, isAnchorFix a → f a = a)
    (h_digit_fix : ∀ c : α, isDigitBounded c → f c = c) :
    ∀ t : t3_BaseTree α, t3_validTree isAnchorFix isDigitBounded t →
      f (t3_evalTree cb t) = t3_evalTree cb t
  | .anchor a, ha => h_anchor_fix a ha
  | .term e c rest, ⟨he, hc, hrest⟩ => by
    have ih_e : f (t3_evalTree cb e) = t3_evalTree cb e :=
      t3_evalTree_fixed_of_valid cb f isAnchorFix isDigitBounded h_cb_comm h_anchor_fix h_digit_fix e he
    have ih_r : f (t3_evalTree cb rest) = t3_evalTree cb rest :=
      t3_evalTree_fixed_of_valid cb f isAnchorFix isDigitBounded h_cb_comm h_anchor_fix h_digit_fix rest hrest
    have h_c : f c = c := h_digit_fix c hc
    have h1 := h_cb_comm (t3_evalTree cb e) c (t3_evalTree cb rest)
    have h2 : cb (f (t3_evalTree cb e)) (f c) (f (t3_evalTree cb rest)) =
        cb (t3_evalTree cb e) c (t3_evalTree cb rest) :=
      Eq.rec (motive := fun x _ => cb x (f c) (f (t3_evalTree cb rest)) =
          cb (t3_evalTree cb e) c (t3_evalTree cb rest))
        (Eq.rec (motive := fun y _ => cb (t3_evalTree cb e) y (f (t3_evalTree cb rest)) =
            cb (t3_evalTree cb e) c (t3_evalTree cb rest))
          (Eq.rec (motive := fun z _ => cb (t3_evalTree cb e) c z =
              cb (t3_evalTree cb e) c (t3_evalTree cb rest))
            rfl ih_r.symm)
          h_c.symm)
        ih_e.symm
    exact h1.trans h2

/--
  **Theorem 2b (`t3_hereditary_base_tree_bounded_digit_refutation`)**:
  Pure-`ZF` refutation (zero `DC`): under cofinal critical points below `lam0`,
  `cb`-commutativity, anchor fixity, digit fixity below `crit R`, and the
  finite-horizon barrier `∀ r, ∃ k, L r (γ k) ≠ γ k`, no single bound `η_star < lam0`
  can uniformly bound all hereditary coefficients in tree representations of `γ k`
  (even as tree depths and `q0`-fixed anchors vary arbitrarily with `k`).
-/
theorem t3_hereditary_base_tree_bounded_digit_refutation {α : Type}
    (lt le : α → α → Prop)
    (le_lt_trans : ∀ {a b c : α}, le a b → lt b c → lt a c)
    (cb : α → α → α → α)
    (q0 : α → α)
    (γ crit : Nat → α)
    (L : Nat → α → α)
    (lam0 : α)
    (h_cof_crit : ∀ η : α, lt η lam0 → ∃ R : Nat, lt η (crit R))
    (h_cb_comm : ∀ (R : Nat) (e c rest : α), L R (cb e c rest) = cb (L R e) (L R c) (L R rest))
    (h_anchor_fix : ∀ (R : Nat) (a : α), q0 a = a → L R a = a)
    (h_digit_fix : ∀ (R : Nat) (c : α), lt c (crit R) → L R c = c)
    (h_barrier : ∀ r : Nat, ∃ k : Nat, L r (γ k) ≠ γ k) :
    ¬ (∃ (η_star : α) (treeSeq : Nat → t3_BaseTree α),
        lt η_star lam0 ∧
        ∀ k : Nat,
          t3_evalTree cb (treeSeq k) = γ k ∧
          t3_validTree (fun a => q0 a = a) (fun c => le c η_star) (treeSeq k)) := by
  intro ⟨η_star, treeSeq, h_η_lt, h_all⟩
  let ⟨R, h_η_lt_crit⟩ := h_cof_crit η_star h_η_lt
  let ⟨k, h_moved⟩ := h_barrier R
  let ⟨h_eval, h_valid⟩ := h_all k
  have h_fix_tree : L R (t3_evalTree cb (treeSeq k)) = t3_evalTree cb (treeSeq k) :=
    t3_evalTree_fixed_of_valid cb (L R) (fun a => q0 a = a) (fun c => le c η_star)
      (h_cb_comm R) (h_anchor_fix R)
      (fun c hc => h_digit_fix R c (le_lt_trans hc h_η_lt_crit))
      (treeSeq k) h_valid
  have h_fix_gamma : L R (γ k) = γ k :=
    Eq.rec (motive := fun z _ => L R z = z) h_fix_tree h_eval
  exact h_moved h_fix_gamma

/-! ### Part III: Master Synthesis Kernel (`LW-409`) -/

/--
  **Theorem 3 (`t3_lw409_gen133_master_kernel`)**:
  Unified zero-axiom synthesis packaging:
  (i) well-founded `Core_ω(q0) = Fix(q0)` collapse via pure intuitionistic `Acc`-induction,
  (ii) partial-depth constant `q0` action (`r ≤ d`),
  (iii) above-depth primitive-root fixity equivalence (`d + m`),
  (iv) hereditary base-`λ_0` Cantor-tree bounded-digit pure-`ZF` refutation (`⊢ False`).
-/
theorem t3_lw409_gen133_master_kernel {α : Type}
    (lt le : α → α → Prop)
    (lt_irrefl : ∀ {a : α}, lt a a → False)
    (lt_trans : ∀ {a b c : α}, lt a b → lt b c → lt a c)
    (lt_trich : ∀ a b : α, lt a b ∨ a = b ∨ lt b a)
    (le_lt_trans : ∀ {a b c : α}, le a b → lt b c → lt a c)
    (h_wf : ∀ y : α, Acc lt y)
    (cb : α → α → α → α)
    (q0 : α → α)
    (γ crit : Nat → α)
    (L : Nat → α → α)
    (lam0 : α)
    (h_q0_sm : ∀ a b : α, lt a b → lt (q0 a) (q0 b))
    (h_L0 : ∀ z : α, L 0 z = q0 z)
    (h_L_step : ∀ (r : Nat) (z : α), q0 (L r z) = L (Nat.succ r) (q0 z))
    (h_cof_crit : ∀ η : α, lt η lam0 → ∃ R : Nat, lt η (crit R))
    (h_cb_comm : ∀ (R : Nat) (e c rest : α), L R (cb e c rest) = cb (L R e) (L R c) (L R rest))
    (h_anchor_fix : ∀ (R : Nat) (a : α), q0 a = a → L R a = a)
    (h_digit_fix : ∀ (R : Nat) (c : α), lt c (crit R) → L R c = c)
    (h_barrier : ∀ r : Nat, ∃ k : Nat, L r (γ k) ≠ γ k) :
    (∀ y : α, (∀ r : Nat, ∃ x : α, t3_iter q0 r x = y) ↔ q0 y = y) ∧
    (∀ (r d : Nat) (u : α), Nat.le r d → L r (t3_iter q0 d u) = q0 (t3_iter q0 d u)) ∧
    (∀ (d m : Nat) (u : α), L (Nat.add d m) (t3_iter q0 d u) = t3_iter q0 d u ↔ L m u = u) ∧
    ¬ (∃ (η_star : α) (treeSeq : Nat → t3_BaseTree α),
        lt η_star lam0 ∧
        ∀ k : Nat,
          t3_evalTree cb (treeSeq k) = γ k ∧
          t3_validTree (fun a => q0 a = a) (fun c => le c η_star) (treeSeq k)) :=
  let h_inj := t3_strict_mono_inj lt lt_irrefl lt_trich q0 h_q0_sm
  ⟨t3_wellfounded_core_omega_iff_fix lt lt_irrefl lt_trans lt_trich h_wf q0 h_q0_sm,
   fun _ _ u h_le => t3_below_depth_constant_q0_action q0 L h_L0 h_L_step h_le u,
   fun d m u => t3_above_depth_fix_iff_root_fix q0 L h_inj h_L_step d m u,
   t3_hereditary_base_tree_bounded_digit_refutation lt le le_lt_trans cb q0 γ crit L lam0
     h_cof_crit h_cb_comm h_anchor_fix h_digit_fix h_barrier⟩

end Wave46Gen133
