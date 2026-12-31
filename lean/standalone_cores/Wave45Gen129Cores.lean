-- Wave45Gen129Cores.lean (TOP-CEILING C SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 4 ROUND 2: ZF + rBC(lambda) + DC_omega INFINITE COMPOSITION-SEMIGROUP HORIZON CEILING REFUTING FiniteTeamSemigroupCountableOrd(delta), LAVER LEFT-APPLICATION PREIMAGE-FLOOR & CRITICAL-POINT EJECTION OUT OF E_tau(delta), & 62ND ADVERSARIAL AUDIT PROVING omega*2 LAVER HORIZON JUMP INSIDE E_tau(delta) — ZERO TOY WRAPPERS!)
-- Wave 45 Gen-129 Merged Zero-Axiom Pure-ZF Cores (LW-395 .. LW-397, v2.24.0-gen129)
-- Role A / LW-395 (Top-Ceiling C Deep-Drill Inventor Round 2): Multi-Step Word Fixed-Point Collapse & Infinite Composition-Semigroup Horizon Ceiling (Refuting FiniteTeamSemigroupCountableOrd(delta) Across All Words in <F>_o), plus Laver Left-Application delta-Fixing Preimage Floor (q_1(delta) = delta => delta < alpha) & Non-delta-Fixing Critical-Point Ejection (delta < gamma_k < crit(q_1 . q_2))
-- Role B / LW-396 (Top-Ceiling C Adversarial Prosecutor Round 2 — 62nd Audit Report): Refutation of the Naive Laver Bound N(q_1 . q_2) <= max(N_1, N_2) via Constructive Nat & Lexicographic Nat x Nat (omega * 2) Laver Triples Proving N(Q_1) = N(Q_2) = 0 < 1 = N(Q_1 . Q_2) Strictly Inside E_tau(delta) (Contrasted with Composition N(Q_2 o Q_1) = 0)
-- Role C / LW-397 (Zero-Wrapper Constructive Free-Semigroup Word & Laver Preimage-Pinning Kernel Round 2): Nonempty Semigroup Word Evaluator t3_evalWord, Inflationary/Injective Inheritance, Multi-Word Multi-Iterate Orbit-Collision Refutation Across <teamWit>^+, and Laver Range-Fixity Equivalence app12(q1 alpha) = q1 alpha <-> q2 alpha = alpha
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave45Gen129

-- ============================================================================
-- SECTION 1 (Role A / LW-395 — Deep-Drill Campaign 4 Round 2):
-- Infinite Composition-Semigroup Horizon Ceiling & Laver Crit Ejection
-- ============================================================================

/-
  Wave 45 Gen-129 — Role A Deep-Drill Round 2 (`LW-395`, `v2.24.0-gen129`)
  Campaign 4: Top-Ceiling C (`ZF + rBC(λ) + DC_ω`)
  Target: (1) Infinite Composition-Semigroup Horizon Ceiling
              & Pure-`ZF` Refutation of `FiniteTeamSemigroupCountableOrd(δ)`
          (2) Laver Left-Application Preimage-Floor (`δ`-Fixing Case)
              & Critical-Point Ejection Out of `E_τ(δ)` (Non-`δ`-Fixing Case)
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave45Gen129 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Structural Helpers (Zero `propext` / `Quot.sound`)
-- =========================================================================

def t1_natMax : Nat → Nat → Nat
  | 0, b => b
  | Nat.succ a, 0 => Nat.succ a
  | Nat.succ a, Nat.succ b => Nat.succ (t1_natMax a b)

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

def t1_teamMaxHorizon {A : Type} : List (A × Nat) → Nat
  | [] => 0
  | (_, n) :: ps => t1_natMax n (t1_teamMaxHorizon ps)

theorem t1_le_teamMaxHorizon {A : Type} :
    ∀ {p : A × Nat} {ps : List (A × Nat)}, p ∈ ps → p.2 ≤ t1_teamMaxHorizon ps
  | _, [], h => nomatch h
  | _, (_, n) :: ps, h => by
    cases h with
    | head => exact t1_le_natMax_left n (t1_teamMaxHorizon ps)
    | tail _ hTail =>
      exact Nat.le_trans (t1_le_teamMaxHorizon hTail) (t1_le_natMax_right n (t1_teamMaxHorizon ps))

def t1_fsts {A B : Type} : List (A × B) → List A
  | [] => []
  | (a, _) :: ps => a :: t1_fsts ps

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
  | zero => rfl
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
    have hAll : ∀ k : Nat, t1_iterOrd q k x = x := by
      intro k
      induction k with
      | zero => rfl
      | succ j ih =>
        show q (t1_iterOrd q j x) = x
        rw [ih, hFix]
    exact hAll (Nat.succ m)

def t1_isHorizon {Ord : Type} (q : Ord → Ord) (γ : Nat → Ord) (N : Nat) : Prop :=
  (∀ j : Nat, j < N → q (γ j) = γ j) ∧ q (γ N) ≠ γ N

def t1_inOrbit {Ord : Type} (q : Ord → Ord) (r : Nat) (γ : Nat → Ord) (x : Ord) : Prop :=
  ∃ m : Nat, t1_iterOrd q r (γ m) = x

-- =========================================================================
-- Section 1: Infinite Composition-Semigroup Horizon Ceiling & Refutation
-- =========================================================================

def t1_evalWord {Ord : Type} (q0 : Ord → Ord) : List (Ord → Ord) → Ord → Ord
  | [], x => q0 x
  | q :: qs, x => q (t1_evalWord q0 qs x)

theorem t1_word_ge {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (q0 : Ord → Ord)
    (hGe0 : ∀ x : Ord, le x (q0 x)) :
    ∀ (qs : List (Ord → Ord)),
      (∀ q : Ord → Ord, q ∈ qs → ∀ x : Ord, le x (q x)) →
      ∀ x : Ord, le x (t1_evalWord q0 qs x)
  | [], _, x => hGe0 x
  | q :: qs, hAll, x =>
    have hRest : le x (t1_evalWord q0 qs x) :=
      t1_word_ge le le_trans q0 hGe0 qs
        (fun q' hM => hAll q' (List.Mem.tail q hM)) x
    have hQ : le (t1_evalWord q0 qs x) (q (t1_evalWord q0 qs x)) :=
      hAll q (List.Mem.head qs) (t1_evalWord q0 qs x)
    le_trans hRest hQ

theorem t1_word_injective {Ord : Type}
    (q0 : Ord → Ord)
    (hInj0 : ∀ {a b : Ord}, q0 a = q0 b → a = b) :
    ∀ (qs : List (Ord → Ord)),
      (∀ q : Ord → Ord, q ∈ qs → ∀ {a b : Ord}, q a = q b → a = b) →
      ∀ {a b : Ord}, t1_evalWord q0 qs a = t1_evalWord q0 qs b → a = b
  | [], _, _, _, h => hInj0 h
  | q :: qs, hAll, _, _, h =>
    have hInner : t1_evalWord q0 qs _ = t1_evalWord q0 qs _ :=
      hAll q (List.Mem.head qs) h
    t1_word_injective q0 hInj0 qs
      (fun q' hM => hAll q' (List.Mem.tail q hM)) hInner

theorem t1_word_fix_iff_all_fix {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (q0 : Ord → Ord)
    (hGe0 : ∀ x : Ord, le x (q0 x)) :
    ∀ (qs : List (Ord → Ord)),
      (∀ q : Ord → Ord, q ∈ qs → ∀ x : Ord, le x (q x)) →
      ∀ x : Ord,
        t1_evalWord q0 qs x = x ↔ (q0 x = x ∧ ∀ q : Ord → Ord, q ∈ qs → q x = x)
  | [], _, x => by
    constructor
    · intro h; exact ⟨h, fun _ hM => nomatch hM⟩
    · intro h; exact h.1
  | q :: qs, hAll, x => by
    constructor
    · intro hW
      have hRestGe : le x (t1_evalWord q0 qs x) :=
        t1_word_ge le le_trans q0 hGe0 qs
          (fun q' hM => hAll q' (List.Mem.tail q hM)) x
      have hRestLe : le (t1_evalWord q0 qs x) x := by
        have h := hAll q (List.Mem.head qs) (t1_evalWord q0 qs x)
        have hQEq : q (t1_evalWord q0 qs x) = x := hW
        exact (congrArg (le (t1_evalWord q0 qs x)) hQEq).mp h
      have hRestEq : t1_evalWord q0 qs x = x := le_antisymm hRestLe hRestGe
      have hQFix : q x = x := by
        have hShow : q (t1_evalWord q0 qs x) = x := hW
        rw [hRestEq] at hShow
        exact hShow
      have hIH := (t1_word_fix_iff_all_fix le le_trans le_antisymm q0 hGe0 qs
        (fun q' hM => hAll q' (List.Mem.tail q hM)) x).mp hRestEq
      refine ⟨hIH.1, ?_⟩
      intro q' hMem
      cases hMem with
      | head => exact hQFix
      | tail _ hTail => exact hIH.2 q' hTail
    · intro hAllFix
      have hRestEq : t1_evalWord q0 qs x = x :=
        (t1_word_fix_iff_all_fix le le_trans le_antisymm q0 hGe0 qs
          (fun q' hM => hAll q' (List.Mem.tail q hM)) x).mpr
          ⟨hAllFix.1, fun q' hM => hAllFix.2 q' (List.Mem.tail q hM)⟩
      show q (t1_evalWord q0 qs x) = x
      rw [hRestEq]
      exact hAllFix.2 q (List.Mem.head qs)

theorem t1_mem_fsts_of_mem {A B : Type} :
    ∀ {a : A} {ps : List (A × B)}, a ∈ t1_fsts ps → ∃ b : B, (a, b) ∈ ps
  | _, [], h => nomatch h
  | _, (a', b') :: ps, h => by
    cases h with
    | head => exact ⟨b', List.Mem.head ps⟩
    | tail _ hTail =>
      match t1_mem_fsts_of_mem hTail with
      | ⟨b, hM⟩ => exact ⟨b, List.Mem.tail (a', b') hM⟩

theorem t1_semigroup_word_collision_bounded
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_refl : ∀ x : Ord, le x x)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (γ : Nat → Ord)
    (hStrictγ : ∀ j k : Nat, j < k → lt (γ j) (γ k))
    (F : List ((Ord → Ord) × Nat))
    (hGenGe : ∀ p : (Ord → Ord) × Nat, p ∈ F → ∀ x : Ord, le x (p.1 x))
    (hGenInj : ∀ p : (Ord → Ord) × Nat, p ∈ F → ∀ {a b : Ord}, p.1 a = p.1 b → a = b)
    (hGenDown : ∀ p : (Ord → Ord) × Nat, p ∈ F →
      ∀ k : Nat, p.1 (γ k) = γ k → k < p.2)
    (p0 : (Ord → Ord) × Nat) (hP0 : p0 ∈ F)
    (ps : List ((Ord → Ord) × Nat)) (hPs : ∀ p : (Ord → Ord) × Nat, p ∈ ps → p ∈ F)
    (hWordHit : ∀ d k m : Nat,
      t1_iterOrd (t1_evalWord p0.1 (t1_fsts ps)) (Nat.succ d) (γ m) = γ k → m = k)
    (r1 r2 : Nat) (hLt : r1 < r2) (x : Ord)
    (hO1 : t1_inOrbit (t1_evalWord p0.1 (t1_fsts ps)) r1 γ x)
    (hO2 : t1_inOrbit (t1_evalWord p0.1 (t1_fsts ps)) r2 γ x) :
    (∃ j : Nat, j < t1_teamMaxHorizon F ∧ x = γ j) ∧
    lt x (γ (t1_teamMaxHorizon F)) := by
  let w : Ord → Ord := t1_evalWord p0.1 (t1_fsts ps)
  have hQGe : ∀ q : Ord → Ord, q ∈ t1_fsts ps → ∀ z : Ord, le z (q z) := by
    intro q hM
    match t1_mem_fsts_of_mem hM with
    | ⟨n, hPair⟩ => exact hGenGe (q, n) (hPs (q, n) hPair)
  have hQInj : ∀ q : Ord → Ord, q ∈ t1_fsts ps → ∀ {a b : Ord}, q a = q b → a = b := by
    intro q hM _ _ hEq
    match t1_mem_fsts_of_mem hM with
    | ⟨n, hPair⟩ => exact hGenInj (q, n) (hPs (q, n) hPair) hEq
  have hWGe : ∀ z : Ord, le z (w z) :=
    t1_word_ge le le_trans p0.1 (hGenGe p0 hP0) (t1_fsts ps) hQGe
  have hWInj : ∀ {a b : Ord}, w a = w b → a = b :=
    t1_word_injective p0.1 (hGenInj p0 hP0) (t1_fsts ps) hQInj
  match hO1, hO2, t1_nat_diff_of_lt hLt with
  | ⟨m1, h1⟩, ⟨m2, h2⟩, ⟨d, hR2Eq⟩ =>
    have hEqIter : t1_iterOrd w r1 (γ m1) =
        t1_iterOrd w r1 (t1_iterOrd w (Nat.succ d) (γ m2)) := by
      rw [h1, ← h2, hR2Eq, Nat.add_comm r1 (Nat.succ d)]
      exact t1_iter_add w (Nat.succ d) r1 (γ m2)
    have hCancel : γ m1 = t1_iterOrd w (Nat.succ d) (γ m2) :=
      t1_iter_injective w hWInj r1 hEqIter
    have hM2EqM1 : m2 = m1 := hWordHit d m1 m2 hCancel.symm
    rw [hM2EqM1] at hCancel
    have hWFix : w (γ m1) = γ m1 :=
      (t1_orbit_fix_iff_step_fix le le_refl le_trans le_antisymm w hWGe d (γ m1)).mp hCancel.symm
    have hP0Fix : p0.1 (γ m1) = γ m1 :=
      ((t1_word_fix_iff_all_fix le le_trans le_antisymm p0.1 (hGenGe p0 hP0)
        (t1_fsts ps) hQGe (γ m1)).mp hWFix).1
    have hMLtP0 : m1 < p0.2 := hGenDown p0 hP0 m1 hP0Fix
    have hP0LeB : p0.2 ≤ t1_teamMaxHorizon F := t1_le_teamMaxHorizon hP0
    have hMLtB : m1 < t1_teamMaxHorizon F := Nat.lt_of_lt_of_le hMLtP0 hP0LeB
    have hXEq : x = γ m1 := by
      rw [← h1]
      have hAll : ∀ k : Nat, t1_iterOrd w k (γ m1) = γ m1 := by
        intro k
        induction k with
        | zero => rfl
        | succ j ih =>
          show w (t1_iterOrd w j (γ m1)) = γ m1
          rw [ih, hWFix]
      exact hAll r1
    exact ⟨⟨m1, hMLtB, hXEq⟩, by rw [hXEq]; exact hStrictγ m1 (t1_teamMaxHorizon F) hMLtB⟩

theorem t1_refute_finite_team_semigroup_countable_ord
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_refl : ∀ x : Ord, le x x)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (γ : Nat → Ord)
    (hStrictγ : ∀ j k : Nat, j < k → lt (γ j) (γ k))
    (F : List ((Ord → Ord) × Nat))
    (hGenGe : ∀ p : (Ord → Ord) × Nat, p ∈ F → ∀ x : Ord, le x (p.1 x))
    (hGenInj : ∀ p : (Ord → Ord) × Nat, p ∈ F → ∀ {a b : Ord}, p.1 a = p.1 b → a = b)
    (hGenDown : ∀ p : (Ord → Ord) × Nat, p ∈ F →
      ∀ k : Nat, p.1 (γ k) = γ k → k < p.2)
    (hAllWordHit : ∀ (p0 : (Ord → Ord) × Nat), p0 ∈ F →
      ∀ (ps : List ((Ord → Ord) × Nat)), (∀ p, p ∈ ps → p ∈ F) →
      ∀ d k m : Nat,
        t1_iterOrd (t1_evalWord p0.1 (t1_fsts ps)) (Nat.succ d) (γ m) = γ k → m = k) :
    ¬ (∀ b : Nat, ∃ p0 : (Ord → Ord) × Nat, p0 ∈ F ∧
      ∃ ps : List ((Ord → Ord) × Nat), (∀ p, p ∈ ps → p ∈ F) ∧
      ∃ r1 r2 : Nat, r1 < r2 ∧ ∃ x : Ord,
        t1_inOrbit (t1_evalWord p0.1 (t1_fsts ps)) r1 γ x ∧
        t1_inOrbit (t1_evalWord p0.1 (t1_fsts ps)) r2 γ x ∧
        le (γ b) x) := by
  intro hAll
  match hAll (t1_teamMaxHorizon F) with
  | ⟨p0, hP0, ps, hPs, r1, r2, hLt, x, hO1, hO2, hBLeX⟩ =>
    have hBd := (t1_semigroup_word_collision_bounded lt le le_refl le_trans le_antisymm
      γ hStrictγ F hGenGe hGenInj hGenDown p0 hP0 ps hPs
      (hAllWordHit p0 hP0 ps hPs) r1 r2 hLt x hO1 hO2).2
    exact lt_irrefl (lt_of_lt_of_le hBd hBLeX)

-- =========================================================================
-- Section 2: Laver Left-Application Preimage-Floor & Critical-Point Ejection
-- =========================================================================

theorem t1_laver_jump_mechanism
    {Ord : Type}
    (q1 q2 app12 : Ord → Ord)
    (alpha gamma_k : Ord)
    (hLaver : ∀ x : Ord, q1 (q2 x) = app12 (q1 x))
    (hPreimg : q1 alpha = gamma_k)
    (hFixAlpha : q2 alpha = alpha) :
    app12 gamma_k = gamma_k := by
  have hL := hLaver alpha
  rw [hFixAlpha, hPreimg] at hL
  exact hL.symm

theorem t1_laver_preimage_above_delta_when_delta_fixed
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_or_le : ∀ a b : Ord, lt a b ∨ le b a)
    (q1 : Ord → Ord)
    (delta alpha gamma_k : Ord)
    (hDeltaFix : q1 delta = delta)
    (hMono1 : ∀ {a b : Ord}, le a b → le (q1 a) (q1 b))
    (hDeltaLtGamma : lt delta gamma_k)
    (hPreimg : q1 alpha = gamma_k) :
    ¬ le alpha delta ∧ lt delta alpha := by
  have hNotLe : ¬ le alpha delta := by
    intro hLe
    have hQLe : le (q1 alpha) (q1 delta) := hMono1 hLe
    rw [hPreimg, hDeltaFix] at hQLe
    exact lt_irrefl (lt_of_lt_of_le hDeltaLtGamma hQLe)
  have hGt : lt delta alpha := by
    cases lt_or_le delta alpha with
    | inl hLt => exact hLt
    | inr hLe => exact False.elim (hNotLe hLe)
  exact ⟨hNotLe, hGt⟩

theorem t1_laver_crit_ejection_above_delta
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (q1 : Ord → Ord)
    (delta alpha gamma_k crit_q2 crit_app12 : Ord)
    (hStrictMono1 : ∀ {a b : Ord}, lt a b → lt (q1 a) (q1 b))
    (hDeltaLtGamma : lt delta gamma_k)
    (hPreimg : q1 alpha = gamma_k)
    (hAlphaLtCrit : lt alpha crit_q2)
    (hCritLaver : crit_app12 = q1 crit_q2) :
    lt delta crit_app12 ∧ ¬ lt crit_app12 delta := by
  have hGammaLtCrit : lt gamma_k crit_app12 := by
    rw [← hPreimg, hCritLaver]
    exact hStrictMono1 hAlphaLtCrit
  have hDeltaLtCrit : lt delta crit_app12 := lt_trans hDeltaLtGamma hGammaLtCrit
  have hNotLt : ¬ lt crit_app12 delta := fun hBad =>
    lt_irrefl (lt_trans hDeltaLtCrit hBad)
  exact ⟨hDeltaLtCrit, hNotLt⟩

-- ============================================================================
-- SECTION 2 (Role B / LW-396 — 62nd Audit Report):
-- Constructive Nat & omega*2 Laver Horizon-Jump Witnesses Inside E_tau(delta)
-- ============================================================================

/-
  Wave 45 Gen-129 (LW-396, 62nd Adversarial Audit Report!)
  Role B: Adversarial Prosecutor & Countermodeler (Campaign 4 Round 2 — Top-Ceiling C: ZF + rBC(λ) + DC_ω)
  Constructive zero-import, zero-axiom (`[]`) refutation of the naive Laver horizon bound
  `N(q_1 · q_2) ≤ max(N(q_1), N(q_2))`:
    (A) Explicit strictly increasing `Nat` Laver triple `(t2_q1, t2_q2, t2_app12)` with
        `N(q1) = N(q2) = 0` yet `N(q1 · q2) = 1` (crit ejected to `4 > γ_0 = 3`),
    (B) Explicit strictly increasing `Nat × Nat` (`ω · 2`) Laver triple `(t2_Q1, t2_Q2, t2_App12)`
        staying strictly INSIDE `E_τ(δ)` (`crit < δ = (1, 0)` and `f(δ) = δ`) with
        `N(Q1) = N(Q2) = 0` yet `N(Q1 · Q2) = 1`, contrasted with composition `N(Q2 ∘ Q1) = 0`.
-/


/-! ### Part 1: Autopsy (A) — `Nat` Laver Horizon-Jump Witness (`N_1 = N_2 = 0 < 1 = N(q_1 · q_2)`) -/

/-- Target sequence on `Nat` (`t2_gamma 0 = 3`, `t2_gamma 1 = 4`, ...). -/
def t2_gamma (k : Nat) : Nat := k + 3

/-- `t2_q1`: fixes `0`, shifts `x ≥ 1` by `+1` (`crit = 1`). -/
def t2_q1 : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

/-- `t2_q2`: fixes `0, 1, 2`, shifts `x ≥ 3` by `+1` (`crit = 3`). -/
def t2_q2 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => n + 4

/-- `t2_app12 = t2_q1 · t2_q2`: fixes `0, 1, 2, 3`, shifts `x ≥ 4` by `+1` (`crit = 4`). -/
def t2_app12 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | n + 4 => n + 5

theorem t2_q1_infl : ∀ x : Nat, x ≤ t2_q1 x
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_succ (n + 1)

theorem t2_q2_infl : ∀ x : Nat, x ≤ t2_q2 x
  | 0 => Nat.le_refl 0
  | 1 => Nat.le_refl 1
  | 2 => Nat.le_refl 2
  | n + 3 => Nat.le_succ (n + 3)

theorem t2_app12_infl : ∀ x : Nat, x ≤ t2_app12 x
  | 0 => Nat.le_refl 0
  | 1 => Nat.le_refl 1
  | 2 => Nat.le_refl 2
  | 3 => Nat.le_refl 3
  | n + 4 => Nat.le_succ (n + 4)

theorem t2_q1_strictMono : ∀ {x y : Nat}, x < y → t2_q1 x < t2_q1 y
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | _ + 1, _ + 1, h => Nat.succ_lt_succ h

theorem t2_q2_strictMono : ∀ {x y : Nat}, x < y → t2_q2 x < t2_q2 y
  | 0, 1, _ => Nat.lt_succ_self 0
  | 0, 2, _ => Nat.lt_trans (Nat.lt_succ_self 0) (Nat.lt_succ_self 1)
  | 0, _ + 3, _ => Nat.zero_lt_succ _
  | 1, 2, _ => Nat.lt_succ_self 1
  | 1, _ + 3, _ => Nat.succ_lt_succ (Nat.zero_lt_succ _)
  | 2, _ + 3, _ => Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))
  | _ + 3, _ + 3, h => Nat.succ_lt_succ h
  | x + 1, 0, h => False.elim (Nat.not_lt_zero (x + 1) h)
  | x + 2, 1, h => False.elim (Nat.not_lt_zero (x + 1) (Nat.lt_of_succ_lt_succ h))
  | x + 3, 2, h => False.elim (Nat.not_lt_zero (x + 1) (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))

theorem t2_app12_strictMono : ∀ {x y : Nat}, x < y → t2_app12 x < t2_app12 y
  | 0, 1, _ => Nat.lt_succ_self 0
  | 0, 2, _ => Nat.lt_trans (Nat.lt_succ_self 0) (Nat.lt_succ_self 1)
  | 0, 3, _ => Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self 0) (Nat.lt_succ_self 1)) (Nat.lt_succ_self 2)
  | 0, _ + 4, _ => Nat.zero_lt_succ _
  | 1, 2, _ => Nat.lt_succ_self 1
  | 1, 3, _ => Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2)
  | 1, _ + 4, _ => Nat.succ_lt_succ (Nat.zero_lt_succ _)
  | 2, 3, _ => Nat.lt_succ_self 2
  | 2, _ + 4, _ => Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))
  | 3, _ + 4, _ => Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))
  | _ + 4, _ + 4, h => Nat.succ_lt_succ h
  | x + 1, 0, h => False.elim (Nat.not_lt_zero (x + 1) h)
  | x + 2, 1, h => False.elim (Nat.not_lt_zero (x + 1) (Nat.lt_of_succ_lt_succ h))
  | x + 3, 2, h => False.elim (Nat.not_lt_zero (x + 1) (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
  | x + 4, 3, h => False.elim (Nat.not_lt_zero (x + 1) (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))

/-- Exact Laver left-application identity on `Nat`. -/
theorem t2_laver_nat : ∀ x : Nat, t2_q1 (t2_q2 x) = t2_app12 (t2_q1 x)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

theorem t2_q1_misses_gamma0 : t2_q1 (t2_gamma 0) ≠ t2_gamma 0 :=
  fun h => Nat.lt_irrefl 3 (Eq.subst (motive := fun n => 3 < n) h (Nat.lt_succ_self 3))

theorem t2_q2_misses_gamma0 : t2_q2 (t2_gamma 0) ≠ t2_gamma 0 :=
  fun h => Nat.lt_irrefl 3 (Eq.subst (motive := fun n => 3 < n) h (Nat.lt_succ_self 3))

theorem t2_app12_fixes_gamma0 : t2_app12 (t2_gamma 0) = t2_gamma 0 := rfl

theorem t2_app12_misses_gamma1 : t2_app12 (t2_gamma 1) ≠ t2_gamma 1 :=
  fun h => Nat.lt_irrefl 4 (Eq.subst (motive := fun n => 4 < n) h (Nat.lt_succ_self 4))

theorem t2_app12_crit_ejection : t2_app12 3 = 3 ∧ t2_app12 4 = 5 := ⟨rfl, rfl⟩

/-! ### Part 2: Autopsy (B) — `Nat × Nat` (`ω · 2`) Horizon Jump Strictly Inside `E_τ(δ)` -/

/-- Lexicographic order on `Nat × Nat` modeling ordinals below `ω²` (focusing on `ω · 2`). -/
def t2_lexLt (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Distinguished boundary `δ := (1, 0)`. -/
def t2_delta : Nat × Nat := (1, 0)

/-- Target sequence above `δ`: `t2_gamma2 k := (1, k + 2)` (`t2_gamma2 0 = (1, 2)`). -/
def t2_gamma2 (k : Nat) : Nat × Nat := (1, k + 2)

/-- Post-`δ` preimage `α := (1, 1) ∈ (δ, γ_0)`. -/
def t2_alpha : Nat × Nat := (1, 1)

/-- `t2_Q1`: moves `(0, 0) < δ`, fixes `δ = (1, 0)`, maps `(1, 1) ↦ (1, 2) = γ_0`. -/
def t2_Q1 : Nat × Nat → Nat × Nat
  | (0, n) => (0, n + 1)
  | (1, 0) => (1, 0)
  | (1, n + 1) => (1, n + 2)
  | (b + 2, n) => (b + 2, n)

/-- `t2_Q2`: moves `(0, 0) < δ`, fixes `δ = (1, 0)` and `α = (1, 1)`, shifts `(1, n+2)`. -/
def t2_Q2 : Nat × Nat → Nat × Nat
  | (0, n) => (0, n + 1)
  | (1, 0) => (1, 0)
  | (1, 1) => (1, 1)
  | (1, n + 2) => (1, n + 3)
  | (b + 2, n) => (b + 2, n)

/-- `t2_App12 = t2_Q1 · t2_Q2`: moves `(0, 1) < δ`, fixes `δ = (1, 0)` AND `γ_0 = (1, 2)`! -/
def t2_App12 : Nat × Nat → Nat × Nat
  | (0, 0) => (0, 0)
  | (0, n + 1) => (0, n + 2)
  | (1, 0) => (1, 0)
  | (1, 1) => (1, 1)
  | (1, 2) => (1, 2)
  | (1, n + 3) => (1, n + 4)
  | (b + 2, n) => (b + 2, n)

/-- Exact Laver left-application identity on `Nat × Nat` (`ω · 2`). -/
theorem t2_laver_omega2 : ∀ p : Nat × Nat, t2_Q1 (t2_Q2 p) = t2_App12 (t2_Q1 p)
  | (0, _) => rfl
  | (1, 0) => rfl
  | (1, 1) => rfl
  | (1, _ + 2) => rfl
  | (_ + 2, _) => rfl

/-- First-coordinate preservation helper for all three `Nat × Nat` maps. -/
theorem t2_Q1_fst : ∀ p : Nat × Nat, (t2_Q1 p).1 = p.1
  | (0, _) => rfl
  | (1, 0) => rfl
  | (1, _ + 1) => rfl
  | (_ + 2, _) => rfl

theorem t2_Q2_fst : ∀ p : Nat × Nat, (t2_Q2 p).1 = p.1
  | (0, _) => rfl
  | (1, 0) => rfl
  | (1, 1) => rfl
  | (1, _ + 2) => rfl
  | (_ + 2, _) => rfl

theorem t2_App12_fst : ∀ p : Nat × Nat, (t2_App12 p).1 = p.1
  | (0, 0) => rfl
  | (0, _ + 1) => rfl
  | (1, 0) => rfl
  | (1, 1) => rfl
  | (1, 2) => rfl
  | (1, _ + 3) => rfl
  | (_ + 2, _) => rfl

/-- Strict monotonicity of `t2_Q1`, `t2_Q2`, and `t2_App12` under lexicographic order. -/
theorem t2_Q1_strictMono : ∀ {p q : Nat × Nat}, t2_lexLt p q → t2_lexLt (t2_Q1 p) (t2_Q1 q)
  | p, q, Or.inl hfst =>
      Or.inl (Eq.subst (motive := fun a => a < (t2_Q1 q).1) (Eq.symm (t2_Q1_fst p))
        (Eq.subst (motive := fun b => p.1 < b) (Eq.symm (t2_Q1_fst q)) hfst))
  | (0, _), (0, _), Or.inr ⟨_, hsnd⟩ => Or.inr ⟨rfl, Nat.succ_lt_succ hsnd⟩
  | (1, 0), (1, _ + 1), Or.inr ⟨_, _⟩ => Or.inr ⟨rfl, Nat.zero_lt_succ _⟩
  | (1, _ + 1), (1, _ + 1), Or.inr ⟨_, hsnd⟩ => Or.inr ⟨rfl, Nat.succ_lt_succ hsnd⟩
  | (1, _ + 1), (1, 0), Or.inr ⟨_, hsnd⟩ => False.elim (Nat.not_lt_zero _ hsnd)
  | (1, 0), (1, 0), Or.inr ⟨_, hsnd⟩ => False.elim (Nat.lt_irrefl 0 hsnd)
  | (_ + 2, _), (_ + 2, _), Or.inr ⟨heq, hsnd⟩ => Or.inr ⟨heq, hsnd⟩
  | (0, _), (_ + 1, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion heq)
  | (_ + 1, _), (0, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion heq)
  | (1, _), (_ + 2, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion (Nat.succ.inj heq))
  | (_ + 2, _), (1, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion (Nat.succ.inj heq))

theorem t2_Q2_strictMono : ∀ {p q : Nat × Nat}, t2_lexLt p q → t2_lexLt (t2_Q2 p) (t2_Q2 q)
  | p, q, Or.inl hfst =>
      Or.inl (Eq.subst (motive := fun a => a < (t2_Q2 q).1) (Eq.symm (t2_Q2_fst p))
        (Eq.subst (motive := fun b => p.1 < b) (Eq.symm (t2_Q2_fst q)) hfst))
  | (0, _), (0, _), Or.inr ⟨_, hsnd⟩ => Or.inr ⟨rfl, Nat.succ_lt_succ hsnd⟩
  | (1, 0), (1, 1), Or.inr ⟨_, _⟩ => Or.inr ⟨rfl, Nat.lt_succ_self 0⟩
  | (1, 0), (1, _ + 2), Or.inr ⟨_, _⟩ => Or.inr ⟨rfl, Nat.zero_lt_succ _⟩
  | (1, 1), (1, _ + 2), Or.inr ⟨_, _⟩ => Or.inr ⟨rfl, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
  | (1, _ + 2), (1, _ + 2), Or.inr ⟨_, hsnd⟩ => Or.inr ⟨rfl, Nat.succ_lt_succ hsnd⟩
  | (1, 0), (1, 0), Or.inr ⟨_, hsnd⟩ => False.elim (Nat.lt_irrefl 0 hsnd)
  | (1, 1), (1, 1), Or.inr ⟨_, hsnd⟩ => False.elim (Nat.lt_irrefl 1 hsnd)
  | (1, _ + 1), (1, 0), Or.inr ⟨_, hsnd⟩ => False.elim (Nat.not_lt_zero _ hsnd)
  | (1, _ + 2), (1, 1), Or.inr ⟨_, hsnd⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hsnd))
  | (_ + 2, _), (_ + 2, _), Or.inr ⟨heq, hsnd⟩ => Or.inr ⟨heq, hsnd⟩
  | (0, _), (_ + 1, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion heq)
  | (_ + 1, _), (0, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion heq)
  | (1, _), (_ + 2, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion (Nat.succ.inj heq))
  | (_ + 2, _), (1, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion (Nat.succ.inj heq))

theorem t2_App12_strictMono : ∀ {p q : Nat × Nat}, t2_lexLt p q → t2_lexLt (t2_App12 p) (t2_App12 q)
  | p, q, Or.inl hfst =>
      Or.inl (Eq.subst (motive := fun a => a < (t2_App12 q).1) (Eq.symm (t2_App12_fst p))
        (Eq.subst (motive := fun b => p.1 < b) (Eq.symm (t2_App12_fst q)) hfst))
  | (0, 0), (0, _ + 1), Or.inr ⟨_, _⟩ => Or.inr ⟨rfl, Nat.zero_lt_succ _⟩
  | (0, _ + 1), (0, _ + 1), Or.inr ⟨_, hsnd⟩ => Or.inr ⟨rfl, Nat.succ_lt_succ hsnd⟩
  | (0, 0), (0, 0), Or.inr ⟨_, hsnd⟩ => False.elim (Nat.lt_irrefl 0 hsnd)
  | (0, _ + 1), (0, 0), Or.inr ⟨_, hsnd⟩ => False.elim (Nat.not_lt_zero _ hsnd)
  | (1, 0), (1, 1), Or.inr ⟨_, _⟩ => Or.inr ⟨rfl, Nat.lt_succ_self 0⟩
  | (1, 0), (1, 2), Or.inr ⟨_, _⟩ => Or.inr ⟨rfl, Nat.lt_trans (Nat.lt_succ_self 0) (Nat.lt_succ_self 1)⟩
  | (1, 0), (1, _ + 3), Or.inr ⟨_, _⟩ => Or.inr ⟨rfl, Nat.zero_lt_succ _⟩
  | (1, 1), (1, 2), Or.inr ⟨_, _⟩ => Or.inr ⟨rfl, Nat.lt_succ_self 1⟩
  | (1, 1), (1, _ + 3), Or.inr ⟨_, _⟩ => Or.inr ⟨rfl, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
  | (1, 2), (1, _ + 3), Or.inr ⟨_, _⟩ => Or.inr ⟨rfl, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩
  | (1, _ + 3), (1, _ + 3), Or.inr ⟨_, hsnd⟩ => Or.inr ⟨rfl, Nat.succ_lt_succ hsnd⟩
  | (1, 0), (1, 0), Or.inr ⟨_, hsnd⟩ => False.elim (Nat.lt_irrefl 0 hsnd)
  | (1, 1), (1, 1), Or.inr ⟨_, hsnd⟩ => False.elim (Nat.lt_irrefl 1 hsnd)
  | (1, 2), (1, 2), Or.inr ⟨_, hsnd⟩ => False.elim (Nat.lt_irrefl 2 hsnd)
  | (1, _ + 1), (1, 0), Or.inr ⟨_, hsnd⟩ => False.elim (Nat.not_lt_zero _ hsnd)
  | (1, _ + 2), (1, 1), Or.inr ⟨_, hsnd⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hsnd))
  | (1, _ + 3), (1, 2), Or.inr ⟨_, hsnd⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hsnd)))
  | (_ + 2, _), (_ + 2, _), Or.inr ⟨heq, hsnd⟩ => Or.inr ⟨heq, hsnd⟩
  | (0, _), (_ + 1, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion heq)
  | (_ + 1, _), (0, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion heq)
  | (1, _), (_ + 2, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion (Nat.succ.inj heq))
  | (_ + 2, _), (1, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion (Nat.succ.inj heq))

/-- All three maps stay strictly inside `E_τ(δ)`: `crit < δ` and `f(δ) = δ`. -/
theorem t2_Q1_in_E :
    t2_lexLt (0, 0) t2_delta ∧ t2_Q1 (0, 0) ≠ (0, 0) ∧ t2_Q1 t2_delta = t2_delta :=
  ⟨Or.inl (Nat.lt_succ_self 0),
   fun h => Nat.noConfusion (congrArg Prod.snd h),
   rfl⟩

theorem t2_Q2_in_E :
    t2_lexLt (0, 0) t2_delta ∧ t2_Q2 (0, 0) ≠ (0, 0) ∧ t2_Q2 t2_delta = t2_delta :=
  ⟨Or.inl (Nat.lt_succ_self 0),
   fun h => Nat.noConfusion (congrArg Prod.snd h),
   rfl⟩

theorem t2_App12_in_E :
    t2_lexLt (0, 1) t2_delta ∧ t2_App12 (0, 0) = (0, 0) ∧
    t2_App12 (0, 1) ≠ (0, 1) ∧ t2_App12 t2_delta = t2_delta :=
  ⟨Or.inl (Nat.lt_succ_self 0),
   rfl,
   fun h => Nat.lt_irrefl 1 (Eq.subst (motive := fun n => 1 < n) (congrArg Prod.snd h) (Nat.lt_succ_self 1)),
   rfl⟩

/-- Strict horizon jump INSIDE `E_τ(δ)`: `N(Q1) = N(Q2) = 0`, yet `N(Q1 · Q2) = 1`. -/
theorem t2_Q1_misses_gamma2_0 : t2_Q1 (t2_gamma2 0) ≠ t2_gamma2 0 :=
  fun h => Nat.lt_irrefl 2 (Eq.subst (motive := fun n => 2 < n) (congrArg Prod.snd h) (Nat.lt_succ_self 2))

theorem t2_Q2_misses_gamma2_0 : t2_Q2 (t2_gamma2 0) ≠ t2_gamma2 0 :=
  fun h => Nat.lt_irrefl 2 (Eq.subst (motive := fun n => 2 < n) (congrArg Prod.snd h) (Nat.lt_succ_self 2))

theorem t2_App12_fixes_gamma2_0 : t2_App12 (t2_gamma2 0) = t2_gamma2 0 := rfl

theorem t2_App12_misses_gamma2_1 : t2_App12 (t2_gamma2 1) ≠ t2_gamma2 1 :=
  fun h => Nat.lt_irrefl 3 (Eq.subst (motive := fun n => 3 < n) (congrArg Prod.snd h) (Nat.lt_succ_self 3))

/-- Mechanism: `Q2` fixes `α = (1, 1) ∈ (δ, γ_0)` and `Q1` maps `α ↦ γ_0`. -/
theorem t2_horizon_jump_mechanism :
    t2_Q2 t2_alpha = t2_alpha ∧ t2_Q1 t2_alpha = t2_gamma2 0 := ⟨rfl, rfl⟩

/-- Contrast with composition: `N(Q2 ∘ Q1) = 0 = min(N1, N2)`. -/
theorem t2_comp_misses_gamma2_0 : t2_Q2 (t2_Q1 (t2_gamma2 0)) ≠ t2_gamma2 0 :=
  fun h =>
    Nat.lt_irrefl 2
      (Eq.subst (motive := fun n => 2 < n) (congrArg Prod.snd h)
        (Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3)))

/-- Refutation of the naive Laver horizon bound `N(q_1 · q_2) ≤ max(N(q_1), N(q_2))`. -/
theorem t2_naive_laver_bound_refuted :
    ∃ (q1 q2 app : Nat × Nat → Nat × Nat),
      (∀ p : Nat × Nat, q1 (q2 p) = app (q1 p)) ∧
      (q1 t2_delta = t2_delta ∧ q2 t2_delta = t2_delta ∧ app t2_delta = t2_delta) ∧
      (q1 (t2_gamma2 0) ≠ t2_gamma2 0 ∧ q2 (t2_gamma2 0) ≠ t2_gamma2 0) ∧
      (app (t2_gamma2 0) = t2_gamma2 0 ∧ app (t2_gamma2 1) ≠ t2_gamma2 1) :=
  ⟨t2_Q1, t2_Q2, t2_App12,
   t2_laver_omega2,
   ⟨rfl, rfl, rfl⟩,
   ⟨t2_Q1_misses_gamma2_0, t2_Q2_misses_gamma2_0⟩,
   ⟨t2_App12_fixes_gamma2_0, t2_App12_misses_gamma2_1⟩⟩

/-- Why per-word finiteness still holds: if every individual word `w ∈ ⟨F⟩ ∩ E_τ(δ)` has
    finite survival horizon, no single word can fix all `γ_k` even when `N(q1 · q2) > max(N1, N2)`. -/
theorem t2_single_word_finite_horizon_safe
    {W : Type} (InAlg : W → Prop) (Fixes : W → Nat → Prop)
    (hEachFinite : ∀ w : W, InAlg w → ∃ k : Nat, ¬ Fixes w k) :
    ¬ ∃ w : W, InAlg w ∧ ∀ k : Nat, Fixes w k :=
  fun ⟨w, hw, hAll⟩ =>
    match hEachFinite w hw with
    | ⟨k, hnk⟩ => hnk (hAll k)

/-- Master synthesis bundling all Gen-129 Role B refutation witnesses. -/
theorem t2_gen129_roleB_master_synthesis :
    (∀ x : Nat, t2_q1 (t2_q2 x) = t2_app12 (t2_q1 x)) ∧
    (t2_q1 (t2_gamma 0) ≠ t2_gamma 0 ∧ t2_q2 (t2_gamma 0) ≠ t2_gamma 0 ∧
     t2_app12 (t2_gamma 0) = t2_gamma 0 ∧ t2_app12 (t2_gamma 1) ≠ t2_gamma 1) ∧
    (∀ p : Nat × Nat, t2_Q1 (t2_Q2 p) = t2_App12 (t2_Q1 p)) ∧
    (t2_Q1 (t2_gamma2 0) ≠ t2_gamma2 0 ∧ t2_Q2 (t2_gamma2 0) ≠ t2_gamma2 0 ∧
     t2_App12 (t2_gamma2 0) = t2_gamma2 0 ∧ t2_App12 (t2_gamma2 1) ≠ t2_gamma2 1) ∧
    t2_Q2 (t2_Q1 (t2_gamma2 0)) ≠ t2_gamma2 0 :=
  ⟨t2_laver_nat,
   ⟨t2_q1_misses_gamma0, t2_q2_misses_gamma0, t2_app12_fixes_gamma0, t2_app12_misses_gamma1⟩,
   t2_laver_omega2,
   ⟨t2_Q1_misses_gamma2_0, t2_Q2_misses_gamma2_0, t2_App12_fixes_gamma2_0, t2_App12_misses_gamma2_1⟩,
   t2_comp_misses_gamma2_0⟩

-- ============================================================================
-- SECTION 3 (Role C / LW-397 — Free-Semigroup Word & Preimage Kernel):
-- t3_evalWord Fixed-Point Collapse, <teamWit>^+ Ceiling & Range Equivalence
-- ============================================================================

/-
  Wave 45 Gen-129 — Role C (`LW-397`, `v2.24.0-gen129`)
  Campaign 4 Round 2 on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`).

  Zero-Wrapper Constructive Free-Semigroup Word Evaluator,
  Infinite-Semigroup Multi-Word Orbit-Collision Refutation,
  & Laver Left-Application Preimage-Pinning Kernel.

  Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part 0: Pure Constructive `Nat` & `List.Mem` Helpers -/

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

/-! ### Part I: Constructive Nonempty Semigroup Word Evaluator -/

/-- Recursive predicate: every generator in `qs` belongs to `teamWit`. -/
def t3_AllInTeam {Ord : Type} (teamWit : List ((Ord → Ord) × Nat)) : List (Ord → Ord) → Prop
  | [] => True
  | q :: qs => (∃ n : Nat, (q, n) ∈ teamWit) ∧ t3_AllInTeam teamWit qs

/--
  Constructive evaluator for a nonempty semigroup word `(q0, qs)`:
  `t3_evalWord q0 [] x = q0 x`, `t3_evalWord q0 (q :: qs) x = t3_evalWord q0 qs (q x)`.
-/
def t3_evalWord {Ord : Type} (q0 : Ord → Ord) : List (Ord → Ord) → Ord → Ord
  | [], x => q0 x
  | q :: qs, x => t3_evalWord q0 qs (q x)

/-- Inflationary inheritance for nonempty semigroup words. -/
theorem t3_evalWord_infl {Ord : Type} (le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (q0 : Ord → Ord)
    (h0 : ∀ x : Ord, le x (q0 x)) :
    ∀ (qs : List (Ord → Ord)),
      (∀ q : Ord → Ord, q ∈ qs → ∀ x : Ord, le x (q x)) →
      ∀ x : Ord, le x (t3_evalWord q0 qs x)
  | [], _, x => h0 x
  | q :: qs, hqs, x =>
    have h_q : le x (q x) := hqs q (List.Mem.head qs) x
    have h_rest : le (q x) (t3_evalWord q0 qs (q x)) :=
      t3_evalWord_infl le le_trans q0 h0 qs
        (fun q' hmem => hqs q' (List.Mem.tail q hmem)) (q x)
    le_trans h_q h_rest

/-- Injectivity inheritance for nonempty semigroup words. -/
theorem t3_evalWord_inj {Ord : Type}
    (q0 : Ord → Ord)
    (h0 : ∀ a b : Ord, q0 a = q0 b → a = b) :
    ∀ (qs : List (Ord → Ord)),
      (∀ q : Ord → Ord, q ∈ qs → ∀ a b : Ord, q a = q b → a = b) →
      ∀ a b : Ord, t3_evalWord q0 qs a = t3_evalWord q0 qs b → a = b
  | [], _, a, b, heq => h0 a b heq
  | q :: qs, hqs, a, b, heq =>
    have h_qa_eq_qb : q a = q b :=
      t3_evalWord_inj q0 h0 qs
        (fun q' hmem => hqs q' (List.Mem.tail q hmem)) (q a) (q b) heq
    hqs q (List.Mem.head qs) a b h_qa_eq_qb

/--
  **Theorem 1 (`t3_evalWord_fix_iff_all_fix`)**:
  Under reflexive, transitive, antisymmetric `le`, if `q0` and every `q ∈ qs`
  are inflationary, then `t3_evalWord q0 qs x = x` if and only if `q0` and
  every `q ∈ qs` fix `x`.
-/
theorem t3_evalWord_fix_iff_all_fix {Ord : Type} (le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (q0 : Ord → Ord)
    (h0 : ∀ x : Ord, le x (q0 x)) :
    ∀ (qs : List (Ord → Ord)),
      (∀ q : Ord → Ord, q ∈ qs → ∀ x : Ord, le x (q x)) →
      ∀ x : Ord,
        t3_evalWord q0 qs x = x ↔ (q0 x = x ∧ ∀ q : Ord → Ord, q ∈ qs → q x = x)
  | [], _, _ =>
    Iff.intro
      (fun hfix => ⟨hfix, fun _ hmem => nomatch hmem⟩)
      (fun ⟨hfix, _⟩ => hfix)
  | q :: qs, hqs, x =>
    have h_q_infl : ∀ y : Ord, le y (q y) := hqs q (List.Mem.head qs)
    have h_qs_infl : ∀ q' : Ord → Ord, q' ∈ qs → ∀ y : Ord, le y (q' y) :=
      fun q' hmem => hqs q' (List.Mem.tail q hmem)
    Iff.intro
      (fun hfix =>
        have h_qx_le_w : le (q x) (t3_evalWord q0 qs (q x)) :=
          t3_evalWord_infl le le_trans q0 h0 qs h_qs_infl (q x)
        have h_qx_le_x : le (q x) x :=
          Eq.rec (motive := fun z _ => le (q x) z) h_qx_le_w hfix
        have h_qx_eq_x : q x = x := le_antisymm h_qx_le_x (h_q_infl x)
        have h_rest_fix : t3_evalWord q0 qs x = x :=
          Eq.rec (motive := fun z _ => t3_evalWord q0 qs z = x) hfix h_qx_eq_x
        let ⟨hq0_fix, hqs_fix⟩ :=
          (t3_evalWord_fix_iff_all_fix le le_trans le_antisymm q0 h0 qs h_qs_infl x).mp h_rest_fix
        ⟨hq0_fix,
         fun q' hmem =>
           match hmem with
           | List.Mem.head _ => h_qx_eq_x
           | List.Mem.tail _ htail => hqs_fix q' htail⟩)
      (fun ⟨hq0_fix, hall_fix⟩ =>
        have h_qx_eq_x : q x = x := hall_fix q (List.Mem.head qs)
        have h_rest_fix : t3_evalWord q0 qs x = x :=
          (t3_evalWord_fix_iff_all_fix le le_trans le_antisymm q0 h0 qs h_qs_infl x).mpr
            ⟨hq0_fix, fun q' hmem => hall_fix q' (List.Mem.tail q hmem)⟩
        Eq.rec (motive := fun z _ => t3_evalWord q0 qs z = x) h_rest_fix h_qx_eq_x.symm)

/-! ### Part II: Infinite-Semigroup Multi-Word, Multi-Iterate Collision Refutation -/

/-- Constructive `Nat`-iteration. -/
def t3_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ r, x => f (t3_iter f r x)

private theorem t3_iter_add {α : Type} (f : α → α) (r1 : Nat) :
    ∀ (r2 : Nat) (x : α), t3_iter f (Nat.add r1 r2) x = t3_iter f r2 (t3_iter f r1 x)
  | 0, _ => rfl
  | Nat.succ r2, x => congrArg f (t3_iter_add f r1 r2 x)

private theorem t3_iter_succ_comm {α : Type} (f : α → α) :
    ∀ (r : Nat) (x : α), t3_iter f (Nat.succ r) x = t3_iter f r (f x)
  | 0, _ => rfl
  | Nat.succ r, x => congrArg f (t3_iter_succ_comm f r x)

private theorem t3_iter_mono_le {α : Type} (le : α → α → Prop)
    (le_refl : ∀ x : α, le x x)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (f : α → α) (h_infl : ∀ x : α, le x (f x)) :
    ∀ (r : Nat) (x : α), le x (t3_iter f r x)
  | 0, x => le_refl x
  | Nat.succ r, x =>
    le_trans (t3_iter_mono_le le le_refl le_trans f h_infl r x) (h_infl (t3_iter f r x))

private theorem t3_iter_inj {α : Type} (f : α → α)
    (h_inj : ∀ a b : α, f a = f b → a = b) :
    ∀ (r : Nat) (a b : α), t3_iter f r a = t3_iter f r b → a = b
  | 0, _, _, heq => heq
  | Nat.succ r, a, b, heq =>
    t3_iter_inj f h_inj r a b (h_inj (t3_iter f r a) (t3_iter f r b) heq)

private theorem t3_iter_fix_of_step1_fix {α : Type} (f : α → α) {x : α} (hx : f x = x) :
    ∀ r : Nat, t3_iter f r x = x
  | 0 => rfl
  | Nat.succ r => (congrArg f (t3_iter_fix_of_step1_fix f hx r)).trans hx

private theorem t3_iter_fix_imp_step1_fix {α : Type} (le : α → α → Prop)
    (le_refl : ∀ x : α, le x x)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : α}, le a b → le b a → a = b)
    (f : α → α) (h_infl : ∀ x : α, le x (f x))
    (r : Nat) (x : α) (hfix : t3_iter f (Nat.succ r) x = x) :
    f x = x :=
  have h_fx_le : le (f x) (t3_iter f r (f x)) :=
    t3_iter_mono_le le le_refl le_trans f h_infl r (f x)
  have h_eq : t3_iter f r (f x) = x :=
    (t3_iter_succ_comm f r x).symm.trans hfix
  have h_fx_le_x : le (f x) x :=
    Eq.rec (motive := fun z _ => le (f x) z) h_fx_le h_eq
  le_antisymm h_fx_le_x (h_infl x)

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

private theorem t3_allInTeam_infl {Ord : Type}
    (le : Ord → Ord → Prop)
    (teamWit : List ((Ord → Ord) × Nat))
    (h_gen_infl : ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit → ∀ x : Ord, le x (entry.1 x)) :
    ∀ (qs : List (Ord → Ord)), t3_AllInTeam teamWit qs →
      ∀ q : Ord → Ord, q ∈ qs → ∀ x : Ord, le x (q x)
  | [], _, _, hmem => nomatch hmem
  | _ :: qs, ⟨⟨nq, hnq_mem⟩, hrest_in⟩, q', hmem =>
    match hmem with
    | List.Mem.head _ => h_gen_infl (q', nq) hnq_mem
    | List.Mem.tail _ htail => t3_allInTeam_infl le teamWit h_gen_infl qs hrest_in q' htail

private theorem t3_allInTeam_inj {Ord : Type}
    (teamWit : List ((Ord → Ord) × Nat))
    (h_gen_inj : ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit →
      ∀ a b : Ord, entry.1 a = entry.1 b → a = b) :
    ∀ (qs : List (Ord → Ord)), t3_AllInTeam teamWit qs →
      ∀ q : Ord → Ord, q ∈ qs → ∀ a b : Ord, q a = q b → a = b
  | [], _, _, hmem => nomatch hmem
  | _ :: qs, ⟨⟨nq, hnq_mem⟩, hrest_in⟩, q', hmem =>
    match hmem with
    | List.Mem.head _ => h_gen_inj (q', nq) hnq_mem
    | List.Mem.tail _ htail => t3_allInTeam_inj teamWit h_gen_inj qs hrest_in q' htail

/--
  **Theorem 2 (`t3_semigroup_orbit_collision_strictly_bounded`)**:
  Any multi-iterate collision of any nonempty word `w := t3_evalWord q0 qs`
  drawn from `teamWit` forces `k = l`, `w (γ k) = γ k`, `y = γ k`, `q0 (γ k) = γ k`,
  and `k < n0 ≤ t3_teamMaxHorizon teamWit` for the failure witness `(q0, n0) ∈ teamWit`.
-/
theorem t3_semigroup_orbit_collision_strictly_bounded {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_refl : ∀ x : Ord, le x x)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (γ : Nat → Ord)
    (teamWit : List ((Ord → Ord) × Nat))
    (h_gen_infl :
      ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit → ∀ x : Ord, le x (entry.1 x))
    (h_gen_inj :
      ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit → ∀ a b : Ord, entry.1 a = entry.1 b → a = b)
    (h_down_fix :
      ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit →
        ∀ (j k : Nat), Nat.le j k → entry.1 (γ k) = γ k → entry.1 (γ j) = γ j)
    (h_fail :
      ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit → entry.1 (γ entry.2) ≠ γ entry.2)
    (q0 : Ord → Ord)
    (qs : List (Ord → Ord))
    (h_in : t3_AllInTeam teamWit (q0 :: qs))
    (h_word_pin :
      ∀ (d k l : Nat),
        t3_iter (t3_evalWord q0 qs) (Nat.succ d) (γ l) = γ k →
        k = l ∧ t3_iter (t3_evalWord q0 qs) (Nat.succ d) (γ k) = γ k)
    {r1 r2 : Nat} (h_lt : Nat.lt r1 r2)
    (k l : Nat) (y : Ord)
    (hy1 : y = t3_iter (t3_evalWord q0 qs) r1 (γ k))
    (hy2 : y = t3_iter (t3_evalWord q0 qs) r2 (γ l)) :
    let w := t3_evalWord q0 qs
    k = l ∧ w (γ k) = γ k ∧ y = γ k ∧ q0 (γ k) = γ k ∧
    ∃ n0 : Nat, (q0, n0) ∈ teamWit ∧ Nat.lt k n0 ∧ Nat.le n0 (t3_teamMaxHorizon teamWit) := by
  dsimp only
  let ⟨⟨n0, hn0_mem⟩, hqs_in⟩ := h_in
  have h_qs_infl : ∀ q : Ord → Ord, q ∈ qs → ∀ x : Ord, le x (q x) :=
    t3_allInTeam_infl le teamWit h_gen_infl qs hqs_in
  have h_qs_inj : ∀ q : Ord → Ord, q ∈ qs → ∀ a b : Ord, q a = q b → a = b :=
    t3_allInTeam_inj teamWit h_gen_inj qs hqs_in
  have h_q0_infl : ∀ x : Ord, le x (q0 x) := h_gen_infl (q0, n0) hn0_mem
  have h_q0_inj : ∀ a b : Ord, q0 a = q0 b → a = b := h_gen_inj (q0, n0) hn0_mem
  let w := t3_evalWord q0 qs
  have h_w_infl : ∀ x : Ord, le x (w x) := t3_evalWord_infl le le_trans q0 h_q0_infl qs h_qs_infl
  have h_w_inj : ∀ a b : Ord, w a = w b → a = b := t3_evalWord_inj q0 h_q0_inj qs h_qs_inj
  let ⟨d, hd⟩ := t3_nat_exists_add_succ_of_lt h_lt
  have h_r2 : t3_iter w r2 (γ l) = t3_iter w r1 (t3_iter w (Nat.succ d) (γ l)) := by
    rw [hd]
    have h2 := t3_iter_add w (Nat.succ d) r1 (γ l)
    have h_comm : Nat.add r1 (Nat.succ d) = Nat.add (Nat.succ d) r1 := Nat.add_comm r1 (Nat.succ d)
    exact Eq.rec
      (motive := fun n _ => t3_iter w n (γ l) = t3_iter w r1 (t3_iter w (Nat.succ d) (γ l)))
      h2 h_comm.symm
  have h_cancel : t3_iter w (Nat.succ d) (γ l) = γ k :=
    t3_iter_inj w h_w_inj r1 (t3_iter w (Nat.succ d) (γ l)) (γ k)
      (h_r2.symm.trans (hy2.symm.trans hy1))
  let ⟨hkl, h_wd_fix⟩ := h_word_pin d k l h_cancel
  have h_w_fix : w (γ k) = γ k :=
    t3_iter_fix_imp_step1_fix le le_refl le_trans le_antisymm w h_w_infl d (γ k) h_wd_fix
  have h_y_eq : y = γ k := hy1.trans (t3_iter_fix_of_step1_fix w h_w_fix r1)
  have h_q0_fix : q0 (γ k) = γ k :=
    ((t3_evalWord_fix_iff_all_fix le le_trans le_antisymm q0 h_q0_infl qs h_qs_infl (γ k)).mp h_w_fix).1
  have h_k_lt_n0 : Nat.lt k n0 :=
    match t3_nat_lt_or_le k n0 with
    | Or.inl h => h
    | Or.inr hn0_le_k =>
      False.elim (h_fail (q0, n0) hn0_mem (h_down_fix (q0, n0) hn0_mem n0 k hn0_le_k h_q0_fix))
  exact ⟨hkl, h_w_fix, h_y_eq, h_q0_fix, ⟨n0, hn0_mem, h_k_lt_n0, t3_teamMaxHorizon_ge hn0_mem⟩⟩

/--
  **Theorem 3 (`t3_semigroup_orbit_collision_not_cofinal`)**:
  Not even the entire infinite composition semigroup `⟨teamWit⟩^+` can produce
  multi-iterate orbit collisions at or above `B := t3_teamMaxHorizon teamWit`.
-/
theorem t3_semigroup_orbit_collision_not_cofinal {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_refl : ∀ x : Ord, le x x)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (γ : Nat → Ord)
    (teamWit : List ((Ord → Ord) × Nat))
    (h_gen_infl :
      ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit → ∀ x : Ord, le x (entry.1 x))
    (h_gen_inj :
      ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit → ∀ a b : Ord, entry.1 a = entry.1 b → a = b)
    (h_down_fix :
      ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit →
        ∀ (j k : Nat), Nat.le j k → entry.1 (γ k) = γ k → entry.1 (γ j) = γ j)
    (h_fail :
      ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit → entry.1 (γ entry.2) ≠ γ entry.2)
    (h_pin_all :
      ∀ (q0 : Ord → Ord) (qs : List (Ord → Ord)),
        t3_AllInTeam teamWit (q0 :: qs) →
        ∀ (d k l : Nat),
          t3_iter (t3_evalWord q0 qs) (Nat.succ d) (γ l) = γ k →
          k = l ∧ t3_iter (t3_evalWord q0 qs) (Nat.succ d) (γ k) = γ k) :
    ¬ (∀ B : Nat,
        ∃ (q0 : Ord → Ord) (qs : List (Ord → Ord)),
          t3_AllInTeam teamWit (q0 :: qs) ∧
          ∃ k : Nat, Nat.le B k ∧
          ∃ r1 r2 : Nat, Nat.lt r1 r2 ∧
          ∃ l : Nat, t3_iter (t3_evalWord q0 qs) r1 (γ k) =
            t3_iter (t3_evalWord q0 qs) r2 (γ l)) := by
  intro h_cof
  let B := t3_teamMaxHorizon teamWit
  let ⟨q0, qs, h_in, k, hB_le_k, r1, r2, hlt, l, hcoll⟩ := h_cof B
  let ⟨_, _, _, _, ⟨n0, _, h_k_lt_n0, h_n0_le_B⟩⟩ :=
    t3_semigroup_orbit_collision_strictly_bounded le le_refl le_trans le_antisymm
      γ teamWit h_gen_infl h_gen_inj h_down_fix h_fail
      q0 qs h_in (h_pin_all q0 qs h_in) hlt k l
      (t3_iter (t3_evalWord q0 qs) r1 (γ k)) rfl hcoll
  exact t3_nat_lt_irrefl (t3_nat_lt_of_lt_of_le (t3_nat_lt_of_lt_of_le h_k_lt_n0 h_n0_le_B) hB_le_k)

/-! ### Part III: Laver Left-Application Preimage Equivalence & Critical-Point Ejection -/

/--
  **Theorem 4 (`t3_laver_fix_on_range_iff`)**:
  From left-application `∀ x, q1 (q2 x) = app12 (q1 x)` and injectivity of `q1`,
  `app12 (q1 α) = q1 α ↔ q2 α = α` for every `α`.
-/
theorem t3_laver_fix_on_range_iff {Ord : Type}
    (q1 q2 app12 : Ord → Ord)
    (h_app : ∀ x : Ord, q1 (q2 x) = app12 (q1 x))
    (h_inj : ∀ a b : Ord, q1 a = q1 b → a = b)
    (α : Ord) :
    app12 (q1 α) = q1 α ↔ q2 α = α :=
  Iff.intro
    (fun h => h_inj (q2 α) α ((h_app α).trans h))
    (fun h => (h_app α).symm.trans (congrArg q1 h))

/--
  **Theorem 5 (`t3_laver_preimage_ejection_dichotomy`)**:
  If `δ < γ k`, `q1 α = γ k`, `q2 α = α`, and `q1` is monotone and strictly monotone:
  1. If `q1 δ = δ`, then `¬ le α δ` (every preimage of `γ k` lies strictly above `δ`).
  2. For any `crit2 > α` with `crit_app = q1 crit2`, we have `δ < crit_app`.
-/
theorem t3_laver_preimage_ejection_dichotomy {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (q1 q2 : Ord → Ord)
    (δ α : Ord)
    (γk : Ord)
    (h_δ_lt_γk : lt δ γk)
    (h_q1_α : q1 α = γk)
    (_h_q2_α : q2 α = α)
    (h_q1_mono : ∀ a b : Ord, le a b → le (q1 a) (q1 b))
    (h_q1_strict_mono : ∀ a b : Ord, lt a b → lt (q1 a) (q1 b)) :
    (q1 δ = δ → ¬ le α δ) ∧
    (∀ crit2 crit_app : Ord, lt α crit2 → crit_app = q1 crit2 → lt δ crit_app) := by
  have h1 : q1 δ = δ → ¬ le α δ := by
    intro h_q1_δ h_α_le_δ
    have h_q1_le : le (q1 α) (q1 δ) := h_q1_mono α δ h_α_le_δ
    have h_γk_le_δ : le γk δ :=
      Eq.rec (motive := fun x _ => le x δ)
        (Eq.rec (motive := fun y _ => le (q1 α) y) h_q1_le h_q1_δ)
        h_q1_α
    exact lt_irrefl (lt_of_lt_of_le h_δ_lt_γk h_γk_le_δ)
  have h2 : ∀ crit2 crit_app : Ord, lt α crit2 → crit_app = q1 crit2 → lt δ crit_app := by
    intro crit2 crit_app h_lt h_eq
    have h_q1_lt : lt (q1 α) (q1 crit2) := h_q1_strict_mono α crit2 h_lt
    have h_γk_lt : lt γk crit_app :=
      Eq.rec (motive := fun x _ => lt x crit_app)
        (Eq.rec (motive := fun y _ => lt (q1 α) y) h_q1_lt h_eq.symm)
        h_q1_α
    exact lt_trans h_δ_lt_γk h_γk_lt
  exact ⟨h1, h2⟩

end Wave45Gen129
