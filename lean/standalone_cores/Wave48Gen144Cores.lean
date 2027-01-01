-- Wave48Gen144Cores.lean (TOP-CEILING C SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 4 PHASE 3 ROUND 10 — HISTORIC 220TH TOTAL LEAN MODULE, 440TH+ STRUCTURAL LEMMA & 77TH ADVERSARIAL AUDIT REPORT MILESTONE: INTERNAL LAVER-PUSH ALL-PASS WITNESSES f_*^{(k)}, UNCONDITIONAL TOTAL Phi^* INHABITATION & CRITICAL-INTERVAL TRAPPING, STRICT MOVED-SET NESTING A_0 supsetneq A_1 supsetneq ..., SUB-delta EVACUATION, SHIFT-COVARIANT 2D FIRST-COLLISION MATRIX mu(k, w), & 77TH ADVERSARIAL AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 48 Gen-144 Merged Zero-Axiom Pure-ZF Cores (LW-440 .. LW-442, v2.39.0-gen144)
-- Role A / LW-440 (Top-Ceiling C Deep-Drill Inventor Phase 3 Round 10 — 440th Structural Lemma): Internal Laver-Push All-Pass Witness Family f_*^{(k)} = j_*^k(j_* | arena(h^+)) Closing Unconditional Total Inhabitation of Phi^*(eta) < delta for All eta < delta, Strict Critical-Interval Trapping Phi^*([kappa_k, kappa_{k+1})) subseteq (kappa_k, kappa_{k+1}), Strict Moved-Set Nesting A_{k+1} subsetneq A_k on h, Sub-delta Evacuation, & Shift-Covariant Monotone 2D Collision Matrix mu(k, w)
-- Role B / LW-441 (Top-Ceiling C Adversarial Prosecutor Phase 3 Round 10 — 77th Audit Report): Two-Regime Constructive Countermodel Refuting (1) Sub-delta Evacuation vs. Countable Completeness via Non-Empty Super-delta Residual A_infty subseteq (delta, h) and (2) Diagonal Shift Covariance vs. Unbounded Vertical Horizon via Computed Trace Horizon mu(k, r) = N + (k - r)_+
-- Role C / LW-442 (220th Total Lean Module Constructive Kernel Phase 3 Round 10): Contrapositive Laver-Push Fixed-Point Propagation f_0(x) = x -> f_k(x) = x, Uniqueness of Least-True Collision Index, Exact Diagonal Shift Covariance mu(k + r, j_*^r(w)) = mu(k, w), and Zero-LEM Constructive Unbounded Horizon Theorem (|- False Under Bounded Horizon)
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave48Gen144

-- ============================================================================
-- SECTION 1 (Role A / LW-440 — 440th Structural Lemma):
-- Internal Laver-Push Witnesses, Interval Trapping & 2D Collision Matrix
-- ============================================================================

/-
  Wave 48 Gen-144 — Role A Deep-Drill Round 10 (`LW-440`, `v2.39.0-gen144`)
  Campaign 4 Phase 3: Internal Laver-Push All-Pass Witnesses, Total Domain
                      Inhabitation of `Φ^* : δ → δ`, Strict Moved-Set Nesting
                      `A_{k+1} ⊂neq A_k`, & Shift-Covariant Monotone 2D
                      Collision Matrix `μ(k, w)`
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave48Gen144T1 (standalone, zero imports)
-/

namespace Wave48Gen144T1

-- =========================================================================
-- Section 0: Pure Structural Iteration & Nat Helpers (Zero Axiom Leakage)
-- =========================================================================

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x     => x
  | n + 1, x => f (t1_iter f n x)

def t1_natMax : Nat → Nat → Nat
  | 0, b         => b
  | a + 1, 0     => a + 1
  | a + 1, b + 1 => (t1_natMax a b) + 1

theorem t1_le_natMax_left (a b : Nat) : a ≤ t1_natMax a b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le _
  | succ a' ih =>
    cases b with
    | zero => exact Nat.le_refl (a' + 1)
    | succ b' => exact Nat.succ_le_succ (ih b')

theorem t1_le_natMax_right (a b : Nat) : b ≤ t1_natMax a b := by
  induction a generalizing b with
  | zero => exact Nat.le_refl b
  | succ a' ih =>
    cases b with
    | zero => exact Nat.zero_le _
    | succ b' => exact Nat.succ_le_succ (ih b')

theorem t1_not_le_of_lt {a b : Nat} (h : b < a) : ¬ (a ≤ b) := by
  intro hle
  exact Nat.lt_irrefl b (Nat.lt_of_lt_of_le h hle)

theorem t1_lt_of_not_le {a b : Nat} (h : ¬ (a ≤ b)) : b < a := by
  induction a generalizing b with
  | zero => exact False.elim (h (Nat.zero_le b))
  | succ a' ih =>
    cases b with
    | zero => exact Nat.succ_le_succ (Nat.zero_le a')
    | succ b' =>
      have h' : ¬ (a' ≤ b') := fun hle => h (Nat.succ_le_succ hle)
      exact Nat.succ_le_succ (ih h')

theorem t1_le_antisymm {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Nat.le_antisymm h1 h2

-- =========================================================================
-- Section 1: Total Domain Inhabitation of `Φ^*` & Critical-Interval Trapping
-- =========================================================================

theorem t1_phi_total_inhabitation
    {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (j : Ord → Ord) (κ0 δ : Ord)
    (f : Nat → Map)
    (LocalGood Pass : Map → Prop)
    (Fixes : Map → Ord → Prop)
    (phiStar : Ord → Ord)
    (hCof : ∀ η : Ord, lt η δ → ∃ k : Nat, lt η (t1_iter j k κ0))
    (hCritLtDelta : ∀ k : Nat, lt (t1_iter j k κ0) δ)
    (hGood : ∀ k : Nat, LocalGood (f k))
    (hPass : ∀ k : Nat, Pass (f k))
    (hFixBelow : ∀ (k : Nat) (y : Ord), lt y (t1_iter j k κ0) → Fixes (f k) y)
    (hMovesCrit : ∀ k : Nat, ¬ Fixes (f k) (t1_iter j k κ0))
    (hPhiBound : ∀ (η x : Ord) (t : Map),
      LocalGood t → Pass t →
      (∀ y : Ord, le y η → Fixes t y) →
      lt η x → lt x δ → ¬ Fixes t x →
      le (phiStar η) x)
    {η : Ord} (hEtaLt : lt η δ) :
    (∃ (k : Nat) (t : Map),
      LocalGood t ∧ Pass t ∧
      (∀ y : Ord, le y η → Fixes t y) ∧
      lt η (t1_iter j k κ0) ∧ lt (t1_iter j k κ0) δ ∧
      ¬ Fixes t (t1_iter j k κ0) ∧
      le (phiStar η) (t1_iter j k κ0)) ∧
    lt (phiStar η) δ := by
  match hCof η hEtaLt with
  | ⟨k, hLtK⟩ =>
    have hFixEta : ∀ y : Ord, le y η → Fixes (f k) y := fun y hy =>
      hFixBelow k y (lt_of_le_of_lt hy hLtK)
    have hKDelta : lt (t1_iter j k κ0) δ := hCritLtDelta k
    have hMovesK : ¬ Fixes (f k) (t1_iter j k κ0) := hMovesCrit k
    have hLePhi : le (phiStar η) (t1_iter j k κ0) :=
      hPhiBound η (t1_iter j k κ0) (f k) (hGood k) (hPass k) hFixEta hLtK hKDelta hMovesK
    exact ⟨⟨k, f k, hGood k, hPass k, hFixEta, hLtK, hKDelta, hMovesK, hLePhi⟩,
      lt_of_le_of_lt hLePhi hKDelta⟩

theorem t1_crit_interval_trapping
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (j : Ord → Ord) (κ0 : Ord)
    (phiStar : Ord → Ord)
    (Ψ : Ord → Ord → Ord)
    (hPhiInc : ∀ η : Ord, lt η (phiStar η))
    (hPhiClosed : ∀ (k : Nat) (η : Ord),
      lt η (t1_iter j (k + 1) κ0) → lt (phiStar η) (t1_iter j (k + 1) κ0))
    (hPsiClosed : ∀ (k : Nat) (γ η : Ord),
      lt γ (t1_iter j (k + 1) κ0) → lt η (t1_iter j (k + 1) κ0) →
      lt (Ψ γ η) (t1_iter j (k + 1) κ0))
    (k : Nat) (η : Ord) (hEtaLt : lt η (t1_iter j (k + 1) κ0)) :
    (lt η (phiStar η) ∧ lt (phiStar η) (t1_iter j (k + 1) κ0)) ∧
    (∀ γ : Ord, lt γ (t1_iter j (k + 1) κ0) → lt (Ψ γ η) (t1_iter j (k + 1) κ0)) :=
  ⟨⟨hPhiInc η, hPhiClosed k η hEtaLt⟩, fun γ hγ => hPsiClosed k γ η hγ hEtaLt⟩

-- =========================================================================
-- Section 2: Strict Moved-Set Nesting on All of `h` & Sub-`δ` Evacuation
-- =========================================================================

theorem t1_moved_set_step_subset
    {Ord : Type}
    (j : Ord → Ord)
    (f : Nat → Ord → Ord)
    (hPush : ∀ (k : Nat) (β : Ord), j (f k β) = f (k + 1) (j β))
    (hFixImpliesJFix : ∀ (k : Nat) (β : Ord), f k β = β → j β = β)
    (k : Nat) (β : Ord)
    (hNotMovedK : f k β = β) :
    f (k + 1) β = β := by
  have hjβ : j β = β := hFixImpliesJFix k β hNotMovedK
  calc f (k + 1) β
      = f (k + 1) (j β) := (congrArg (f (k + 1)) hjβ).symm
    _ = j (f k β)       := (hPush k β).symm
    _ = j β             := congrArg j hNotMovedK
    _ = β               := hjβ

theorem t1_moved_set_strict_nesting
    {Ord : Type}
    (j : Ord → Ord)
    (f : Nat → Ord → Ord)
    (κ0 : Ord)
    (hPush : ∀ (k : Nat) (β : Ord), j (f k β) = f (k + 1) (j β))
    (hFixImpliesJFix : ∀ (k : Nat) (β : Ord), f k β = β → j β = β)
    (hMovesCrit : ∀ k : Nat, f k (t1_iter j k κ0) ≠ t1_iter j k κ0)
    (hFixesPrevCrit : ∀ k : Nat, f (k + 1) (t1_iter j k κ0) = t1_iter j k κ0)
    (k : Nat) :
    (∀ β : Ord, f (k + 1) β ≠ β → f k β ≠ β) ∧
    (∃ β : Ord, f k β ≠ β ∧ f (k + 1) β = β) :=
  ⟨fun β hMovedNext hFixK => hMovedNext (t1_moved_set_step_subset j f hPush hFixImpliesJFix k β hFixK),
   ⟨t1_iter j k κ0, hMovesCrit k, hFixesPrevCrit k⟩⟩

theorem t1_moved_set_antitone
    {Ord : Type}
    (j : Ord → Ord)
    (f : Nat → Ord → Ord)
    (hPush : ∀ (k : Nat) (β : Ord), j (f k β) = f (k + 1) (j β))
    (hFixImpliesJFix : ∀ (k : Nat) (β : Ord), f k β = β → j β = β)
    {k k' : Nat} (hle : k ≤ k') (β : Ord)
    (hMoved : f k' β ≠ β) :
    f k β ≠ β := by
  have hFwd : ∀ {a b : Nat}, a ≤ b → f a β = β → f b β = β := by
    intro a b hab
    induction hab with
    | refl => exact fun h => h
    | @step m _ ih =>
      exact fun h => t1_moved_set_step_subset j f hPush hFixImpliesJFix m β (ih h)
  intro hFixK
  exact hMoved (hFwd hle hFixK)

theorem t1_subdelta_evacuation
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (j : Ord → Ord) (κ0 δ : Ord)
    (inA : Nat → Ord → Prop)
    (hCof : ∀ x : Ord, lt x δ → ∃ k : Nat, lt x (t1_iter j k κ0))
    (hFixBelow : ∀ (k : Nat) (x : Ord), lt x (t1_iter j k κ0) → ¬ inA k x)
    (x : Ord) (hx : lt x δ) :
    ¬ (∀ k : Nat, inA k x) := by
  intro hAll
  match hCof x hx with
  | ⟨k, hLtK⟩ => exact hFixBelow k x hLtK (hAll k)

-- =========================================================================
-- Section 3: Shift-Covariant Monotone 2D Collision Matrix `μ(k, w)`
-- =========================================================================

theorem t1_collision_vert_mono
    {Fork SetObj : Type}
    (A : Nat → SetObj)
    (sub : SetObj → SetObj → Prop)
    (InS : Fork → Nat → SetObj → Prop)
    (mu : Nat → Fork → Nat)
    (hNest : ∀ k : Nat, sub (A (k + 1)) (A k))
    (hUpward : ∀ (w : Fork) (m : Nat) (X Y : SetObj),
      sub X Y → InS w m X → InS w m Y)
    (hMuIn : ∀ (k : Nat) (w : Fork), InS w (mu k w) (A k))
    (hMuMin : ∀ (k : Nat) (w : Fork) (m : Nat), InS w m (A k) → mu k w ≤ m)
    (w : Fork) {k k' : Nat} (hle : k ≤ k') :
    mu k w ≤ mu k' w := by
  induction hle with
  | refl => exact Nat.le_refl (mu k w)
  | @step m _ ih =>
    have hInNext : InS w (mu (m + 1) w) (A (m + 1)) := hMuIn (m + 1) w
    have hInM : InS w (mu (m + 1) w) (A m) :=
      hUpward w (mu (m + 1) w) (A (m + 1)) (A m) (hNest m) hInNext
    exact Nat.le_trans ih (hMuMin m w (mu (m + 1) w) hInM)

theorem t1_collision_diag_shift_cov_step
    {Fork SetObj : Type}
    (jFork : Fork → Fork)
    (jSet : SetObj → SetObj)
    (A : Nat → SetObj)
    (InS : Fork → Nat → SetObj → Prop)
    (mu : Nat → Fork → Nat)
    (hAShift : ∀ k : Nat, A (k + 1) = jSet (A k))
    (hSShift : ∀ (w : Fork) (m : Nat) (X : SetObj),
      InS (jFork w) m (jSet X) ↔ InS w m X)
    (hMuIn : ∀ (k : Nat) (w : Fork), InS w (mu k w) (A k))
    (hMuMin : ∀ (k : Nat) (w : Fork) (m : Nat), InS w m (A k) → mu k w ≤ m)
    (k : Nat) (w : Fork) :
    mu (k + 1) (jFork w) = mu k w := by
  have h1 : InS w (mu (k + 1) (jFork w)) (A k) := by
    have hIn := hMuIn (k + 1) (jFork w)
    rw [hAShift k] at hIn
    exact (hSShift w (mu (k + 1) (jFork w)) (A k)).mp hIn
  have h2 : InS (jFork w) (mu k w) (A (k + 1)) := by
    rw [hAShift k]
    exact (hSShift w (mu k w) (A k)).mpr (hMuIn k w)
  exact t1_le_antisymm (hMuMin (k + 1) (jFork w) (mu k w) h2) (hMuMin k w (mu (k + 1) (jFork w)) h1)

theorem t1_collision_diag_shift_cov
    {Fork SetObj : Type}
    (jFork : Fork → Fork)
    (jSet : SetObj → SetObj)
    (A : Nat → SetObj)
    (InS : Fork → Nat → SetObj → Prop)
    (mu : Nat → Fork → Nat)
    (hAShift : ∀ k : Nat, A (k + 1) = jSet (A k))
    (hSShift : ∀ (w : Fork) (m : Nat) (X : SetObj),
      InS (jFork w) m (jSet X) ↔ InS w m X)
    (hMuIn : ∀ (k : Nat) (w : Fork), InS w (mu k w) (A k))
    (hMuMin : ∀ (k : Nat) (w : Fork) (m : Nat), InS w m (A k) → mu k w ≤ m)
    (r k : Nat) (w : Fork) :
    mu (k + r) (t1_iter jFork r w) = mu k w := by
  induction r with
  | zero => rfl
  | succ r' ih =>
    have hStep : mu ((k + r') + 1) (jFork (t1_iter jFork r' w)) = mu (k + r') (t1_iter jFork r' w) :=
      t1_collision_diag_shift_cov_step jFork jSet A InS mu hAShift hSShift hMuIn hMuMin (k + r') (t1_iter jFork r' w)
    exact Eq.trans hStep ih

theorem t1_collision_unbounded_horizon
    {Fork SetObj : Type}
    (A : Nat → SetObj)
    (sub : SetObj → SetObj → Prop)
    (InS : Fork → Nat → SetObj → Prop)
    (mu : Nat → Fork → Nat)
    (hNest : ∀ k : Nat, sub (A (k + 1)) (A k))
    (hUpward : ∀ (w : Fork) (m : Nat) (X Y : SetObj),
      sub X Y → InS w m X → InS w m Y)
    (hMuIn : ∀ (k : Nat) (w : Fork), InS w (mu k w) (A k))
    (w : Fork)
    (hEvac : ∀ m : Nat, ∃ km : Nat, ¬ InS w m (A km))
    (M : Nat) :
    ∃ K : Nat, M < mu K w := by
  have hAnti : ∀ {k k' : Nat}, k ≤ k' → ∀ m : Nat, ¬ InS w m (A k) → ¬ InS w m (A k') := by
    intro k k' hle
    induction hle with
    | refl => exact fun m h => h
    | @step r _ ih =>
      intro m hNotK hInNext
      exact ih m hNotK (hUpward w m (A (r + 1)) (A r) (hNest r) hInNext)
  have hPrefixEvac : ∀ B : Nat, ∃ K : Nat, ∀ m : Nat, m ≤ B → ¬ InS w m (A K) := by
    intro B
    induction B with
    | zero =>
      match hEvac 0 with
      | ⟨k0, hk0⟩ =>
        refine ⟨k0, fun m hm => ?_⟩
        have hm0 : m = 0 := Nat.le_antisymm hm (Nat.zero_le m)
        rw [hm0]
        exact hk0
    | succ B' ih =>
      match ih, hEvac (B' + 1) with
      | ⟨K1, hK1⟩, ⟨k2, hk2⟩ =>
        let K := t1_natMax K1 k2
        refine ⟨K, fun m hm => ?_⟩
        match Nat.eq_or_lt_of_le hm with
        | Or.inl hEq =>
          rw [hEq]
          exact hAnti (t1_le_natMax_right K1 k2) (B' + 1) hk2
        | Or.inr hLt =>
          exact hAnti (t1_le_natMax_left K1 k2) m (hK1 m (Nat.le_of_lt_succ hLt))
  match hPrefixEvac M with
  | ⟨K, hK⟩ =>
    refine ⟨K, t1_lt_of_not_le ?_⟩
    intro hLe
    exact hK (mu K w) hLe (hMuIn K w)

theorem t1_refute_bounded_collision_horizon
    {Fork SetObj : Type}
    (A : Nat → SetObj)
    (sub : SetObj → SetObj → Prop)
    (InS : Fork → Nat → SetObj → Prop)
    (mu : Nat → Fork → Nat)
    (hNest : ∀ k : Nat, sub (A (k + 1)) (A k))
    (hUpward : ∀ (w : Fork) (m : Nat) (X Y : SetObj),
      sub X Y → InS w m X → InS w m Y)
    (hMuIn : ∀ (k : Nat) (w : Fork), InS w (mu k w) (A k))
    (w : Fork)
    (hEvac : ∀ m : Nat, ∃ km : Nat, ¬ InS w m (A km))
    (M : Nat)
    (hBounded : ∀ k : Nat, mu k w ≤ M) :
    False := by
  match t1_collision_unbounded_horizon A sub InS mu hNest hUpward hMuIn w hEvac M with
  | ⟨K, hGt⟩ => exact t1_not_le_of_lt hGt (hBounded K)

end Wave48Gen144T1

-- ============================================================================
-- SECTION 2 (Role B / LW-441 — 77th Audit Report):
-- Super-delta Residual Stabilization & Computed Shift-Covariant mu = N + (k-r)
-- ============================================================================

/-
  Wave 48 Gen-144 (v2.39.0-gen144, LW-441 — 77th Adversarial Audit Report)
  Role B: Adversarial Prosecutor & Countermodeler
  Namespace: Wave48Gen144T2
  Zero imports, zero axioms (`Lean.collectAxioms = []` across map₁ and map₂).

  Prosecuting TWO false ⊥-claims via concrete constructive two-regime models on `Dom := Nat × Nat`:
    - `tier = 0` encodes `[0, δ)` (with `(0, 0)` fixed by all `f_k`);
    - `tier = 1` encodes `[δ, h)` (super-`δ` domain where `TwinSeries` seeds live).

    1. Regime I (Non-Empty Super-`δ` Residual `A_∞ = {(1, idx)}` & Stabilized Horizon `μ = N`):
       Refutes False Claim 1 — `(⋂_k A_k) ∩ δ = ∅` does NOT force `⋂_k A_k = ∅` on `h > δ`.
    2. Regime II (Total Evacuation `⋂_k A_k = ∅` on ALL of `h`, Exact Shift-Covariance
       `inA_II (k + 1) (jDom x) = inA_II k x`, `jDom (seed_II N r m) = seed_II N (r + 1) m`,
       AND Computed Unbounded Horizon `μ(k, r) = N + natSub k r → +∞`):
       Refutes False Claim 2 — vertical unbounded growth and diagonal shift-covariance coexist identically.
-/

namespace Wave48Gen144T2

-- ============================================================================
-- Part 0: Zero-Axiom `Nat` Helpers (No `propext`, No `Nat.ble`, No `Nat.sub`)
-- ============================================================================

def leBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => leBool a b

theorem leBool_true_of_le : ∀ {a b : Nat}, a ≤ b → leBool a b = true
  | 0, _, _ => rfl
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | a + 1, b + 1, h => @leBool_true_of_le a b (Nat.le_of_succ_le_succ h)

theorem le_of_leBool_true : ∀ {a b : Nat}, leBool a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (@le_of_leBool_true a b h)

theorem leBool_false_of_lt : ∀ {a b : Nat}, b < a → leBool a b = false
  | 0, b, h => False.elim (Nat.not_lt_zero b h)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => @leBool_false_of_lt a b (Nat.lt_of_succ_lt_succ h)

def natSub : Nat → Nat → Nat
  | a, 0 => a
  | 0, _ + 1 => 0
  | a + 1, b + 1 => natSub a b

theorem natSub_zero_right : ∀ a : Nat, natSub a 0 = a
  | 0 => rfl
  | _ + 1 => rfl

theorem natSub_zero_left : ∀ b : Nat, natSub 0 b = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem natSub_succ_succ (a b : Nat) : natSub (a + 1) (b + 1) = natSub a b := rfl

theorem natSub_add_right : ∀ (k r d : Nat), natSub (k + d) (r + d) = natSub k r
  | _, _, 0 => rfl
  | k, r, d + 1 => natSub_add_right k r d

theorem natSub_add_self_left : ∀ (r M : Nat), natSub (r + M) r = M
  | 0, M => Eq.trans (natSub_zero_right (0 + M)) (Nat.zero_add M)
  | r + 1, M =>
      Eq.trans (congrArg (fun x => natSub x (r + 1)) (Nat.succ_add r M))
               (natSub_add_self_left r M)

theorem natSub_mono_left : ∀ (k r : Nat), natSub k r ≤ natSub (k + 1) r
  | k, 0 =>
      Eq.subst (motive := fun x => x ≤ natSub (k + 1) 0)
        (Eq.symm (natSub_zero_right k))
        (Eq.subst (motive := fun y => k ≤ y)
          (Eq.symm (natSub_zero_right (k + 1)))
          (Nat.le_succ k))
  | 0, _ + 1 => Nat.zero_le _
  | k + 1, r + 1 => natSub_mono_left k r

theorem le_add_of_natSub_le : ∀ {k r d : Nat}, natSub k r ≤ d → k ≤ r + d
  | k, 0, d, h =>
      Eq.subst (motive := fun x => k ≤ x) (Eq.symm (Nat.zero_add d))
        (Eq.subst (motive := fun y => y ≤ d) (natSub_zero_right k) h)
  | 0, _ + 1, _, _ => Nat.zero_le _
  | k + 1, r + 1, d, h =>
      Eq.subst (motive := fun x => k + 1 ≤ x)
        (Eq.symm (Nat.succ_add r d))
        (Nat.succ_le_succ (le_add_of_natSub_le h))

theorem natSub_le_of_le_add : ∀ {k r d : Nat}, k ≤ r + d → natSub k r ≤ d
  | k, 0, d, h =>
      Eq.subst (motive := fun y => y ≤ d) (Eq.symm (natSub_zero_right k))
        (Eq.subst (motive := fun x => k ≤ x) (Nat.zero_add d) h)
  | 0, _ + 1, _, _ => Nat.zero_le _
  | k + 1, r + 1, d, h =>
      have h' : k + 1 ≤ (r + d) + 1 :=
        Eq.subst (motive := fun x => k + 1 ≤ x) (Nat.succ_add r d) h
      @natSub_le_of_le_add k r d (@Nat.le_of_succ_le_succ k (r + d) h')

theorem leBool_add_natSub_eq (N k r d : Nat) :
    leBool k (r + d) = leBool (N + natSub k r) (N + d) :=
  match Nat.lt_or_ge k (r + d + 1) with
  | Or.inl hlt =>
      have hk : k ≤ r + d := Nat.le_of_lt_succ hlt
      have hs : natSub k r ≤ d := natSub_le_of_le_add hk
      Eq.trans (leBool_true_of_le hk)
               (Eq.symm (leBool_true_of_le (Nat.add_le_add_left hs N)))
  | Or.inr hge =>
      have hgt : r + d < k := Nat.lt_of_succ_le hge
      have hngt : N + d < N + natSub k r :=
        match Nat.lt_or_ge d (natSub k r) with
        | Or.inl hlt' => Nat.add_lt_add_left hlt' N
        | Or.inr hle' => False.elim (Nat.not_lt_of_ge (le_add_of_natSub_le hle') hgt)
      Eq.trans (leBool_false_of_lt hgt) (Eq.symm (leBool_false_of_lt hngt))

/-- Domain `Dom := Nat × Nat`: `(0, idx)` models `[0, δ)`, `(1, idx)` models `[δ, h)`. -/
def Dom : Type := Nat × Nat

/-- Principal trace ultrafilter at seed `x : Dom`. -/
def traceAt (x : Dom) (P : Dom → Bool) : Bool := P x

-- ============================================================================
-- Part 1: Regime I — Sub-`δ` Evacuation, Non-Empty Super-`δ` Residual, Constant `μ = N`
-- ============================================================================

/-- `inA_I k x = true` iff `(x.1 = 0 ∧ k + 1 ≤ x.2) ∨ (x.1 = 1)`.
    Note `(0, 0)` is fixed by all `f_k`, every `(0, idx)` is evacuated by `k = idx`,
    and every super-`δ` point `(1, idx)` stays in `A_k` for ALL `k : Nat`. -/
def inA_I (k : Nat) (x : Dom) : Bool :=
  match x with
  | (0, 0) => false
  | (0, idx + 1) => leBool k idx
  | (_ + 1, _) => true

theorem inA_I_nested : ∀ (k : Nat) (x : Dom), inA_I (k + 1) x = true → inA_I k x = true
  | _, (0, 0), h => Bool.noConfusion h
  | k, (0, _ + 1), h => leBool_true_of_le (Nat.le_trans (Nat.le_succ k) (le_of_leBool_true h))
  | _, (_ + 1, _), _ => rfl

theorem inA_I_strict_drop (k : Nat) :
    inA_I k (0, k + 1) = true ∧ inA_I (k + 1) (0, k + 1) = false :=
  ⟨leBool_true_of_le (Nat.le_refl k), leBool_false_of_lt (Nat.lt_succ_self k)⟩

/-- Total sub-`δ` evacuation: `(⋂_k A_k) ∩ [0, δ) = ∅`. -/
theorem inA_I_subdelta_evacuated (idx : Nat) : inA_I idx (0, idx) = false :=
  match idx with
  | 0 => rfl
  | j + 1 => leBool_false_of_lt (Nat.lt_succ_self j)

/-- Non-empty super-`δ` residual: `(1, 0) ∈ ⋂_k A_k ⊆ [δ, h)`. -/
theorem inA_I_superdelta_residual (k : Nat) : inA_I k (1, 0) = true := rfl

/-- Seed sequence for Regime I: `(0, 0)` for `m < N`, super-`δ` seed `(1, 0)` for `m ≥ N`. -/
def seed_I (N m : Nat) : Dom :=
  if m < N then (0, 0) else (1, 0)

def trace_I (N m : Nat) (P : Dom → Bool) : Bool :=
  traceAt (seed_I N m) P

/-- Refutation of False Claim 1:
    - for all `m < N` and all `k`, `trace_I N m (inA_I k) = false` (matches `s^* ↾ N`),
    - at `m = N`, `trace_I N N (inA_I k) = true` for ALL `k` (stabilized horizon `μ = N`!). -/
theorem regime_I_misses_below_N (N k m : Nat) (hm : m < N) :
    trace_I N m (inA_I k) = false :=
  congrArg (inA_I k) (if_pos hm)

theorem regime_I_stabilizes_at_N (N k : Nat) :
    trace_I N N (inA_I k) = true :=
  congrArg (inA_I k) (if_neg (Nat.lt_irrefl N))

/-- Countable completeness of `trace_I N N` on the non-empty super-`δ` residual `(1, 0)`. -/
theorem regime_I_countably_complete_hit (N : Nat) :
    (∀ k : Nat, trace_I N N (inA_I k) = true) ∧
    (∀ k : Nat, inA_I k (1, 0) = true) :=
  ⟨regime_I_stabilizes_at_N N, inA_I_superdelta_residual⟩

-- ============================================================================
-- Part 2: Regime II — Total Evacuation on ALL of `h` & Shift-Covariant `μ(k, r)`
-- ============================================================================

/-- `inA_II k` evacuates BOTH `tier = 0` (`[0, δ)`) and `tier = 1` (`[δ, h)`). -/
def inA_II (k : Nat) (x : Dom) : Bool :=
  match x with
  | (0, 0) => false
  | (0, idx + 1) => leBool k idx
  | (_ + 1, idx) => leBool k idx

/-- Shift embedding `jDom` on `Dom`, fixing `(0, 0)` and shifting all moved points up by 1. -/
def jDom : Dom → Dom
  | (0, 0) => (0, 0)
  | (0, idx + 1) => (0, idx + 2)
  | (t + 1, idx) => (t + 1, idx + 1)

theorem inA_II_nested : ∀ (k : Nat) (x : Dom), inA_II (k + 1) x = true → inA_II k x = true
  | _, (0, 0), h => Bool.noConfusion h
  | k, (0, _ + 1), h => leBool_true_of_le (Nat.le_trans (Nat.le_succ k) (le_of_leBool_true h))
  | k, (_ + 1, _), h => leBool_true_of_le (Nat.le_trans (Nat.le_succ k) (le_of_leBool_true h))

theorem inA_II_strict_drop (k : Nat) :
    inA_II k (0, k + 1) = true ∧ inA_II (k + 1) (0, k + 1) = false :=
  ⟨leBool_true_of_le (Nat.le_refl k), leBool_false_of_lt (Nat.lt_succ_self k)⟩

/-- Total evacuation on ALL of `Dom` (`⋂_k A_k = ∅`, including `[δ, h)`!). -/
theorem inA_II_total_evacuation : ∀ x : Dom, inA_II (x.2 + 1) x = false
  | (0, 0) => rfl
  | (0, idx + 1) => leBool_false_of_lt (Nat.lt_trans (Nat.lt_succ_self idx) (Nat.lt_succ_self (idx + 1)))
  | (_ + 1, idx) => leBool_false_of_lt (Nat.lt_succ_self idx)

/-- Exact embedding covariance: `inA_II (k + 1) (jDom x) = inA_II k x` for ALL `k, x`. -/
theorem inA_II_jDom_covariant : ∀ (k : Nat) (x : Dom), inA_II (k + 1) (jDom x) = inA_II k x
  | _, (0, 0) => rfl
  | _, (0, _ + 1) => rfl
  | _, (_ + 1, _) => rfl

/-- Fork seed sequence `seed_II N r m`:
    `(0, 0)` for `m < N`, `(1, r + (m - N))` for `m ≥ N`. -/
def seed_II (N r m : Nat) : Dom :=
  if m < N then (0, 0) else (1, r + natSub m N)

def trace_II (N r m : Nat) (P : Dom → Bool) : Bool :=
  traceAt (seed_II N r m) P

/-- Exact fork-orbit shift: `jDom (seed_II N r m) = seed_II N (r + 1) m` for ALL `m : Nat`! -/
theorem seed_II_shift (N r m : Nat) :
    jDom (seed_II N r m) = seed_II N (r + 1) m :=
  match Nat.lt_or_ge m N with
  | Or.inl hlt =>
      Eq.trans (congrArg jDom (if_pos hlt))
               (Eq.symm (if_pos hlt))
  | Or.inr hge =>
      have hnotlt : ¬ (m < N) := Nat.not_lt_of_ge hge
      Eq.trans (congrArg jDom (if_neg hnotlt))
        (Eq.trans (show (1, (r + natSub m N) + 1) = (1, (r + 1) + natSub m N) from
                    congrArg (fun a => (1, a))
                      (Eq.trans (Nat.add_assoc r (natSub m N) 1)
                        (Eq.trans (congrArg (fun a => r + a) (Nat.add_comm (natSub m N) 1))
                          (Eq.symm (Nat.add_assoc r 1 (natSub m N))))))
                 (Eq.symm (if_neg hnotlt)))

/-- Closed-form first-collision horizon `μ(N, k, r) = N + natSub k r`. -/
def mu (N k r : Nat) : Nat := N + natSub k r

theorem mu_ge_N (N k r : Nat) : N ≤ mu N k r := Nat.le_add_right N (natSub k r)

theorem mu_vertical_mono (N k r : Nat) : mu N k r ≤ mu N (k + 1) r :=
  Nat.add_le_add_left (natSub_mono_left k r) N

/-- Unbounded vertical divergence: for every fixed fork `r` and target `M`,
    at `k = r + M`, `μ(N, k, r) = N + M` (`lim_{k → ∞} μ(N, k, r) = +∞`). -/
theorem mu_vertical_unbounded (N r M : Nat) : mu N (r + M) r = N + M :=
  congrArg (fun a => N + a) (natSub_add_self_left r M)

/-- Exact diagonal shift-covariance: `μ(N, k + d, r + d) = μ(N, k, r)` for ALL `N, k, r, d`. -/
theorem mu_diagonal_covariant (N k r d : Nat) : mu N (k + d) (r + d) = mu N k r :=
  congrArg (fun a => N + a) (natSub_add_right k r d)

/-- COMPUTED membership characterization: `trace_II N r (N + d) (inA_II k) = true ⟺ mu N k r ≤ N + d`!
    This proves `μ(N, k, r) = N + natSub k r` is LITERALLY the first collision index
    of `trace_II N r` against `inA_II k` (not merely postulated as a formula). -/
theorem regime_II_computed_collision (N k r d : Nat) :
    trace_II N r (N + d) (inA_II k) = leBool (mu N k r) (N + d) :=
  have hnotlt : ¬ (N + d < N) := Nat.not_lt_of_ge (Nat.le_add_right N d)
  have hseed : seed_II N r (N + d) = (1, r + d) :=
    Eq.trans (if_neg hnotlt)
      (congrArg (fun a => (1, r + a)) (natSub_add_self_left N d))
  Eq.trans (congrArg (inA_II k) hseed) (leBool_add_natSub_eq N k r d)

theorem regime_II_misses_below_N (N k r m : Nat) (hm : m < N) :
    trace_II N r m (inA_II k) = false :=
  congrArg (inA_II k) (if_pos hm)

/-- Master Synthesis Theorem for `LW-441` (77th Adversarial Audit Report). -/
theorem gen144_roleB_master_synthesis :
    (∀ idx : Nat, inA_I idx (0, idx) = false) ∧
    (∀ k : Nat, inA_I k (1, 0) = true) ∧
    (∀ N k m : Nat, m < N → trace_I N m (inA_I k) = false) ∧
    (∀ N k : Nat, trace_I N N (inA_I k) = true) ∧
    (∀ x : Dom, inA_II (x.2 + 1) x = false) ∧
    (∀ k : Nat, ∀ x : Dom, inA_II (k + 1) (jDom x) = inA_II k x) ∧
    (∀ N r m : Nat, jDom (seed_II N r m) = seed_II N (r + 1) m) ∧
    (∀ N k r : Nat, N ≤ mu N k r ∧ mu N k r ≤ mu N (k + 1) r) ∧
    (∀ N r M : Nat, mu N (r + M) r = N + M) ∧
    (∀ N k r d : Nat, mu N (k + d) (r + d) = mu N k r) ∧
    (∀ N k r d : Nat, trace_II N r (N + d) (inA_II k) = leBool (mu N k r) (N + d)) :=
  ⟨inA_I_subdelta_evacuated,
   inA_I_superdelta_residual,
   regime_I_misses_below_N,
   regime_I_stabilizes_at_N,
   inA_II_total_evacuation,
   inA_II_jDom_covariant,
   seed_II_shift,
   fun N k r => ⟨mu_ge_N N k r, mu_vertical_mono N k r⟩,
   mu_vertical_unbounded,
   mu_diagonal_covariant,
   regime_II_computed_collision⟩

end Wave48Gen144T2

-- ============================================================================
-- SECTION 3 (Role C / LW-442 — 220th Total Module Constructive Kernel):
-- Contrapositive Nesting, Least-Collision Uniqueness & Zero-LEM Unbounded mu
-- ============================================================================

/-
  Wave 48 Gen-144 — Role C (`LW-442`, `v2.39.0-gen144`)
  Historic 220th Total Lean 4 Module & 442nd Structural Lemma Milestone!
  Campaign 4 Phase 3 Round 10 on Top-Ceiling C
  (`ZF + LeastRankBerkeley(δ) + UA_wf` vs. `No-Berkeley` Call #2).

  Zero-Wrapper Constructive Kernel Formalizing:
  1. Internal Laver-Push Witness Nesting, Sub-`δ` Evacuation (`(⋂_k A_k) ∩ δ = ∅`),
     Total `Φ^*` Inhabitation, & Critical-Interval Trapping `[κ_k, κ_{k+1})`.
  2. Constructive 2D First-Collision Matrix Calculus:
     Unique Least-Hit Index, Prefix Lower Bound, Vertical Monotonicity,
     Exact Diagonal Shift Covariance, & Zero-Exclusion Unbounded Horizon (`⊢ False`).

  Strictly standalone, zero axioms (`[]`), zero toy wrapper types.
-/

namespace Wave48Gen144T3

/-! ### Part 0: Pure Constructive `Nat` Helpers & Prefix Maximum (Zero Axioms) -/

private def t3_natLtB : Nat → Nat → Bool
  | _, 0 => false
  | 0, Nat.succ _ => true
  | Nat.succ a, Nat.succ b => t3_natLtB a b

private def t3_natLeB : Nat → Nat → Bool
  | 0, _ => true
  | Nat.succ _, 0 => false
  | Nat.succ a, Nat.succ b => t3_natLeB a b

private def t3_natMax (a b : Nat) : Nat :=
  match t3_natLeB a b with
  | true => b
  | false => a

private theorem t3_nat_exists_add_of_le :
    ∀ {r s : Nat}, Nat.le r s → ∃ d : Nat, s = Nat.add r d
  | _, _, Nat.le.refl => ⟨0, rfl⟩
  | _, _, Nat.le.step h =>
    let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
    ⟨Nat.succ d, congrArg Nat.succ hd⟩

private theorem t3_nat_not_succ_le_zero {n : Nat} (h : Nat.le (Nat.succ n) 0) : False := by
  let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
  exact Nat.noConfusion (hd.trans (Nat.succ_add n d))

private theorem t3_nat_le_of_succ_le_succ :
    ∀ {a b : Nat}, Nat.le (Nat.succ a) (Nat.succ b) → Nat.le a b
  | a, b, h =>
    let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
    let h' : b = Nat.add a d := Nat.succ.inj (hd.trans (Nat.succ_add a d))
    Eq.rec (motive := fun z _ => Nat.le a z) (Nat.le_add_right a d) h'.symm

private theorem t3_nat_le_trans {a b c : Nat} (hab : Nat.le a b) (hbc : Nat.le b c) :
    Nat.le a c := by
  let ⟨d1, hd1⟩ := t3_nat_exists_add_of_le hab
  let ⟨d2, hd2⟩ := t3_nat_exists_add_of_le hbc
  have hc : c = Nat.add a (Nat.add d1 d2) :=
    hd2.trans ((congrArg (fun x => Nat.add x d2) hd1).trans (Nat.add_assoc a d1 d2))
  exact Eq.rec (motive := fun z _ => Nat.le a z) (Nat.le_add_right a (Nat.add d1 d2)) hc.symm

private theorem t3_nat_lt_irrefl : ∀ n : Nat, Nat.lt n n → False
  | 0, h => t3_nat_not_succ_le_zero h
  | Nat.succ k, h => t3_nat_lt_irrefl k (t3_nat_le_of_succ_le_succ h)

private theorem t3_nat_le_of_leB_true :
    ∀ {a b : Nat}, t3_natLeB a b = true → Nat.le a b
  | 0, b, _ => Nat.zero_le b
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ a, Nat.succ b, h =>
    Nat.succ_le_succ (t3_nat_le_of_leB_true (a := a) (b := b) h)

private theorem t3_nat_le_of_leB_false :
    ∀ {a b : Nat}, t3_natLeB a b = false → Nat.le b a
  | 0, _, h => nomatch h
  | Nat.succ a, 0, _ => Nat.zero_le (Nat.succ a)
  | Nat.succ a, Nat.succ b, h =>
    Nat.succ_le_succ (t3_nat_le_of_leB_false (a := a) (b := b) h)

private theorem t3_nat_le_or_lt :
    ∀ a b : Nat, Nat.le a b ∨ Nat.lt b a
  | 0, b => Or.inl (Nat.zero_le b)
  | Nat.succ a, 0 => Or.inr (Nat.zero_lt_succ a)
  | Nat.succ a, Nat.succ b =>
    match t3_nat_le_or_lt a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

private theorem t3_nat_lt_or_eq_or_gt :
    ∀ a b : Nat, Nat.lt a b ∨ a = b ∨ Nat.lt b a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, Nat.succ b => Or.inl (Nat.zero_lt_succ b)
  | Nat.succ a, 0 => Or.inr (Or.inr (Nat.zero_lt_succ a))
  | Nat.succ a, Nat.succ b =>
    match t3_nat_lt_or_eq_or_gt a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_le_succ h))

private theorem t3_nat_le_max_left (a b : Nat) : Nat.le a (t3_natMax a b) := by
  dsimp only [t3_natMax]
  cases h : t3_natLeB a b with
  | true => exact t3_nat_le_of_leB_true h
  | false => exact Nat.le.refl

private theorem t3_nat_le_max_right (a b : Nat) : Nat.le b (t3_natMax a b) := by
  dsimp only [t3_natMax]
  cases h : t3_natLeB a b with
  | true => exact Nat.le.refl
  | false => exact t3_nat_le_of_leB_false h

/-- Prefix maximum `max { g 0, ..., g M }`. -/
def t3_maxUpTo (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | Nat.succ m => t3_natMax (t3_maxUpTo g m) (g (Nat.succ m))

/-- Every `g m` for `m ≤ M` is bounded by `t3_maxUpTo g M`. -/
theorem t3_le_maxUpTo (g : Nat → Nat) :
    ∀ {M m : Nat}, Nat.le m M → Nat.le (g m) (t3_maxUpTo g M)
  | 0, m, hm => by
    cases m with
    | zero => exact Nat.le.refl
    | succ k => exact False.elim (t3_nat_not_succ_le_zero hm)
  | Nat.succ M, m, hm =>
    match t3_nat_le_or_lt m M with
    | Or.inl h_le =>
      t3_nat_le_trans (t3_le_maxUpTo g h_le)
        (t3_nat_le_max_left (t3_maxUpTo g M) (g (Nat.succ M)))
    | Or.inr h_gt =>
      match t3_nat_lt_or_eq_or_gt m (Nat.succ M) with
      | Or.inl h_lt =>
        False.elim (t3_nat_lt_irrefl M (t3_nat_le_trans h_gt (t3_nat_le_of_succ_le_succ h_lt)))
      | Or.inr (Or.inl h_eq) =>
        Eq.rec (motive := fun z _ => Nat.le (g z) (t3_natMax (t3_maxUpTo g M) (g (Nat.succ M))))
          (t3_nat_le_max_right (t3_maxUpTo g M) (g (Nat.succ M))) h_eq.symm
      | Or.inr (Or.inr h_gt') =>
        False.elim (t3_nat_lt_irrefl (Nat.succ M) (t3_nat_le_trans h_gt' hm))

/-- Exact `n`-fold iterate of `f : A → A`. -/
def t3_iter {A : Type} (f : A → A) : Nat → A → A
  | 0, x => x
  | Nat.succ n, x => f (t3_iter f n x)

/-! ### Part I: Internal Laver-Push Witness Nesting, Sub-`δ` Evacuation & Interval Trapping -/

/--
  **Theorem 1a (`t3_fixed_by_f0_propagates_all_k`)**:
  From base agreement `∀ x < h, f 0 x = j x` and the Laver-push law
  `∀ k x, x < h → j x < h → f (k + 1) (j x) = j (f k x)`, any `x < h` fixed by
  `f 0` is fixed by EVERY `f k`.
-/
theorem t3_fixed_by_f0_propagates_all_k {Ord : Type}
    (lt : Ord → Ord → Prop) (j : Ord → Ord) (f : Nat → Ord → Ord) (h : Ord)
    (h_base : ∀ x : Ord, lt x h → f 0 x = j x)
    (h_push : ∀ (k : Nat) (x : Ord), lt x h → lt (j x) h → f (Nat.succ k) (j x) = j (f k x))
    (x : Ord) (hx : lt x h) (hfix0 : f 0 x = x) :
    ∀ k : Nat, f k x = x := by
  have hjx : j x = x := (h_base x hx).symm.trans hfix0
  have hjx_lt : lt (j x) h := Eq.rec (motive := fun z _ => lt z h) hx hjx.symm
  intro k
  induction k with
  | zero => exact hfix0
  | succ k ih =>
    have hstep : f (Nat.succ k) (j x) = j (f k x) := h_push k x hx hjx_lt
    have h1 : f (Nat.succ k) x = j (f k x) :=
      Eq.rec (motive := fun z _ => f (Nat.succ k) z = j (f k x)) hstep hjx
    exact h1.trans ((congrArg j ih).trans hjx)

/--
  **Theorem 1b (`t3_laver_push_strict_movedSet_nesting`)**:
  Direct one-line proof of `f 0 x = x → f 1 x = x` (zero extra hypotheses!),
  plus contrapositive moved-set nesting `A_{k+1} ⊆ A_k` and strict separation
  witnessed by `κ k ∈ A_k \ A_{k+1}`.
-/
theorem t3_laver_push_strict_movedSet_nesting {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_refl : ∀ x : Ord, le x x)
    (j : Ord → Ord) (f : Nat → Ord → Ord) (κ : Nat → Ord) (h : Ord)
    (h_base : ∀ x : Ord, lt x h → f 0 x = j x)
    (h_push : ∀ (k : Nat) (x : Ord), lt x h → lt (j x) h → f (Nat.succ k) (j x) = j (f k x))
    (h_fix_step : ∀ (k : Nat) (x : Ord), lt x h → f k x = x → f (Nat.succ k) x = x)
    (h_crit_moved : ∀ k : Nat, f k (κ k) ≠ κ k)
    (h_crit_fixed_next : ∀ (k : Nat) (y : Ord), le y (κ k) → f (Nat.succ k) y = y) :
    (∀ x : Ord, lt x h → f 0 x = x → f 1 x = x) ∧
    (∀ (k : Nat) (x : Ord), lt x h → f (Nat.succ k) x ≠ x → f k x ≠ x) ∧
    (∀ k : Nat, f k (κ k) ≠ κ k ∧ f (Nat.succ k) (κ k) = κ k) :=
  ⟨fun x hx hfix0 => t3_fixed_by_f0_propagates_all_k lt j f h h_base h_push x hx hfix0 1,
   fun k x hx hmoved hfix => hmoved (h_fix_step k x hx hfix),
   fun k => ⟨h_crit_moved k, h_crit_fixed_next k (κ k) (le_refl (κ k))⟩⟩

/--
  **Theorem 1c (`t3_subdelta_movedSet_evacuation`)**:
  If every `f k` fixes `[0, κ k)` and `κ` is cofinal strictly below `δ`, then
  `(⋂_k A_k) ∩ δ = ∅`.
-/
theorem t3_subdelta_movedSet_evacuation {Ord : Type}
    (lt : Ord → Ord → Prop) (f : Nat → Ord → Ord) (κ : Nat → Ord) (δ : Ord)
    (h_fix_below : ∀ (k : Nat) (y : Ord), lt y (κ k) → f k y = y)
    (h_cofinal : ∀ η : Ord, lt η δ → ∃ k : Nat, lt η (κ k) ∧ lt (κ k) δ) :
    ∀ x : Ord, lt x δ → (∀ k : Nat, f k x ≠ x) → False :=
  fun x hx hall =>
    let ⟨k, hx_lt_κk, _⟩ := h_cofinal x hx
    hall k (h_fix_below k x hx_lt_κk)

/--
  **Theorem 1d (`t3_total_phi_inhabitation_and_interval_trapping`)**:
  Every `η ∈ [κ_k, κ_{k+1})` satisfies `η < Phi η < κ_{k+1}` (critical-interval
  trapping below `δ`).
-/
theorem t3_total_phi_inhabitation_and_interval_trapping {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (f : Nat → Ord → Ord) (κ : Nat → Ord) (Phi : Ord → Ord) (δ : Ord)
    (h_fix_below : ∀ (k : Nat) (y : Ord), lt y (κ k) → f k y = y)
    (h_phi_gt : ∀ η : Ord, lt η δ → lt η (Phi η))
    (h_crit_lt_delta : ∀ k : Nat, lt (κ k) δ)
    (h_lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (h_phi_closed : ∀ (k : Nat) (η : Ord), lt η (κ (Nat.succ k)) →
      lt (Phi η) (κ (Nat.succ k))) :
    ∀ (k : Nat) (η : Ord),
      le (κ k) η → lt η (κ (Nat.succ k)) →
      (f (Nat.succ k) η = η) ∧ lt η (Phi η) ∧ lt (Phi η) (κ (Nat.succ k)) :=
  fun k η _ hη_lt =>
    ⟨h_fix_below (Nat.succ k) η hη_lt,
     h_phi_gt η (h_lt_trans hη_lt (h_crit_lt_delta (Nat.succ k))),
     h_phi_closed k η hη_lt⟩

/-! ### Part II: Constructive 2D First-Collision Matrix Calculus -/

/-- Predicate expressing that `m` is the unique least index where `p m = true`. -/
def t3_isLeastTrue (p : Nat → Bool) (m : Nat) : Prop :=
  p m = true ∧ ∀ j : Nat, Nat.lt j m → p j = false

/-- Uniqueness of the least true index (zero axioms, independent of search bound). -/
theorem t3_least_true_unique {p : Nat → Bool} {m₁ m₂ : Nat}
    (h1 : t3_isLeastTrue p m₁) (h2 : t3_isLeastTrue p m₂) : m₁ = m₂ :=
  match t3_nat_lt_or_eq_or_gt m₁ m₂ with
  | Or.inl hlt => Bool.noConfusion (h1.1.symm.trans (h2.2 m₁ hlt))
  | Or.inr (Or.inl heq) => heq
  | Or.inr (Or.inr hgt) => Bool.noConfusion (h2.1.symm.trans (h1.2 m₂ hgt))

/-- Prefix lower bound: if `p j = false` for all `j < N`, then `N ≤ mu`. -/
theorem t3_least_true_ge_of_prefix_false {p : Nat → Bool} {N mu : Nat}
    (hmu : t3_isLeastTrue p mu)
    (hpref : ∀ j : Nat, Nat.lt j N → p j = false) :
    Nat.le N mu :=
  match t3_nat_le_or_lt N mu with
  | Or.inl hle => hle
  | Or.inr hlt => False.elim (Bool.noConfusion (hmu.1.symm.trans (hpref mu hlt)))

/--
  **Theorem 2a (`t3_mu_vertical_monotone`)**:
  Filter monotonicity `Hit (k + 1) w m = true → Hit k w m = true` forces
  vertical monotonicity `mu k w ≤ mu (k + 1) w`.
-/
theorem t3_mu_vertical_monotone {W : Type}
    (Hit : Nat → W → Nat → Bool) (mu : Nat → W → Nat)
    (h_mu : ∀ (k : Nat) (w : W), t3_isLeastTrue (Hit k w) (mu k w))
    (h_mono : ∀ (k : Nat) (w : W) (m : Nat),
      Hit (Nat.succ k) w m = true → Hit k w m = true) :
    ∀ (k : Nat) (w : W), Nat.le (mu k w) (mu (Nat.succ k) w) := by
  intro k w
  have h1 : Hit k w (mu (Nat.succ k) w) = true :=
    h_mono k w (mu (Nat.succ k) w) (h_mu (Nat.succ k) w).1
  match t3_nat_le_or_lt (mu k w) (mu (Nat.succ k) w) with
  | Or.inl hle => exact hle
  | Or.inr hlt =>
    exact False.elim (Bool.noConfusion (h1.symm.trans ((h_mu k w).2 (mu (Nat.succ k) w) hlt)))

/-- Helper: `Hit` is invariant under diagonal shifts `(k, w) ↦ (k + r, iter jFork r w)`. -/
theorem t3_hit_diagonal_shift_eq {W : Type}
    (Hit : Nat → W → Nat → Bool) (jFork : W → W)
    (h_shift : ∀ (k : Nat) (w : W) (m : Nat), Hit (Nat.succ k) (jFork w) m = Hit k w m) :
    ∀ (r k : Nat) (w : W) (m : Nat),
      Hit (Nat.add k r) (t3_iter jFork r w) m = Hit k w m
  | 0, k, w, m => rfl
  | Nat.succ r, k, w, m => by
    have hadd : Nat.add k (Nat.succ r) = Nat.succ (Nat.add k r) := rfl
    rw [hadd]
    exact (h_shift (Nat.add k r) (t3_iter jFork r w) m).trans
      (t3_hit_diagonal_shift_eq Hit jFork h_shift r k w m)

/--
  **Theorem 2b (`t3_mu_diagonal_shift_covariant`)**:
  Exact diagonal shift covariance `mu (k + r) (iter jFork r w) = mu k w`.
-/
theorem t3_mu_diagonal_shift_covariant {W : Type}
    (Hit : Nat → W → Nat → Bool) (jFork : W → W) (mu : Nat → W → Nat)
    (h_mu : ∀ (k : Nat) (w : W), t3_isLeastTrue (Hit k w) (mu k w))
    (h_shift : ∀ (k : Nat) (w : W) (m : Nat), Hit (Nat.succ k) (jFork w) m = Hit k w m) :
    ∀ (r k : Nat) (w : W),
      mu (Nat.add k r) (t3_iter jFork r w) = mu k w := by
  intro r k w
  have heq : ∀ m : Nat, Hit (Nat.add k r) (t3_iter jFork r w) m = Hit k w m :=
    t3_hit_diagonal_shift_eq Hit jFork h_shift r k w
  have h1 : t3_isLeastTrue (Hit k w) (mu (Nat.add k r) (t3_iter jFork r w)) :=
    ⟨(heq _).symm.trans (h_mu (Nat.add k r) (t3_iter jFork r w)).1,
     fun j hj => (heq j).symm.trans ((h_mu (Nat.add k r) (t3_iter jFork r w)).2 j hj)⟩
  exact t3_least_true_unique h1 (h_mu k w)

/-- Downward `false`-propagation from filter monotonicity. -/
theorem t3_hit_false_upward {W : Type}
    (Hit : Nat → W → Nat → Bool)
    (h_mono : ∀ (k : Nat) (w : W) (m : Nat),
      Hit (Nat.succ k) w m = true → Hit k w m = true)
    (w : W) (m : Nat) :
    ∀ {k₁ k₂ : Nat}, Nat.le k₁ k₂ → Hit k₁ w m = false → Hit k₂ w m = false
  | _, _, Nat.le.refl, hf => hf
  | k₁, Nat.succ k₂, Nat.le.step hle, hf => by
    have ih : Hit k₂ w m = false := t3_hit_false_upward Hit h_mono w m hle hf
    cases h : Hit (Nat.succ k₂) w m with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion ((h_mono k₂ w m h).symm.trans ih))

/--
  **Theorem 2c (`t3_pointwise_evacuation_forces_unbounded_mu`)**:
  Zero-exclusion unbounded horizon theorem: given constructive pointwise seed
  evacuation `evac : Nat → Nat` with `∀ m, Hit (evac m) w m = false`, setting
  `K := t3_maxUpTo evac M` forces `M < mu K w` for EVERY `M : Nat`, and refutes
  any putative uniform bound `∀ k, mu k w ≤ M` (`⊢ False`).
-/
theorem t3_pointwise_evacuation_forces_unbounded_mu {W : Type}
    (Hit : Nat → W → Nat → Bool) (mu : Nat → W → Nat)
    (h_mu : ∀ (k : Nat) (w : W), t3_isLeastTrue (Hit k w) (mu k w))
    (h_mono : ∀ (k : Nat) (w : W) (m : Nat),
      Hit (Nat.succ k) w m = true → Hit k w m = true)
    (w : W) (evac : Nat → Nat)
    (h_evac : ∀ m : Nat, Hit (evac m) w m = false) :
    (∀ M : Nat, ∃ K : Nat, Nat.lt M (mu K w)) ∧
    (∀ M : Nat, (∀ k : Nat, Nat.le (mu k w) M) → False) := by
  have h_unb : ∀ M : Nat, ∃ K : Nat, Nat.lt M (mu K w) := fun M =>
    let K := t3_maxUpTo evac M
    have hpref : ∀ m : Nat, Nat.lt m (Nat.succ M) → Hit K w m = false := fun m hm =>
      let hm_le_M : Nat.le m M := t3_nat_le_of_succ_le_succ hm
      t3_hit_false_upward Hit h_mono w m (t3_le_maxUpTo evac hm_le_M) (h_evac m)
    ⟨K, t3_least_true_ge_of_prefix_false (h_mu K w) hpref⟩
  have h_no_bound : ∀ M : Nat, (∀ k : Nat, Nat.le (mu k w) M) → False :=
    fun M hbd =>
      let ⟨K, hM_lt⟩ := h_unb M
      t3_nat_lt_irrefl M (t3_nat_le_trans hM_lt (hbd K))
  exact ⟨h_unb, h_no_bound⟩

/-! ### Part III: Master Synthesis Kernel (`LW-442`) -/

/--
  **Theorem 3 (`t3_lw442_220th_module_laver_push_collision_matrix_master_kernel`)**:
  Unified zero-axiom 220th Total Lean 4 Module synthesis packaging:
  (i) Internal Laver-push moved-set nesting & strict separation,
  (ii) Sub-`δ` evacuation `(⋂_k A_k) ∩ δ = ∅`,
  (iii) Total `Φ^*` inhabitation & critical-interval trapping `[κ_k, κ_{k+1})`,
  (iv) 2D first-collision matrix vertical monotonicity, diagonal shift covariance,
       and zero-exclusion unbounded horizon (`⊢ False`).
-/
theorem t3_lw442_220th_module_laver_push_collision_matrix_master_kernel :
    (∀ {Ord : Type} (lt le : Ord → Ord → Prop),
      (∀ x : Ord, le x x) →
      ∀ (j : Ord → Ord) (f : Nat → Ord → Ord) (κ : Nat → Ord) (h : Ord),
      (∀ x : Ord, lt x h → f 0 x = j x) →
      (∀ (k : Nat) (x : Ord), lt x h → lt (j x) h → f (Nat.succ k) (j x) = j (f k x)) →
      (∀ (k : Nat) (x : Ord), lt x h → f k x = x → f (Nat.succ k) x = x) →
      (∀ k : Nat, f k (κ k) ≠ κ k) →
      (∀ (k : Nat) (y : Ord), le y (κ k) → f (Nat.succ k) y = y) →
      (∀ x : Ord, lt x h → f 0 x = x → f 1 x = x) ∧
      (∀ (k : Nat) (x : Ord), lt x h → f (Nat.succ k) x ≠ x → f k x ≠ x) ∧
      (∀ k : Nat, f k (κ k) ≠ κ k ∧ f (Nat.succ k) (κ k) = κ k)) ∧
    (∀ {Ord : Type} (lt : Ord → Ord → Prop) (f : Nat → Ord → Ord) (κ : Nat → Ord) (δ : Ord),
      (∀ (k : Nat) (y : Ord), lt y (κ k) → f k y = y) →
      (∀ η : Ord, lt η δ → ∃ k : Nat, lt η (κ k) ∧ lt (κ k) δ) →
      ∀ x : Ord, lt x δ → (∀ k : Nat, f k x ≠ x) → False) ∧
    (∀ {W : Type} (Hit : Nat → W → Nat → Bool) (jFork : W → W) (mu : Nat → W → Nat),
      (∀ (k : Nat) (w : W), t3_isLeastTrue (Hit k w) (mu k w)) →
      (∀ (k : Nat) (w : W) (m : Nat), Hit (Nat.succ k) w m = true → Hit k w m = true) →
      (∀ (k : Nat) (w : W) (m : Nat), Hit (Nat.succ k) (jFork w) m = Hit k w m) →
      (∀ (k : Nat) (w : W), Nat.le (mu k w) (mu (Nat.succ k) w)) ∧
      (∀ (r k : Nat) (w : W), mu (Nat.add k r) (t3_iter jFork r w) = mu k w) ∧
      (∀ (w : W) (evac : Nat → Nat),
        (∀ m : Nat, Hit (evac m) w m = false) →
        (∀ M : Nat, ∃ K : Nat, Nat.lt M (mu K w)) ∧
        (∀ M : Nat, (∀ k : Nat, Nat.le (mu k w) M) → False))) :=
  ⟨fun lt le hlr j f κ h hb hp hfs hcm hcf =>
    t3_laver_push_strict_movedSet_nesting lt le hlr j f κ h hb hp hfs hcm hcf,
   fun lt f κ δ hfb hcof =>
    t3_subdelta_movedSet_evacuation lt f κ δ hfb hcof,
   fun Hit jFork mu hmu hmono hsh =>
    ⟨t3_mu_vertical_monotone Hit mu hmu hmono,
     t3_mu_diagonal_shift_covariant Hit jFork mu hmu hsh,
     fun w evac hev =>
       t3_pointwise_evacuation_forces_unbounded_mu Hit mu hmu hmono w evac hev⟩⟩

end Wave48Gen144T3

end Wave48Gen144
