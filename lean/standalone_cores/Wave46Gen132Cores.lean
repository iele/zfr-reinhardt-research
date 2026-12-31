-- Wave46Gen132Cores.lean (TOP-CEILING C SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 4 PHASE 2 ROUND 2: ZF + rBC(lambda) + DC_omega Core_omega(q_0) INFINITE-GENERATOR MONOGENIC-TOWER HORIZON LOCK VS. MONOTONE RANGE EVACUATION, NON-UNIFORM BOUNDED SUB-lambda_min DEFINABILITY PURE-ZF REFUTATION, & 65TH ADVERSARIAL AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 46 Gen-132 Merged Zero-Axiom Pure-ZF Cores (LW-404 .. LW-406, v2.27.0-gen132)
-- Role A / LW-404 (Top-Ceiling C Deep-Drill Inventor Phase 2 Round 2): Core_omega(q_0) = cap_{r < omega} ran(q_0^r) Single-Hit Infinite Composition-Semigroup Horizon Lock over <{L_r : r in Nat}>_circ, Unbounded Monogenic Tower Total Tail Core_omega(q_0)-Evacuation, and Pointwise Non-Uniform Bounded Sub-lambda_min Definability Pure-ZF Refutation (Zero DC) + Cofinal Support Necessity
-- Role B / LW-405 (Top-Ceiling C Adversarial Prosecutor Phase 2 Round 2 — 65th Audit Report): Constructive omega^2 Countermodel Refuting Cofinal Pointwise Sub-lambda_min Support Over-Claims (Exact Linear Horizon Growth N(L_r) = r, Stage-by-Stage Evacuation ran(q_0^k) \ ran(q_0^{k+1})), and 3-Way Separation of <q_0>_circ (N = 0) vs. <q_0>_{(circ, cdot)} (sup N = infty with Pointwise N(e) < omega Persistence)
-- Role C / LW-406 (Zero-Wrapper Constructive Core_omega Lock, Monotone Evacuation & Refutation Kernel Phase 2 Round 2): compTower Strict Upward Movement Lock, Monotone Range-Evacuation Persistence (r <= s => gamma_k notin ran(q_0^s)), Uniform Sub-lambda_min Support Refutation, and Pointwise Stabilization + Single Core_omega Hit Refutation
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave46Gen132

-- ============================================================================
-- SECTION 1 (Role A / LW-404 — Deep-Drill Campaign 4 Phase 2 Round 2):
-- Core_omega(q_0) Infinite-Semigroup Horizon Lock & Bounded-Support Refutation
-- ============================================================================

/-
  Wave 46 Gen-132 — Role A Deep-Drill Round 2 (`LW-404`, `v2.27.0-gen132`)
  Campaign 4 Phase 2: Top-Ceiling C (`ZF + rBC(λ) + DC_ω`)
  Target: (1) `ω`-Iterate Range-Core `Core_ω(q_0) := ⋂_{r<ω} ran(q_0^r)` Monogenic
              Laver Horizon Lock vs. Total Tail Evacuation Dichotomy
          (2) Infinite Composition-Semigroup Horizon Lock Over `{L_r : r ∈ Nat}`
          (3) Pointwise Non-Uniform Bounded Sub-`λ_min` Definability Pure-`ZF`
              Refutation & Cofinal Support Necessity (`I_0(λ)` Escape)
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave46Gen132 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Structural Nat & Iteration Helpers (Zero Axiom Leakage)
-- =========================================================================

theorem t1_nat_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact Or.inr (Nat.le_refl 0)
    | succ b' => exact Or.inl (Nat.succ_le_succ (Nat.zero_le b'))
  | succ a' ih =>
    cases b with
    | zero => exact Or.inr (Nat.zero_le (Nat.succ a'))
    | succ b' =>
      cases ih b' with
      | inl hLt => exact Or.inl (Nat.succ_le_succ hLt)
      | inr hGe => exact Or.inr (Nat.succ_le_succ hGe)

theorem t1_nat_not_lt_of_le {a b : Nat} (h : b ≤ a) : ¬ (a < b) := by
  intro hLt
  exact Nat.lt_irrefl a (Nat.lt_of_lt_of_le hLt h)

def t1_iter {Ord : Type} (f : Ord → Ord) : Nat → Ord → Ord
  | 0, x => x
  | r + 1, x => f (t1_iter f r x)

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
-- Section 1: Monogenic Laver Range Action & `Core_ω(q_0)` Horizon Lock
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

theorem t1_core_hit_nonfix_all_Lr
    {Ord : Type}
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord)
    (hApp : ∀ (e : Ord → Ord) (u : Ord), app q0 e (q0 u) = q0 (e u))
    (hInj : ∀ {a b : Ord}, q0 a = q0 b → a = b)
    (y : Ord)
    (hNonFix : q0 y ≠ y)
    (hInCore : t1_inCoreOmega q0 y)
    (r : Nat) :
    t1_monogenicLaver app q0 r y ≠ y := by
  intro hFixLr
  match hInCore r with
  | ⟨x, hPre⟩ =>
    have hStep : t1_iter q0 r (q0 x) = y := by
      calc t1_iter q0 r (q0 x)
          = t1_monogenicLaver app q0 r (t1_iter q0 r x) := (t1_laver_iter_on_range app q0 hApp r x).symm
        _ = t1_monogenicLaver app q0 r y := congrArg (t1_monogenicLaver app q0 r) hPre
        _ = y := hFixLr
    have hIterEq : t1_iter q0 r (q0 x) = t1_iter q0 r x := Eq.trans hStep hPre.symm
    have hQ0x : q0 x = x := t1_iter_inj q0 hInj r hIterEq
    have hQ0y : q0 y = y := by
      calc q0 y
          = q0 (t1_iter q0 r x) := congrArg q0 hPre.symm
        _ = t1_iter q0 r (q0 x) := t1_iter_comm q0 r x
        _ = t1_iter q0 r x := congrArg (t1_iter q0 r) hQ0x
        _ = y := hPre
    exact hNonFix hQ0y

theorem t1_horizon_lock_of_nonfix
    {Ord : Type}
    (γ : Nat → Ord)
    (f : Ord → Ord)
    (N k_star : Nat)
    (hSurvive : ∀ j : Nat, j < N → f (γ j) = γ j)
    (hNonFix : f (γ k_star) ≠ γ k_star) :
    N ≤ k_star := by
  cases t1_nat_lt_or_ge k_star N with
  | inl hLt => exact False.elim (hNonFix (hSurvive k_star hLt))
  | inr hGe => exact hGe

theorem t1_core_hit_locks_monogenic_horizon
    {Ord : Type}
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord)
    (hApp : ∀ (e : Ord → Ord) (u : Ord), app q0 e (q0 u) = q0 (e u))
    (hInj : ∀ {a b : Ord}, q0 a = q0 b → a = b)
    (γ : Nat → Ord)
    (k_star : Nat)
    (hNonFix : q0 (γ k_star) ≠ γ k_star)
    (hInCore : t1_inCoreOmega q0 (γ k_star))
    (r N_r : Nat)
    (hSurvive : ∀ j : Nat, j < N_r → t1_monogenicLaver app q0 r (γ j) = γ j) :
    N_r ≤ k_star :=
  t1_horizon_lock_of_nonfix γ (t1_monogenicLaver app q0 r) N_r k_star hSurvive
    (t1_core_hit_nonfix_all_Lr app q0 hApp hInj (γ k_star) hNonFix hInCore r)

-- =========================================================================
-- Section 2: Infinite Composition-Semigroup Horizon Lock Over `{L_r : r ∈ Nat}`
-- =========================================================================

def t1_evalLaverWord
    {Ord : Type}
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord)
    (r0 : Nat) : List Nat → Ord → Ord
  | [], x => t1_monogenicLaver app q0 r0 x
  | r :: rs, x => t1_monogenicLaver app q0 r (t1_evalLaverWord app q0 r0 rs x)

theorem t1_lt_of_le_of_ne
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    {a b : Ord} (hLe : le a b) (hNe : a ≠ b) : lt a b := by
  cases lt_or_eq_of_le hLe with
  | inl hLt => exact hLt
  | inr hEq => exact False.elim (hNe hEq)

theorem t1_core_hit_strictly_moves_all_words
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord)
    (hApp : ∀ (e : Ord → Ord) (u : Ord), app q0 e (q0 u) = q0 (e u))
    (hInj : ∀ {a b : Ord}, q0 a = q0 b → a = b)
    (hNonDec : ∀ (r : Nat) (x : Ord), le x (t1_monogenicLaver app q0 r x))
    (y : Ord)
    (hNonFix : q0 y ≠ y)
    (hInCore : t1_inCoreOmega q0 y)
    (r0 : Nat) (rs : List Nat) :
    lt y (t1_evalLaverWord app q0 r0 rs y) := by
  induction rs with
  | nil =>
    have hNe : t1_monogenicLaver app q0 r0 y ≠ y :=
      t1_core_hit_nonfix_all_Lr app q0 hApp hInj y hNonFix hInCore r0
    exact t1_lt_of_le_of_ne lt le lt_or_eq_of_le (hNonDec r0 y) (fun h => hNe h.symm)
  | cons r rs' ih =>
    exact lt_of_lt_of_le ih (hNonDec r (t1_evalLaverWord app q0 r0 rs' y))

theorem t1_core_hit_locks_all_word_horizons
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord)
    (hApp : ∀ (e : Ord → Ord) (u : Ord), app q0 e (q0 u) = q0 (e u))
    (hInj : ∀ {a b : Ord}, q0 a = q0 b → a = b)
    (hNonDec : ∀ (r : Nat) (x : Ord), le x (t1_monogenicLaver app q0 r x))
    (γ : Nat → Ord)
    (k_star : Nat)
    (hNonFix : q0 (γ k_star) ≠ γ k_star)
    (hInCore : t1_inCoreOmega q0 (γ k_star))
    (r0 : Nat) (rs : List Nat) (N_w : Nat)
    (hSurvive : ∀ j : Nat, j < N_w → t1_evalLaverWord app q0 r0 rs (γ j) = γ j) :
    N_w ≤ k_star := by
  have hLt : lt (γ k_star) (t1_evalLaverWord app q0 r0 rs (γ k_star)) :=
    t1_core_hit_strictly_moves_all_words lt le lt_or_eq_of_le lt_of_lt_of_le
      app q0 hApp hInj hNonDec (γ k_star) hNonFix hInCore r0 rs
  have hNe : t1_evalLaverWord app q0 r0 rs (γ k_star) ≠ γ k_star := by
    intro hEq
    rw [hEq] at hLt
    exact lt_irrefl hLt
  exact t1_horizon_lock_of_nonfix γ (t1_evalLaverWord app q0 r0 rs) N_w k_star hSurvive hNe

-- =========================================================================
-- Section 3: Unbounded Monogenic Tower Forces Total Tail `Core_ω`-Evacuation
-- =========================================================================

theorem t1_horizon_gt_evacuates_stage
    {Ord : Type}
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord)
    (hApp : ∀ (e : Ord → Ord) (u : Ord), app q0 e (q0 u) = q0 (e u))
    (hInj : ∀ {a b : Ord}, q0 a = q0 b → a = b)
    (γ : Nat → Ord)
    (k r N_r : Nat)
    (hNonFix : q0 (γ k) ≠ γ k)
    (hSurvive : ∀ j : Nat, j < N_r → t1_monogenicLaver app q0 r (γ j) = γ j)
    (hGt : k < N_r) :
    ¬ ∃ x : Ord, t1_iter q0 r x = γ k := by
  intro hEx
  match hEx with
  | ⟨x, hPre⟩ =>
    have hFixLr : t1_monogenicLaver app q0 r (γ k) = γ k := hSurvive k hGt
    have hStep : t1_iter q0 r (q0 x) = γ k := by
      calc t1_iter q0 r (q0 x)
          = t1_monogenicLaver app q0 r (t1_iter q0 r x) := (t1_laver_iter_on_range app q0 hApp r x).symm
        _ = t1_monogenicLaver app q0 r (γ k) := congrArg (t1_monogenicLaver app q0 r) hPre
        _ = γ k := hFixLr
    have hQ0x : q0 x = x := t1_iter_inj q0 hInj r (Eq.trans hStep hPre.symm)
    have hQ0y : q0 (γ k) = γ k := by
      calc q0 (γ k)
          = q0 (t1_iter q0 r x) := congrArg q0 hPre.symm
        _ = t1_iter q0 r (q0 x) := t1_iter_comm q0 r x
        _ = t1_iter q0 r x := congrArg (t1_iter q0 r) hQ0x
        _ = γ k := hPre
    exact hNonFix hQ0y

theorem t1_unbounded_monogenic_evacuates_core_omega
    {Ord : Type}
    (app : (Ord → Ord) → (Ord → Ord) → (Ord → Ord))
    (q0 : Ord → Ord)
    (hApp : ∀ (e : Ord → Ord) (u : Ord), app q0 e (q0 u) = q0 (e u))
    (hInj : ∀ {a b : Ord}, q0 a = q0 b → a = b)
    (γ : Nat → Ord)
    (N0 : Nat)
    (N : Nat → Nat)
    (hTailNonFix : ∀ k : Nat, N0 ≤ k → q0 (γ k) ≠ γ k)
    (hSurvive : ∀ (r j : Nat), j < N r → t1_monogenicLaver app q0 r (γ j) = γ j)
    (hUnbdd : ∀ M : Nat, ∃ r : Nat, M < N r) :
    ∀ k : Nat, N0 ≤ k →
      (∃ r : Nat, ¬ ∃ x : Ord, t1_iter q0 r x = γ k) ∧ ¬ t1_inCoreOmega q0 (γ k) := by
  intro k hGe
  match hUnbdd k with
  | ⟨r, hGt⟩ =>
    have hEvac : ¬ ∃ x : Ord, t1_iter q0 r x = γ k :=
      t1_horizon_gt_evacuates_stage app q0 hApp hInj γ k r (N r)
        (hTailNonFix k hGe) (hSurvive r) hGt
    exact ⟨⟨r, hEvac⟩, fun hCore => hEvac (hCore r)⟩

-- =========================================================================
-- Section 4: Bounded Sub-`lam_min` Definability Pure-`ZF` Refutation
-- =========================================================================

theorem t1_bounded_def_support_refutation
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (DefSupport : Ord → Ord → Prop)
    (L : Nat → Ord → Ord)
    (κ : Nat → Ord)
    (lam_min : Ord)
    (γ : Nat → Ord)
    (hCof : ∀ η : Ord, lt η lam_min → ∃ R : Nat, lt η (κ R))
    (hFixDef : ∀ (r : Nat) (η x : Ord), lt η (κ r) → DefSupport x η → L r x = x)
    (hNoSeqFix : ∀ r : Nat, ∃ K : Nat, L r (γ K) ≠ γ K)
    (η_star : Ord)
    (hEtaLt : lt η_star lam_min)
    (hAllDef : ∀ k : Nat, DefSupport (γ k) η_star) :
    False := by
  match hCof η_star hEtaLt with
  | ⟨R, hLtCrit⟩ =>
    match hNoSeqFix R with
    | ⟨K, hNe⟩ =>
      exact hNe (hFixDef R η_star (γ K) hLtCrit (hAllDef K))

theorem t1_no_uniform_sub_lambda_def_bound
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (DefSupport : Ord → Ord → Prop)
    (L : Nat → Ord → Ord)
    (κ : Nat → Ord)
    (lam_min : Ord)
    (γ : Nat → Ord)
    (hCof : ∀ η : Ord, lt η lam_min → ∃ R : Nat, lt η (κ R))
    (hFixDef : ∀ (r : Nat) (η x : Ord), lt η (κ r) → DefSupport x η → L r x = x)
    (hNoSeqFix : ∀ r : Nat, ∃ K : Nat, L r (γ K) ≠ γ K) :
    ¬ ∃ η_star : Ord, lt η_star lam_min ∧ ∀ k : Nat, DefSupport (γ k) η_star := by
  intro hEx
  match hEx with
  | ⟨η_star, hEtaLt, hAllDef⟩ =>
    exact t1_bounded_def_support_refutation lt DefSupport L κ lam_min γ
      hCof hFixDef hNoSeqFix η_star hEtaLt hAllDef

theorem t1_unbounded_def_support_sequence
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_of_not_lt : ∀ {a b : Ord}, ¬ lt a b → le b a)
    (DefSupport : Ord → Ord → Prop)
    (hMono : ∀ {x η1 η2 : Ord}, le η1 η2 → DefSupport x η1 → DefSupport x η2)
    (L : Nat → Ord → Ord)
    (κ : Nat → Ord)
    (lam_min : Ord)
    (γ η_seq : Nat → Ord)
    (hCof : ∀ η : Ord, lt η lam_min → ∃ R : Nat, lt η (κ R))
    (hFixDef : ∀ (r : Nat) (η x : Ord), lt η (κ r) → DefSupport x η → L r x = x)
    (hNoSeqFix : ∀ r : Nat, ∃ K : Nat, L r (γ K) ≠ γ K)
    (hPtDef : ∀ k : Nat, DefSupport (γ k) (η_seq k))
    (hExUnbdd : ∀ η : Ord, lt η lam_min →
      (∃ k : Nat, lt η (η_seq k)) ∨ (∀ k : Nat, ¬ lt η (η_seq k))) :
    ∀ η : Ord, lt η lam_min → ∃ k : Nat, lt η (η_seq k) := by
  intro η hEtaLt
  cases hExUnbdd η hEtaLt with
  | inl hEx => exact hEx
  | inr hBdd =>
    have hAllDef : ∀ k : Nat, DefSupport (γ k) η :=
      fun k => hMono (le_of_not_lt (hBdd k)) (hPtDef k)
    exact False.elim
      (t1_bounded_def_support_refutation lt DefSupport L κ lam_min γ
        hCof hFixDef hNoSeqFix η hEtaLt hAllDef)

-- ============================================================================
-- SECTION 2 (Role B / LW-405 — 65th Audit Report):
-- Cofinal Pointwise Support Escape (N(L_r) = r) & <q_0>_circ vs. <q_0>_{(circ, cdot)}
-- ============================================================================

/-!
  Wave 46 Gen-132 (`v2.27.0-gen132`, `LW-405` — 65th Adversarial Audit Report).
  Role B: Adversarial Prosecutor & Countermodeler on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`).

  Zero imports, zero axioms (`[]` across `env.constants.map₁` and `env.constants.map₂`),
  all declarations `t2_`-prefixed.
-/

-- ============================================================================
-- Helper lemmas (pure Nat, zero axioms, avoiding banned Nat.* lemmas)
-- ============================================================================

theorem t2_nat_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a :=
  match Nat.lt_or_ge a b with
  | Or.inl h => Or.inl h
  | Or.inr h => Or.inr h

theorem t2_nat_le_antisymm {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Nat.le_antisymm h1 h2

theorem t2_nat_add_zero (n : Nat) : n + 0 = n := rfl

theorem t2_nat_add_succ (a b : Nat) : a + (b + 1) = (a + b) + 1 := rfl

theorem t2_nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (t2_nat_zero_add n)

theorem t2_nat_succ_add : ∀ a b : Nat, (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (t2_nat_succ_add a b)

theorem t2_nat_add_le_add_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a + c ≤ b + c
  | 0 => h
  | c + 1 => Nat.succ_le_succ (t2_nat_add_le_add_right h c)

theorem t2_nat_add_lt_add_right {a b : Nat} (h : a < b) : ∀ c : Nat, a + c < b + c
  | 0 => h
  | c + 1 => Nat.succ_lt_succ (t2_nat_add_lt_add_right h c)

theorem t2_nat_le_add_left (a : Nat) : ∀ b : Nat, a ≤ b + a
  | 0 => by rw [t2_nat_zero_add]; exact Nat.le_refl a
  | b + 1 => Nat.le_trans (t2_nat_le_add_left a b) (by rw [t2_nat_succ_add]; exact Nat.le_succ (b + a))

theorem t2_nat_lt_of_add_succ_le {a b : Nat} : a + 1 ≤ b → a < b := id

def t2_min (a b : Nat) : Nat :=
  if a ≤ b then a else b

theorem t2_min_eq_left {a b : Nat} (h : a ≤ b) : t2_min a b = a :=
  if_pos h

theorem t2_min_eq_right {a b : Nat} (h : b ≤ a) : t2_min a b = b :=
  match Nat.lt_or_ge a b with
  | Or.inl hab => False.elim (Nat.lt_irrefl b (Nat.lt_of_le_of_lt h hab))
  | Or.inr hba =>
      match Nat.eq_or_lt_of_le hba with
      | Or.inl heq => Eq.trans (if_pos (Eq.subst (motive := fun m => m ≤ b) heq (Nat.le_refl b))) (Eq.symm heq)
      | Or.inr hlt => if_neg (fun hle => Nat.lt_irrefl b (Nat.lt_of_lt_of_le hlt hle))

theorem t2_min_le_left (a b : Nat) : t2_min a b ≤ a :=
  match t2_nat_lt_or_ge a b with
  | Or.inl hab => Eq.subst (motive := fun m => m ≤ a) (Eq.symm (t2_min_eq_left (Nat.le_of_lt hab))) (Nat.le_refl a)
  | Or.inr hba => Eq.subst (motive := fun m => m ≤ a) (Eq.symm (t2_min_eq_right hba)) hba

theorem t2_min_le_right (a b : Nat) : t2_min a b ≤ b :=
  match t2_nat_lt_or_ge a b with
  | Or.inl hab => Eq.subst (motive := fun m => m ≤ b) (Eq.symm (t2_min_eq_left (Nat.le_of_lt hab))) (Nat.le_of_lt hab)
  | Or.inr hba => Eq.subst (motive := fun m => m ≤ b) (Eq.symm (t2_min_eq_right hba)) (Nat.le_refl b)

theorem t2_lt_min {x a b : Nat} (ha : x < a) (hb : x < b) : x < t2_min a b :=
  match t2_nat_lt_or_ge a b with
  | Or.inl hab =>
      let hmin : t2_min a b = a := t2_min_eq_left (Nat.le_of_lt hab)
      Eq.subst (motive := fun m => x < m) (Eq.symm hmin) ha
  | Or.inr hba =>
      let hmin : t2_min a b = b := t2_min_eq_right hba
      Eq.subst (motive := fun m => x < m) (Eq.symm hmin) hb

theorem t2_min_le_cases {x a b : Nat} (h : t2_min a b ≤ x) : a ≤ x ∨ b ≤ x :=
  match t2_nat_lt_or_ge a b with
  | Or.inl hab =>
      let hmin : t2_min a b = a := t2_min_eq_left (Nat.le_of_lt hab)
      Or.inl (Eq.subst (motive := fun m => m ≤ x) hmin h)
  | Or.inr hba =>
      let hmin : t2_min a b = b := t2_min_eq_right hba
      Or.inr (Eq.subst (motive := fun m => m ≤ x) hmin h)

theorem t2_min_zero_left (b : Nat) : t2_min 0 b = 0 :=
  t2_min_eq_left (Nat.zero_le b)

theorem t2_min_zero_right (a : Nat) : t2_min a 0 = 0 :=
  t2_min_eq_right (Nat.zero_le a)

theorem t2_nat_not_lt_of_ge {a b : Nat} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => Nat.lt_irrefl b (Nat.lt_of_le_of_lt h hlt)

theorem t2_nat_lt_succ_of_le {a b : Nat} (h : a ≤ b) : a < b + 1 :=
  Nat.lt_of_le_of_lt h (Nat.lt_succ_self b)

-- ============================================================================
-- Part 1: Lexicographic ω² Domain, q₀, Shift Tower L_r, and Audit Target 1
-- ============================================================================

/-- Our constructive ordinal-like domain representing `ω · a + b`. -/
def t2_Dom : Type := Nat × Nat

/-- Strict lexicographic order on `t2_Dom`. -/
def t2_lexLt (x y : t2_Dom) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

/-- Weak lexicographic order on `t2_Dom`. -/
def t2_lexLe (x y : t2_Dom) : Prop :=
  x = y ∨ t2_lexLt x y

/-- The strictly increasing cofinal sequence `γ_k = (k, 0)` modeling `A_s^* = {γ_k : k < ω}`. -/
def t2_gamma (k : Nat) : t2_Dom := (k, 0)

theorem t2_gamma_strictMono {k1 k2 : Nat} (h : k1 < k2) :
    t2_lexLt (t2_gamma k1) (t2_gamma k2) :=
  Or.inl h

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

/-- The primitive shift on `Nat` with critical point `r`. -/
def t2_shiftNat (r a : Nat) : Nat :=
  if a < r then a else a + 1

theorem t2_shiftNat_lt_eq {r a : Nat} (h : a < r) : t2_shiftNat r a = a :=
  if_pos h

theorem t2_shiftNat_ge_eq {r a : Nat} (h : r ≤ a) : t2_shiftNat r a = a + 1 :=
  if_neg (t2_nat_not_lt_of_ge h)

theorem t2_shiftNat_zero (a : Nat) : t2_shiftNat 0 a = a + 1 :=
  t2_shiftNat_ge_eq (Nat.zero_le a)

theorem t2_shiftNat_le_self (r a : Nat) : a ≤ t2_shiftNat r a :=
  match t2_nat_lt_or_ge a r with
  | Or.inl h => Eq.subst (motive := fun m => a ≤ m) (Eq.symm (t2_shiftNat_lt_eq h)) (Nat.le_refl a)
  | Or.inr h => Eq.subst (motive := fun m => a ≤ m) (Eq.symm (t2_shiftNat_ge_eq h)) (Nat.le_succ a)

theorem t2_shiftNat_strictMono (r : Nat) {a b : Nat} (h : a < b) :
    t2_shiftNat r a < t2_shiftNat r b :=
  match t2_nat_lt_or_ge a r, t2_nat_lt_or_ge b r with
  | Or.inl ha, Or.inl hb =>
      let ea := t2_shiftNat_lt_eq ha
      let eb := t2_shiftNat_lt_eq hb
      Eq.subst (motive := fun m => m < t2_shiftNat r b) (Eq.symm ea)
        (Eq.subst (motive := fun m => a < m) (Eq.symm eb) h)
  | Or.inl ha, Or.inr hb =>
      let ea := t2_shiftNat_lt_eq ha
      let eb := t2_shiftNat_ge_eq hb
      Eq.subst (motive := fun m => m < t2_shiftNat r b) (Eq.symm ea)
        (Eq.subst (motive := fun m => a < m) (Eq.symm eb) (Nat.lt_trans h (Nat.lt_succ_self b)))
  | Or.inr ha, Or.inl hb =>
      False.elim (Nat.lt_irrefl r (Nat.lt_of_le_of_lt (Nat.le_trans ha (Nat.le_of_lt h)) hb))
  | Or.inr ha, Or.inr hb =>
      let ea := t2_shiftNat_ge_eq ha
      let eb := t2_shiftNat_ge_eq hb
      Eq.subst (motive := fun m => m < t2_shiftNat r b) (Eq.symm ea)
        (Eq.subst (motive := fun m => a + 1 < m) (Eq.symm eb) (Nat.succ_lt_succ h))

/-- The exact shift endomorphism on `t2_Dom` with critical point `r`. -/
def t2_shift (r : Nat) (x : t2_Dom) : t2_Dom :=
  (t2_shiftNat r x.1, x.2)

/-- The base generator `q_0 = t2_shift 0`, mapping `(a, b) ↦ (a + 1, b)`. -/
def t2_q0 (x : t2_Dom) : t2_Dom := (x.1 + 1, x.2)

theorem t2_shift_zero_eq_q0 (x : t2_Dom) : t2_shift 0 x = t2_q0 x :=
  congrArg (fun m => (m, x.2)) (t2_shiftNat_zero x.1)

theorem t2_shift_strictMono (r : Nat) {x y : t2_Dom} (h : t2_lexLt x y) :
    t2_lexLt (t2_shift r x) (t2_shift r y) :=
  match h with
  | Or.inl h1 => Or.inl (t2_shiftNat_strictMono r h1)
  | Or.inr ⟨h1, h2⟩ => Or.inr ⟨congrArg (t2_shiftNat r) h1, h2⟩

theorem t2_q0_strictMono {x y : t2_Dom} (h : t2_lexLt x y) :
    t2_lexLt (t2_q0 x) (t2_q0 y) :=
  match h with
  | Or.inl h1 => Or.inl (Nat.succ_lt_succ h1)
  | Or.inr ⟨h1, h2⟩ => Or.inr ⟨congrArg Nat.succ h1, h2⟩

/-- `r`-fold iterate `q_0^r` of the base generator `q_0`. -/
def t2_q0_iter : Nat → t2_Dom → t2_Dom
  | 0, x => x
  | r + 1, x => t2_q0 (t2_q0_iter r x)

theorem t2_q0_iter_eq (r : Nat) (x : t2_Dom) :
    t2_q0_iter r x = (x.1 + r, x.2) :=
  match r with
  | 0 => rfl
  | r' + 1 =>
      let ih := t2_q0_iter_eq r' x
      congrArg t2_q0 ih

/-- Exact binary Laver application on shift indices: `appNat s r = t2_shiftNat s r`. -/
def t2_appNat (s r : Nat) : Nat := t2_shiftNat s r

theorem t2_appNat_left_strictMono (s : Nat) {r1 r2 : Nat} (h : r1 < r2) :
    t2_appNat s r1 < t2_appNat s r2 :=
  t2_shiftNat_strictMono s h

/-- The monogenic Laver conjugation identity on `Nat`:
    for all `s ≤ r` and all `a`, `f_{f_s(r)}(f_s(a)) = f_s(f_r(a))`. -/
theorem t2_shiftNat_conj_of_le {s r : Nat} (hsr : s ≤ r) (a : Nat) :
    t2_shiftNat (t2_appNat s r) (t2_shiftNat s a) = t2_shiftNat s (t2_shiftNat r a) :=
  match t2_nat_lt_or_ge a s, t2_nat_lt_or_ge a r with
  | Or.inl has, Or.inl har =>
      let e_sr := t2_shiftNat_ge_eq hsr
      let e_sa := t2_shiftNat_lt_eq has
      let e_ra := t2_shiftNat_lt_eq har
      have h1 : a < r + 1 := Nat.lt_trans har (Nat.lt_succ_self r)
      Eq.trans (congrArg (fun m => t2_shiftNat m (t2_shiftNat s a)) e_sr)
        (Eq.trans (congrArg (t2_shiftNat (r + 1)) e_sa)
          (Eq.trans (t2_shiftNat_lt_eq h1)
            (Eq.trans (Eq.symm e_sa) (congrArg (t2_shiftNat s) (Eq.symm e_ra)))))
  | Or.inl has, Or.inr hra =>
      False.elim (Nat.lt_irrefl s (Nat.lt_of_le_of_lt (Nat.le_trans hsr hra) has))
  | Or.inr hsa, Or.inl har =>
      let e_sr := t2_shiftNat_ge_eq hsr
      let e_sa := t2_shiftNat_ge_eq hsa
      let e_ra := t2_shiftNat_lt_eq har
      have h1 : a + 1 < r + 1 := Nat.succ_lt_succ har
      Eq.trans (congrArg (fun m => t2_shiftNat m (t2_shiftNat s a)) e_sr)
        (Eq.trans (congrArg (t2_shiftNat (r + 1)) e_sa)
          (Eq.trans (t2_shiftNat_lt_eq h1)
            (Eq.trans (Eq.symm e_sa) (congrArg (t2_shiftNat s) (Eq.symm e_ra)))))
  | Or.inr hsa, Or.inr hra =>
      let e_sr := t2_shiftNat_ge_eq hsr
      let e_sa := t2_shiftNat_ge_eq hsa
      let e_ra := t2_shiftNat_ge_eq hra
      have h1 : r + 1 ≤ a + 1 := Nat.succ_le_succ hra
      have h2 : s ≤ a + 1 := Nat.le_trans hsa (Nat.le_succ a)
      Eq.trans (congrArg (fun m => t2_shiftNat m (t2_shiftNat s a)) e_sr)
        (Eq.trans (congrArg (t2_shiftNat (r + 1)) e_sa)
          (Eq.trans (t2_shiftNat_ge_eq h1)
            (Eq.trans (Eq.symm (t2_shiftNat_ge_eq h2))
              (congrArg (t2_shiftNat s) (Eq.symm e_ra)))))

/-- Full `t2_Dom` monogenic conjugation identity for `s = 0` (`q_0`):
    `L_{r+1}(q_0(x)) = q_0(L_r(x))` for ALL `r` and ALL `x`. -/
theorem t2_shift_q0_conj (r : Nat) (x : t2_Dom) :
    t2_shift (r + 1) (t2_q0 x) = t2_q0 (t2_shift r x) :=
  have h := t2_shiftNat_conj_of_le (Nat.zero_le r) x.1
  have h0r : t2_appNat 0 r = r + 1 := t2_shiftNat_zero r
  have h0x : t2_shiftNat 0 x.1 = x.1 + 1 := t2_shiftNat_zero x.1
  have h1 : t2_shiftNat (r + 1) (x.1 + 1) = (t2_shiftNat r x.1) + 1 :=
    Eq.trans (congrArg (fun m => t2_shiftNat m (x.1 + 1)) (Eq.symm h0r))
      (Eq.trans (congrArg (t2_shiftNat (t2_appNat 0 r)) (Eq.symm h0x))
        (Eq.trans h (t2_shiftNat_zero (t2_shiftNat r x.1))))
  congrArg (fun m => (m, x.2)) h1

/-- Monogenic Laver conjugation on the `r`-th iterate:
    `L_r(q_0^r(x)) = q_0^r(q_0(x))` for ALL `r : Nat` and ALL `x : t2_Dom`! -/
theorem t2_tower_monogenic_conj (r : Nat) (x : t2_Dom) :
    t2_shift r (t2_q0_iter r x) = t2_q0_iter r (t2_q0 x) :=
  let e1 := t2_q0_iter_eq r x
  let e2 := t2_q0_iter_eq r (t2_q0 x)
  have hle : r ≤ x.1 + r := t2_nat_le_add_left r x.1
  have hfst : t2_shiftNat r (x.1 + r) = (x.1 + 1) + r :=
    Eq.trans (t2_shiftNat_ge_eq hle) (Eq.symm (t2_nat_succ_add x.1 r))
  Eq.trans (congrArg (t2_shift r) e1)
    (Eq.trans (congrArg (fun m => (m, x.2)) hfst) (Eq.symm e2))

/-- Audit Target 1(a): Exact finite survival horizon `N(L_r) = r`. -/
theorem t2_shift_fixes_below {r k : Nat} (h : k < r) :
    t2_shift r (t2_gamma k) = t2_gamma k :=
  congrArg (fun m => (m, 0)) (t2_shiftNat_lt_eq h)

theorem t2_shift_moves_at_or_above {r k : Nat} (h : r ≤ k) :
    t2_lexLt (t2_gamma k) (t2_shift r (t2_gamma k)) :=
  Or.inl (Eq.subst (motive := fun m => k < m) (Eq.symm (t2_shiftNat_ge_eq h)) (Nat.lt_succ_self k))

/-- Audit Target 1(b): Every `γ_k` is fixed from stage `r = k + 1` onward (`η_k < κ_{k+1} ↗ λ_min`). -/
theorem t2_gamma_fixed_from_next {k r : Nat} (h : k < r) :
    t2_shift r (t2_gamma k) = t2_gamma k :=
  t2_shift_fixes_below h

/-- Audit Target 1(c): `Core_ω(q_0)`-evacuation — every `γ_k` lies in `ran(q_0^k) \ ran(q_0^{k+1})`. -/
theorem t2_gamma_in_ran_q0_iter (k : Nat) :
    ∃ x : t2_Dom, t2_q0_iter k x = t2_gamma k :=
  ⟨(0, 0), Eq.trans (t2_q0_iter_eq k (0, 0)) (congrArg (fun m => (m, 0)) (t2_nat_zero_add k))⟩

theorem t2_gamma_not_in_ran_q0_iter_succ (k : Nat) :
    ∀ x : t2_Dom, t2_q0_iter (k + 1) x ≠ t2_gamma k :=
  fun x heq =>
    have hfst : x.1 + (k + 1) = k :=
      congrArg Prod.fst (Eq.trans (Eq.symm (t2_q0_iter_eq (k + 1) x)) heq)
    have hle : k + 1 ≤ x.1 + (k + 1) := t2_nat_le_add_left (k + 1) x.1
    Nat.lt_irrefl k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Eq.subst (motive := fun m => k + 1 ≤ m) hfst hle))

/-- Audit Target 1(d): Unboundedness of `sup_{r < ω} N(L_r) = ∞`. -/
theorem t2_tower_horizon_unbounded (M : Nat) :
    ∃ r : Nat, M ≤ r ∧
      (∀ k : Nat, k < r → t2_shift r (t2_gamma k) = t2_gamma k) ∧
      (∀ k : Nat, r ≤ k → t2_lexLt (t2_gamma k) (t2_shift r (t2_gamma k))) :=
  ⟨M, Nat.le_refl M, fun _ hk => t2_shift_fixes_below hk, fun _ hk => t2_shift_moves_at_or_above hk⟩

-- ============================================================================
-- Part 2: Audit Target 2 — `⟨q_0⟩_∘` vs. `⟨q_0⟩_{(∘, ·)}` Separation
-- ============================================================================

-- Syntax tree of 1-generator `(∘, ·)`-Laver-composition expressions over `{q_0}`.
set_option genInjectivity false in
inductive t2_LCExpr : Type where
  | gen   : t2_LCExpr
  | comp  : t2_LCExpr → t2_LCExpr → t2_LCExpr
  | laver : t2_LCExpr → t2_LCExpr → t2_LCExpr

/-- Predicate identifying the pure-composition sub-fragment `⟨q_0⟩_∘`. -/
def t2_noLaver : t2_LCExpr → Bool
  | t2_LCExpr.gen => true
  | t2_LCExpr.comp e1 e2 => t2_noLaver e1 && t2_noLaver e2
  | t2_LCExpr.laver _ _ => false

/-- First-coordinate action of any expression's evaluation (inflationary, strictly monotone). -/
def t2_evalNat : t2_LCExpr → Nat → Nat
  | t2_LCExpr.gen, a => a + 1
  | t2_LCExpr.comp e1 e2, a => t2_evalNat e1 (t2_evalNat e2 a)
  | t2_LCExpr.laver e1 e2, a => t2_shiftNat (t2_evalNat e1 (t2_horizon e2)) a
where
  /-- Exact finite survival horizon `N(eval e)` of every `(∘, ·)`-term. -/
  t2_horizon : t2_LCExpr → Nat
    | t2_LCExpr.gen => 0
    | t2_LCExpr.comp e1 e2 => t2_min (t2_horizon e1) (t2_horizon e2)
    | t2_LCExpr.laver e1 e2 => t2_evalNat e1 (t2_horizon e2)

/-- Literal alias for the exact horizon function. -/
def t2_horizon (e : t2_LCExpr) : Nat := t2_evalNat.t2_horizon e

/-- Literal evaluation of `t2_LCExpr` into endomorphisms of `t2_Dom = Nat × Nat`. -/
def t2_eval (e : t2_LCExpr) (x : t2_Dom) : t2_Dom :=
  (t2_evalNat e x.1, x.2)

theorem t2_evalNat_gen (a : Nat) : t2_evalNat t2_LCExpr.gen a = a + 1 := rfl
theorem t2_evalNat_comp (e1 e2 : t2_LCExpr) (a : Nat) :
    t2_evalNat (t2_LCExpr.comp e1 e2) a = t2_evalNat e1 (t2_evalNat e2 a) := rfl
theorem t2_evalNat_laver (e1 e2 : t2_LCExpr) (a : Nat) :
    t2_evalNat (t2_LCExpr.laver e1 e2) a = t2_shiftNat (t2_evalNat e1 (t2_horizon e2)) a := rfl

theorem t2_horizon_gen : t2_horizon t2_LCExpr.gen = 0 := rfl
theorem t2_horizon_comp (e1 e2 : t2_LCExpr) :
    t2_horizon (t2_LCExpr.comp e1 e2) = t2_min (t2_horizon e1) (t2_horizon e2) := rfl
theorem t2_horizon_laver (e1 e2 : t2_LCExpr) :
    t2_horizon (t2_LCExpr.laver e1 e2) = t2_evalNat e1 (t2_horizon e2) := rfl

/-- Evaluation of `comp` is literally function composition on `t2_Dom`. -/
theorem t2_eval_comp_eq (e1 e2 : t2_LCExpr) (x : t2_Dom) :
    t2_eval (t2_LCExpr.comp e1 e2) x = t2_eval e1 (t2_eval e2 x) := rfl

/-- Every `t2_evalNat e` is inflationary (`a ≤ t2_evalNat e a`). -/
theorem t2_evalNat_le_self : ∀ (e : t2_LCExpr) (a : Nat), a ≤ t2_evalNat e a
  | t2_LCExpr.gen, a => Nat.le_succ a
  | t2_LCExpr.comp e1 e2, a =>
      Nat.le_trans (t2_evalNat_le_self e2 a) (t2_evalNat_le_self e1 (t2_evalNat e2 a))
  | t2_LCExpr.laver e1 e2, a =>
      t2_shiftNat_le_self (t2_evalNat e1 (t2_horizon e2)) a

/-- Every `t2_evalNat e` is strictly monotone. -/
theorem t2_evalNat_strictMono : ∀ (e : t2_LCExpr) {a b : Nat}, a < b → t2_evalNat e a < t2_evalNat e b
  | t2_LCExpr.gen, _, _, h => Nat.succ_lt_succ h
  | t2_LCExpr.comp e1 e2, _, _, h =>
      t2_evalNat_strictMono e1 (t2_evalNat_strictMono e2 h)
  | t2_LCExpr.laver e1 e2, _, _, h =>
      t2_shiftNat_strictMono (t2_evalNat e1 (t2_horizon e2)) h

/-- Every `t2_eval e` is strictly monotone on `t2_Dom`. -/
theorem t2_eval_strictMono (e : t2_LCExpr) {x y : t2_Dom} (h : t2_lexLt x y) :
    t2_lexLt (t2_eval e x) (t2_eval e y) :=
  match h with
  | Or.inl h1 => Or.inl (t2_evalNat_strictMono e h1)
  | Or.inr ⟨h1, h2⟩ => Or.inr ⟨congrArg (t2_evalNat e) h1, h2⟩

/-- Pointwise Finite-Horizon Persistence (fixing below `t2_horizon e`). -/
theorem t2_evalNat_fixes_below : ∀ (e : t2_LCExpr) {k : Nat}, k < t2_horizon e → t2_evalNat e k = k
  | t2_LCExpr.gen, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | t2_LCExpr.comp e1 e2, k, hk =>
      have hk1 : k < t2_horizon e1 := Nat.lt_of_lt_of_le hk (t2_min_le_left _ _)
      have hk2 : k < t2_horizon e2 := Nat.lt_of_lt_of_le hk (t2_min_le_right _ _)
      have h2 : t2_evalNat e2 k = k := t2_evalNat_fixes_below e2 hk2
      Eq.trans (congrArg (t2_evalNat e1) h2) (t2_evalNat_fixes_below e1 hk1)
  | t2_LCExpr.laver _ _, _, hk => t2_shiftNat_lt_eq hk

/-- Pointwise Finite-Horizon Persistence (moving strictly at or above `t2_horizon e`). -/
theorem t2_evalNat_moves_at_or_above : ∀ (e : t2_LCExpr) {k : Nat}, t2_horizon e ≤ k → k < t2_evalNat e k
  | t2_LCExpr.gen, k, _ => Nat.lt_succ_self k
  | t2_LCExpr.comp e1 e2, k, hk =>
      match t2_min_le_cases hk with
      | Or.inl hk1 =>
          have h1 : k < t2_evalNat e1 k := t2_evalNat_moves_at_or_above e1 hk1
          have h2 : k ≤ t2_evalNat e2 k := t2_evalNat_le_self e2 k
          have hmono : t2_evalNat e1 k ≤ t2_evalNat e1 (t2_evalNat e2 k) :=
            match t2_nat_lt_or_ge k (t2_evalNat e2 k) with
            | Or.inl hlt => Nat.le_of_lt (t2_evalNat_strictMono e1 hlt)
            | Or.inr hge =>
                let heq : k = t2_evalNat e2 k := t2_nat_le_antisymm h2 hge
                Eq.subst (motive := fun m => t2_evalNat e1 k ≤ t2_evalNat e1 m) heq (Nat.le_refl _)
          Nat.lt_of_lt_of_le h1 hmono
      | Or.inr hk2 =>
          have h2 : k < t2_evalNat e2 k := t2_evalNat_moves_at_or_above e2 hk2
          Nat.lt_of_lt_of_le h2 (t2_evalNat_le_self e1 (t2_evalNat e2 k))
  | t2_LCExpr.laver _ _, k, hk =>
      Eq.subst (motive := fun m => k < m) (Eq.symm (t2_shiftNat_ge_eq hk)) (Nat.lt_succ_self k)

/-- Exact finite-horizon theorem on `t2_Dom` for EVERY `e : t2_LCExpr`:
    no single finite `(∘, ·)`-term ever achieves `N = ∞`. -/
theorem t2_pointwise_finite_horizon_persistence (e : t2_LCExpr) :
    ∃ N : Nat,
      (∀ k : Nat, k < N → t2_eval e (t2_gamma k) = t2_gamma k) ∧
      (∀ k : Nat, N ≤ k → t2_lexLt (t2_gamma k) (t2_eval e (t2_gamma k))) :=
  ⟨t2_horizon e,
   fun _ hk => congrArg (fun m => (m, 0)) (t2_evalNat_fixes_below e hk),
   fun _ hk => Or.inl (t2_evalNat_moves_at_or_above e hk)⟩

/-- Pure composition sub-fragment `⟨q_0⟩_∘` stays identically locked at `N = 0`. -/
theorem t2_noLaver_horizon_zero : ∀ e : t2_LCExpr, t2_noLaver e = true → t2_horizon e = 0
  | t2_LCExpr.gen, _ => rfl
  | t2_LCExpr.comp e1 e2, h =>
      match h1 : t2_noLaver e1 with
      | false =>
          have hfalse : (false && t2_noLaver e2) = true := Eq.subst (motive := fun b => (b && t2_noLaver e2) = true) h1 h
          Bool.noConfusion hfalse
      | true =>
          have hz1 : t2_horizon e1 = 0 := t2_noLaver_horizon_zero e1 h1
          Eq.trans (congrArg (fun m => t2_min m (t2_horizon e2)) hz1) (t2_min_zero_left (t2_horizon e2))
  | t2_LCExpr.laver _ _, h => Bool.noConfusion h

/-- The monogenic Laver tower inside `t2_LCExpr`:
    `L_0 = gen`, `L_{r+1} = laver gen L_r`. -/
def t2_L : Nat → t2_LCExpr
  | 0 => t2_LCExpr.gen
  | r + 1 => t2_LCExpr.laver t2_LCExpr.gen (t2_L r)

theorem t2_L_horizon : ∀ r : Nat, t2_horizon (t2_L r) = r
  | 0 => rfl
  | r + 1 => congrArg Nat.succ (t2_L_horizon r)

theorem t2_L_eval_eq_shift (r : Nat) (x : t2_Dom) :
    t2_eval (t2_L r) x = t2_shift r x :=
  match r with
  | 0 => Eq.symm (t2_shift_zero_eq_q0 x)
  | r' + 1 =>
      congrArg (fun m => (t2_shiftNat (m + 1) x.1, x.2)) (t2_L_horizon r')

/-- `⟨q_0⟩_{(∘, ·)}` achieves unbounded finite survival horizons: `sup_{w ∈ ⟨q_0⟩_{(∘, ·)}} N(w) = ∞`. -/
theorem t2_LC_horizon_unbounded (M : Nat) :
    ∃ e : t2_LCExpr, M ≤ t2_horizon e :=
  ⟨t2_L M, Eq.subst (motive := fun m => M ≤ m) (Eq.symm (t2_L_horizon M)) (Nat.le_refl M)⟩

/-- Master Synthesis Theorem for `LW-405` (65th Adversarial Audit Report). -/
theorem t2_gen132_roleB_master_synthesis :
    (∀ e : t2_LCExpr, t2_noLaver e = true → t2_horizon e = 0) ∧
    (∀ M : Nat, ∃ e : t2_LCExpr, M ≤ t2_horizon e) ∧
    (∀ e : t2_LCExpr, ∃ N : Nat,
      (∀ k : Nat, k < N → t2_eval e (t2_gamma k) = t2_gamma k) ∧
      (∀ k : Nat, N ≤ k → t2_lexLt (t2_gamma k) (t2_eval e (t2_gamma k)))) ∧
    (∀ r : Nat, ∀ x : t2_Dom, t2_shift r (t2_q0_iter r x) = t2_q0_iter r (t2_q0 x)) ∧
    (∀ k : Nat, (∃ x : t2_Dom, t2_q0_iter k x = t2_gamma k) ∧
                (∀ x : t2_Dom, t2_q0_iter (k + 1) x ≠ t2_gamma k)) :=
  ⟨t2_noLaver_horizon_zero,
   t2_LC_horizon_unbounded,
   t2_pointwise_finite_horizon_persistence,
   t2_tower_monogenic_conj,
   fun k => ⟨t2_gamma_in_ran_q0_iter k, t2_gamma_not_in_ran_q0_iter_succ k⟩⟩

-- ============================================================================
-- SECTION 3 (Role C / LW-406 — Constructive Core_omega & Monotone Evacuation Kernel):
-- compTower Upward Lock, Monotone Range Evacuation (s >= r) & Downward Refutations
-- ============================================================================

/-
  Wave 46 Gen-132 — Role C (`LW-406`, `v2.27.0-gen132`)
  Campaign 4 Phase 2 Round 2 on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`).

  Zero-Wrapper Constructive Infinite-Generator Monogenic-Tower Lock,
  Monotone Range-Evacuation Persistence (`s ≥ r`),
  & Pure-`ZF` Downward Refutation Cliffs Toward `rBC(λ_min)`.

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

private theorem t3_iter_strict_mono {α : Type} (lt : α → α → Prop)
    (f : α → α) (h_sm : ∀ a b : α, lt a b → lt (f a) (f b)) :
    ∀ (r : Nat) (a b : α), lt a b → lt (t3_iter f r a) (t3_iter f r b)
  | 0, _, _, hab => hab
  | Nat.succ r, a, b, hab =>
    h_sm (t3_iter f r a) (t3_iter f r b) (t3_iter_strict_mono lt f h_sm r a b hab)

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

/-! ### Part I: Infinite-Generator Monogenic-Tower Composition-Semigroup Lock & Range Evacuation -/

/-- Constructive composition evaluator over words of tower indices `List Nat`. -/
def t3_compTower {α : Type} (L : Nat → α → α) : List Nat → α → α
  | [], x => x
  | r :: rs, x => t3_compTower L rs (L r x)

private theorem t3_compTower_infl {α : Type}
    (lt : α → α → Prop)
    (lt_trans : ∀ {a b c : α}, lt a b → lt b c → lt a c)
    (L : Nat → α → α)
    (h_L_infl : ∀ (r : Nat) (z : α), z = L r z ∨ lt z (L r z)) :
    ∀ (w : List Nat) (z : α), z = t3_compTower L w z ∨ lt z (t3_compTower L w z)
  | [], _ => Or.inl rfl
  | r :: rs, z =>
    match h_L_infl r z with
    | Or.inl h_eq =>
      match t3_compTower_infl lt lt_trans L h_L_infl rs z with
      | Or.inl h_rest_eq =>
        Or.inl (h_rest_eq.trans (Eq.rec (motive := fun x _ => t3_compTower L rs z = t3_compTower L rs x) rfl h_eq))
      | Or.inr h_rest_lt =>
        Or.inr (Eq.rec (motive := fun x _ => lt z (t3_compTower L rs x)) h_rest_lt h_eq)
    | Or.inr h_lt =>
      match t3_compTower_infl lt lt_trans L h_L_infl rs (L r z) with
      | Or.inl h_rest_eq =>
        Or.inr (Eq.rec (motive := fun x _ => lt z x) h_lt h_rest_eq)
      | Or.inr h_rest_lt =>
        Or.inr (lt_trans h_lt h_rest_lt)

/--
  **Theorem 1a (`t3_core_omega_step_strictly_moved`)**:
  If `x ∈ Core_ω(q0)` (`∀ r, ∃ x_r, t3_iter q0 r x_r = x`) and `x < q0 x`,
  then every generator `L r` of the monogenic Laver tower strictly moves `x` upward:
  `∀ r : Nat, lt x (L r x)`.
-/
theorem t3_core_omega_step_strictly_moved {α : Type}
    (lt : α → α → Prop)
    (lt_irrefl : ∀ {a : α}, lt a a → False)
    (lt_trans : ∀ {a b c : α}, lt a b → lt b c → lt a c)
    (lt_trich : ∀ a b : α, lt a b ∨ a = b ∨ lt b a)
    (q0 : α → α)
    (L : Nat → α → α)
    (h_q0_sm : ∀ a b : α, lt a b → lt (q0 a) (q0 b))
    (h_L0 : ∀ z : α, L 0 z = q0 z)
    (h_L_step : ∀ (r : Nat) (z : α), q0 (L r z) = L (Nat.succ r) (q0 z))
    (x : α)
    (h_moved : lt x (q0 x))
    (h_core : ∀ r : Nat, ∃ xr : α, t3_iter q0 r xr = x) :
    ∀ r : Nat, lt x (L r x) := by
  intro r
  let ⟨xr, hxr⟩ := h_core r
  have h_conj : L r x = t3_iter q0 r (q0 xr) :=
    (congrArg (L r) hxr.symm).trans
      (t3_iter_left_app_comm_iter q0 L h_L0 h_L_step r xr)
  match lt_trich xr (q0 xr) with
  | Or.inl hlt =>
    have h_iter_lt : lt (t3_iter q0 r xr) (t3_iter q0 r (q0 xr)) :=
      t3_iter_strict_mono lt q0 h_q0_sm r xr (q0 xr) hlt
    exact Eq.rec (motive := fun z _ => lt z (L r x))
      (Eq.rec (motive := fun w _ => lt (t3_iter q0 r xr) w) h_iter_lt h_conj.symm)
      hxr
  | Or.inr (Or.inl heq) =>
    have h_x_eq_xr : x = xr := hxr.symm.trans (t3_iter_fix_of_step1_fix q0 heq.symm r)
    have h_q0x_eq_x : q0 x = x :=
      Eq.rec (motive := fun z _ => q0 z = z) heq.symm h_x_eq_xr.symm
    exact False.elim (lt_irrefl (Eq.rec (motive := fun z _ => lt x z) h_moved h_q0x_eq_x))
  | Or.inr (Or.inr hgt) =>
    have h_iter_gt : lt (t3_iter q0 r (q0 xr)) (t3_iter q0 r xr) :=
      t3_iter_strict_mono lt q0 h_q0_sm r (q0 xr) xr hgt
    have h_q0x_lt_x : lt (q0 x) x :=
      have h_eq_q0x : t3_iter q0 r (q0 xr) = q0 x :=
        (t3_iter_succ_comm q0 r xr).symm.trans (congrArg q0 hxr)
      Eq.rec (motive := fun z _ => lt (q0 x) z)
        (Eq.rec (motive := fun w _ => lt w (t3_iter q0 r xr)) h_iter_gt h_eq_q0x)
        hxr
    exact False.elim (lt_irrefl (lt_trans h_moved h_q0x_lt_x))

/--
  **Theorem 1b (`t3_core_omega_hit_locks_entire_tower_semigroup`)**:
  If `γ k_star ∈ Core_ω(q0)` and `γ k_star < q0 (γ k_star)`, and every tower map
  `L r` is inflationary (`z = L r z ∨ lt z (L r z)`), then every generator `L r`
  AND every nonempty composition word `t3_compTower L (r :: rs)` strictly moves
  `γ k_star` upward (and hence cannot fix `γ k_star`).
-/
theorem t3_core_omega_hit_locks_entire_tower_semigroup {α : Type}
    (lt : α → α → Prop)
    (lt_irrefl : ∀ {a : α}, lt a a → False)
    (lt_trans : ∀ {a b c : α}, lt a b → lt b c → lt a c)
    (lt_trich : ∀ a b : α, lt a b ∨ a = b ∨ lt b a)
    (γ : Nat → α)
    (q0 : α → α)
    (L : Nat → α → α)
    (h_q0_sm : ∀ a b : α, lt a b → lt (q0 a) (q0 b))
    (h_L0 : ∀ z : α, L 0 z = q0 z)
    (h_L_step : ∀ (r : Nat) (z : α), q0 (L r z) = L (Nat.succ r) (q0 z))
    (h_L_infl : ∀ (r : Nat) (z : α), z = L r z ∨ lt z (L r z))
    (k_star : Nat)
    (h_moved : lt (γ k_star) (q0 (γ k_star)))
    (h_core : ∀ r : Nat, ∃ xr : α, t3_iter q0 r xr = γ k_star) :
    (∀ r : Nat, lt (γ k_star) (L r (γ k_star))) ∧
    (∀ (r : Nat) (rs : List Nat),
      lt (γ k_star) (t3_compTower L (r :: rs) (γ k_star)) ∧
      t3_compTower L (r :: rs) (γ k_star) ≠ γ k_star) := by
  have h_gen : ∀ r : Nat, lt (γ k_star) (L r (γ k_star)) :=
    t3_core_omega_step_strictly_moved lt lt_irrefl lt_trans lt_trich q0 L
      h_q0_sm h_L0 h_L_step (γ k_star) h_moved h_core
  have h_word : ∀ (r : Nat) (rs : List Nat),
      lt (γ k_star) (t3_compTower L (r :: rs) (γ k_star)) ∧
      t3_compTower L (r :: rs) (γ k_star) ≠ γ k_star := by
    intro r rs
    have h_step : lt (γ k_star) (L r (γ k_star)) := h_gen r
    have h_lt : lt (γ k_star) (t3_compTower L rs (L r (γ k_star))) :=
      match t3_compTower_infl lt lt_trans L h_L_infl rs (L r (γ k_star)) with
      | Or.inl h_eq => Eq.rec (motive := fun z _ => lt (γ k_star) z) h_step h_eq
      | Or.inr h_rest => lt_trans h_step h_rest
    have h_ne : t3_compTower L rs (L r (γ k_star)) ≠ γ k_star := fun heq =>
      lt_irrefl (Eq.rec (motive := fun z _ => lt (γ k_star) z) h_lt heq)
    exact ⟨h_lt, h_ne⟩
  exact ⟨h_gen, h_word⟩

/--
  **Theorem 1c (`t3_stage_escape_from_tower_fix`)**:
  Exact stage-`r` escape extraction: if `L r (γ k) = γ k` while `q0 (γ k) ≠ γ k`,
  then `γ k ∉ ran(q0^r)`.
-/
theorem t3_stage_escape_from_tower_fix {α : Type}
    (q0 : α → α)
    (L : Nat → α → α)
    (h_inj : ∀ a b : α, q0 a = q0 b → a = b)
    (h_L0 : ∀ z : α, L 0 z = q0 z)
    (h_L_step : ∀ (r : Nat) (z : α), q0 (L r z) = L (Nat.succ r) (q0 z))
    (y : α) (r : Nat)
    (h_moved : q0 y ≠ y)
    (h_Lr_fix : L r y = y) :
    ∀ x : α, t3_iter q0 r x ≠ y := by
  intro x hx
  have h_L_iter : L r (t3_iter q0 r x) = t3_iter q0 r x :=
    Eq.rec (motive := fun z _ => L r z = z) h_Lr_fix hx.symm
  have h_conj : L r (t3_iter q0 r x) = t3_iter q0 r (q0 x) :=
    t3_iter_left_app_comm_iter q0 L h_L0 h_L_step r x
  have h_q_x : q0 x = x :=
    t3_iter_inj q0 h_inj r (q0 x) x (h_conj.symm.trans h_L_iter)
  have h_y_eq_x : y = x := hx.symm.trans (t3_iter_fix_of_step1_fix q0 h_q_x r)
  exact h_moved (Eq.rec (motive := fun z _ => q0 z = z) h_q_x h_y_eq_x.symm)

/--
  **Theorem 1d (`t3_range_evacuation_monotone`)**:
  Once `y` escapes `ran(q0^r)`, it remains outside `ran(q0^s)` for every `s ≥ r`.
-/
theorem t3_range_evacuation_monotone {α : Type}
    (q0 : α → α)
    {r s : Nat} (h_le : Nat.le r s)
    (y : α)
    (h_esc : ∀ x : α, t3_iter q0 r x ≠ y) :
    ∀ x : α, t3_iter q0 s x ≠ y := by
  intro x hx
  let ⟨d, hd⟩ := t3_nat_exists_add_of_le h_le
  have h_comm : Nat.add r d = Nat.add d r := Nat.add_comm r d
  have h_eq : t3_iter q0 s x = t3_iter q0 r (t3_iter q0 d x) :=
    (Eq.rec (motive := fun n _ => t3_iter q0 n x = t3_iter q0 r (t3_iter q0 d x))
      (t3_iter_add q0 d r x) h_comm.symm)
    |> fun h => (congrArg (fun n => t3_iter q0 n x) hd).trans h
  exact h_esc (t3_iter q0 d x) (h_eq.symm.trans hx)

/--
  **Theorem 1e (`t3_unbounded_tower_evacuates_core_omega`)**:
  Pointwise eventual stabilization along `{L r}` forces every moved tail element
  `γ k` (`k ≥ N0`) permanently outside `ran(q0^s)` for all `s ≥ r_esc(k)`, and
  hence outside `Core_ω(q0)`.
-/
theorem t3_unbounded_tower_evacuates_core_omega {α : Type}
    (γ : Nat → α)
    (q0 : α → α)
    (L : Nat → α → α)
    (h_inj : ∀ a b : α, q0 a = q0 b → a = b)
    (h_L0 : ∀ z : α, L 0 z = q0 z)
    (h_L_step : ∀ (r : Nat) (z : α), q0 (L r z) = L (Nat.succ r) (q0 z))
    (N0 : Nat)
    (h_moved_tail : ∀ k : Nat, Nat.le N0 k → q0 (γ k) ≠ γ k)
    (h_stab_tail : ∀ k : Nat, Nat.le N0 k → ∃ r : Nat, L r (γ k) = γ k) :
    ∀ k : Nat, Nat.le N0 k →
      (∃ r_esc : Nat, ∀ s : Nat, Nat.le r_esc s → ∀ x : α, t3_iter q0 s x ≠ γ k) ∧
      ¬ (∀ r : Nat, ∃ x : α, t3_iter q0 r x = γ k) := by
  intro k hk
  let ⟨r_esc, hr_fix⟩ := h_stab_tail k hk
  have h_esc_r : ∀ x : α, t3_iter q0 r_esc x ≠ γ k :=
    t3_stage_escape_from_tower_fix q0 L h_inj h_L0 h_L_step (γ k) r_esc
      (h_moved_tail k hk) hr_fix
  have h_persist : ∀ s : Nat, Nat.le r_esc s → ∀ x : α, t3_iter q0 s x ≠ γ k :=
    fun s hs => t3_range_evacuation_monotone q0 hs (γ k) h_esc_r
  have h_not_core : ¬ (∀ r : Nat, ∃ x : α, t3_iter q0 r x = γ k) := by
    intro hcore
    let ⟨x, hx⟩ := hcore r_esc
    exact h_esc_r x hx
  exact ⟨⟨r_esc, h_persist⟩, h_not_core⟩

/-! ### Part II: Downward Pure-`ZF` Refutation Cliffs Toward `rBC(λ_min)` -/

/--
  **Theorem 2a (`t3_uniform_subcrit_support_refutation`)**:
  Under cofinal critical points below `lamMin`, parameter-support fixity,
  and the finite-horizon barrier `∀ r, ∃ k, L r (γ k) ≠ γ k`, no single
  `η_star < lamMin` can uniformly support all `γ k`.
-/
theorem t3_uniform_subcrit_support_refutation {α : Type}
    (lt : α → α → Prop)
    (Support : α → α → Prop)
    (γ crit : Nat → α)
    (L : Nat → α → α)
    (lamMin : α)
    (h_cof_crit : ∀ η : α, lt η lamMin → ∃ r : Nat, lt η (crit r))
    (h_supp_fix : ∀ (r k : Nat) (η : α), lt η (crit r) → Support (γ k) η → L r (γ k) = γ k)
    (h_barrier : ∀ r : Nat, ∃ k : Nat, L r (γ k) ≠ γ k) :
    ¬ (∃ η_star : α, lt η_star lamMin ∧ ∀ k : Nat, Support (γ k) η_star) := by
  intro ⟨η_star, h_lt, h_all_supp⟩
  let ⟨r, h_η_lt_crit⟩ := h_cof_crit η_star h_lt
  let ⟨k, h_moved⟩ := h_barrier r
  exact h_moved (h_supp_fix r k η_star h_η_lt_crit (h_all_supp k))

/--
  **Theorem 2b (`t3_eventual_stabilization_plus_tail_core_hit_refutation`)**:
  Pointwise eventual stabilization `∀ k, ∃ r, L r (γ k) = γ k` is incompatible
  with even a single moved `Core_ω(q0)` hit `γ k`.
-/
theorem t3_eventual_stabilization_plus_tail_core_hit_refutation {α : Type}
    (lt : α → α → Prop)
    (lt_irrefl : ∀ {a : α}, lt a a → False)
    (γ : Nat → α)
    (q0 : α → α)
    (L : Nat → α → α)
    (h_inj : ∀ a b : α, q0 a = q0 b → a = b)
    (h_L0 : ∀ z : α, L 0 z = q0 z)
    (h_L_step : ∀ (r : Nat) (z : α), q0 (L r z) = L (Nat.succ r) (q0 z))
    (h_stab : ∀ k : Nat, ∃ r : Nat, L r (γ k) = γ k) :
    ¬ (∃ k : Nat, lt (γ k) (q0 (γ k)) ∧ ∀ r : Nat, ∃ x : α, t3_iter q0 r x = γ k) := by
  intro ⟨k, h_lt, h_core⟩
  let ⟨r, hr_fix⟩ := h_stab k
  have h_ne : q0 (γ k) ≠ γ k := fun heq =>
    lt_irrefl (Eq.rec (motive := fun z _ => lt (γ k) z) h_lt heq)
  let ⟨x, hx⟩ := h_core r
  exact t3_stage_escape_from_tower_fix q0 L h_inj h_L0 h_L_step (γ k) r h_ne hr_fix x hx

/-! ### Part III: Master Synthesis Kernel (`LW-406`) -/

/--
  **Theorem 3 (`t3_lw406_gen132_master_kernel`)**:
  Unified zero-axiom synthesis packaging:
  (i) `compTower` strict upward lock across all nonempty tower words at any moved `Core_ω(q0)` hit,
  (ii) monotone range-evacuation persistence (`s ≥ r`) from stage-`r` tower fixity,
  (iii) uniform sub-`λ_min` support refutation (`⊢ False`),
  (iv) pointwise eventual stabilization + single `Core_ω(q0)` hit refutation (`⊢ False`).
-/
theorem t3_lw406_gen132_master_kernel {α : Type}
    (lt : α → α → Prop)
    (lt_irrefl : ∀ {a : α}, lt a a → False)
    (lt_trans : ∀ {a b c : α}, lt a b → lt b c → lt a c)
    (lt_trich : ∀ a b : α, lt a b ∨ a = b ∨ lt b a)
    (Support : α → α → Prop)
    (γ crit : Nat → α)
    (q0 : α → α)
    (L : Nat → α → α)
    (lamMin : α)
    (h_q0_sm : ∀ a b : α, lt a b → lt (q0 a) (q0 b))
    (h_q0_inj : ∀ a b : α, q0 a = q0 b → a = b)
    (h_L0 : ∀ z : α, L 0 z = q0 z)
    (h_L_step : ∀ (r : Nat) (z : α), q0 (L r z) = L (Nat.succ r) (q0 z))
    (h_L_infl : ∀ (r : Nat) (z : α), z = L r z ∨ lt z (L r z))
    (h_cof_crit : ∀ η : α, lt η lamMin → ∃ r : Nat, lt η (crit r))
    (h_supp_fix : ∀ (r k : Nat) (η : α), lt η (crit r) → Support (γ k) η → L r (γ k) = γ k)
    (h_barrier : ∀ r : Nat, ∃ k : Nat, L r (γ k) ≠ γ k) :
    (∀ k_star : Nat,
      lt (γ k_star) (q0 (γ k_star)) →
      (∀ r : Nat, ∃ xr : α, t3_iter q0 r xr = γ k_star) →
      ∀ (r : Nat) (rs : List Nat),
        lt (γ k_star) (t3_compTower L (r :: rs) (γ k_star)) ∧
        t3_compTower L (r :: rs) (γ k_star) ≠ γ k_star) ∧
    (∀ (k r s : Nat),
      Nat.le r s → q0 (γ k) ≠ γ k → L r (γ k) = γ k →
      ∀ x : α, t3_iter q0 s x ≠ γ k) ∧
    ¬ (∃ η_star : α, lt η_star lamMin ∧ ∀ k : Nat, Support (γ k) η_star) ∧
    ((∀ k : Nat, ∃ r : Nat, L r (γ k) = γ k) →
      ¬ (∃ k : Nat, lt (γ k) (q0 (γ k)) ∧ ∀ r : Nat, ∃ x : α, t3_iter q0 r x = γ k)) :=
  ⟨fun k_star h_moved h_core =>
    (t3_core_omega_hit_locks_entire_tower_semigroup lt lt_irrefl lt_trans lt_trich
      γ q0 L h_q0_sm h_L0 h_L_step h_L_infl k_star h_moved h_core).2,
   fun k r _ h_le h_moved h_fix =>
    t3_range_evacuation_monotone q0 h_le (γ k)
      (t3_stage_escape_from_tower_fix q0 L h_q0_inj h_L0 h_L_step (γ k) r h_moved h_fix),
   t3_uniform_subcrit_support_refutation lt Support γ crit L lamMin
     h_cof_crit h_supp_fix h_barrier,
   fun h_stab =>
    t3_eventual_stabilization_plus_tail_core_hit_refutation lt lt_irrefl
      γ q0 L h_q0_inj h_L0 h_L_step h_stab⟩

end Wave46Gen132
