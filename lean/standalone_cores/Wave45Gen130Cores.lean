-- Wave45Gen130Cores.lean (HISTORIC 400TH LIVE STRUCTURAL LEMMA, 550TH RESEARCH NOTE & 140TH STANDALONE ZERO-AXIOM CORE TRIPLE MILESTONE — TOP-CEILING C CAMPAIGN 4 ROUND 3: ZF + rBC(lambda) + DC_omega MONOGENIC LAVER RANGE-FIXITY COLLAPSE, ORDINAL-ADDITION PERIODIC TOOTH-MOVEMENT, 63RD AUDIT OFF-RANGE MONOGENIC JUMP & omega^2 CANTOR NORMAL-FORM HOMOMORPHISM AUDIT, & GRAND LW-400 MASTER KERNEL — ZERO TOY WRAPPERS!)
-- Wave 45 Gen-130 Merged Zero-Axiom Pure-ZF Cores (LW-398 .. LW-400, v2.25.0-gen130)
-- Role A / LW-398 (Top-Ceiling C Deep-Drill Inventor Round 3): Monogenic 1-Generator Laver Range-Fixity Collapse Fix(q_0 . q_0) cap ran(q_0) = Fix(q_0) & Range-Horizon Invariance, Ordinal-Addition Periodic Tooth-Movement delta . m + c < q(delta . m + c) Refuting Contiguous Fixed Intervals [delta, beta] of Length > crit(q), and Iterated Left-Application Critical-Point Ascent & Simultaneous Preimage Tuple Law
-- Role B / LW-399 (Top-Ceiling C Adversarial Prosecutor Round 3 — 63rd Audit Report & 550th Research Note Milestone): Off-Range Monogenic 1-Generator Horizon Jump Witness (gamma_0 = 1 notin ran(q_0) => N(q_0) = 0 < 1 = N(q_0 . q_0), Proving Sharpness of gamma_{N_0} in ran(q_0)), Exact Cantor Normal-Form Ordinal Addition +_{ord} on omega^2 Refuting Gen-129 t2_Q2 Homomorphism, and Genuine omega |-> omega . 2 Homomorphism t2_homShift
-- Role C / LW-400 (HISTORIC 400TH STRUCTURAL LEMMA & 140TH STANDALONE ZERO-AXIOM CORE MILESTONE): Iterated Monogenic Laver Conjugation L_r(q_0^r x) = q_0^r(q_0 x) & All-r Range-Fixity Collapse, Periodic Tooth-Movement & Interval Unfixability [delta . m + c, delta . m + q(c)), and Grand LW-400 Campaign-4 Phase-1 Master Kernel
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave45Gen130

-- ============================================================================
-- SECTION 1 (Role A / LW-398 — Deep-Drill Campaign 4 Round 3):
-- Monogenic Laver Range Collapse, Periodic Teeth & Iterated Left-App Ascent
-- ============================================================================

/-
  Wave 45 Gen-130 — Role A Deep-Drill Round 3 (`LW-398`, `v2.25.0-gen130`)
  Milestone: 400th Structural Lemma / 550th Note / 140th Standalone Core Triple Milestone
  Campaign 4: Top-Ceiling C (`ZF + rBC(λ) + DC_ω`)
  Target: (1) Monogenic 1-Generator Laver Range-Fixity Collapse
          (2) Ordinal-Addition Periodic Tooth-Movement Above Fixed `δ`
          (3) Iterated Left-Application Critical-Point Ascent & Simultaneous Preimage Tuple Law
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave45Gen130 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Constructive Helpers
-- =========================================================================

def t1_iterOrd {Ord : Type} (q : Ord → Ord) : Nat → Ord → Ord
  | 0, x => x
  | Nat.succ m, x => q (t1_iterOrd q m x)

theorem t1_iter_injective {Ord : Type} (q : Ord → Ord)
    (hInj : ∀ {a b : Ord}, q a = q b → a = b) :
    ∀ (m : Nat) {a b : Ord}, t1_iterOrd q m a = t1_iterOrd q m b → a = b := by
  intro m
  induction m with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro a b h
    exact ih (hInj h)

def t1_isHorizon {Ord : Type} (q : Ord → Ord) (γ : Nat → Ord) (N : Nat) : Prop :=
  (∀ j : Nat, j < N → q (γ j) = γ j) ∧ q (γ N) ≠ γ N

def t1_mulOrd {Ord : Type} (add : Ord → Ord → Ord) (zero d : Ord) : Nat → Ord
  | 0 => zero
  | Nat.succ m => add (t1_mulOrd add zero d m) d

-- =========================================================================
-- Section 1: Monogenic 1-Generator Laver Range-Fixity Collapse
-- =========================================================================

theorem t1_monogenic_self_app_fix_on_range_iff
    {Ord : Type}
    (q0 q0_sq : Ord → Ord)
    (hInj : ∀ {a b : Ord}, q0 a = q0 b → a = b)
    (hSelfLaver : ∀ x : Ord, q0 (q0 x) = q0_sq (q0 x))
    (α : Ord) :
    q0_sq (q0 α) = q0 α ↔ q0 α = α := by
  constructor
  · intro hFixSq
    have hL := hSelfLaver α
    rw [hFixSq] at hL
    exact hInj hL
  · intro hFix0
    have hL := hSelfLaver α
    exact hL.symm.trans (congrArg q0 hFix0)

theorem t1_monogenic_horizon_invariant_on_range
    {Ord : Type}
    (q0 q0_sq : Ord → Ord)
    (γ : Nat → Ord) (N0 : Nat)
    (hInj : ∀ {a b : Ord}, q0 a = q0 b → a = b)
    (hSelfLaver : ∀ x : Ord, q0 (q0 x) = q0_sq (q0 x))
    (hHor : t1_isHorizon q0 γ N0)
    (hInRan : ∃ α : Ord, q0 α = γ N0) :
    t1_isHorizon q0_sq γ N0 := by
  constructor
  · intro j hLt
    have hFix : q0 (γ j) = γ j := hHor.1 j hLt
    have hL := (t1_monogenic_self_app_fix_on_range_iff q0 q0_sq hInj hSelfLaver (γ j)).mpr hFix
    rw [hFix] at hL
    exact hL
  · intro hBad
    match hInRan with
    | ⟨α, hPre⟩ =>
      have hSqAtQ : q0_sq (q0 α) = q0 α := by
        rw [hPre]
        exact hBad
      have hFixα : q0 α = α :=
        (t1_monogenic_self_app_fix_on_range_iff q0 q0_sq hInj hSelfLaver α).mp hSqAtQ
      have hAlphaEq : α = γ N0 := by
        rw [← hPre, hFixα]
      rw [hAlphaEq] at hFixα
      exact hHor.2 hFixα

-- =========================================================================
-- Section 2: Ordinal-Addition Periodic Tooth-Movement Above Fixed `δ`
-- =========================================================================

theorem t1_post_delta_crit_tooth_moved
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (add : Ord → Ord → Ord)
    (q : Ord → Ord)
    (delta c : Ord)
    (hAddPres : ∀ a b : Ord, q (add a b) = add (q a) (q b))
    (hAddRightLt : ∀ (a b1 b2 : Ord), lt b1 b2 → lt (add a b1) (add a b2))
    (hDeltaFix : q delta = delta)
    (hCritMoved : lt c (q c)) :
    lt (add delta c) (q (add delta c)) ∧
    q (add delta c) ≠ add delta c := by
  have hLt : lt (add delta c) (q (add delta c)) := by
    rw [hAddPres delta c, hDeltaFix]
    exact hAddRightLt delta c (q c) hCritMoved
  have hNe : q (add delta c) ≠ add delta c := by
    intro hEq
    rw [hEq] at hLt
    exact lt_irrefl hLt
  exact ⟨hLt, hNe⟩

theorem t1_no_contiguous_fixed_interval_of_length_gt_crit
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (add : Ord → Ord → Ord)
    (q : Ord → Ord)
    (delta c beta : Ord)
    (hAddPres : ∀ a b : Ord, q (add a b) = add (q a) (q b))
    (hAddRightLt : ∀ (a b1 b2 : Ord), lt b1 b2 → lt (add a b1) (add a b2))
    (hDeltaFix : q delta = delta)
    (hCritMoved : lt c (q c))
    (hDeltaLeTooth : le delta (add delta c))
    (hToothLeBeta : le (add delta c) beta) :
    ¬ (∀ x : Ord, le delta x → le x beta → q x = x) := by
  intro hAllFix
  have hMoved := (t1_post_delta_crit_tooth_moved lt lt_irrefl add q delta c
    hAddPres hAddRightLt hDeltaFix hCritMoved).2
  exact hMoved (hAllFix (add delta c) hDeltaLeTooth hToothLeBeta)

theorem t1_periodic_delta_blocks_moved_teeth
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (add : Ord → Ord → Ord)
    (q : Ord → Ord)
    (zero delta c : Ord)
    (hAddPres : ∀ a b : Ord, q (add a b) = add (q a) (q b))
    (hAddRightLt : ∀ (a b1 b2 : Ord), lt b1 b2 → lt (add a b1) (add a b2))
    (hZeroFix : q zero = zero)
    (hDeltaFix : q delta = delta)
    (hCritMoved : lt c (q c)) :
    ∀ m : Nat,
      q (t1_mulOrd add zero delta m) = t1_mulOrd add zero delta m ∧
      lt (add (t1_mulOrd add zero delta m) c) (q (add (t1_mulOrd add zero delta m) c)) := by
  have hBlockFix : ∀ m : Nat,
      q (t1_mulOrd add zero delta m) = t1_mulOrd add zero delta m := by
    intro m
    induction m with
    | zero => exact hZeroFix
    | succ k ih =>
      show q (add (t1_mulOrd add zero delta k) delta) =
        add (t1_mulOrd add zero delta k) delta
      rw [hAddPres, ih, hDeltaFix]
  intro m
  have hFixM := hBlockFix m
  have hTooth := (t1_post_delta_crit_tooth_moved lt lt_irrefl add q
    (t1_mulOrd add zero delta m) c hAddPres hAddRightLt hFixM hCritMoved).1
  exact ⟨hFixM, hTooth⟩

-- =========================================================================
-- Section 3: Iterated Left-Application Ascent & Simultaneous Preimages
-- =========================================================================

theorem t1_iter_left_app_crit_ascent
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (q1 : Ord → Ord)
    (critW : Nat → Ord)
    (hCritStep : ∀ r : Nat, critW (Nat.succ r) = q1 (critW r))
    (hCritLt : ∀ r : Nat, lt (critW r) (q1 (critW r))) :
    (∀ r : Nat, critW r = t1_iterOrd q1 r (critW 0)) ∧
    (∀ r : Nat, lt (critW r) (critW (Nat.succ r))) := by
  constructor
  · intro r
    induction r with
    | zero => rfl
    | succ k ih =>
      rw [hCritStep k, ih]
      rfl
  · intro r
    rw [hCritStep r]
    exact hCritLt r

theorem t1_iter_left_app_fix_iff
    {Ord : Type}
    (q1 q2 : Ord → Ord)
    (W : Nat → Ord → Ord)
    (hInj : ∀ {a b : Ord}, q1 a = q1 b → a = b)
    (hBase : ∀ x : Ord, W 0 x = q2 x)
    (hStep : ∀ (r : Nat) (x : Ord), q1 (W r x) = W (Nat.succ r) (q1 x)) :
    ∀ (r : Nat) (α : Ord),
      W r (t1_iterOrd q1 r α) = t1_iterOrd q1 r α ↔ q2 α = α := by
  intro r
  induction r with
  | zero =>
    intro α
    show W 0 α = α ↔ q2 α = α
    rw [hBase α]
  | succ k ih =>
    intro α
    constructor
    · intro hFix
      have hL := hStep k (t1_iterOrd q1 k α)
      have hFix' : W (Nat.succ k) (q1 (t1_iterOrd q1 k α)) = q1 (t1_iterOrd q1 k α) := hFix
      rw [hFix'] at hL
      exact (ih α).mp (hInj hL)
    · intro hQ2
      have hWk : W k (t1_iterOrd q1 k α) = t1_iterOrd q1 k α := (ih α).mpr hQ2
      have hL := hStep k (t1_iterOrd q1 k α)
      rw [hWk] at hL
      exact hL.symm

theorem t1_iter_left_app_simultaneous_preimages
    {Ord : Type}
    (q1 q2 : Ord → Ord)
    (W : Nat → Ord → Ord)
    (hInj : ∀ {a b : Ord}, q1 a = q1 b → a = b)
    (hBase : ∀ x : Ord, W 0 x = q2 x)
    (hStep : ∀ (r : Nat) (x : Ord), q1 (W r x) = W (Nat.succ r) (q1 x))
    (r : Nat)
    (targets : List Ord)
    (hAllFixed : ∀ g : Ord, g ∈ targets → W r g = g)
    (hAllInRan : ∀ g : Ord, g ∈ targets → ∃ α : Ord, t1_iterOrd q1 r α = g) :
    (∀ g : Ord, g ∈ targets → ∃ α : Ord, t1_iterOrd q1 r α = g ∧ q2 α = α) ∧
    (∀ (α1 α2 g1 g2 : Ord),
      t1_iterOrd q1 r α1 = g1 → t1_iterOrd q1 r α2 = g2 → g1 ≠ g2 → α1 ≠ α2) := by
  constructor
  · intro g hMem
    match hAllInRan g hMem with
    | ⟨α, hPre⟩ =>
      have hWFix : W r (t1_iterOrd q1 r α) = t1_iterOrd q1 r α := by
        rw [hPre]
        exact hAllFixed g hMem
      have hQ2Fix : q2 α = α :=
        (t1_iter_left_app_fix_iff q1 q2 W hInj hBase hStep r α).mp hWFix
      exact ⟨α, hPre, hQ2Fix⟩
  · intro α1 α2 g1 g2 h1 h2 hNe hEq
    rw [hEq] at h1
    exact hNe (by rw [← h1, h2])

-- ============================================================================
-- SECTION 2 (Role B / LW-399 — 63rd Audit & 550th Research Note Milestone):
-- Off-Range Monogenic Jump & Exact Cantor Normal-Form +_{ord} on omega^2
-- ============================================================================

/-
  Wave 45 Gen-130 (LW-399, 63rd Adversarial Audit Report & 550th Research Note Milestone!)
  Role B: Adversarial Prosecutor & Countermodeler (Campaign 4 Round 3 — Top-Ceiling C: ZF + rBC(λ) + DC_ω)
  Constructive zero-import, zero-axiom (`[]`) formalization:
    (A) Sharpness of `γ_{N_0} ∈ ran(q_0)`: off-range monogenic 1-generator Laver self-application
        `(t2_q0, t2_q0_sq)` jumps `N(q_0) = 0 < 1 = N(q_0 · q_0)` at `γ_0 = 1 ∉ ran(t2_q0)`,
        while `Fix(q_0 · q_0) ∩ ran(q_0) = Fix(q_0)` holds on-range.
    (B) Exact Cantor normal-form ordinal addition `t2_ordAdd` on `ω²` (`Nat × Nat`):
        proves `t2_ordAdd`-preserving maps fixing `δ = (1, 0)` lock `(1, n) = (1, 0) + F(0, n)`
        (ruling out Gen-129 `t2_Q2`-style jumps), and constructs a genuine `t2_ordAdd`-homomorphism
        `t2_homShift (a, b) = (a + a, b)` (`ω ↦ ω · 2`) moving every nonzero `ω`-block.
-/


/-! ### Part 1: Autopsy (A) — Off-Range Monogenic 1-Generator Horizon Jump -/

/-- Target sequence `γ_k = k + 1` (`γ_0 = 1 ∉ ran(t2_q0)`, `γ_1 = 2`). -/
def t2_offGamma (k : Nat) : Nat := k + 1

/-- `t2_q0`: fixes `0`, shifts `x ≥ 1` by `+1` (`crit = 1`, omits `1`). -/
def t2_q0 : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

/-- `t2_q0_sq = t2_q0 · t2_q0`: fixes `0, 1`, shifts `x ≥ 2` by `+1` (`crit = 2`). -/
def t2_q0_sq : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => n + 3

theorem t2_q0_infl : ∀ x : Nat, x ≤ t2_q0 x
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_succ (n + 1)

theorem t2_q0_sq_infl : ∀ x : Nat, x ≤ t2_q0_sq x
  | 0 => Nat.le_refl 0
  | 1 => Nat.le_refl 1
  | n + 2 => Nat.le_succ (n + 2)

theorem t2_q0_strictMono : ∀ {x y : Nat}, x < y → t2_q0 x < t2_q0 y
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | _ + 1, _ + 1, h => Nat.succ_lt_succ h
  | x + 1, 0, h => False.elim (Nat.not_lt_zero (x + 1) h)

theorem t2_q0_sq_strictMono : ∀ {x y : Nat}, x < y → t2_q0_sq x < t2_q0_sq y
  | 0, 1, _ => Nat.lt_succ_self 0
  | 0, _ + 2, _ => Nat.zero_lt_succ _
  | 1, _ + 2, _ => Nat.succ_lt_succ (Nat.zero_lt_succ _)
  | _ + 2, _ + 2, h => Nat.succ_lt_succ h
  | x + 1, 0, h => False.elim (Nat.not_lt_zero (x + 1) h)
  | x + 2, 1, h => False.elim (Nat.not_lt_zero (x + 1) (Nat.lt_of_succ_lt_succ h))

theorem t2_q0_inj : ∀ {x y : Nat}, t2_q0 x = t2_q0 y → x = y
  | 0, 0, _ => rfl
  | _ + 1, _ + 1, h => congrArg Nat.succ (Nat.succ.inj (Nat.succ.inj h))
  | 0, _ + 1, h => False.elim (Nat.noConfusion h)
  | _ + 1, 0, h => False.elim (Nat.noConfusion h)

/-- Exact monogenic 1-generator Laver self-application identity. -/
theorem t2_monogenic_laver_id : ∀ x : Nat, t2_q0 (t2_q0 x) = t2_q0_sq (t2_q0 x)
  | 0 => rfl
  | _ + 1 => rfl

/-- `γ_0 = 1` is strictly omitted from `ran(t2_q0)`. -/
theorem t2_one_not_in_ran_q0 : ∀ x : Nat, t2_q0 x ≠ 1
  | 0 => fun h => Nat.noConfusion h
  | _ + 1 => fun h => Nat.noConfusion (Nat.succ.inj h)

theorem t2_q0_misses_offGamma0 : t2_q0 (t2_offGamma 0) ≠ t2_offGamma 0 :=
  fun h => Nat.lt_irrefl 1 (Eq.subst (motive := fun n => 1 < n) h (Nat.lt_succ_self 1))

theorem t2_q0_sq_fixes_offGamma0 : t2_q0_sq (t2_offGamma 0) = t2_offGamma 0 := rfl

theorem t2_q0_sq_misses_offGamma1 : t2_q0_sq (t2_offGamma 1) ≠ t2_offGamma 1 :=
  fun h => Nat.lt_irrefl 2 (Eq.subst (motive := fun n => 2 < n) h (Nat.lt_succ_self 2))

/-- Sharpness check: on `ran(t2_q0)`, `Fix(q_0 · q_0) ∩ ran(q_0) = Fix(q_0)` holds. -/
theorem t2_monogenic_on_range_fixed (x : Nat)
    (hFix : t2_q0_sq (t2_q0 x) = t2_q0 x) : t2_q0 x = x :=
  t2_q0_inj (Eq.trans (t2_monogenic_laver_id x) hFix)

/-! ### Part 2: Exact Cantor Normal-Form Ordinal Addition `t2_ordAdd` on `ω²` -/

/-- Lexicographic order on `Nat × Nat` modeling `ω²` (`(a, b)` encodes `ω · a + b`). -/
def t2_lexLt (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Exact Cantor normal-form ordinal addition on `ω²`. -/
def t2_ordAdd : (Nat × Nat) → (Nat × Nat) → (Nat × Nat)
  | (a, b), (0, d) => (a, b + d)
  | (a, _), (c + 1, d) => (a + (c + 1), d)

theorem t2_ordAdd_zero_left : ∀ p : Nat × Nat, t2_ordAdd (0, 0) p = p
  | (0, d) => congrArg (fun n => (0, n)) (Nat.zero_add d)
  | (c + 1, d) => congrArg (fun n => (n, d)) (Nat.zero_add (c + 1))

theorem t2_ordAdd_zero_right : ∀ p : Nat × Nat, t2_ordAdd p (0, 0) = p
  | (_, _) => rfl

theorem t2_ordAdd_assoc : ∀ p q r : Nat × Nat,
    t2_ordAdd (t2_ordAdd p q) r = t2_ordAdd p (t2_ordAdd q r)
  | (a, b), (0, d), (0, f) => congrArg (fun n => (a, n)) (Nat.add_assoc b d f)
  | (a, _), (0, _), (e + 1, f) => congrArg (fun n => (a + n, f)) (Eq.symm (Nat.zero_add (e + 1)))
  | (_, _), (_ + 1, d), (0, f) => congrArg (fun n => (n, d + f)) rfl
  | (a, _), (c + 1, _), (e + 1, f) => congrArg (fun n => (n, f)) (Nat.add_assoc a (c + 1) (e + 1))

/-- Non-commutativity: `1 + ω = ω ≠ ω + 1`. -/
theorem t2_ordAdd_noncomm : t2_ordAdd (0, 1) (1, 0) ≠ t2_ordAdd (1, 0) (0, 1) :=
  fun h => Nat.noConfusion (congrArg Prod.snd h)

/-- Helper: strict left-addition monotonicity on `Nat`. -/
theorem t2_add_lt_add_left (b : Nat) : ∀ {d f : Nat}, d < f → b + d < b + f
  | _, _, h => Nat.add_lt_add_left h b

/-- `t2_ordAdd` is strictly right-monotone under `t2_lexLt`. -/
theorem t2_ordAdd_strictRightMono : ∀ (p q r : Nat × Nat),
    t2_lexLt q r → t2_lexLt (t2_ordAdd p q) (t2_ordAdd p r)
  | (_, _), (0, _), (0, _), Or.inl hfst => False.elim (Nat.lt_irrefl 0 hfst)
  | (_, b), (0, _), (0, _), Or.inr ⟨_, hsnd⟩ => Or.inr ⟨rfl, t2_add_lt_add_left b hsnd⟩
  | (a, _), (0, _), (e + 1, _), Or.inl _ =>
      Or.inl (Nat.lt_of_le_of_lt (Nat.le_refl a) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ e)))
  | (_, _), (0, _), (_ + 1, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion heq)
  | (_, _), (c + 1, _), (0, _), Or.inl hfst => False.elim (Nat.not_lt_zero (c + 1) hfst)
  | (_, _), (_ + 1, _), (0, _), Or.inr ⟨heq, _⟩ => False.elim (Nat.noConfusion heq)
  | (a, _), (_ + 1, _), (_ + 1, _), Or.inl hfst => Or.inl (t2_add_lt_add_left a hfst)
  | (a, _), (_ + 1, _), (_ + 1, _), Or.inr ⟨heq, hsnd⟩ =>
      Or.inr ⟨congrArg (fun n => a + n) heq, hsnd⟩

/-! ### Part 3: Audit 1 — `+_{ord}`-Homomorphism Periodic Lock Kills `Gen-129` `t2_Q2` -/

/-- Any `t2_ordAdd`-homomorphism fixing `δ = (1, 0)` locks `(1, n) = (1, 0) + F (0, n)`. -/
theorem t2_ordAdd_hom_delta_shift
    (F : Nat × Nat → Nat × Nat)
    (hHom : ∀ p q : Nat × Nat, F (t2_ordAdd p q) = t2_ordAdd (F p) (F q))
    (hFixD : F (1, 0) = (1, 0)) (n : Nat) :
    F (1, n) = t2_ordAdd (1, 0) (F (0, n)) :=
  Eq.trans (congrArg (fun m => F (1, m)) (Eq.symm (Nat.zero_add n)))
    (Eq.trans (hHom (1, 0) (0, n)) (congrArg (fun p => t2_ordAdd p (F (0, n))) hFixD))

/-- No `t2_ordAdd`-preserving map fixing `δ = (1, 0)` and moving `(0, 1)` inside the
    finite block `< δ` can fix `(1, 1)` (blocking `Gen-129` `t2_Q2`-style jumps). -/
theorem t2_ordAdd_hom_blocks_fix_1_1
    (F : Nat × Nat → Nat × Nat)
    (hHom : ∀ p q : Nat × Nat, F (t2_ordAdd p q) = t2_ordAdd (F p) (F q))
    (hFixD : F (1, 0) = (1, 0))
    (hFst0 : (F (0, 1)).1 = 0)
    (hMove : F (0, 1) ≠ (0, 1)) :
    F (1, 1) ≠ (1, 1) :=
  fun hFix11 =>
    match hPair : F (0, 1) with
    | (0, d) =>
        let hLock : F (1, 1) = (1, d) :=
          Eq.trans (t2_ordAdd_hom_delta_shift F hHom hFixD 1)
            (Eq.trans (congrArg (fun p => t2_ordAdd (1, 0) p) hPair)
              (congrArg (fun n => (1, n)) (Nat.zero_add d)))
        let hd1 : d = 1 := congrArg Prod.snd (Eq.trans (Eq.symm hLock) hFix11)
        hMove (Eq.trans hPair (congrArg (fun n => (0, n)) hd1))
    | (_ + 1, _) =>
        Nat.noConfusion (Eq.trans (Eq.symm (congrArg Prod.fst hPair)) hFst0)

/-- Direct refutation of any `t2_ordAdd`-homomorphism matching `t2_Q2`'s behavior on `(1,0),(0,1),(1,1)`. -/
theorem t2_ordAdd_hom_no_gen129_Q2
    (F : Nat × Nat → Nat × Nat)
    (hHom : ∀ p q : Nat × Nat, F (t2_ordAdd p q) = t2_ordAdd (F p) (F q))
    (hFixD : F (1, 0) = (1, 0))
    (hMove01 : F (0, 1) = (0, 2))
    (hFix11 : F (1, 1) = (1, 1)) : False :=
  t2_ordAdd_hom_blocks_fix_1_1 F hHom hFixD
    (congrArg Prod.fst hMove01)
    (fun h => Nat.lt_irrefl 1 (Eq.subst (motive := fun n => 1 < n) (congrArg Prod.snd (Eq.trans (Eq.symm hMove01) h)) (Nat.lt_succ_self 1)))
    hFix11

/-! ### Part 4: Audit 2 — Genuine `t2_ordAdd`-Homomorphism on `ω²` (`ω ↦ ω · 2`) -/

/-- Genuine `t2_ordAdd`-homomorphic endomorphism `t2_homShift (a, b) := (a + a, b)`
    (`ω · a + b ↦ ω · (2a) + b`, fixing all finite ordinals `< ω`, `crit = (1, 0)`). -/
def t2_homShift (p : Nat × Nat) : Nat × Nat := (p.1 + p.1, p.2)

theorem t2_homShift_fixes_finite (n : Nat) : t2_homShift (0, n) = (0, n) := rfl

theorem t2_homShift_crit_omega : t2_homShift (1, 0) = (2, 0) ∧ t2_homShift (1, 0) ≠ (1, 0) :=
  ⟨rfl, fun h => Nat.lt_irrefl 1 (Eq.subst (motive := fun n => 1 < n) (congrArg Prod.fst h) (Nat.lt_succ_self 1))⟩

/-- `t2_homShift` strictly preserves exact Cantor normal-form ordinal addition `t2_ordAdd`. -/
theorem t2_homShift_preserves_ordAdd : ∀ p q : Nat × Nat,
    t2_homShift (t2_ordAdd p q) = t2_ordAdd (t2_homShift p) (t2_homShift q)
  | (_, _), (0, _) => rfl
  | (a, _), (c + 1, d) =>
      let hAdd : (a + (c + 1)) + (a + (c + 1)) = (a + a) + ((c + 1) + (c + 1)) :=
        Eq.trans (Nat.add_assoc a (c + 1) (a + (c + 1)))
          (Eq.trans (congrArg (fun n => a + n)
              (Eq.trans (Eq.symm (Nat.add_assoc (c + 1) a (c + 1)))
                (Eq.trans (congrArg (fun n => n + (c + 1)) (Nat.add_comm (c + 1) a))
                  (Nat.add_assoc a (c + 1) (c + 1)))))
            (Eq.symm (Nat.add_assoc a a ((c + 1) + (c + 1)))))
      let hSucc : (c + 1) + (c + 1) = ((c + 1) + c) + 1 := rfl
      let hStep : t2_ordAdd (a + a, _) ((c + 1) + (c + 1), d) = ((a + a) + ((c + 1) + (c + 1)), d) :=
        Eq.trans (congrArg (fun n => t2_ordAdd (a + a, _) (n, d)) hSucc)
          (congrArg (fun n => ((a + a) + n, d)) (Eq.symm hSucc))
      Eq.trans (congrArg (fun n => (n, d)) hAdd) (Eq.symm hStep)

/-- Helper: `a < b → a + a < b + b`. -/
theorem t2_double_strictMono {a b : Nat} (h : a < b) : a + a < b + b :=
  Nat.lt_trans (Nat.add_lt_add_left h a) (Nat.add_lt_add_right h b)

/-- `t2_homShift` is strictly monotone under lexicographic order `t2_lexLt`. -/
theorem t2_homShift_strictMono {p q : Nat × Nat} (h : t2_lexLt p q) :
    t2_lexLt (t2_homShift p) (t2_homShift q) :=
  match h with
  | Or.inl hfst => Or.inl (t2_double_strictMono hfst)
  | Or.inr ⟨heq, hsnd⟩ => Or.inr ⟨congrArg (fun n => n + n) heq, hsnd⟩

/-- Every nonzero `ω`-block `(m + 1, 0)` is strictly moved (`t2_homShift (m+1, 0) ≠ (m+1, 0)`). -/
theorem t2_homShift_periodic_teeth (m : Nat) : t2_homShift (m + 1, 0) ≠ (m + 1, 0) :=
  fun h =>
    Nat.lt_irrefl (m + 1)
      (Eq.subst (motive := fun n => m + 1 < n) (congrArg Prod.fst h)
        (Nat.lt_add_of_pos_right (Nat.zero_lt_succ m)))

/-- Master synthesis bundling all Gen-130 Role B witnesses. -/
theorem t2_gen130_roleB_master_synthesis :
    (∀ x : Nat, t2_q0 (t2_q0 x) = t2_q0_sq (t2_q0 x)) ∧
    (∀ x : Nat, t2_q0 x ≠ 1) ∧
    (t2_q0 (t2_offGamma 0) ≠ t2_offGamma 0 ∧
     t2_q0_sq (t2_offGamma 0) = t2_offGamma 0 ∧
     t2_q0_sq (t2_offGamma 1) ≠ t2_offGamma 1) ∧
    (∀ x : Nat, t2_q0_sq (t2_q0 x) = t2_q0 x → t2_q0 x = x) ∧
    (t2_ordAdd (0, 1) (1, 0) ≠ t2_ordAdd (1, 0) (0, 1)) ∧
    (∀ p q : Nat × Nat, t2_homShift (t2_ordAdd p q) = t2_ordAdd (t2_homShift p) (t2_homShift q)) ∧
    (∀ m : Nat, t2_homShift (m + 1, 0) ≠ (m + 1, 0)) :=
  ⟨t2_monogenic_laver_id,
   t2_one_not_in_ran_q0,
   ⟨t2_q0_misses_offGamma0, t2_q0_sq_fixes_offGamma0, t2_q0_sq_misses_offGamma1⟩,
   t2_monogenic_on_range_fixed,
   t2_ordAdd_noncomm,
   t2_homShift_preserves_ordAdd,
   t2_homShift_periodic_teeth⟩

-- ============================================================================
-- SECTION 3 (Role C / LW-400 — 400th Lemma & 140th Standalone Core Milestone):
-- All-r Monogenic Laver Conjugation & Campaign-4 Phase-1 Master Kernel
-- ============================================================================

/-
  Wave 45 Gen-130 — Role C (`LW-400`, `v2.25.0-gen130`)
  HISTORIC 400TH LIVE STRUCTURAL LEMMA & 140TH STANDALONE ZERO-AXIOM CORE MILESTONE!
  Campaign 4 Round 3 on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`).

  Zero-Wrapper Constructive Iterated Monogenic Laver Range-Collapse,
  Periodic Ordinal-Addition Tooth-Movement,
  & Grand `LW-400` Campaign-4 Phase-1 Master Kernel.

  Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part 0: Pure Constructive `Nat` Helpers -/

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

/-! ### Part I: Constructive Iterated Monogenic Laver Shelf Range-Fixity Collapse -/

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

/--
  **Theorem 1 (`t3_iter_left_app_comm_iter`)**:
  Exact conjugation law for an `r`-step monogenic Laver left-application
  sequence `L 0 = q0`, `q0 (L r x) = L (r + 1) (q0 x)`:
  `L r (t3_iter q0 r x) = t3_iter q0 r (q0 x)`.
-/
theorem t3_iter_left_app_comm_iter {Ord : Type}
    (q0 : Ord → Ord)
    (L : Nat → Ord → Ord)
    (h_L0 : ∀ x : Ord, L 0 x = q0 x)
    (h_L_step : ∀ (r : Nat) (x : Ord), q0 (L r x) = L (Nat.succ r) (q0 x)) :
    ∀ (r : Nat) (x : Ord), L r (t3_iter q0 r x) = t3_iter q0 r (q0 x)
  | 0, x => h_L0 x
  | Nat.succ r, x =>
    have h1 : L (Nat.succ r) (q0 (t3_iter q0 r x)) = q0 (L r (t3_iter q0 r x)) :=
      (h_L_step r (t3_iter q0 r x)).symm
    have ih : L r (t3_iter q0 r x) = t3_iter q0 r (q0 x) :=
      t3_iter_left_app_comm_iter q0 L h_L0 h_L_step r x
    h1.trans (congrArg q0 ih)

/--
  **Theorem 2 (`t3_monogenic_iter_range_fix_iff`)**:
  Using injectivity of `t3_iter q0 r`, fixity of `L r` on `t3_iter q0 r α`
  collapses identically to fixity of `q0` on `α`.
-/
theorem t3_monogenic_iter_range_fix_iff {Ord : Type}
    (q0 : Ord → Ord)
    (L : Nat → Ord → Ord)
    (h_inj : ∀ a b : Ord, q0 a = q0 b → a = b)
    (h_L0 : ∀ x : Ord, L 0 x = q0 x)
    (h_L_step : ∀ (r : Nat) (x : Ord), q0 (L r x) = L (Nat.succ r) (q0 x))
    (r : Nat) (α : Ord) :
    L r (t3_iter q0 r α) = t3_iter q0 r α ↔ q0 α = α :=
  let h_conj := t3_iter_left_app_comm_iter q0 L h_L0 h_L_step r α
  Iff.intro
    (fun h => t3_iter_inj q0 h_inj r (q0 α) α (h_conj.symm.trans h))
    (fun h => h_conj.trans (congrArg (t3_iter q0 r) h))

/--
  **Theorem 3 (`t3_monogenic_iter_horizon_locked`)**:
  If every `γ j` (`j ≤ N0`) lies in `ran(q0^r)`, `q0` fixes `γ j` for all `j < N0`,
  and `q0 (γ N0) ≠ γ N0`, then `L r` preserves the exact same failure horizon `N0`.
-/
theorem t3_monogenic_iter_horizon_locked {Ord : Type}
    (q0 : Ord → Ord)
    (L : Nat → Ord → Ord)
    (h_inj : ∀ a b : Ord, q0 a = q0 b → a = b)
    (h_L0 : ∀ x : Ord, L 0 x = q0 x)
    (h_L_step : ∀ (r : Nat) (x : Ord), q0 (L r x) = L (Nat.succ r) (q0 x))
    (γ : Nat → Ord)
    (r N0 : Nat)
    (h_in_ran : ∀ j : Nat, Nat.le j N0 → ∃ α : Ord, γ j = t3_iter q0 r α)
    (h_fix_below : ∀ j : Nat, Nat.lt j N0 → q0 (γ j) = γ j)
    (h_fail_N0 : q0 (γ N0) ≠ γ N0) :
    (∀ j : Nat, Nat.lt j N0 → L r (γ j) = γ j) ∧ L r (γ N0) ≠ γ N0 := by
  have h_below : ∀ j : Nat, Nat.lt j N0 → L r (γ j) = γ j := by
    intro j hj
    let ⟨α, hα⟩ := h_in_ran j (t3_nat_le_trans (Nat.le.step Nat.le.refl) hj)
    have hq_iter : q0 (t3_iter q0 r α) = t3_iter q0 r α :=
      Eq.rec (motive := fun z _ => q0 z = z) (h_fix_below j hj) hα
    have hq_α : q0 α = α :=
      t3_iter_inj q0 h_inj r (q0 α) α ((t3_iter_succ_comm q0 r α).symm.trans hq_iter)
    have hL_iter : L r (t3_iter q0 r α) = t3_iter q0 r α :=
      (t3_monogenic_iter_range_fix_iff q0 L h_inj h_L0 h_L_step r α).mpr hq_α
    exact Eq.rec (motive := fun z _ => L r z = z) hL_iter hα.symm
  have h_N0 : L r (γ N0) ≠ γ N0 := by
    intro hL_fix
    let ⟨α, hα⟩ := h_in_ran N0 Nat.le.refl
    have hL_iter : L r (t3_iter q0 r α) = t3_iter q0 r α :=
      Eq.rec (motive := fun z _ => L r z = z) hL_fix hα
    have hq_α : q0 α = α :=
      (t3_monogenic_iter_range_fix_iff q0 L h_inj h_L0 h_L_step r α).mp hL_iter
    have hq_iter : q0 (t3_iter q0 r α) = t3_iter q0 r α :=
      (t3_iter_succ_comm q0 r α).trans (congrArg (t3_iter q0 r) hq_α)
    exact h_fail_N0 (Eq.rec (motive := fun z _ => q0 z = z) hq_iter hα.symm)
  exact ⟨h_below, h_N0⟩

/-! ### Part II: Periodic Ordinal-Addition Tooth-Movement Kernel -/

/-- Constructive finite ordinal multiple `δ · m`. -/
def t3_mulOrd {Ord : Type} (add : Ord → Ord → Ord) (zero δ : Ord) : Nat → Ord
  | 0 => zero
  | Nat.succ m => add (t3_mulOrd add zero δ m) δ

/-- `q` fixes every finite multiple `δ · m` when `q` preserves `add` and fixes `zero, δ`. -/
theorem t3_mulOrd_fixed {Ord : Type}
    (add : Ord → Ord → Ord) (q : Ord → Ord) (zero δ : Ord)
    (h_q_add : ∀ a b : Ord, q (add a b) = add (q a) (q b))
    (h_q_zero : q zero = zero)
    (h_q_δ : q δ = δ) :
    ∀ m : Nat, q (t3_mulOrd add zero δ m) = t3_mulOrd add zero δ m
  | 0 => h_q_zero
  | Nat.succ m =>
    have ih := t3_mulOrd_fixed add q zero δ h_q_add h_q_zero h_q_δ m
    (h_q_add (t3_mulOrd add zero δ m) δ).trans
      (Eq.rec (motive := fun x _ => add x (q δ) = add (t3_mulOrd add zero δ m) δ)
        (congrArg (add (t3_mulOrd add zero δ m)) h_q_δ)
        ih.symm)

/--
  **Theorem 4 (`t3_periodic_tooth_strictly_moved`)**:
  For every `c` with `c < q c` and every `m : Nat`, the periodic tooth
  `δ · m + c` is strictly moved upward (`δ · m + c < q (δ · m + c)`) and hence unfixed.
-/
theorem t3_periodic_tooth_strictly_moved {Ord : Type}
    (lt : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (add : Ord → Ord → Ord)
    (q : Ord → Ord)
    (zero δ c : Ord)
    (h_q_add : ∀ a b : Ord, q (add a b) = add (q a) (q b))
    (h_q_zero : q zero = zero)
    (h_q_δ : q δ = δ)
    (h_add_strict_right : ∀ a b1 b2 : Ord, lt b1 b2 → lt (add a b1) (add a b2))
    (h_c_moved : lt c (q c))
    (m : Nat) :
    lt (add (t3_mulOrd add zero δ m) c) (q (add (t3_mulOrd add zero δ m) c)) ∧
    q (add (t3_mulOrd add zero δ m) c) ≠ add (t3_mulOrd add zero δ m) c := by
  let base := t3_mulOrd add zero δ m
  have h_q_base : q base = base := t3_mulOrd_fixed add q zero δ h_q_add h_q_zero h_q_δ m
  have h_lt_add : lt (add base c) (add base (q c)) := h_add_strict_right base c (q c) h_c_moved
  have h_q_tooth : q (add base c) = add base (q c) :=
    (h_q_add base c).trans (Eq.rec (motive := fun x _ => add x (q c) = add base (q c)) rfl h_q_base.symm)
  have h_moved : lt (add base c) (q (add base c)) :=
    Eq.rec (motive := fun z _ => lt (add base c) z) h_lt_add h_q_tooth.symm
  have h_ne : q (add base c) ≠ add base c := fun heq =>
    lt_irrefl (Eq.rec (motive := fun z _ => lt (add base c) z) h_moved heq)
  exact ⟨h_moved, h_ne⟩

/--
  **Theorem 5 (`t3_interval_cannot_fix_tooth`)**:
  No ordinal `θ ∈ [δ · m + c, δ · m + q c)` can be fixed by a monotone `q`.
-/
theorem t3_interval_cannot_fix_tooth {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (add : Ord → Ord → Ord)
    (q : Ord → Ord)
    (zero δ c : Ord)
    (h_q_add : ∀ a b : Ord, q (add a b) = add (q a) (q b))
    (h_q_zero : q zero = zero)
    (h_q_δ : q δ = δ)
    (h_q_mono : ∀ a b : Ord, le a b → le (q a) (q b))
    (m : Nat) (θ : Ord)
    (h_lo : le (add (t3_mulOrd add zero δ m) c) θ)
    (h_hi : lt θ (add (t3_mulOrd add zero δ m) (q c))) :
    lt θ (q θ) ∧ q θ ≠ θ := by
  let base := t3_mulOrd add zero δ m
  have h_q_base : q base = base := t3_mulOrd_fixed add q zero δ h_q_add h_q_zero h_q_δ m
  have h_q_tooth : q (add base c) = add base (q c) :=
    (h_q_add base c).trans (Eq.rec (motive := fun x _ => add x (q c) = add base (q c)) rfl h_q_base.symm)
  have h_hi' : lt θ (q (add base c)) :=
    Eq.rec (motive := fun z _ => lt θ z) h_hi h_q_tooth.symm
  have h_lt : lt θ (q θ) := lt_of_lt_of_le h_hi' (h_q_mono (add base c) θ h_lo)
  have h_ne : q θ ≠ θ := fun heq =>
    lt_irrefl (Eq.rec (motive := fun z _ => lt θ z) h_lt heq)
  exact ⟨h_lt, h_ne⟩

/-! ### Part III: Historic 400th Structural Lemma (`LW-400`) Master Kernel -/

/-- Recursive membership predicate for semigroup words over `teamWit`. -/
def t3_AllInTeam {Ord : Type} (teamWit : List ((Ord → Ord) × Nat)) : List (Ord → Ord) → Prop
  | [] => True
  | q :: qs => (∃ n : Nat, (q, n) ∈ teamWit) ∧ t3_AllInTeam teamWit qs

/-- Nonempty semigroup word evaluator. -/
def t3_evalWord {Ord : Type} (q0 : Ord → Ord) : List (Ord → Ord) → Ord → Ord
  | [], x => q0 x
  | q :: qs, x => t3_evalWord q0 qs (q x)

private theorem t3_evalWord_infl {Ord : Type} (le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (q0 : Ord → Ord) (h0 : ∀ x : Ord, le x (q0 x)) :
    ∀ (qs : List (Ord → Ord)),
      (∀ q : Ord → Ord, q ∈ qs → ∀ x : Ord, le x (q x)) →
      ∀ x : Ord, le x (t3_evalWord q0 qs x)
  | [], _, x => h0 x
  | q :: qs, hqs, x =>
    le_trans (hqs q (List.Mem.head qs) x)
      (t3_evalWord_infl le le_trans q0 h0 qs
        (fun q' hmem => hqs q' (List.Mem.tail q hmem)) (q x))

private theorem t3_evalWord_inj {Ord : Type}
    (q0 : Ord → Ord) (h0 : ∀ a b : Ord, q0 a = q0 b → a = b) :
    ∀ (qs : List (Ord → Ord)),
      (∀ q : Ord → Ord, q ∈ qs → ∀ a b : Ord, q a = q b → a = b) →
      ∀ a b : Ord, t3_evalWord q0 qs a = t3_evalWord q0 qs b → a = b
  | [], _, a, b, heq => h0 a b heq
  | q :: qs, hqs, a, b, heq =>
    hqs q (List.Mem.head qs) a b
      (t3_evalWord_inj q0 h0 qs
        (fun q' hmem => hqs q' (List.Mem.tail q hmem)) (q a) (q b) heq)

/-- Exact joint-fixity collapse for nonempty semigroup words. -/
theorem t3_evalWord_fix_iff_all_fix {Ord : Type} (le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (q0 : Ord → Ord) (h0 : ∀ x : Ord, le x (q0 x)) :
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

/-- Constructive list-maximum failure horizon over a finite witnessed team. -/
def t3_teamMaxHorizon {Ord : Type} : List ((Ord → Ord) × Nat) → Nat
  | [] => 0
  | (_, n) :: rest => t3_nat_max n (t3_teamMaxHorizon rest)

private theorem t3_teamMaxHorizon_ge {Ord : Type} :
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
  **Theorem 6 (`t3_lw400_campaign4_phase1_master_kernel`) — HISTORIC 400TH LEMMA (`LW-400`)**:
  Unifies in one standalone, zero-axiom (`[]`), zero-wrapper theorem:
  (i) free-semigroup word joint-fixity collapse and infinite-semigroup `⟨teamWit⟩^+` collision ceiling,
  (ii) exact `r`-fold monogenic Laver self-application conjugation and range-fixity collapse,
  (iii) periodic ordinal-addition tooth movement across all `m : Nat`.
-/
theorem t3_lw400_campaign4_phase1_master_kernel {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_refl : ∀ x : Ord, le x x)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (lt_irrefl : ∀ {a : Ord}, lt a a → False)
    (add : Ord → Ord → Ord)
    (zero δ c : Ord)
    (γ : Nat → Ord)
    (teamWit : List ((Ord → Ord) × Nat))
    (h_gen_infl : ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit → ∀ x : Ord, le x (entry.1 x))
    (h_gen_inj : ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit →
      ∀ a b : Ord, entry.1 a = entry.1 b → a = b)
    (h_down_fix : ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit →
      ∀ (j k : Nat), Nat.le j k → entry.1 (γ k) = γ k → entry.1 (γ j) = γ j)
    (h_fail : ∀ entry : (Ord → Ord) × Nat, entry ∈ teamWit → entry.1 (γ entry.2) ≠ γ entry.2)
    (h_pin_all : ∀ (q0 : Ord → Ord) (qs : List (Ord → Ord)),
      t3_AllInTeam teamWit (q0 :: qs) →
      ∀ (d k l : Nat),
        t3_iter (t3_evalWord q0 qs) (Nat.succ d) (γ l) = γ k →
        k = l ∧ t3_iter (t3_evalWord q0 qs) (Nat.succ d) (γ k) = γ k)
    (q0 : Ord → Ord)
    (L : Nat → Ord → Ord)
    (h_q0_inj : ∀ a b : Ord, q0 a = q0 b → a = b)
    (h_L0 : ∀ x : Ord, L 0 x = q0 x)
    (h_L_step : ∀ (r : Nat) (x : Ord), q0 (L r x) = L (Nat.succ r) (q0 x))
    (h_q0_add : ∀ a b : Ord, q0 (add a b) = add (q0 a) (q0 b))
    (h_q0_zero : q0 zero = zero)
    (h_q0_δ : q0 δ = δ)
    (h_add_strict_right : ∀ a b1 b2 : Ord, lt b1 b2 → lt (add a b1) (add a b2))
    (h_c_moved : lt c (q0 c)) :
    (∀ (g0 : Ord → Ord) (gs : List (Ord → Ord)),
      t3_AllInTeam teamWit (g0 :: gs) →
      ∀ x : Ord, t3_evalWord g0 gs x = x ↔ (g0 x = x ∧ ∀ g : Ord → Ord, g ∈ gs → g x = x)) ∧
    ¬ (∀ B : Nat,
        ∃ (g0 : Ord → Ord) (gs : List (Ord → Ord)),
          t3_AllInTeam teamWit (g0 :: gs) ∧
          ∃ k : Nat, Nat.le B k ∧
          ∃ r1 r2 : Nat, Nat.lt r1 r2 ∧
          ∃ l : Nat, t3_iter (t3_evalWord g0 gs) r1 (γ k) =
            t3_iter (t3_evalWord g0 gs) r2 (γ l)) ∧
    (∀ (r : Nat) (x : Ord), L r (t3_iter q0 r x) = t3_iter q0 r (q0 x)) ∧
    (∀ (r : Nat) (α : Ord), L r (t3_iter q0 r α) = t3_iter q0 r α ↔ q0 α = α) ∧
    (∀ m : Nat,
      lt (add (t3_mulOrd add zero δ m) c) (q0 (add (t3_mulOrd add zero δ m) c))) := by
  have h_word_fix :
      ∀ (g0 : Ord → Ord) (gs : List (Ord → Ord)),
        t3_AllInTeam teamWit (g0 :: gs) →
        ∀ x : Ord, t3_evalWord g0 gs x = x ↔ (g0 x = x ∧ ∀ g : Ord → Ord, g ∈ gs → g x = x) := by
    intro g0 gs ⟨⟨n0, hn0_mem⟩, hgs_in⟩ x
    exact t3_evalWord_fix_iff_all_fix le le_trans le_antisymm
      g0 (h_gen_infl (g0, n0) hn0_mem) gs (t3_allInTeam_infl le teamWit h_gen_infl gs hgs_in) x
  have h_not_cof :
      ¬ (∀ B : Nat,
          ∃ (g0 : Ord → Ord) (gs : List (Ord → Ord)),
            t3_AllInTeam teamWit (g0 :: gs) ∧
            ∃ k : Nat, Nat.le B k ∧
            ∃ r1 r2 : Nat, Nat.lt r1 r2 ∧
            ∃ l : Nat, t3_iter (t3_evalWord g0 gs) r1 (γ k) =
              t3_iter (t3_evalWord g0 gs) r2 (γ l)) := by
    intro h_cof
    let B := t3_teamMaxHorizon teamWit
    let ⟨g0, gs, h_in, k, hB_le_k, r1, r2, hlt, l, hcoll⟩ := h_cof B
    let ⟨⟨n0, hn0_mem⟩, hgs_in⟩ := h_in
    let w := t3_evalWord g0 gs
    have h_w_infl : ∀ x : Ord, le x (w x) :=
      t3_evalWord_infl le le_trans g0 (h_gen_infl (g0, n0) hn0_mem)
        gs (t3_allInTeam_infl le teamWit h_gen_infl gs hgs_in)
    have h_w_inj : ∀ a b : Ord, w a = w b → a = b :=
      t3_evalWord_inj g0 (h_gen_inj (g0, n0) hn0_mem)
        gs (t3_allInTeam_inj teamWit h_gen_inj gs hgs_in)
    let ⟨d, hd⟩ := t3_nat_exists_add_succ_of_lt hlt
    have h_r2 : t3_iter w r2 (γ l) = t3_iter w r1 (t3_iter w (Nat.succ d) (γ l)) := by
      rw [hd]
      have h2 := t3_iter_add w (Nat.succ d) r1 (γ l)
      have h_comm : Nat.add r1 (Nat.succ d) = Nat.add (Nat.succ d) r1 := Nat.add_comm r1 (Nat.succ d)
      exact Eq.rec
        (motive := fun n _ => t3_iter w n (γ l) = t3_iter w r1 (t3_iter w (Nat.succ d) (γ l)))
        h2 h_comm.symm
    have h_cancel : t3_iter w (Nat.succ d) (γ l) = γ k :=
      t3_iter_inj w h_w_inj r1 (t3_iter w (Nat.succ d) (γ l)) (γ k)
        (h_r2.symm.trans hcoll.symm)
    let ⟨_, h_wd_fix⟩ := h_pin_all g0 gs ⟨⟨n0, hn0_mem⟩, hgs_in⟩ d k l h_cancel
    have h_w_fix : w (γ k) = γ k :=
      t3_iter_fix_imp_step1_fix le le_refl le_trans le_antisymm w h_w_infl d (γ k) h_wd_fix
    have h_g0_fix : g0 (γ k) = γ k :=
      ((h_word_fix g0 gs ⟨⟨n0, hn0_mem⟩, hgs_in⟩ (γ k)).mp h_w_fix).1
    have h_k_lt_n0 : Nat.lt k n0 :=
      match t3_nat_lt_or_le k n0 with
      | Or.inl h => h
      | Or.inr hn0_le_k =>
        False.elim (h_fail (g0, n0) hn0_mem (h_down_fix (g0, n0) hn0_mem n0 k hn0_le_k h_g0_fix))
    exact t3_nat_lt_irrefl
      (t3_nat_lt_of_lt_of_le (t3_nat_lt_of_lt_of_le h_k_lt_n0 (t3_teamMaxHorizon_ge hn0_mem)) hB_le_k)
  exact ⟨h_word_fix,
         h_not_cof,
         t3_iter_left_app_comm_iter q0 L h_L0 h_L_step,
         t3_monogenic_iter_range_fix_iff q0 L h_q0_inj h_L0 h_L_step,
         fun m => (t3_periodic_tooth_strictly_moved lt lt_irrefl add q0 zero δ c
           h_q0_add h_q0_zero h_q0_δ h_add_strict_right h_c_moved m).1⟩

end Wave45Gen130
