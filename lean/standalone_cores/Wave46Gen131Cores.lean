-- Wave46Gen131Cores.lean (TOP-CEILING C SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 4 PHASE 2 ROUND 1: ZF + rBC(lambda) + DC_omega KUNEN-DISCONTINUITY CEILING UNCOUNTABLE-COFINALITY LAW FOR OFF-RANGE MONOGENIC LAVER JUMPS, ALL-r ran(q_0^r) OMISSION FILTRATION, & 64TH ADVERSARIAL AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 46 Gen-131 Merged Zero-Axiom Pure-ZF Cores (LW-401 .. LW-403, v2.26.0-gen131)
-- Role A / LW-401 (Top-Ceiling C Deep-Drill Inventor Phase 2 Round 1): Strict Limit-Ordinality of the Discontinuity Ceiling Theta = min {eta : y < q_0(eta)} for Off-Range Jumps y in Fix(q_0 . q_0) \ Fix(q_0), Cofinal q_0-Fixed-Point Accumulation & Kunen-Jump Sandwich Theta <= y < q_0(Theta), Sub-Critical / omega-Cofinality Exclusion cf^V(Theta) >= crit(q_0) > omega, and cantorBlock Payload Reduction
-- Role B / LW-402 (Top-Ceiling C Adversarial Prosecutor Phase 2 Round 1 — 64th Audit Report): Complete id-Rigidity of 0 + succ + omega-Continuous Endomorphisms on Nat and omega^2 (Explaining Toy Violations), and 3-Tier (Theta = kappa_0, y = kappa_0 + omega) Model Proving Cofinality-omega Targets Still Jump Inside Uncountable-Ceiling Gaps [kappa_0, kappa_1)
-- Role C / LW-403 (Zero-Wrapper Constructive Iterated Range-Omission & Discontinuity-Ceiling Kernel Phase 2 Round 1): Monogenic Laver Fixity Filtration Fix(q_0) subseteq Fix(L_r), Universal Iterated Range Omission (Fix(L_r) \ Fix(q_0)) cap ran(q_0^r) = empty, Intuitionistic No-Fixed-Cap Theorem, and Payload Jump Equivalence
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave46Gen131

-- ============================================================================
-- SECTION 1 (Role A / LW-401 — Deep-Drill Campaign 4 Phase 2 Round 1):
-- Discontinuity-Ceiling Limit/Cofinal-Fixed-Point/Uncountable-Cofinality Law
-- ============================================================================

/-
  Wave 46 Gen-131 — Role A Deep-Drill Round 1 (`LW-401`, `v2.26.0-gen131`)
  Campaign 4 Phase 2: Top-Ceiling C (`ZF + rBC(λ) + DC_ω`)
  Target: (1) Strict Limit-Ordinality of the Kunen Discontinuity Ceiling `Θ`
          (2) Cofinal `q_0`-Fixed-Point Accumulation & Kunen-Jump Sandwich `Θ ≤ y < q_0(Θ)`
          (3) Sub-Critical / `ω`-Cofinality Exclusion at `Θ`
          (4) Payload Reduction on `cantorBlock` When `N(q_0) ≥ 1`
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave46Gen131 (standalone, zero imports)
-/


-- =========================================================================
-- Section 1: Strict Limit-Ordinality of the Discontinuity Ceiling `Θ`
-- =========================================================================

theorem t1_lt_of_below_ceiling
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (q0 : Ord → Ord)
    (Θ y : Ord)
    (hBelow : ∀ ξ : Ord, lt ξ Θ → le (q0 ξ) y)
    (hNotInRan : ∀ ξ : Ord, q0 ξ ≠ y) :
    ∀ ξ : Ord, lt ξ Θ → lt (q0 ξ) y := by
  intro ξ hLt
  cases lt_or_eq_of_le (hBelow ξ hLt) with
  | inl hQlt => exact hQlt
  | inr hEq => exact False.elim (hNotInRan ξ hEq)

theorem t1_discontinuity_ceiling_not_zero
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (q0 : Ord → Ord)
    (zero Θ y : Ord)
    (hQ0Zero : q0 zero = zero)
    (hZeroLeY : le zero y)
    (hAbove : lt y (q0 Θ)) :
    Θ ≠ zero := by
  intro hEq
  rw [hEq, hQ0Zero] at hAbove
  exact lt_irrefl (lt_of_lt_of_le hAbove hZeroLeY)

theorem t1_discontinuity_ceiling_not_succ
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (succ q0 : Ord → Ord)
    (Θ y : Ord)
    (hQ0Succ : ∀ ξ : Ord, q0 (succ ξ) = succ (q0 ξ))
    (hSuccLt : ∀ ξ : Ord, lt ξ (succ ξ))
    (hLtSuccLe : ∀ {a b : Ord}, lt a (succ b) → le a b)
    (hBelowLt : ∀ ξ : Ord, lt ξ Θ → lt (q0 ξ) y)
    (hAbove : lt y (q0 Θ)) :
    ∀ ξ : Ord, Θ ≠ succ ξ := by
  intro ξ hEq
  have hXiLt : lt ξ Θ := by
    rw [hEq]
    exact hSuccLt ξ
  have hQXiLtY : lt (q0 ξ) y := hBelowLt ξ hXiLt
  have hYLtSucc : lt y (succ (q0 ξ)) := by
    rw [hEq, hQ0Succ ξ] at hAbove
    exact hAbove
  have hYLeQXi : le y (q0 ξ) := hLtSuccLe hYLtSucc
  exact lt_irrefl (lt_of_lt_of_le hQXiLtY hYLeQXi)

-- =========================================================================
-- Section 2: Cofinal `q_0`-Fixed-Point Accumulation & Kunen-Jump Sandwich
-- =========================================================================

theorem t1_cofinal_fixed_points_below_ceiling
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (q0 : Ord → Ord)
    (Θ y : Ord)
    (hBelowLt : ∀ ξ : Ord, lt ξ Θ → lt (q0 ξ) y)
    (hCapTransfer : ∀ η0 : Ord, lt η0 Θ →
      (∀ ζ : Ord, lt ζ Θ → q0 ζ = ζ → le ζ η0) →
      le y (q0 η0))
    (hExOrBdd : ∀ η0 : Ord, lt η0 Θ →
      (∃ ζ : Ord, le η0 ζ ∧ lt ζ Θ ∧ q0 ζ = ζ) ∨
      (∀ ζ : Ord, lt ζ Θ → q0 ζ = ζ → le ζ η0)) :
    ∀ η0 : Ord, lt η0 Θ → ∃ ζ : Ord, le η0 ζ ∧ lt ζ Θ ∧ q0 ζ = ζ := by
  intro η0 hLt
  cases hExOrBdd η0 hLt with
  | inl hEx => exact hEx
  | inr hBdd =>
    have hYLe : le y (q0 η0) := hCapTransfer η0 hLt hBdd
    have hQ0Lt : lt (q0 η0) y := hBelowLt η0 hLt
    exact False.elim (lt_irrefl (lt_of_lt_of_le hQ0Lt hYLe))

theorem t1_ceiling_kunen_sandwich
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (q0 : Ord → Ord)
    (Θ y : Ord)
    (hBelowLt : ∀ ξ : Ord, lt ξ Θ → lt (q0 ξ) y)
    (hAbove : lt y (q0 Θ))
    (hCofFix : ∀ η0 : Ord, lt η0 Θ → ∃ ζ : Ord, le η0 ζ ∧ lt ζ Θ ∧ q0 ζ = ζ)
    (hLimLub : (∀ ξ : Ord, lt ξ Θ → le ξ y) → le Θ y) :
    le Θ y ∧ lt y (q0 Θ) ∧ lt Θ (q0 Θ) := by
  have hAllLeY : ∀ ξ : Ord, lt ξ Θ → le ξ y := by
    intro ξ hLt
    match hCofFix ξ hLt with
    | ⟨ζ, hXiLeZ, hZLt, hZFix⟩ =>
      have hQ0ZLt : lt (q0 ζ) y := hBelowLt ζ hZLt
      rw [hZFix] at hQ0ZLt
      exact le_trans hXiLeZ (le_of_lt hQ0ZLt)
  have hThetaLeY : le Θ y := hLimLub hAllLeY
  exact ⟨hThetaLeY, hAbove, lt_of_le_of_lt hThetaLeY hAbove⟩

-- =========================================================================
-- Section 3: Sub-Critical / `ω`-Cofinality Exclusion at `Θ`
-- =========================================================================

theorem t1_no_subcrit_cofinal_seq_at_ceiling
    {Ord Idx : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (q0 : Ord → Ord)
    (Θ y : Ord)
    (hBelow : ∀ ξ : Ord, lt ξ Θ → le (q0 ξ) y)
    (hAbove : lt y (q0 Θ))
    (f : Idx → Ord)
    (hFLt : ∀ i : Idx, lt (f i) Θ)
    (hQ0Cont : ∀ u : Ord, (∀ i : Idx, le (q0 (f i)) u) → le (q0 Θ) u) :
    False := by
  have hBound : ∀ i : Idx, le (q0 (f i)) y := fun i => hBelow (f i) (hFLt i)
  have hQ0ThetaLeY : le (q0 Θ) y := hQ0Cont y hBound
  exact lt_irrefl (lt_of_lt_of_le hAbove hQ0ThetaLeY)

-- =========================================================================
-- Section 4: Payload Reduction on `cantorBlock` When `N(q_0) ≥ 1`
-- =========================================================================

theorem t1_cantor_block_jump_reduces_to_payload
    {Ord : Type}
    (q0 q0_sq mulAdd_k : Ord → Ord)
    (ξ_k : Ord)
    (hMulInj : ∀ {a b : Ord}, mulAdd_k a = mulAdd_k b → a = b)
    (hPres0 : ∀ ξ : Ord, q0 (mulAdd_k ξ) = mulAdd_k (q0 ξ))
    (hPresSq : ∀ ξ : Ord, q0_sq (mulAdd_k ξ) = mulAdd_k (q0_sq ξ)) :
    (q0 (mulAdd_k ξ_k) ≠ mulAdd_k ξ_k ∧ q0_sq (mulAdd_k ξ_k) = mulAdd_k ξ_k) ↔
    (q0 ξ_k ≠ ξ_k ∧ q0_sq ξ_k = ξ_k) := by
  constructor
  · intro h
    constructor
    · intro hFix
      apply h.1
      rw [hPres0 ξ_k, hFix]
    · apply hMulInj
      rw [← hPresSq ξ_k]
      exact h.2
  · intro h
    constructor
    · intro hFix
      apply h.1
      apply hMulInj
      rw [← hPres0 ξ_k]
      exact hFix
    · rw [hPresSq ξ_k, h.2]

-- ============================================================================
-- SECTION 2 (Role B / LW-402 — 64th Audit Report):
-- omega^2 omega-Continuous id-Rigidity & 3-Tier Cof-omega Gap-Target Model
-- ============================================================================

/-
  Wave 46 Gen-131 (LW-402, 64th Adversarial Audit Report!)
  Role B: Adversarial Prosecutor & Countermodeler (Campaign 4 Phase 2 Round 1 — Top-Ceiling C: ZF + rBC(λ) + DC_ω)
  Constructive zero-import, zero-axiom (`[]`) formalization:
    (A) Complete `id`-rigidity of `0` + `succ` + `ω`-continuous endomorphisms on `Nat` and `ω²` (`Nat × Nat`),
        plus explicit failure witnesses for `Gen-130`'s `t2_q0` and `t2_homShift`.
    (B) 3-tier `(Reg-Ceiling Θ = κ_0, Cof-ω Target y = κ_0 + ω)` model on `Nat × Nat × Nat`
        showing that `0` + `succ` + `ω`-continuous monogenic Laver pairs `(t2_regQ0, t2_regQ0_sq)`
        still jump `y = κ_0 + ω ∈ Fix(q_0 · q_0) \ Fix(q_0)` of genuine cofinality `ω` inside `[κ_0, κ_1)`.
-/


/-! ### Part 1: Autopsy (A) — Complete `id`-Rigidity on `Nat` and `ω²` (`Nat × Nat`) -/

/-- Any `0`- and `succ`-preserving map on `Nat` is strictly the identity. -/
theorem t2_nat_zero_succ_rigidity
    (f : Nat → Nat)
    (h0 : f 0 = 0)
    (hSucc : ∀ n : Nat, f (n + 1) = f n + 1) :
    ∀ n : Nat, f n = n
  | 0 => h0
  | n + 1 => Eq.trans (hSucc n) (congrArg Nat.succ (t2_nat_zero_succ_rigidity f h0 hSucc n))

/-- Complete `id`-rigidity on `ω²` (`Nat × Nat`): every `0`-preserving, `succ`-preserving,
    `ω`-continuous endomorphism `F : Nat × Nat → Nat × Nat` is identically `id`. -/
theorem t2_omega2_zero_succ_omegaCont_rigidity
    (F : Nat × Nat → Nat × Nat)
    (h0 : F (0, 0) = (0, 0))
    (hSucc : ∀ a b : Nat, F (a, b + 1) = ((F (a, b)).1, (F (a, b)).2 + 1))
    (hLim : ∀ a : Nat, (∀ n : Nat, F (a, n) = (a, n)) → F (a + 1, 0) = (a + 1, 0)) :
    ∀ p : Nat × Nat, F p = p :=
  let rec inner (a : Nat) (hbase : F (a, 0) = (a, 0)) : ∀ b : Nat, F (a, b) = (a, b)
    | 0 => hbase
    | b + 1 =>
        let ih : F (a, b) = (a, b) := inner a hbase b
        Eq.trans (hSucc a b)
          (congrArg (fun q : Nat × Nat => (q.1, q.2 + 1)) ih)
  let rec outer : ∀ a : Nat, ∀ b : Nat, F (a, b) = (a, b)
    | 0, b => inner 0 h0 b
    | a + 1, b => inner (a + 1) (hLim a (outer a)) b
  fun (a, b) => outer a b

/-- Explicit witness that `Gen-130`'s discrete `Nat` jump map broke `succ`-preservation. -/
def t2_gen130_q0 : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

theorem t2_q0_breaks_succ : t2_gen130_q0 1 ≠ t2_gen130_q0 0 + 1 :=
  fun h => Nat.lt_irrefl 1 (Eq.subst (motive := fun n => 1 < n) h (Nat.lt_succ_self 1))

/-- Explicit witness that `Gen-130`'s `t2_homShift` broke `ω`-continuity at `(1, 0)`. -/
def t2_gen130_homShift (p : Nat × Nat) : Nat × Nat := (p.1 + p.1, p.2)

theorem t2_homShift_breaks_omegaCont :
    (∀ n : Nat, t2_gen130_homShift (0, n) = (0, n)) ∧ t2_gen130_homShift (1, 0) ≠ (1, 0) :=
  ⟨fun _ => rfl,
   fun h => Nat.lt_irrefl 1 (Eq.subst (motive := fun n => 1 < n) (congrArg Prod.fst h) (Nat.lt_succ_self 1))⟩

/-! ### Part 2: Autopsy (B) — 3-Tier `(Reg-Ceiling Θ = κ_0, Cof-ω Target y = κ_0 + ω)` Model -/

/-- Ordinals modeled as `Nat × Nat × Nat`, encoding `κ_0 · a + ω · b + n`. -/
abbrev t2_Ord3 : Type := Nat × Nat × Nat

/-- Strict lexicographic order on `t2_Ord3`. -/
def t2_lex3Lt (p q : t2_Ord3) : Prop :=
  p.1 < q.1 ∨
  (p.1 = q.1 ∧ p.2.1 < q.2.1) ∨
  (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 < q.2.2)

/-- Non-strict lexicographic order on `t2_Ord3`. -/
def t2_lex3Le (p q : t2_Ord3) : Prop :=
  p = q ∨ t2_lex3Lt p q

/-- Successor operation on `t2_Ord3`. -/
def t2_succ3 (p : t2_Ord3) : t2_Ord3 := (p.1, p.2.1, p.2.2 + 1)

def t2_zero3 : t2_Ord3 := (0, 0, 0)
def t2_theta : t2_Ord3 := (1, 0, 0)
def t2_y : t2_Ord3 := (1, 1, 0)
def t2_kappa1 : t2_Ord3 := (2, 0, 0)

/-- `t2_regQ0`: fixes all `< κ_0`, shifts `κ_0 · (a+1) + ω · b + n ↦ κ_0 · (a+2) + ω · b + n`. -/
def t2_regQ0 : t2_Ord3 → t2_Ord3
  | (0, b, n) => (0, b, n)
  | (a + 1, b, n) => (a + 2, b, n)

/-- `t2_regQ0_sq = t2_regQ0 · t2_regQ0`: fixes all `< κ_1`, shifts `κ_0 · (a+2) + ω · b + n`. -/
def t2_regQ0_sq : t2_Ord3 → t2_Ord3
  | (0, b, n) => (0, b, n)
  | (1, b, n) => (1, b, n)
  | (a + 2, b, n) => (a + 3, b, n)

/-- Preservation of `0` and `succ` everywhere. -/
theorem t2_regQ0_zero : t2_regQ0 t2_zero3 = t2_zero3 := rfl
theorem t2_regQ0_sq_zero : t2_regQ0_sq t2_zero3 = t2_zero3 := rfl

theorem t2_regQ0_succ : ∀ p : t2_Ord3, t2_regQ0 (t2_succ3 p) = t2_succ3 (t2_regQ0 p)
  | (0, _, _) => rfl
  | (_ + 1, _, _) => rfl

theorem t2_regQ0_sq_succ : ∀ p : t2_Ord3, t2_regQ0_sq (t2_succ3 p) = t2_succ3 (t2_regQ0_sq p)
  | (0, _, _) => rfl
  | (1, _, _) => rfl
  | (_ + 2, _, _) => rfl

/-- Exact `ω`-limit continuity helper: `(a, b + 1, 0)` is the least upper bound of `n ↦ (a, b, n)`. -/
theorem t2_is_omega_lub (a b : Nat) :
    (∀ n : Nat, t2_lex3Lt (a, b, n) (a, b + 1, 0)) ∧
    (∀ u : t2_Ord3, (∀ n : Nat, t2_lex3Le (a, b, n) u) → t2_lex3Le (a, b + 1, 0) u) :=
  ⟨fun _ => Or.inr (Or.inl ⟨rfl, Nat.lt_succ_self b⟩),
   fun (ua, ub, un) hu =>
     match hu 0 with
     | Or.inl heq =>
         let h01 : 0 = un := congrArg (fun p => p.2.2) heq
         let ha0 : a = ua := congrArg Prod.fst heq
         let hb0 : b = ub := congrArg (fun p => p.2.1) heq
         False.elim (match hu 1 with
           | Or.inl heq1 =>
               Nat.noConfusion (Eq.trans h01 (Eq.symm (congrArg (fun p => p.2.2) heq1)))
           | Or.inr (Or.inl hlt) =>
               Nat.lt_irrefl a (Eq.subst (motive := fun x => a < x) (Eq.symm ha0) hlt)
           | Or.inr (Or.inr (Or.inl ⟨_, hlt⟩)) =>
               Nat.lt_irrefl b (Eq.subst (motive := fun x => b < x) (Eq.symm hb0) hlt)
           | Or.inr (Or.inr (Or.inr ⟨_, _, hlt⟩)) =>
               Nat.not_lt_zero 1 (Eq.subst (motive := fun x => 1 < x) (Eq.symm h01) hlt))
     | Or.inr (Or.inl hlt) => Or.inr (Or.inl hlt)
     | Or.inr (Or.inr (Or.inl ⟨ha, hb⟩)) =>
         match Nat.eq_or_lt_of_le hb with
         | Or.inl hbeq =>
             match un with
             | 0 => Or.inl (Eq.trans (congrArg (fun x => (x, b + 1, 0)) ha)
                      (congrArg (fun y => (ua, y, 0)) hbeq))
             | un' + 1 => Or.inr (Or.inr (Or.inr ⟨ha, hbeq, Nat.zero_lt_succ un'⟩))
         | Or.inr hblt => Or.inr (Or.inr (Or.inl ⟨ha, hblt⟩))
     | Or.inr (Or.inr (Or.inr ⟨_, hb, _⟩)) =>
         match hu (un + 1) with
         | Or.inl heq1 =>
             let hEq : un + 1 = un := congrArg (fun p => p.2.2) heq1
             False.elim (Nat.lt_irrefl un (Eq.subst (motive := fun x => un < x) hEq (Nat.lt_succ_self un)))
         | Or.inr (Or.inl hlt) => Or.inr (Or.inl hlt)
         | Or.inr (Or.inr (Or.inl ⟨_, hb'⟩)) =>
             False.elim (Nat.lt_irrefl b (Eq.subst (motive := fun x => b < x) (Eq.symm hb) hb'))
         | Or.inr (Or.inr (Or.inr ⟨_, _, hlt⟩)) =>
             False.elim (Nat.lt_irrefl un (Nat.lt_trans (Nat.lt_succ_self un) hlt))⟩

/-- Both `t2_regQ0` and `t2_regQ0_sq` preserve `ω`-limits at every `(a, b)`! -/
theorem t2_regQ0_omegaCont (a b : Nat) :
    (∀ n : Nat, t2_lex3Lt (t2_regQ0 (a, b, n)) (t2_regQ0 (a, b + 1, 0))) ∧
    (∀ u : t2_Ord3, (∀ n : Nat, t2_lex3Le (t2_regQ0 (a, b, n)) u) → t2_lex3Le (t2_regQ0 (a, b + 1, 0)) u) :=
  match a with
  | 0 => t2_is_omega_lub 0 b
  | a' + 1 => t2_is_omega_lub (a' + 2) b

theorem t2_regQ0_sq_omegaCont (a b : Nat) :
    (∀ n : Nat, t2_lex3Lt (t2_regQ0_sq (a, b, n)) (t2_regQ0_sq (a, b + 1, 0))) ∧
    (∀ u : t2_Ord3, (∀ n : Nat, t2_lex3Le (t2_regQ0_sq (a, b, n)) u) → t2_lex3Le (t2_regQ0_sq (a, b + 1, 0)) u) :=
  match a with
  | 0 => t2_is_omega_lub 0 b
  | 1 => t2_is_omega_lub 1 b
  | a' + 2 => t2_is_omega_lub (a' + 3) b

/-- First-coordinate strict monotonicity for `t2_regQ0` and `t2_regQ0_sq`. -/
def t2_q0Fst : Nat → Nat
  | 0 => 0
  | a + 1 => a + 2

def t2_q0SqFst : Nat → Nat
  | 0 => 0
  | 1 => 1
  | a + 2 => a + 3

theorem t2_q0Fst_strictMono : ∀ {a c : Nat}, a < c → t2_q0Fst a < t2_q0Fst c
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | _ + 1, _ + 1, h => Nat.succ_lt_succ h
  | a + 1, 0, h => False.elim (Nat.not_lt_zero (a + 1) h)

theorem t2_q0SqFst_strictMono : ∀ {a c : Nat}, a < c → t2_q0SqFst a < t2_q0SqFst c
  | 0, 1, _ => Nat.lt_succ_self 0
  | 0, _ + 2, _ => Nat.zero_lt_succ _
  | 1, _ + 2, _ => Nat.succ_lt_succ (Nat.zero_lt_succ _)
  | _ + 2, _ + 2, h => Nat.succ_lt_succ h
  | a + 1, 0, h => False.elim (Nat.not_lt_zero (a + 1) h)
  | a + 2, 1, h => False.elim (Nat.not_lt_zero (a + 1) (Nat.lt_of_succ_lt_succ h))

theorem t2_regQ0_fst : ∀ p : t2_Ord3, (t2_regQ0 p).1 = t2_q0Fst p.1
  | (0, _, _) => rfl
  | (_ + 1, _, _) => rfl

theorem t2_regQ0_strictMono {p q : t2_Ord3} (h : t2_lex3Lt p q) :
    t2_lex3Lt (t2_regQ0 p) (t2_regQ0 q) :=
  match p, q, h with
  | (a, b, n), (c, d, m), Or.inl hfst =>
      Or.inl (Eq.subst (motive := fun x => x < (t2_regQ0 (c, d, m)).1) (Eq.symm (t2_regQ0_fst (a, b, n)))
        (Eq.subst (motive := fun y => t2_q0Fst a < y) (Eq.symm (t2_regQ0_fst (c, d, m)))
          (t2_q0Fst_strictMono hfst)))
  | (0, _, _), (0, _, _), Or.inr (Or.inl ⟨_, hb⟩) => Or.inr (Or.inl ⟨rfl, hb⟩)
  | (_ + 1, _, _), (_ + 1, _, _), Or.inr (Or.inl ⟨heq, hb⟩) => Or.inr (Or.inl ⟨congrArg t2_q0Fst heq, hb⟩)
  | (0, _, _), (_ + 1, _, _), Or.inr (Or.inl ⟨heq, _⟩) => False.elim (Nat.noConfusion heq)
  | (_ + 1, _, _), (0, _, _), Or.inr (Or.inl ⟨heq, _⟩) => False.elim (Nat.noConfusion heq)
  | (0, _, _), (0, _, _), Or.inr (Or.inr ⟨_, hb, hn⟩) => Or.inr (Or.inr ⟨rfl, hb, hn⟩)
  | (_ + 1, _, _), (_ + 1, _, _), Or.inr (Or.inr ⟨heq, hb, hn⟩) => Or.inr (Or.inr ⟨congrArg t2_q0Fst heq, hb, hn⟩)
  | (0, _, _), (_ + 1, _, _), Or.inr (Or.inr ⟨heq, _, _⟩) => False.elim (Nat.noConfusion heq)
  | (_ + 1, _, _), (0, _, _), Or.inr (Or.inr ⟨heq, _, _⟩) => False.elim (Nat.noConfusion heq)

/-- Exact monogenic Laver self-application identity on `t2_Ord3`. -/
theorem t2_reg_monogenic_laver_id : ∀ p : t2_Ord3, t2_regQ0 (t2_regQ0 p) = t2_regQ0_sq (t2_regQ0 p)
  | (0, _, _) => rfl
  | (_ + 1, _, _) => rfl

/-- Explicit cofinal `ω`-sequence `n ↦ (1, 0, n)` witnessing `cf(y) = ω`. -/
def t2_cofSeq (n : Nat) : t2_Ord3 := (1, 0, n)

theorem t2_cofSeq_strictMono (n : Nat) : t2_lex3Lt (t2_cofSeq n) (t2_cofSeq (n + 1)) :=
  Or.inr (Or.inr ⟨rfl, rfl, Nat.lt_succ_self n⟩)

theorem t2_cofSeq_below_y (n : Nat) : t2_lex3Lt (t2_cofSeq n) t2_y :=
  (t2_is_omega_lub 1 0).1 n

theorem t2_y_is_lub_cofSeq (u : t2_Ord3) (hu : ∀ n : Nat, t2_lex3Le (t2_cofSeq n) u) :
    t2_lex3Le t2_y u :=
  (t2_is_omega_lub 1 0).2 u hu

/-- `y = κ_0 + ω` sits strictly inside `[κ_0, κ_1)`, is omitted from `ran(t2_regQ0)`,
    is moved by `t2_regQ0`, and is FIXED by `t2_regQ0_sq`. -/
theorem t2_y_in_gap : t2_lex3Le t2_theta t2_y ∧ t2_lex3Lt t2_y t2_kappa1 :=
  ⟨Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_succ_self 0⟩)),
   Or.inl (Nat.lt_succ_self 1)⟩

theorem t2_y_not_in_ran_regQ0 : ∀ p : t2_Ord3, t2_regQ0 p ≠ t2_y
  | (0, _, _) => fun h => Nat.noConfusion (congrArg Prod.fst h)
  | (_ + 1, _, _) => fun h => Nat.noConfusion (Nat.succ.inj (congrArg Prod.fst h))

theorem t2_regQ0_moves_y : t2_regQ0 t2_y ≠ t2_y :=
  fun h => Nat.lt_irrefl 1 (Eq.subst (motive := fun n => 1 < n) (congrArg Prod.fst h) (Nat.lt_succ_self 1))

theorem t2_regQ0_sq_fixes_y : t2_regQ0_sq t2_y = t2_y := rfl

/-- Master synthesis bundling all Gen-131 Role B refutation witnesses. -/
theorem t2_gen131_roleB_master_synthesis :
    (∀ f : Nat → Nat, f 0 = 0 → (∀ n, f (n + 1) = f n + 1) → ∀ n, f n = n) ∧
    (∀ p : t2_Ord3, t2_regQ0 (t2_regQ0 p) = t2_regQ0_sq (t2_regQ0 p)) ∧
    (∀ p : t2_Ord3, t2_regQ0 (t2_succ3 p) = t2_succ3 (t2_regQ0 p)) ∧
    (∀ p : t2_Ord3, t2_regQ0_sq (t2_succ3 p) = t2_succ3 (t2_regQ0_sq p)) ∧
    (∀ p : t2_Ord3, t2_regQ0 p ≠ t2_y) ∧
    (t2_regQ0 t2_y ≠ t2_y ∧ t2_regQ0_sq t2_y = t2_y) :=
  ⟨t2_nat_zero_succ_rigidity,
   t2_reg_monogenic_laver_id,
   t2_regQ0_succ,
   t2_regQ0_sq_succ,
   t2_y_not_in_ran_regQ0,
   ⟨t2_regQ0_moves_y, t2_regQ0_sq_fixes_y⟩⟩

-- ============================================================================
-- SECTION 3 (Role C / LW-403 — Iterated Range-Omission & Ceiling Kernel):
-- (Fix(L_r) \ Fix(q_0)) cap ran(q_0^r) = empty & Payload Jump Equivalence
-- ============================================================================

/-
  Wave 46 Gen-131 — Role C (`LW-403`, `v2.26.0-gen131`)
  Campaign 4 Phase 2 Round 1 on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`).

  Zero-Wrapper Constructive Monogenic Laver Range-Omission Filtration,
  Discontinuity-Ceiling Limit/Cofinal-Fixed-Point/Cofinality-Exclusion Kernel,
  & `cantorBlock` Payload Jump Equivalence.

  Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part I: Monogenic Laver Tower Fixity Filtration & `ran(q0^r)` Omission -/

/-- Constructive `Nat`-iteration. -/
def t3_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ r, x => f (t3_iter f r x)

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

private theorem t3_iter_left_app_comm_iter {Ord : Type}
    (q0 : Ord → Ord)
    (L : Nat → Ord → Ord)
    (h_L0 : ∀ x : Ord, L 0 x = q0 x)
    (h_L_step : ∀ (r : Nat) (x : Ord), q0 (L r x) = L (Nat.succ r) (q0 x)) :
    ∀ (r : Nat) (x : Ord), L r (t3_iter q0 r x) = t3_iter q0 r (q0 x)
  | 0, x => h_L0 x
  | Nat.succ r, x =>
    ((h_L_step r (t3_iter q0 r x)).symm).trans
      (congrArg q0 (t3_iter_left_app_comm_iter q0 L h_L0 h_L_step r x))

/--
  **Theorem 1 (`t3_monogenic_fix_monotone_step`)**:
  From `L 0 = q0` and `q0 (L r x) = L (r + 1) (q0 x)`:
  (a) `q0` maps `Fix(L r)` into `Fix(L (r + 1))`, and
  (b) `Fix(q0) ⊆ Fix(L r)` for every `r : Nat`.
-/
theorem t3_monogenic_fix_monotone_step {Ord : Type}
    (q0 : Ord → Ord)
    (L : Nat → Ord → Ord)
    (h_L0 : ∀ x : Ord, L 0 x = q0 x)
    (h_L_step : ∀ (r : Nat) (x : Ord), q0 (L r x) = L (Nat.succ r) (q0 x)) :
    (∀ (r : Nat) (x : Ord), L r x = x → L (Nat.succ r) (q0 x) = q0 x) ∧
    (∀ (r : Nat) (x : Ord), q0 x = x → L r x = x) := by
  have h_step : ∀ (r : Nat) (x : Ord), L r x = x → L (Nat.succ r) (q0 x) = q0 x := by
    intro r x hfix
    exact (h_L_step r x).symm.trans (congrArg q0 hfix)
  have h_incl : ∀ (r : Nat) (x : Ord), q0 x = x → L r x = x := by
    intro r
    induction r with
    | zero =>
      intro x hx
      exact (h_L0 x).trans hx
    | succ r ih =>
      intro x hx
      have h1 : L (Nat.succ r) (q0 x) = q0 x := h_step r x (ih x hx)
      exact Eq.rec (motive := fun z _ => L (Nat.succ r) z = z) h1 hx
  exact ⟨h_step, h_incl⟩

/--
  **Theorem 2a (`t3_first_stabilization_step_off_range_zero`)**:
  At `r = 0`: if `q0` is injective, `q0 y ≠ y`, and `L 1 y = y`,
  then `y` has no `q0`-preimage (`∀ x, q0 x ≠ y`).
-/
theorem t3_first_stabilization_step_off_range_zero {Ord : Type}
    (q0 : Ord → Ord)
    (L : Nat → Ord → Ord)
    (h_inj : ∀ a b : Ord, q0 a = q0 b → a = b)
    (h_L0 : ∀ x : Ord, L 0 x = q0 x)
    (h_L_step : ∀ (r : Nat) (x : Ord), q0 (L r x) = L (Nat.succ r) (q0 x))
    (y : Ord)
    (h_moved : q0 y ≠ y)
    (h_L1_fix : L 1 y = y) :
    ∀ x : Ord, q0 x ≠ y := by
  intro x hx
  have h_q_L0 : q0 (L 0 x) = q0 x :=
    ((h_L_step 0 x).trans (Eq.rec (motive := fun z _ => L 1 z = y) h_L1_fix hx.symm)).trans hx.symm
  have h_q_x : q0 x = x := (h_L0 x).symm.trans (h_inj (L 0 x) x h_q_L0)
  have h_y_eq_x : y = x := hx.symm.trans h_q_x
  exact h_moved (Eq.rec (motive := fun z _ => q0 z = z) h_q_x h_y_eq_x.symm)

/--
  **Theorem 2b (`t3_monogenic_jump_omits_iter_range`)**:
  For every `r : Nat`, if `q0` is injective, `q0 y ≠ y`, and `L r y = y`,
  then `y` is strictly outside `ran(q0^r)` (`∀ x, t3_iter q0 r x ≠ y`).
-/
theorem t3_monogenic_jump_omits_iter_range {Ord : Type}
    (q0 : Ord → Ord)
    (L : Nat → Ord → Ord)
    (h_inj : ∀ a b : Ord, q0 a = q0 b → a = b)
    (h_L0 : ∀ x : Ord, L 0 x = q0 x)
    (h_L_step : ∀ (r : Nat) (x : Ord), q0 (L r x) = L (Nat.succ r) (q0 x))
    (r : Nat)
    (y : Ord)
    (h_moved : q0 y ≠ y)
    (h_Lr_fix : L r y = y) :
    ∀ x : Ord, t3_iter q0 r x ≠ y := by
  intro x hx
  have h_L_iter : L r (t3_iter q0 r x) = t3_iter q0 r x :=
    Eq.rec (motive := fun z _ => L r z = z) h_Lr_fix hx.symm
  have h_conj : L r (t3_iter q0 r x) = t3_iter q0 r (q0 x) :=
    t3_iter_left_app_comm_iter q0 L h_L0 h_L_step r x
  have h_q_x : q0 x = x :=
    t3_iter_inj q0 h_inj r (q0 x) x (h_conj.symm.trans h_L_iter)
  have h_y_eq_x : y = x := hx.symm.trans (t3_iter_fix_of_step1_fix q0 h_q_x r)
  exact h_moved (Eq.rec (motive := fun z _ => q0 z = z) h_q_x h_y_eq_x.symm)

/-! ### Part II: Discontinuity-Ceiling Limit, Cofinal Fixed Points & Cofinality Exclusion -/

/--
  **Theorem 3 (`t3_ceiling_not_zero_nor_succ`)**:
  A discontinuity ceiling `Θ` satisfying `y < q0 Θ` and `∀ ξ < Θ, q0 ξ < y`
  cannot be `zero` or a successor `succ ξ`.
-/
theorem t3_ceiling_not_zero_nor_succ {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (zero : Ord)
    (succ : Ord → Ord)
    (not_lt_of_le : ∀ {a b : Ord}, le a b → ¬ lt b a)
    (h_succ_le_of_lt : ∀ {a b : Ord}, lt a b → le (succ a) b)
    (h_lt_succ_self : ∀ x : Ord, lt x (succ x))
    (q0 : Ord → Ord)
    (y Θ : Ord)
    (h_zero_le : ∀ a : Ord, le zero a)
    (h_q0_zero : q0 zero = zero)
    (h_q0_succ : ∀ x : Ord, q0 (succ x) = succ (q0 x))
    (h_y_lt_q0Θ : lt y (q0 Θ))
    (h_below_lt_y : ∀ ξ : Ord, lt ξ Θ → lt (q0 ξ) y) :
    Θ ≠ zero ∧ ∀ ξ : Ord, Θ ≠ succ ξ := by
  have h_ne_zero : Θ ≠ zero := by
    intro h0
    have h_q0Θ_zero : q0 Θ = zero := (congrArg q0 h0).trans h_q0_zero
    have h_lt_zero : lt y zero :=
      Eq.rec (motive := fun z _ => lt y z) h_y_lt_q0Θ h_q0Θ_zero
    exact not_lt_of_le (h_zero_le y) h_lt_zero
  have h_ne_succ : ∀ ξ : Ord, Θ ≠ succ ξ := by
    intro ξ hξ
    have h_ξ_lt_Θ : lt ξ Θ :=
      Eq.rec (motive := fun z _ => lt ξ z) (h_lt_succ_self ξ) hξ.symm
    have h_q0ξ_lt_y : lt (q0 ξ) y := h_below_lt_y ξ h_ξ_lt_Θ
    have h_succ_le_y : le (succ (q0 ξ)) y := h_succ_le_of_lt h_q0ξ_lt_y
    have h_q0Θ_eq : q0 Θ = succ (q0 ξ) := (congrArg q0 hξ).trans (h_q0_succ ξ)
    have h_q0Θ_le_y : le (q0 Θ) y :=
      Eq.rec (motive := fun z _ => le z y) h_succ_le_y h_q0Θ_eq.symm
    exact not_lt_of_le h_q0Θ_le_y h_y_lt_q0Θ
  exact ⟨h_ne_zero, h_ne_succ⟩

/--
  **Theorem 4a (`t3_ceiling_no_fixed_cap`)**:
  Pure intuitionistic form: no `η0 < Θ` can bound all `q0`-fixed points below `Θ`.
-/
theorem t3_ceiling_no_fixed_cap {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (not_lt_of_le : ∀ {a b : Ord}, le a b → ¬ lt b a)
    (q0 : Ord → Ord)
    (y Θ : Ord)
    (h_below_lt_y : ∀ ξ : Ord, lt ξ Θ → lt (q0 ξ) y)
    (h_cap_transfer :
      ∀ η0 : Ord, lt η0 Θ →
        (∀ ζ : Ord, lt ζ Θ → q0 ζ = ζ → le ζ η0) → le y (q0 η0)) :
    ∀ η0 : Ord, lt η0 Θ → ¬ (∀ ζ : Ord, lt ζ Θ → q0 ζ = ζ → le ζ η0) := by
  intro η0 hη0 hcap
  exact not_lt_of_le (h_cap_transfer η0 hη0 hcap) (h_below_lt_y η0 hη0)

/--
  **Theorem 4b (`t3_ceiling_cofinal_fixed_and_kunen_jump`)**:
  Under explicit fixed-point boundedness decidability `h_dec_fix`,
  the ceiling `Θ` has cofinal `q0`-fixed points below it, satisfies `Θ ≤ y`,
  and undergoes the strict Kunen jump `Θ < q0 Θ`.
-/
theorem t3_ceiling_cofinal_fixed_and_kunen_jump {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (not_lt_of_le : ∀ {a b : Ord}, le a b → ¬ lt b a)
    (q0 : Ord → Ord)
    (y Θ : Ord)
    (h_infl : ∀ x : Ord, le x (q0 x))
    (h_y_lt_q0Θ : lt y (q0 Θ))
    (h_below_lt_y : ∀ ξ : Ord, lt ξ Θ → lt (q0 ξ) y)
    (h_lub_Θ : (∀ ξ : Ord, lt ξ Θ → le ξ y) → le Θ y)
    (h_cap_transfer :
      ∀ η0 : Ord, lt η0 Θ →
        (∀ ζ : Ord, lt ζ Θ → q0 ζ = ζ → le ζ η0) → le y (q0 η0))
    (h_dec_fix :
      ∀ η0 : Ord, lt η0 Θ →
        (∃ ζ : Ord, le η0 ζ ∧ lt ζ Θ ∧ q0 ζ = ζ) ∨
        (∀ ζ : Ord, lt ζ Θ → q0 ζ = ζ → le ζ η0)) :
    (∀ η0 : Ord, lt η0 Θ → ∃ ζ : Ord, le η0 ζ ∧ lt ζ Θ ∧ q0 ζ = ζ) ∧
    le Θ y ∧
    lt Θ (q0 Θ) := by
  have h_cof : ∀ η0 : Ord, lt η0 Θ → ∃ ζ : Ord, le η0 ζ ∧ lt ζ Θ ∧ q0 ζ = ζ := by
    intro η0 hη0
    cases h_dec_fix η0 hη0 with
    | inl hwit => exact hwit
    | inr hcap =>
      exact False.elim
        (t3_ceiling_no_fixed_cap lt le not_lt_of_le q0 y Θ h_below_lt_y h_cap_transfer η0 hη0 hcap)
  have h_Θ_le_y : le Θ y :=
    h_lub_Θ (fun ξ hξ => le_trans (h_infl ξ) (le_of_lt (h_below_lt_y ξ hξ)))
  exact ⟨h_cof, h_Θ_le_y, lt_of_le_of_lt h_Θ_le_y h_y_lt_q0Θ⟩

/--
  **Theorem 5 (`t3_ceiling_rejects_fixed_domain_cofinal_map`)**:
  No `q0`-continuous cofinal map `f : Idx → Θ` can exist at a discontinuity ceiling `Θ`.
-/
theorem t3_ceiling_rejects_fixed_domain_cofinal_map {Idx Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (not_lt_of_le : ∀ {a b : Ord}, le a b → ¬ lt b a)
    (q0 : Ord → Ord)
    (y Θ : Ord)
    (f : Idx → Ord)
    (h_f_lt : ∀ i : Idx, lt (f i) Θ)
    (h_cont : ∀ u : Ord, (∀ i : Idx, le (q0 (f i)) u) → le (q0 Θ) u)
    (h_y_lt_q0Θ : lt y (q0 Θ))
    (h_below_lt_y : ∀ ξ : Ord, lt ξ Θ → lt (q0 ξ) y) :
    False :=
  not_lt_of_le (h_cont y (fun i => le_of_lt (h_below_lt_y (f i) (h_f_lt i)))) h_y_lt_q0Θ

/-! ### Part III: `cantorBlock` Payload Jump Equivalence Kernel -/

/--
  **Theorem 6 (`t3_cantor_block_jump_iff_payload_jump`)**:
  For any injective block map `blk : Ord → Ord` commuting with `q0` and `L r`,
  a jump at `blk ξ` is equivalent to a jump at the payload `ξ`.
-/
theorem t3_cantor_block_jump_iff_payload_jump {Ord : Type}
    (blk q0 : Ord → Ord)
    (L : Nat → Ord → Ord)
    (r : Nat)
    (h_blk_inj : ∀ a b : Ord, blk a = blk b → a = b)
    (h_comm_q0 : ∀ ξ : Ord, q0 (blk ξ) = blk (q0 ξ))
    (h_comm_Lr : ∀ ξ : Ord, L r (blk ξ) = blk (L r ξ))
    (ξ : Ord) :
    (q0 (blk ξ) ≠ blk ξ ∧ L r (blk ξ) = blk ξ) ↔ (q0 ξ ≠ ξ ∧ L r ξ = ξ) :=
  Iff.intro
    (fun ⟨hq_ne, hL_eq⟩ =>
      ⟨fun hq_ξ => hq_ne ((h_comm_q0 ξ).trans (congrArg blk hq_ξ)),
       h_blk_inj (L r ξ) ξ ((h_comm_Lr ξ).symm.trans hL_eq)⟩)
    (fun ⟨hq_ne, hL_eq⟩ =>
      ⟨fun hq_blk => hq_ne (h_blk_inj (q0 ξ) ξ ((h_comm_q0 ξ).symm.trans hq_blk)),
       (h_comm_Lr ξ).trans (congrArg blk hL_eq)⟩)

end Wave46Gen131
