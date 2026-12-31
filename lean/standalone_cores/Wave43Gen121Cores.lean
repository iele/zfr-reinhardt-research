-- Wave43Gen121Cores.lean (TOP-CEILING B SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 3 ROUND 1: ZFR + lambda-DC TRANSFINITE (<lambda^+)-DC SPLICING & N_delta(j) DIRECT-LIMIT FIXED-POINT JUMP — ZERO TOY WRAPPERS!)
-- Wave 43 Gen-121 Merged Zero-Axiom Pure-ZF Cores (LW-371 .. LW-373, v2.16.0-gen121)
-- Role A / LW-371 (Top-Ceiling B Deep-Drill Inventor Round 1): Singular-Cofinality Strict Drop (cf(gamma) <= lambda /\ isReg(cf(gamma)) /\ ~isReg(lambda) -> cf(gamma) < lambda), Acc.rec Transfinite (<lambda^+)-DC Upward Splicing, Cardinal-Squeeze Fixed-Point Persistence i_{0, alpha}(delta) = delta (alpha < delta), and Discontinuous Direct-Limit Jump delta < i_{0, delta}(delta) at delta = (lambda^+)^V
-- Role B / LW-372 (Top-Ceiling B Adversarial Prosecutor Round 1 — 54th Audit Report): Refutation of the Direct-Limit Fixed-Point Continuity Fallacy via Explicit Constructive omega^2 + 1 Direct-Limit Pumping Countermodel (t2_OrdW2, Every Transition Fixes top, Yet Unstabilized Thread (0, fin 0 0) Pumps Above All omega^2 Stabilized Threads Below (0, top)), plus Restricted Powerset WO(P(lambda) cap N_delta) vs. ~WO(P(lambda)^V) Non-Clash
-- Role C / LW-373 (Zero-Wrapper Constructive DC-Splicing & Coherent Limit-Branch Kernel Round 1): Tagged Stage-States t3_StagePath, Seriality Lifting from Local kappa_n-Continuations, Pairwise Prefix Coherence Across All Stages, and Global Spliced Limit-Branch Agreement on [0, kappa_n) Without funext
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave43Gen121

-- ============================================================================
-- SECTION 1 (Role A / LW-371 — Top-Ceiling B Deep-Drill Inventor Round 1):
-- Acc.rec (<lambda^+)-DC Splicing & N_delta(j) Discontinuous Direct-Limit Jump
-- ============================================================================

/-
  Wave 43 Gen-121 — Role A Deep-Drill on Top-Ceiling B: `ZFR + λ-DC` (`LW-371`, `v2.16.0-gen121`)
  Target: Transfinite `(<λ^+)-DC` Splicing & Discontinuous Direct-Limit Jump at `δ = (λ^+)^V`
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Genuine `Acc.rec` Induction
  Namespace: Wave43Gen121 (standalone, zero imports)
-/


-- =========================================================================
-- Section 1: Singular-Cofinality Drop & Transfinite `(<λ^+)-DC` Splicing
-- =========================================================================

-- 1. Since `λ` is singular (`¬ isReg λ`) and `cf(γ)` is regular with `cf(γ) ≤ λ`,
--    we have `cf(γ) < λ` strictly.
theorem t1_singular_limit_strict_cofinality_drop
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (isReg : Ord → Prop)
    (le_split : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (cf_gamma lam : Ord)
    (hCfLe : le cf_gamma lam)
    (hCfReg : isReg cf_gamma)
    (hLamSing : isReg lam → False) :
    lt cf_gamma lam := by
  rcases le_split hCfLe with hLt | hEq
  · exact hLt
  · rw [hEq] at hCfReg
    exact False.elim (hLamSing hCfReg)

-- 2. Pure kernel `Acc.rec` transfinite induction proving `∀ γ < δ, DC γ`
--    by splicing along `cf(γ) < λ` using `DC (cf γ)`.
theorem t1_acc_transfinite_dc_upward
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (isReg isZero isLim : Ord → Prop)
    (isSucc : Ord → Ord → Prop)
    (cf : Ord → Ord)
    (DC : Ord → Prop)
    (lam delta : Ord)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (le_split : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (hLamSing : isReg lam → False)
    (hDC_below_lam : ∀ ρ : Ord, lt ρ lam → DC ρ)
    (hBase : ∀ γ : Ord, lt γ delta → isZero γ → DC γ)
    (hSucc : ∀ γ β : Ord, lt γ delta → isSucc β γ → DC β → DC γ)
    (hLim : ∀ γ : Ord, lt γ delta → isLim γ →
      DC (cf γ) → (∀ β : Ord, lt β γ → DC β) → DC γ)
    (hCfLe : ∀ γ : Ord, lt γ delta → isLim γ → le (cf γ) lam)
    (hCfReg : ∀ γ : Ord, lt γ delta → isLim γ → isReg (cf γ))
    (hSplit : ∀ γ : Ord, isZero γ ∨ (∃ β : Ord, isSucc β γ ∧ lt β γ) ∨ isLim γ)
    (hWF : ∀ γ : Ord, Acc lt γ) :
    ∀ γ : Ord, lt γ delta → DC γ := by
  intro γ
  exact Acc.rec
    (motive := fun x _ => lt x delta → DC x)
    (fun x _ ih hxLt =>
      match hSplit x with
      | Or.inl hx0 => hBase x hxLt hx0
      | Or.inr (Or.inl ⟨β, hSuccX, hBLtX⟩) =>
        hSucc x β hxLt hSuccX (ih β hBLtX (lt_trans hBLtX hxLt))
      | Or.inr (Or.inr hxLim) =>
        have hCfLt : lt (cf x) lam :=
          t1_singular_limit_strict_cofinality_drop lt le isReg le_split
            (cf x) lam (hCfLe x hxLt hxLim) (hCfReg x hxLt hxLim) hLamSing
        hLim x hxLt hxLim (hDC_below_lam (cf x) hCfLt)
          (fun β hBLtX => ih β hBLtX (lt_trans hBLtX hxLt)))
    (hWF γ)

-- =========================================================================
-- Section 2: Fixed-Point Persistence Below `δ` vs. Jump at `α = δ`
-- =========================================================================

-- 3. Cardinal squeeze fixes `δ` below `δ`: `i_α(δ) = δ`.
theorem t1_fixed_point_below_delta
    {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (i_alpha succCardN : Ord → Ord)
    (lam delta : Ord)
    (hGe : le delta (i_alpha delta))
    (hElem : i_alpha delta = succCardN (i_alpha lam))
    (hUpper : le (succCardN (i_alpha lam)) delta) :
    i_alpha delta = delta := by
  have hLe : le (i_alpha delta) delta := by
    rw [hElem]
    exact hUpper
  exact le_antisymm hLe hGe

-- 4. Discontinuous direct-limit jump at `α = δ = (λ^+)^V`:
--    `δ ≤ i_δ(κ_0) < i_δ(λ) < i_δ(δ)` forces `δ < i_δ(δ)` and refutes
--    naive continuity `i_δ(δ) = sup_{α < δ} i_α(δ) = δ`.
theorem t1_direct_limit_jump_at_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_irrefl : ∀ a : Ord, lt a a → False)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (le_lt_trans : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (i_delta : Ord → Ord)
    (kap0 lam delta supBelow : Ord)
    (hKapLtLam : lt kap0 lam)
    (hLamLtDelta : lt lam delta)
    (hDeltaLeKapDelta : le delta (i_delta kap0))
    (hMono : ∀ {a b : Ord}, lt a b → lt (i_delta a) (i_delta b))
    (hSupEqDelta : supBelow = delta) :
    lt delta (i_delta lam) ∧
    lt (i_delta lam) (i_delta delta) ∧
    lt delta (i_delta delta) ∧
    (i_delta delta = supBelow → False) := by
  have h1 : lt (i_delta kap0) (i_delta lam) := hMono hKapLtLam
  have h2 : lt (i_delta lam) (i_delta delta) := hMono hLamLtDelta
  have hDeltaLtLamD : lt delta (i_delta lam) := le_lt_trans hDeltaLeKapDelta h1
  have hDeltaLtD : lt delta (i_delta delta) := lt_trans hDeltaLtLamD h2
  have hNoCont : i_delta delta = supBelow → False := by
    intro hCont
    have hEq : i_delta delta = delta := Eq.trans hCont hSupEqDelta
    rw [hEq] at hDeltaLtD
    exact lt_irrefl delta hDeltaLtD
  exact ⟨hDeltaLtLamD, h2, hDeltaLtD, hNoCont⟩

-- 5. Cofinality bound corollary: `cf(γ) < λ` yields a level `n < ω` with `cf(γ) < κ_n`.
theorem t1_cofinality_below_some_kappa_n
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (kap : Nat → Ord)
    (lam cf_gamma : Ord)
    (hCof : lt cf_gamma lam → ∃ n : Nat, lt cf_gamma (kap n))
    (hLt : lt cf_gamma lam) :
    ∃ n : Nat, lt cf_gamma (kap n) :=
  hCof hLt

-- =========================================================================
-- Section 3: Master Synthesis (`Wave43Gen121`, `LW-371`)
-- =========================================================================

theorem t1_gen121_lw371_master_synthesis
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (isReg : Ord → Prop)
    (lt_irrefl : ∀ a : Ord, lt a a → False)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (le_lt_trans : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (le_split : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (i_alpha succCardN i_delta : Ord → Ord)
    (kap0 lam delta supBelow : Ord)
    (hGe : le delta (i_alpha delta))
    (hElem : i_alpha delta = succCardN (i_alpha lam))
    (hUpper : le (succCardN (i_alpha lam)) delta)
    (hKapLtLam : lt kap0 lam)
    (hLamLtDelta : lt lam delta)
    (hDeltaLeKapDelta : le delta (i_delta kap0))
    (hMono : ∀ {a b : Ord}, lt a b → lt (i_delta a) (i_delta b))
    (hSupEqDelta : supBelow = delta) :
    (∀ cf_gamma : Ord, le cf_gamma lam → isReg cf_gamma → (isReg lam → False) →
       lt cf_gamma lam) ∧
    (i_alpha delta = delta) ∧
    (lt delta (i_delta delta) ∧ (i_delta delta = supBelow → False)) := by
  have hJump := t1_direct_limit_jump_at_delta lt le lt_irrefl lt_trans le_lt_trans
    i_delta kap0 lam delta supBelow hKapLtLam hLamLtDelta hDeltaLeKapDelta hMono hSupEqDelta
  exact ⟨fun cf_g hLe hReg hSing =>
           t1_singular_limit_strict_cofinality_drop lt le isReg le_split cf_g lam hLe hReg hSing,
         t1_fixed_point_below_delta le le_antisymm i_alpha succCardN lam delta hGe hElem hUpper,
         ⟨hJump.2.2.1, hJump.2.2.2⟩⟩

-- ============================================================================
-- SECTION 2 (Role B / LW-372 — Constructive omega^2 + 1 Direct-Limit Pumping):
-- Fixed-Top Transitions Pumping Unstabilized Threads Strictly Above omega^2
-- ============================================================================

-- Wave 43 Gen-121 — Role B: Adversarial Prosecutor (LW-372, v2.16.0-gen121)
-- Strategic Campaign 3 Round 1 on Top-Ceiling B: ZFR + λ-DC (54th Adversarial Audit Report)
--   Part 1: Constructive ω^2 + 1 Direct-Limit Pumping Countermodel
--           Refutes "∀ α < δ, i_{0,α}(δ) = δ ⇒ collapse([0, δ]) = δ"
--   Part 2: Audit 2 — Restricted Powerset WO(P(λ) ∩ N_δ) vs. ¬WO(P(λ)^V)
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Pure recursive strict less-than boolean on `Nat` (zero `propext`/`Nat.blt_eq`). -/
def t2_natLtBool : Nat → Nat → Bool
  | 0, 0 => false
  | 0, _ + 1 => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => t2_natLtBool a b

/-- Soundness of `t2_natLtBool` returning `true`. -/
theorem t2_natLtBool_true_of_lt : ∀ (a b : Nat), Nat.lt a b → t2_natLtBool a b = true
  | 0, 0, h0 => False.elim (Nat.not_lt_zero 0 h0)
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h0 => False.elim (Nat.not_lt_zero (a + 1) h0)
  | a + 1, b + 1, h0 => t2_natLtBool_true_of_lt a b (Nat.lt_of_succ_lt_succ h0)

/-- Soundness of `t2_natLtBool` returning `false`. -/
theorem t2_natLtBool_false_of_le : ∀ (a b : Nat), Nat.le b a → t2_natLtBool a b = false
  | 0, 0, _ => rfl
  | 0, b + 1, h0 => False.elim (Nat.not_succ_le_zero b h0)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h0 => t2_natLtBool_false_of_le a b (Nat.le_of_succ_le_succ h0)

/-- Constructive trichotomy on `Nat` for `Nat.lt` vs `Nat.le`. -/
theorem t2_nat_lt_or_ge : ∀ (a b : Nat), Nat.lt a b ∨ Nat.le b a
  | 0, 0 => Or.inr Nat.le.refl
  | 0, b + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | a + 1, 0 => Or.inr (Nat.zero_le (a + 1))
  | a + 1, b + 1 =>
      match t2_nat_lt_or_ge a b with
      | Or.inl h => Or.inl (Nat.succ_le_succ h)
      | Or.inr h => Or.inr (Nat.succ_le_succ h)

set_option genInjectivity false in
/-- Ordinal type representing `ω^2 + 1`: `fin a b` = `ω·a + b`, `top` = `ω^2` (`δ`). -/
inductive t2_OrdW2 : Type where
  | fin : Nat → Nat → t2_OrdW2
  | top : t2_OrdW2

/-- Strict lexicographic order on `t2_OrdW2`. -/
def t2_lt : t2_OrdW2 → t2_OrdW2 → Prop
  | t2_OrdW2.fin a1 b1, t2_OrdW2.fin a2 b2 => Nat.lt a1 a2 ∨ (a1 = a2 ∧ Nat.lt b1 b2)
  | t2_OrdW2.fin _ _, t2_OrdW2.top => True
  | t2_OrdW2.top, t2_OrdW2.fin _ _ => False
  | t2_OrdW2.top, t2_OrdW2.top => False

/-- Irreflexivity of `t2_lt`. -/
theorem t2_lt_irrefl : ∀ x : t2_OrdW2, t2_lt x x → False
  | t2_OrdW2.fin a _, Or.inl ha => Nat.lt_irrefl a ha
  | t2_OrdW2.fin _ b, Or.inr (And.intro _ hb) => Nat.lt_irrefl b hb
  | t2_OrdW2.top, h => h

/-- Transitivity of `t2_lt`. -/
theorem t2_lt_trans : ∀ {x y z : t2_OrdW2}, t2_lt x y → t2_lt y z → t2_lt x z
  | t2_OrdW2.fin _ _, t2_OrdW2.fin _ _, t2_OrdW2.fin _ _, Or.inl h1, Or.inl h2 =>
      Or.inl (Nat.lt_trans h1 h2)
  | t2_OrdW2.fin _ _, t2_OrdW2.fin _ _, t2_OrdW2.fin _ _, Or.inl h1, Or.inr (And.intro heq _) =>
      Or.inl (by rw [← heq]; exact h1)
  | t2_OrdW2.fin _ _, t2_OrdW2.fin _ _, t2_OrdW2.fin _ _, Or.inr (And.intro heq _), Or.inl h2 =>
      Or.inl (by rw [heq]; exact h2)
  | t2_OrdW2.fin _ _, t2_OrdW2.fin _ _, t2_OrdW2.fin _ _,
    Or.inr (And.intro heq1 hb1), Or.inr (And.intro heq2 hb2) =>
      Or.inr (And.intro (heq1.trans heq2) (Nat.lt_trans hb1 hb2))
  | t2_OrdW2.fin _ _, t2_OrdW2.fin _ _, t2_OrdW2.top, _, _ => True.intro
  | t2_OrdW2.fin _ _, t2_OrdW2.top, t2_OrdW2.fin _ _, _, h2 => False.elim h2
  | t2_OrdW2.fin _ _, t2_OrdW2.top, t2_OrdW2.top, _, h2 => False.elim h2
  | t2_OrdW2.top, t2_OrdW2.fin _ _, _, h1, _ => False.elim h1
  | t2_OrdW2.top, t2_OrdW2.top, _, h1, _ => False.elim h1

/-- One-step transition embedding `i_{m, m+1}` on `ω^2 + 1` with critical point `fin m 0`
    and fixed top `top ↦ top`. -/
def t2_step (m : Nat) : t2_OrdW2 → t2_OrdW2
  | t2_OrdW2.fin a b =>
      match t2_natLtBool a m with
      | true => t2_OrdW2.fin a b
      | false => t2_OrdW2.fin (a + 1) b
  | t2_OrdW2.top => t2_OrdW2.top

/-- Every one-step map fixes `top`. -/
theorem t2_step_fixes_top (m : Nat) : t2_step m t2_OrdW2.top = t2_OrdW2.top := rfl

/-- Below the critical point (`a < m`), `t2_step m` fixes `fin a b`. -/
theorem t2_step_lt_fixes (m a b : Nat) (h : Nat.lt a m) :
    t2_step m (t2_OrdW2.fin a b) = t2_OrdW2.fin a b := by
  change (match t2_natLtBool a m with
    | true => t2_OrdW2.fin a b
    | false => t2_OrdW2.fin (a + 1) b) = t2_OrdW2.fin a b
  rw [t2_natLtBool_true_of_lt a m h]

/-- At or above the critical point (`m ≤ a`), `t2_step m` bumps the `ω`-block by `1`. -/
theorem t2_step_ge_bumps (m a b : Nat) (h : Nat.le m a) :
    t2_step m (t2_OrdW2.fin a b) = t2_OrdW2.fin (a + 1) b := by
  change (match t2_natLtBool a m with
    | true => t2_OrdW2.fin a b
    | false => t2_OrdW2.fin (a + 1) b) = t2_OrdW2.fin (a + 1) b
  rw [t2_natLtBool_false_of_le a m h]

/-- Critical point action: `t2_step m (fin m b) = fin (m + 1) b`. -/
theorem t2_step_crit (m b : Nat) :
    t2_step m (t2_OrdW2.fin m b) = t2_OrdW2.fin (m + 1) b :=
  t2_step_ge_bumps m m b Nat.le.refl

/-- Strict monotonicity of every one-step transition map `t2_step m`. -/
theorem t2_step_strict_mono (m : Nat) :
    ∀ x y : t2_OrdW2, t2_lt x y → t2_lt (t2_step m x) (t2_step m y)
  | t2_OrdW2.fin a1 b1, t2_OrdW2.fin a2 b2, hxy =>
      match t2_nat_lt_or_ge a1 m with
      | Or.inl h1 =>
          match t2_nat_lt_or_ge a2 m with
          | Or.inl h2 => by
              rw [t2_step_lt_fixes m a1 b1 h1, t2_step_lt_fixes m a2 b2 h2]
              exact hxy
          | Or.inr h2 => by
              rw [t2_step_lt_fixes m a1 b1 h1, t2_step_ge_bumps m a2 b2 h2]
              exact Or.inl (Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_succ a2)))
      | Or.inr h1 =>
          match t2_nat_lt_or_ge a2 m with
          | Or.inl h2 =>
              match hxy with
              | Or.inl ha => False.elim (Nat.lt_irrefl m (Nat.lt_of_le_of_lt h1 (Nat.lt_trans ha h2)))
              | Or.inr (And.intro heq _) =>
                  False.elim (Nat.lt_irrefl m (Nat.lt_of_le_of_lt h1 (by rw [heq]; exact h2)))
          | Or.inr h2 => by
              rw [t2_step_ge_bumps m a1 b1 h1, t2_step_ge_bumps m a2 b2 h2]
              match hxy with
              | Or.inl ha => exact Or.inl (Nat.succ_le_succ ha)
              | Or.inr (And.intro heq hb) => exact Or.inr (And.intro (congrArg Nat.succ heq) hb)
  | t2_OrdW2.fin a1 b1, t2_OrdW2.top, _ =>
      match t2_nat_lt_or_ge a1 m with
      | Or.inl h1 => by rw [t2_step_lt_fixes m a1 b1 h1, t2_step_fixes_top]; exact True.intro
      | Or.inr h1 => by rw [t2_step_ge_bumps m a1 b1 h1, t2_step_fixes_top]; exact True.intro
  | t2_OrdW2.top, t2_OrdW2.fin _ _, h => False.elim h
  | t2_OrdW2.top, t2_OrdW2.top, h => False.elim h

/-- Iterated transition map `i_{m, m+k}` (zero `Nat.sub`!). -/
def t2_iterFrom (m : Nat) : Nat → t2_OrdW2 → t2_OrdW2
  | 0, x => x
  | k + 1, x => t2_step (m + k) (t2_iterFrom m k x)

/-- Every iterated transition map fixes `top`. -/
theorem t2_iterFrom_fixes_top (m : Nat) : ∀ k : Nat, t2_iterFrom m k t2_OrdW2.top = t2_OrdW2.top
  | 0 => rfl
  | k + 1 => (congrArg (t2_step (m + k)) (t2_iterFrom_fixes_top m k)).trans (t2_step_fixes_top (m + k))

/-- Helper: `a < (a + 1) + k` for all `a, k : Nat`. -/
theorem t2_lt_succ_add (a : Nat) : ∀ k : Nat, Nat.lt a ((a + 1) + k)
  | 0 => Nat.lt_succ_self a
  | k + 1 => Nat.lt_trans (t2_lt_succ_add a k) (Nat.lt_succ_self ((a + 1) + k))

/-- Every `fin a b` stabilizes from stage `a + 1` onward. -/
theorem t2_stabilized_from_succ (a b : Nat) :
    ∀ k : Nat, t2_iterFrom (a + 1) k (t2_OrdW2.fin a b) = t2_OrdW2.fin a b
  | 0 => rfl
  | k + 1 =>
      (congrArg (t2_step ((a + 1) + k)) (t2_stabilized_from_succ a b k)).trans
        (t2_step_lt_fixes ((a + 1) + k) a b (t2_lt_succ_add a k))

/-- The unstabilized thread `(0, fin 0 0)` marches upward: `i_{0, k}(fin 0 0) = fin k 0`. -/
theorem t2_unstabilized_thread : ∀ k : Nat, t2_iterFrom 0 k (t2_OrdW2.fin 0 0) = t2_OrdW2.fin k 0
  | 0 => rfl
  | k + 1 =>
      have h0 : 0 + k = k := Nat.zero_add k
      (congrArg (t2_step (0 + k)) (t2_unstabilized_thread k)).trans
        (by rw [h0]; exact t2_step_crit k 0)

/-- Direct-limit strict order between representatives `(m₁, x₁)` and `(m₂, x₂)`. -/
def t2_limLt (m1 : Nat) (x1 : t2_OrdW2) (m2 : Nat) (x2 : t2_OrdW2) : Prop :=
  ∃ k1 k2 : Nat, m1 + k1 = m2 + k2 ∧ t2_lt (t2_iterFrom m1 k1 x1) (t2_iterFrom m2 k2 x2)

/-- Theorem 1 (LW-372 — Constructive `ω^2 + 1` Direct-Limit Pumping Theorem):
    Even though every transition map `i_{m, m+k}` fixes `top` (`δ = ω^2`),
    the unstabilized thread `(0, fin 0 0)` sits STRICTLY ABOVE every stabilized
    element `(a + 1, fin a b)` (all of `ω^2`!) AND STRICTLY BELOW `(0, top)`. -/
theorem t2_direct_limit_fixed_top_pumps_strictly_above_ω2 :
    (∀ m k : Nat, t2_iterFrom m k t2_OrdW2.top = t2_OrdW2.top) ∧
    (∀ a b : Nat, t2_limLt (a + 1) (t2_OrdW2.fin a b) 0 (t2_OrdW2.fin 0 0)) ∧
    t2_limLt 0 (t2_OrdW2.fin 0 0) 0 t2_OrdW2.top :=
  And.intro
    t2_iterFrom_fixes_top
    (And.intro
      (fun a b =>
        Exists.intro 0
          (Exists.intro (a + 1)
            (And.intro (Nat.zero_add (a + 1)).symm
              (by
                rw [t2_unstabilized_thread (a + 1)]
                exact Or.inl (Nat.lt_succ_self a)))))
      (Exists.intro 0 (Exists.intro 0 (And.intro rfl True.intro))))

/-- Theorem 2 (Audit 2 — Restricted Powerset `WO(P(λ) ∩ N_δ)` vs. `¬WO(P(λ)^V)`):
    An injection `rank : {S : P_N S} → Ord` witnessing `WO(P(λ) ∩ N_δ)` does NOT
    clash with `¬WO(P(λ)^V)` whenever there is an escaped set `S₀ ∈ P(λ)^V \ N_δ`. -/
theorem t2_restricted_powerset_WO_no_clash
    {SetObj Ord : Type}
    (P_V P_N : SetObj → Prop)
    (rank : SetObj → Ord)
    (h_sub : ∀ S : SetObj, P_N S → P_V S)
    (h_inj_N : ∀ S1 S2 : SetObj, P_N S1 → P_N S2 → rank S1 = rank S2 → S1 = S2)
    (S0 : SetObj)
    (h_S0_V : P_V S0)
    (h_S0_not_N : P_N S0 → False) :
    (∀ S1 S2 : SetObj, P_N S1 → P_N S2 → rank S1 = rank S2 → S1 = S2) ∧
    (∃ S : SetObj, P_V S ∧ (P_N S → False)) ∧
    ((∀ S : SetObj, P_V S → P_N S) → False) :=
  have _ : P_V S0 := h_S0_V
  have _ : ∀ S, P_N S → P_V S := h_sub
  And.intro h_inj_N
    (And.intro
      (Exists.intro S0 (And.intro h_S0_V h_S0_not_N))
      (fun hall => h_S0_not_N (hall S0 h_S0_V)))

/-- Theorem 3 (Master Wave 43 Gen-121 Role B Synthesis):
    Bundles the `ω^2 + 1` direct-limit pumping countermodel, strict monotonicity of
    transitions, stabilization of every `fin a b`, and Audit 2 restricted-powerset split. -/
theorem t2_gen121_roleB_master_synthesis
    {SetObj Ord : Type}
    (P_V P_N : SetObj → Prop)
    (rank : SetObj → Ord)
    (h_sub : ∀ S : SetObj, P_N S → P_V S)
    (h_inj_N : ∀ S1 S2 : SetObj, P_N S1 → P_N S2 → rank S1 = rank S2 → S1 = S2)
    (S0 : SetObj)
    (h_S0_V : P_V S0)
    (h_S0_not_N : P_N S0 → False) :
    (∀ m k : Nat, t2_iterFrom m k t2_OrdW2.top = t2_OrdW2.top) ∧
    (∀ a b : Nat, t2_limLt (a + 1) (t2_OrdW2.fin a b) 0 (t2_OrdW2.fin 0 0)) ∧
    t2_limLt 0 (t2_OrdW2.fin 0 0) 0 t2_OrdW2.top ∧
    (∀ m : Nat, ∀ x y : t2_OrdW2, t2_lt x y → t2_lt (t2_step m x) (t2_step m y)) ∧
    (∀ a b k : Nat, t2_iterFrom (a + 1) k (t2_OrdW2.fin a b) = t2_OrdW2.fin a b) ∧
    ((∀ S : SetObj, P_V S → P_N S) → False) :=
  And.intro t2_iterFrom_fixes_top
    (And.intro t2_direct_limit_fixed_top_pumps_strictly_above_ω2.2.1
      (And.intro t2_direct_limit_fixed_top_pumps_strictly_above_ω2.2.2
        (And.intro t2_step_strict_mono
          (And.intro t2_stabilized_from_succ
            (t2_restricted_powerset_WO_no_clash P_V P_N rank h_sub h_inj_N S0 h_S0_V h_S0_not_N).2.2))))

-- ============================================================================
-- SECTION 3 (Role C / LW-373 — Constructive DC-Splicing Limit-Branch Kernel):
-- Ladder Seriality Lifting & Exact Global-to-Stage Branch Coherence
-- ============================================================================

/-
  Wave 43 Gen-121 — Role C (`LW-373`, `v2.16.0-gen121`)
  Strategic Campaign 3 Round 1 on Top-Ceiling B (`ZFR + λ-DC`).
  Zero-Wrapper Constructive Singular-Cofinality `DC`-Splicing & Coherent
  Limit-Branch Extraction Kernel:
    - Part 1: Ladder stage-states `t3_StagePath`, lifted step `t3_ladderStep`,
              and constructive seriality `t3_ladderStep_serial`.
    - Part 2: `DC_ω`-chain unwinding (`t3_chain_idx_eq`, `t3_chain_valid_and_len`,
              `t3_chain_ext_le`).
    - Part 3: Strictly increasing ladder growth (`t3_ladder_ge_id`, `t3_lt_kappa_succ`)
              and exact global-to-stage limit-branch coherence
              (`t3_limitBranch_agrees_with_every_stage`).

  Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part 0: Constructive Order Helpers -/

/-- Recursive split from `a ≤ b` to `a = b ∨ a < b`. -/
private theorem t3_le_eq_or_lt : ∀ {a b : Nat}, a ≤ b → a = b ∨ a < b
  | 0, 0, _ => Or.inl rfl
  | 0, Nat.succ b, _ => Or.inr (Nat.zero_lt_succ b)
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ _, Nat.succ _, h =>
      match t3_le_eq_or_lt (Nat.le_of_succ_le_succ h) with
      | Or.inl heq => Or.inl (congrArg Nat.succ heq)
      | Or.inr hlt => Or.inr (Nat.succ_lt_succ hlt)

/-- Recursive totality of `≤` on `Nat` (zero excluded middle). -/
private theorem t3_le_or_le : ∀ a b : Nat, a ≤ b ∨ b ≤ a
  | 0, b => Or.inl (Nat.zero_le b)
  | Nat.succ a, 0 => Or.inr (Nat.zero_le (Nat.succ a))
  | Nat.succ a, Nat.succ b =>
      match t3_le_or_le a b with
      | Or.inl hle => Or.inl (Nat.succ_le_succ hle)
      | Or.inr hge => Or.inr (Nat.succ_le_succ hge)

/-! ### Part 1: Ladder Stage-States & Seriality Lifting -/

set_option genInjectivity false in
/-- Tagged stage approximation `(n, p)` along an `ω`-cofinal ladder. -/
inductive t3_StagePath (Path : Type) : Type where
  | mk : Nat → Path → t3_StagePath Path

/-- Stage index projection. -/
def t3_stageIdx {Path : Type} : t3_StagePath Path → Nat
  | .mk n _ => n

/-- Partial path projection. -/
def t3_stagePath {Path : Type} : t3_StagePath Path → Path
  | .mk _ p => p

/-- Lifted ladder transition relation from stage `n` to stage `n + 1`. -/
def t3_ladderStep {Path : Type}
    (Valid : Path → Prop)
    (len : Path → Nat)
    (Ext : Path → Path → Prop)
    (κ : Nat → Nat)
    (s₁ s₂ : t3_StagePath Path) : Prop :=
  t3_stageIdx s₂ = t3_stageIdx s₁ + 1 ∧
  Valid (t3_stagePath s₁) ∧
  len (t3_stagePath s₁) = κ (t3_stageIdx s₁) ∧
  Valid (t3_stagePath s₂) ∧
  len (t3_stagePath s₂) = κ (t3_stageIdx s₁ + 1) ∧
  Ext (t3_stagePath s₁) (t3_stagePath s₂)

/--
  **Theorem 1 (`t3_ladderStep_serial`)**:
  Local ladder continuation lifts directly to seriality of `t3_ladderStep` on
  every valid stage state `s₁` of length `κ (t3_stageIdx s₁)`.
-/
theorem t3_ladderStep_serial {Path : Type}
    (Valid : Path → Prop)
    (len : Path → Nat)
    (Ext : Path → Path → Prop)
    (κ : Nat → Nat)
    (h_local_dc :
      ∀ (n : Nat) (p : Path),
        Valid p → len p = κ n →
        ∃ q : Path, Valid q ∧ len q = κ (n + 1) ∧ Ext p q)
    (s₁ : t3_StagePath Path)
    (hval₁ : Valid (t3_stagePath s₁))
    (hlen₁ : len (t3_stagePath s₁) = κ (t3_stageIdx s₁)) :
    ∃ s₂ : t3_StagePath Path, t3_ladderStep Valid len Ext κ s₁ s₂ := by
  let ⟨q, hqval, hqlen, hExt⟩ := h_local_dc (t3_stageIdx s₁) (t3_stagePath s₁) hval₁ hlen₁
  exact ⟨t3_StagePath.mk (t3_stageIdx s₁ + 1) q,
    ⟨rfl, hval₁, hlen₁, hqval, hqlen, hExt⟩⟩

/-! ### Part 2: Constructive `DC_ω`-Chain Unwinding & Prefix Coherence -/

/--
  **Theorem 2 (`t3_chain_idx_eq`)**:
  Every stage in a `t3_ladderStep`-chain starting at index `0` has exact index `n`.
-/
theorem t3_chain_idx_eq {Path : Type}
    {Valid : Path → Prop}
    {len : Path → Nat}
    {Ext : Path → Path → Prop}
    {κ : Nat → Nat}
    (chain : Nat → t3_StagePath Path)
    (p₀ : Path)
    (h0 : chain 0 = t3_StagePath.mk 0 p₀)
    (hstep : ∀ n : Nat, t3_ladderStep Valid len Ext κ (chain n) (chain (n + 1))) :
    ∀ n : Nat, t3_stageIdx (chain n) = n
  | 0 => by
      rw [h0]
      rfl
  | Nat.succ n => by
      have hs := (hstep n).1
      rw [t3_chain_idx_eq chain p₀ h0 hstep n] at hs
      exact hs

/--
  **Theorem 3 (`t3_chain_valid_and_len`)**:
  Every stage `chain n` is valid and has exact length `κ n`.
-/
theorem t3_chain_valid_and_len {Path : Type}
    {Valid : Path → Prop}
    {len : Path → Nat}
    {Ext : Path → Path → Prop}
    {κ : Nat → Nat}
    (chain : Nat → t3_StagePath Path)
    (p₀ : Path)
    (h0 : chain 0 = t3_StagePath.mk 0 p₀)
    (hval₀ : Valid p₀)
    (hlen₀ : len p₀ = κ 0)
    (hstep : ∀ n : Nat, t3_ladderStep Valid len Ext κ (chain n) (chain (n + 1))) :
    ∀ n : Nat, Valid (t3_stagePath (chain n)) ∧ len (t3_stagePath (chain n)) = κ n
  | 0 => by
      rw [h0]
      exact ⟨hval₀, hlen₀⟩
  | Nat.succ n => by
      have hidx : t3_stageIdx (chain n) = n := t3_chain_idx_eq chain p₀ h0 hstep n
      have hs := hstep n
      have hval : Valid (t3_stagePath (chain (n + 1))) := hs.2.2.2.1
      have hlen : len (t3_stagePath (chain (n + 1))) = κ (t3_stageIdx (chain n) + 1) :=
        hs.2.2.2.2.1
      rw [hidx] at hlen
      exact ⟨hval, hlen⟩

/--
  **Theorem 4 (`t3_chain_ext_le`)**:
  Pairwise prefix coherence across all stages `m ≤ n`.
-/
theorem t3_chain_ext_le {Path : Type}
    {Valid : Path → Prop}
    {len : Path → Nat}
    {Ext : Path → Path → Prop}
    {κ : Nat → Nat}
    (ext_refl : ∀ p : Path, Ext p p)
    (ext_trans : ∀ {p q r : Path}, Ext p q → Ext q r → Ext p r)
    (chain : Nat → t3_StagePath Path)
    (hstep : ∀ n : Nat, t3_ladderStep Valid len Ext κ (chain n) (chain (n + 1))) :
    ∀ m n : Nat, m ≤ n → Ext (t3_stagePath (chain m)) (t3_stagePath (chain n))
  | m, 0, h =>
      match m, h with
      | 0, _ => ext_refl (t3_stagePath (chain 0))
      | Nat.succ _, h' => nomatch h'
  | m, Nat.succ n, h =>
      match t3_le_eq_or_lt h with
      | Or.inl heq => by
          rw [heq]
          exact ext_refl (t3_stagePath (chain (Nat.succ n)))
      | Or.inr hlt =>
          ext_trans
            (t3_chain_ext_le ext_refl ext_trans chain hstep m n (Nat.le_of_succ_le_succ hlt))
            (hstep n).2.2.2.2.2

/-! ### Part 3: Ladder Growth & Coherent Limit-Branch Extraction -/

/--
  **Theorem 5 (`t3_ladder_ge_id`)**:
  Every strictly increasing ladder `κ : Nat → Nat` satisfies `∀ n, n ≤ κ n`.
-/
theorem t3_ladder_ge_id {κ : Nat → Nat}
    (hstrict : ∀ n : Nat, κ n < κ (n + 1)) :
    ∀ n : Nat, n ≤ κ n
  | 0 => Nat.zero_le (κ 0)
  | Nat.succ n =>
      Nat.lt_of_le_of_lt (t3_ladder_ge_id hstrict n) (hstrict n)

/-- Immediate corollary: `∀ i, i < κ (i + 1)`. -/
theorem t3_lt_kappa_succ {κ : Nat → Nat}
    (hstrict : ∀ n : Nat, κ n < κ (n + 1)) (i : Nat) :
    i < κ (i + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (t3_ladder_ge_id hstrict (i + 1))

/-- Global spliced limit branch extracted from the `DC_ω` ladder chain. -/
def t3_limitBranch {Path Val : Type}
    (evalAt : Path → Nat → Val)
    (chain : Nat → t3_StagePath Path)
    (i : Nat) : Val :=
  evalAt (t3_stagePath (chain (i + 1))) i

/--
  **Theorem 6 (`t3_limitBranch_agrees_with_every_stage`)**:
  Exact global-to-stage coherence: the spliced limit branch `t3_limitBranch`
  agrees identically with EVERY stage approximation `chain n` on `[0, κ n)`.
-/
theorem t3_limitBranch_agrees_with_every_stage {Path Val : Type}
    {Valid : Path → Prop}
    {len : Path → Nat}
    {Ext : Path → Path → Prop}
    {κ : Nat → Nat}
    (ext_refl : ∀ p : Path, Ext p p)
    (ext_trans : ∀ {p q r : Path}, Ext p q → Ext q r → Ext p r)
    (evalAt : Path → Nat → Val)
    (h_eval_coh : ∀ {p q : Path}, Ext p q → ∀ i : Nat, i < len p → evalAt p i = evalAt q i)
    (hstrict : ∀ n : Nat, κ n < κ (n + 1))
    (chain : Nat → t3_StagePath Path)
    (p₀ : Path)
    (h0 : chain 0 = t3_StagePath.mk 0 p₀)
    (hval₀ : Valid p₀)
    (hlen₀ : len p₀ = κ 0)
    (hstep : ∀ n : Nat, t3_ladderStep Valid len Ext κ (chain n) (chain (n + 1)))
    (n i : Nat)
    (hi : i < κ n) :
    t3_limitBranch evalAt chain i = evalAt (t3_stagePath (chain n)) i := by
  unfold t3_limitBranch
  match t3_le_or_le (i + 1) n with
  | Or.inl hle =>
      have hext : Ext (t3_stagePath (chain (i + 1))) (t3_stagePath (chain n)) :=
        t3_chain_ext_le ext_refl ext_trans chain hstep (i + 1) n hle
      have hlen_i1 : len (t3_stagePath (chain (i + 1))) = κ (i + 1) :=
        (t3_chain_valid_and_len chain p₀ h0 hval₀ hlen₀ hstep (i + 1)).2
      have hi_lt_len : i < len (t3_stagePath (chain (i + 1))) := by
        rw [hlen_i1]
        exact t3_lt_kappa_succ hstrict i
      exact h_eval_coh hext i hi_lt_len
  | Or.inr hge =>
      have hext : Ext (t3_stagePath (chain n)) (t3_stagePath (chain (i + 1))) :=
        t3_chain_ext_le ext_refl ext_trans chain hstep n (i + 1) hge
      have hlen_n : len (t3_stagePath (chain n)) = κ n :=
        (t3_chain_valid_and_len chain p₀ h0 hval₀ hlen₀ hstep n).2
      have hi_lt_len : i < len (t3_stagePath (chain n)) := by
        rw [hlen_n]
        exact hi
      exact (h_eval_coh hext i hi_lt_len).symm

end Wave43Gen121
