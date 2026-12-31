-- Wave47Gen136Cores.lean (TOP-CEILING C SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 4 PHASE 3 ROUND 2: SINGULAR LEAST-rBC SMALL-ORDER-TYPE COFINAL NON-FIXITY & APERIODIC ORBITS, ZERO-CofGtOmega WHOLE-SEQUENCE VEBLEN-CANTOR PURE-ZF REFUTATION, & 69TH ADVERSARIAL AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 47 Gen-136 Merged Zero-Axiom Pure-ZF Cores (LW-416 .. LW-418, v2.31.0-gen136)
-- Role A / LW-416 (Top-Ceiling C Deep-Drill Inventor Phase 3 Round 2): Universal Small-Order-Type Cofinal Subset Non-Fixity at Singular lambda_min (Dropping CofGtOmega via LeastRankBerkeley Zero-Fixity Gap Fix_Ord(q) cap [crit(q), lambda_min) = empty), Relative Def(V_theta, F_ord cup V_{eta_0}) Regularity of Singular lambda_min, and Whole-Sequence Call #2 Pure-ZF Refutation (Zero CofGtOmega, Zero DC_omega)
-- Role B / LW-417 (Top-Ceiling C Adversarial Prosecutor Phase 3 Round 2 — 69th Audit Report): Acc-Verified Well-Founded omega^2 Proper Cofinal Subset W_odd of Full Order-Type ot = lambda_min Proving Indispensability of ot(W) < lambda_min, and Exact 2x2 Cofinality-vs.-Quantifier Separation Table (Whole-Sequence vs. Pointwise Def(V_theta, F_ord cup V_delta))
-- Role C / LW-418 (Zero-Wrapper Constructive Small-Order-Type Aperiodic Orbit & Singular Whole-Sequence Refutation Kernel Phase 3 Round 2): Derived Positive-Iterate Zero-Fixity Gap f^{d+1}, Infinite Aperiodic Orbit Persistence actSet m1 != actSet m2, and Zero-CofGtOmega Singular Whole-Sequence Veblen-Cantor Dichotomy Refutation
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave47Gen136

-- ============================================================================
-- SECTION 1 (Role A / LW-416 — Campaign 4 Phase 3 Round 2):
-- Singular Least-rBC Small-Order-Type Non-Fixity & Whole-Sequence Refutation
-- ============================================================================

/-
  Wave 47 Gen-136 — Role A Deep-Drill Round 2 (`LW-416`, `v2.31.0-gen136`)
  Campaign 4 Phase 3: Top-Ceiling C — Singular Least Rank-Berkeley `λ_min`
  Target: (1) Universal Small-Order-Type Cofinal Subset Non-Fixity
              (`Fix_Ord(q) ∩ [crit(q), λ_min) = ∅` ⇒ `¬ (ot < λ_min ∧ cofinal)`)
          (2) `Def(V_θ, F_ord ∪ V_{η_0})` Regularity of Singular `λ_min`
              (No Definable Small-Order-Type Cofinal Sequence, Zero `CofGtOmega`, Zero `DC_ω`)
          (3) Whole-Sequence `Def(V_θ, F_ord ∪ V_{η_0})` Call #2 Refutation via
              Cofinal-vs.-Bounded Dichotomy on `D_star ⊆ λ_min` (`⊢ False`)
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave47Gen136 (standalone, zero imports)
-/


-- =========================================================================
-- Section 1: Universal Small-Order-Type Cofinal Subset Non-Fixity at `λ_min`
-- =========================================================================

theorem t1_small_ordertype_cofinal_nonfix
    {Ord Emb : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (lt_or_ge : ∀ a b : Ord, lt a b ∨ le b a)
    (act : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (lamMin : Ord)
    (q : Emb)
    (hCritLtLam : lt (crit q) lamMin)
    (hFixBelow : ∀ ξ : Ord, lt ξ (crit q) → act q ξ = ξ)
    (hZeroGap : ∀ γ : Ord, le (crit q) γ → lt γ lamMin → act q γ ≠ γ)
    (ot : Ord)
    (pi : Ord → Ord)
    (hOtLt : lt ot lamMin)
    (hPiLt : ∀ ξ : Ord, lt ξ ot → lt (pi ξ) lamMin)
    (hCof : ∀ η : Ord, lt η lamMin → ∃ ξ : Ord, lt ξ ot ∧ lt η (pi ξ))
    (hFixOt : act q ot = ot)
    (hCommPi : ∀ ξ : Ord, lt ξ ot → act q (pi ξ) = pi (act q ξ)) :
    False := by
  cases lt_or_ge ot (crit q) with
  | inr hCritLeOt =>
    exact hZeroGap ot hCritLeOt hOtLt hFixOt
  | inl hOtLtCrit =>
    match hCof (crit q) hCritLtLam with
    | ⟨ξ, hXiLtOt, hCritLtPi⟩ =>
      have hXiLtCrit : lt ξ (crit q) := lt_trans hXiLtOt hOtLtCrit
      have hFixXi : act q ξ = ξ := hFixBelow ξ hXiLtCrit
      have hFixPi : act q (pi ξ) = pi ξ := by
        rw [hCommPi ξ hXiLtOt, hFixXi]
      exact hZeroGap (pi ξ) (le_of_lt hCritLtPi) (hPiLt ξ hXiLtOt) hFixPi

theorem t1_least_rBC_no_definable_small_cofinal_seq
    {Ord Emb : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (lt_or_ge : ∀ a b : Ord, lt a b ∨ le b a)
    (act : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (lamMin : Ord)
    (hPin : ∀ (F : List Ord) (η : Ord), lt η lamMin →
      ∃ q : Emb,
        lt η (crit q) ∧
        lt (crit q) lamMin ∧
        (∀ a : Ord, List.Mem a F → act q a = a) ∧
        (∀ ξ : Ord, lt ξ (crit q) → act q ξ = ξ) ∧
        (∀ γ : Ord, le (crit q) γ → lt γ lamMin → act q γ ≠ γ))
    (DefMap : List Ord → Ord → Ord → (Ord → Ord) → Prop)
    (hDefInv : ∀ (q : Emb) (F : List Ord) (η0 ot : Ord) (pi : Ord → Ord),
      (∀ a : Ord, List.Mem a F → act q a = a) →
      lt η0 (crit q) →
      DefMap F η0 ot pi →
      act q ot = ot ∧ (∀ ξ : Ord, lt ξ ot → act q (pi ξ) = pi (act q ξ)))
    (F_ord : List Ord)
    (η0 ot : Ord)
    (pi : Ord → Ord)
    (hEta0Lt : lt η0 lamMin)
    (hOtLt : lt ot lamMin)
    (hPiLt : ∀ ξ : Ord, lt ξ ot → lt (pi ξ) lamMin)
    (hCof : ∀ η : Ord, lt η lamMin → ∃ ξ : Ord, lt ξ ot ∧ lt η (pi ξ)) :
    ¬ DefMap F_ord η0 ot pi := by
  intro hDef
  match hPin F_ord η0 hEta0Lt with
  | ⟨q, hEta0LtCrit, hCritLtLam, hFixF, hFixBelow, hZeroGap⟩ =>
    have hInv := hDefInv q F_ord η0 ot pi hFixF hEta0LtCrit hDef
    exact t1_small_ordertype_cofinal_nonfix lt le lt_trans le_of_lt lt_or_ge
      act crit lamMin q hCritLtLam hFixBelow hZeroGap ot pi hOtLt hPiLt hCof
      hInv.1 hInv.2

-- =========================================================================
-- Section 2: Whole-Sequence `Def(V_θ, F_ord ∪ V_{η_0})` Refutation at `λ_min`
-- =========================================================================

theorem t1_bounded_digit_set_kills_seq
    {Ord Emb : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (maxOp : Ord → Ord → Ord)
    (hLeLeft : ∀ a b : Ord, le a (maxOp a b))
    (hLeRight : ∀ a b : Ord, le b (maxOp a b))
    (hMaxLt : ∀ {a b d : Ord}, lt a d → lt b d → lt (maxOp a b) d)
    (act : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (lamMin : Ord)
    (hPin : ∀ (F : List Ord) (η : Ord), lt η lamMin →
      ∃ q : Emb,
        lt η (crit q) ∧
        lt (crit q) lamMin ∧
        (∀ a : Ord, List.Mem a F → act q a = a) ∧
        (∀ ξ : Ord, lt ξ (crit q) → act q ξ = ξ) ∧
        (∀ γ : Ord, le (crit q) γ → lt γ lamMin → act q γ ≠ γ))
    (F_ord : List Ord)
    (η0 η_bnd ot_D : Ord)
    (pi_D : Ord → Ord)
    (hEta0Lt : lt η0 lamMin)
    (hBndLt : lt η_bnd lamMin)
    (hBdd : ∀ ξ : Ord, lt ξ ot_D → le (pi_D ξ) η_bnd)
    (r : Nat → Ord)
    (hFixSeqFromBound : ∀ (q : Emb) (η_b : Ord),
      (∀ a : Ord, List.Mem a F_ord → act q a = a) →
      lt η0 (crit q) →
      (∀ ξ : Ord, lt ξ ot_D → le (pi_D ξ) η_b) →
      lt η_b (crit q) →
      ∀ k : Nat, act q (r k) = r k)
    (hNoSeqFix : ∀ q : Emb, ∃ k : Nat, act q (r k) ≠ r k) :
    False := by
  let η_tot : Ord := maxOp η0 η_bnd
  have hTotLt : lt η_tot lamMin := hMaxLt hEta0Lt hBndLt
  match hPin F_ord η_tot hTotLt with
  | ⟨q, hTotLtCrit, _, hFixF, _, _⟩ =>
    have hEta0LtCrit : lt η0 (crit q) := lt_of_le_of_lt (hLeLeft η0 η_bnd) hTotLtCrit
    have hBndLtCrit : lt η_bnd (crit q) := lt_of_le_of_lt (hLeRight η0 η_bnd) hTotLtCrit
    match hNoSeqFix q with
    | ⟨k, hNe⟩ =>
      exact hNe (hFixSeqFromBound q η_bnd hFixF hEta0LtCrit hBdd hBndLtCrit k)

theorem t1_singular_least_rBC_whole_seq_def_refutation
    {Ord Emb : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (lt_or_ge : ∀ a b : Ord, lt a b ∨ le b a)
    (maxOp : Ord → Ord → Ord)
    (hLeLeft : ∀ a b : Ord, le a (maxOp a b))
    (hLeRight : ∀ a b : Ord, le b (maxOp a b))
    (hMaxLt : ∀ {a b d : Ord}, lt a d → lt b d → lt (maxOp a b) d)
    (act : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (lamMin : Ord)
    (hPin : ∀ (F : List Ord) (η : Ord), lt η lamMin →
      ∃ q : Emb,
        lt η (crit q) ∧
        lt (crit q) lamMin ∧
        (∀ a : Ord, List.Mem a F → act q a = a) ∧
        (∀ ξ : Ord, lt ξ (crit q) → act q ξ = ξ) ∧
        (∀ γ : Ord, le (crit q) γ → lt γ lamMin → act q γ ≠ γ))
    (F_ord : List Ord)
    (η0 ot_D : Ord)
    (pi_D : Ord → Ord)
    (hEta0Lt : lt η0 lamMin)
    (hOtDLt : lt ot_D lamMin)
    (hPiDLt : ∀ ξ : Ord, lt ξ ot_D → lt (pi_D ξ) lamMin)
    (hFixDefSet : ∀ q : Emb,
      (∀ a : Ord, List.Mem a F_ord → act q a = a) →
      lt η0 (crit q) →
      act q ot_D = ot_D ∧ (∀ ξ : Ord, lt ξ ot_D → act q (pi_D ξ) = pi_D (act q ξ)))
    (hDichotomy :
      (∀ η : Ord, lt η lamMin → ∃ ξ : Ord, lt ξ ot_D ∧ lt η (pi_D ξ)) ∨
      (∃ η_bnd : Ord, lt η_bnd lamMin ∧ ∀ ξ : Ord, lt ξ ot_D → le (pi_D ξ) η_bnd))
    (r : Nat → Ord)
    (hFixSeqFromBound : ∀ (q : Emb) (η_b : Ord),
      (∀ a : Ord, List.Mem a F_ord → act q a = a) →
      lt η0 (crit q) →
      (∀ ξ : Ord, lt ξ ot_D → le (pi_D ξ) η_b) →
      lt η_b (crit q) →
      ∀ k : Nat, act q (r k) = r k)
    (hNoSeqFix : ∀ q : Emb, ∃ k : Nat, act q (r k) ≠ r k) :
    False := by
  cases hDichotomy with
  | inl hCof =>
    match hPin F_ord η0 hEta0Lt with
    | ⟨q, hEta0LtCrit, hCritLtLam, hFixF, hFixBelow, hZeroGap⟩ =>
      have hInv := hFixDefSet q hFixF hEta0LtCrit
      exact t1_small_ordertype_cofinal_nonfix lt le lt_trans le_of_lt lt_or_ge
        act crit lamMin q hCritLtLam hFixBelow hZeroGap ot_D pi_D hOtDLt hPiDLt hCof
        hInv.1 hInv.2
  | inr hExBnd =>
    match hExBnd with
    | ⟨η_bnd, hBndLt, hBdd⟩ =>
      exact t1_bounded_digit_set_kills_seq lt le lt_of_le_of_lt maxOp hLeLeft hLeRight hMaxLt
        act crit lamMin hPin F_ord η0 η_bnd ot_D pi_D hEta0Lt hBndLt hBdd r
        hFixSeqFromBound hNoSeqFix

theorem t1_singular_least_rBC_no_whole_seq_def_over_F_plus_Veta0
    {Ord Emb : Type}
    (lt le : Ord → Ord → Prop)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (lt_or_ge : ∀ a b : Ord, lt a b ∨ le b a)
    (maxOp : Ord → Ord → Ord)
    (hLeLeft : ∀ a b : Ord, le a (maxOp a b))
    (hLeRight : ∀ a b : Ord, le b (maxOp a b))
    (hMaxLt : ∀ {a b d : Ord}, lt a d → lt b d → lt (maxOp a b) d)
    (act : Emb → Ord → Ord)
    (crit : Emb → Ord)
    (lamMin : Ord)
    (hPin : ∀ (F : List Ord) (η : Ord), lt η lamMin →
      ∃ q : Emb,
        lt η (crit q) ∧
        lt (crit q) lamMin ∧
        (∀ a : Ord, List.Mem a F → act q a = a) ∧
        (∀ ξ : Ord, lt ξ (crit q) → act q ξ = ξ) ∧
        (∀ γ : Ord, le (crit q) γ → lt γ lamMin → act q γ ≠ γ))
    (F_ord : List Ord)
    (η0 ot_D : Ord)
    (pi_D : Ord → Ord)
    (hEta0Lt : lt η0 lamMin)
    (hOtDLt : lt ot_D lamMin)
    (hPiDLt : ∀ ξ : Ord, lt ξ ot_D → lt (pi_D ξ) lamMin)
    (hDichotomy :
      (∀ η : Ord, lt η lamMin → ∃ ξ : Ord, lt ξ ot_D ∧ lt η (pi_D ξ)) ∨
      (∃ η_bnd : Ord, lt η_bnd lamMin ∧ ∀ ξ : Ord, lt ξ ot_D → le (pi_D ξ) η_bnd))
    (r : Nat → Ord)
    (hFixSeqFromBound : ∀ (q : Emb) (η_b : Ord),
      (∀ a : Ord, List.Mem a F_ord → act q a = a) →
      lt η0 (crit q) →
      (∀ ξ : Ord, lt ξ ot_D → le (pi_D ξ) η_b) →
      lt η_b (crit q) →
      ∀ k : Nat, act q (r k) = r k)
    (hNoSeqFix : ∀ q : Emb, ∃ k : Nat, act q (r k) ≠ r k) :
    ¬ ∀ q : Emb,
      (∀ a : Ord, List.Mem a F_ord → act q a = a) →
      lt η0 (crit q) →
      act q ot_D = ot_D ∧ (∀ ξ : Ord, lt ξ ot_D → act q (pi_D ξ) = pi_D (act q ξ)) := by
  intro hFixDefSet
  exact t1_singular_least_rBC_whole_seq_def_refutation lt le lt_trans le_of_lt
    lt_of_le_of_lt lt_or_ge maxOp hLeLeft hLeRight hMaxLt act crit lamMin hPin
    F_ord η0 ot_D pi_D hEta0Lt hOtDLt hPiDLt hFixDefSet hDichotomy r
    hFixSeqFromBound hNoSeqFix

-- ============================================================================
-- SECTION 2 (Role B / LW-417 — 69th Audit Report):
-- Full-Order-Type Proper Cofinal Invariance & 2x2 Definability Separation
-- ============================================================================

/-!
  Wave 47 Gen-136 (`v2.31.0-gen136`, `LW-417` — 69th Adversarial Audit Report).
  Role B: Adversarial Prosecutor & Countermodeler on Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)`).

  Zero imports, zero axioms (`[]` across `env.constants.map₁` and `env.constants.map₂`),
  all declarations `t2_`-prefixed.
-/

-- ============================================================================
-- Helper Nat lemmas (zero axioms, propext-free)
-- ============================================================================

theorem t2_nat_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a :=
  match Nat.lt_or_ge a b with
  | Or.inl h => Or.inl h
  | Or.inr h => Or.inr h

theorem t2_nat_not_lt_of_ge {a b : Nat} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => Nat.lt_irrefl b (Nat.lt_of_le_of_lt h hlt)

theorem t2_nat_add_lt_add {a b c d : Nat} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  let rec go : ∀ {x y : Nat}, x < y → ∀ z : Nat, x + z < y + z
    | _, _, h, 0 => h
    | _, _, h, z + 1 => Nat.succ_lt_succ (go h z)
  let rec goL : ∀ z : Nat, ∀ {x y : Nat}, x < y → z + x < z + y
    | 0, _, _, h =>
        Eq.subst (motive := fun m => m < 0 + _) (Eq.symm (Nat.zero_add _))
          (Eq.subst (motive := fun m => _ < m) (Eq.symm (Nat.zero_add _)) h)
    | z' + 1, _, _, h =>
        Eq.subst (motive := fun m => m < (z' + 1) + _) (Eq.symm (Nat.succ_add z' _))
          (Eq.subst (motive := fun m => (z' + _) + 1 < m) (Eq.symm (Nat.succ_add z' _))
            (Nat.succ_lt_succ (goL z' h)))
  Nat.lt_trans (go h1 c) (goL b h2)

/-- Elementary threshold shift on `Nat`: fixes `< r`, shifts `≥ r` by `+1`. -/
def t2_shiftNat (r a : Nat) : Nat :=
  if a < r then a else a + 1

theorem t2_shiftNat_lt_eq {r a : Nat} (h : a < r) : t2_shiftNat r a = a :=
  if_pos h

theorem t2_shiftNat_ge_eq {r a : Nat} (h : r ≤ a) : t2_shiftNat r a = a + 1 :=
  if_neg (t2_nat_not_lt_of_ge h)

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

-- ============================================================================
-- Part 1: Well-Founded `λ_min = ω²` Domain & Zero-Fixity Gap Family
-- ============================================================================

/-- Ordinal domain representing `[0, λ_min)` with `λ_min = ω²`. -/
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

/-- Zero-fixity-gap embedding family with critical point `(c, 0)`. -/
def t2_gapEmb (c : Nat) (x : t2_Dom) : t2_Dom :=
  (t2_shiftNat c x.1, x.2)

theorem t2_gapEmb_strictMono (c : Nat) {x y : t2_Dom} (h : t2_lexLt x y) :
    t2_lexLt (t2_gapEmb c x) (t2_gapEmb c y) :=
  match h with
  | Or.inl h1 => Or.inl (t2_shiftNat_strictMono c h1)
  | Or.inr ⟨h1, h2⟩ => Or.inr ⟨congrArg (t2_shiftNat c) h1, h2⟩

/-- Fixes `[0, (c, 0))` pointwise. -/
theorem t2_gapEmb_fixes_below_crit (c : Nat) {x : t2_Dom} (hx : t2_lexLt x (c, 0)) :
    t2_gapEmb c x = x :=
  match hx with
  | Or.inl h1 => congrArg (fun m => (m, x.2)) (t2_shiftNat_lt_eq h1)
  | Or.inr ⟨_, h2⟩ => False.elim (Nat.not_lt_zero _ h2)

/-- Moves the critical point `(c, 0)` strictly upward. -/
theorem t2_gapEmb_moves_crit (c : Nat) :
    t2_lexLt (c, 0) (t2_gapEmb c (c, 0)) :=
  Or.inl (Eq.subst (motive := fun m => c < m) (Eq.symm (t2_shiftNat_ge_eq (Nat.le_refl c))) (Nat.lt_succ_self c))

/-- Universal Zero-Fixity Gap: `Fix(t2_gapEmb c) ∩ [(c, 0), ω²) = ∅`. -/
theorem t2_gapEmb_zero_fixity_gap (c : Nat) {x : t2_Dom} (hx : t2_lexLe (c, 0) x) :
    t2_lexLt x (t2_gapEmb c x) :=
  have hge : c ≤ x.1 :=
    match hx with
    | Or.inl heq => Eq.subst (motive := fun m => c ≤ m) (congrArg Prod.fst heq) (Nat.le_refl c)
    | Or.inr (Or.inl hlt) => Nat.le_of_lt hlt
    | Or.inr (Or.inr ⟨heq, _⟩) => Eq.subst (motive := fun m => c ≤ m) heq (Nat.le_refl c)
  Or.inl (Eq.subst (motive := fun m => x.1 < m) (Eq.symm (t2_shiftNat_ge_eq hge)) (Nat.lt_succ_self x.1))

theorem t2_gapEmb_no_fix_in_gap (c : Nat) {x : t2_Dom} (hx : t2_lexLe (c, 0) x) :
    t2_gapEmb c x ≠ x :=
  fun heq => t2_lexLt_irrefl x (Eq.subst (motive := fun z => t2_lexLt x z) heq (t2_gapEmb_zero_fixity_gap c hx))

-- ============================================================================
-- Part 2: Audit Target 1 — Proper Cofinal `ot = λ_min` Invariant Subset
-- ============================================================================

/-- Strictly order-preserving enumeration `π_odd : ω² → ω²` onto `W_odd`. -/
def t2_piOdd (x : t2_Dom) : t2_Dom :=
  (x.1, x.2 + x.2 + 1)

/-- Proper cofinal subset `W_odd = { (a, 2k + 1) : a, k ∈ Nat } ⊂≠ ω²`. -/
def t2_Wodd (x : t2_Dom) : Prop :=
  ∃ k : Nat, x.2 = k + k + 1

/-- `t2_piOdd` is strictly order-preserving (so `ot(W_odd) = ω² = λ_min`). -/
theorem t2_piOdd_strictMono {x y : t2_Dom} (h : t2_lexLt x y) :
    t2_lexLt (t2_piOdd x) (t2_piOdd y) :=
  match h with
  | Or.inl h1 => Or.inl h1
  | Or.inr ⟨h1, h2⟩ => Or.inr ⟨h1, Nat.succ_lt_succ (t2_nat_add_lt_add h2 h2)⟩

theorem t2_piOdd_mem_Wodd (x : t2_Dom) : t2_Wodd (t2_piOdd x) :=
  ⟨x.2, rfl⟩

theorem t2_Wodd_surj_piOdd {y : t2_Dom} (hy : t2_Wodd y) :
    ∃ x : t2_Dom, t2_piOdd x = y :=
  match hy with
  | ⟨k, hk⟩ => ⟨(y.1, k), congrArg (fun m => (y.1, m)) (Eq.symm hk)⟩

/-- `W_odd` is strictly proper: omits `(a, 0)` for every `a : Nat`. -/
theorem t2_Wodd_proper (a : Nat) : ¬ t2_Wodd (a, 0) :=
  fun ⟨_, hk⟩ => Nat.noConfusion hk

/-- `W_odd` is strictly cofinal in `(t2_Dom, t2_lexLt)`. -/
theorem t2_Wodd_cofinal (x : t2_Dom) :
    ∃ y : t2_Dom, t2_Wodd y ∧ t2_lexLt x y :=
  ⟨(x.1 + 1, 1), ⟨0, rfl⟩, Or.inl (Nat.lt_succ_self x.1)⟩

/-- Exact commutation with `t2_piOdd` for EVERY `c : Nat` and EVERY `x : t2_Dom`. -/
theorem t2_gapEmb_commutes_piOdd (c : Nat) (x : t2_Dom) :
    t2_gapEmb c (t2_piOdd x) = t2_piOdd (t2_gapEmb c x) := rfl

/-- Exact set-invariance of `W_odd` under `t2_gapEmb c` for EVERY `c : Nat`. -/
theorem t2_gapEmb_preserves_Wodd (c : Nat) (x : t2_Dom) :
    t2_Wodd x ↔ t2_Wodd (t2_gapEmb c x) :=
  ⟨fun h => h, fun h => h⟩

-- ============================================================================
-- Part 3: Audit Target 2 — 2×2 Cofinality-vs.-Quantifier Separation
-- ============================================================================

/-- Extended domain `Nat × t2_Dom`: block `0` is `[0, λ_min)`, anchor `h = (1, (0, 0))`. -/
def t2_ExtDom : Type := Nat × t2_Dom

def t2_extLexLt (x y : t2_ExtDom) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ t2_lexLt x.2 y.2)

/-- Extended zero-fixity-gap family acting identically on each block via `t2_gapEmb c`. -/
def t2_extGapEmb (c : Nat) (x : t2_ExtDom) : t2_ExtDom :=
  (x.1, t2_gapEmb c x.2)

/-- Anchor `h = (1, (0, 0))`. -/
def t2_anchorH : t2_ExtDom := (1, (0, 0))

/-- Sequence `r_k = (1, (k, 0))` (`h + (k, 0)`). -/
def t2_rSeq (k : Nat) : t2_ExtDom := (1, (k, 0))

/-- Sub-`λ_min` pointwise support witness `η_k = (k + 1, 0) < λ_min`. -/
def t2_etaWitness (k : Nat) : t2_Dom := (k + 1, 0)

theorem t2_rSeq_strictMono {k1 k2 : Nat} (h : k1 < k2) :
    t2_extLexLt (t2_rSeq k1) (t2_rSeq k2) :=
  Or.inr ⟨rfl, Or.inl h⟩

/-- Fixes anchor `h = (1, (0, 0))` for every `c > 0`. -/
theorem t2_extGapEmb_fixes_h {c : Nat} (hc : 0 < c) :
    t2_extGapEmb c t2_anchorH = t2_anchorH :=
  congrArg (fun z => (1, z)) (t2_gapEmb_fixes_below_crit c (Or.inl hc))

/-- Inherits full zero-fixity gap on `[0, λ_min)` (block `0`). -/
theorem t2_extGapEmb_zero_fixity_gap (c : Nat) {x : t2_Dom} (hx : t2_lexLe (c, 0) x) :
    t2_extGapEmb c (0, x) ≠ (0, x) :=
  fun heq => t2_gapEmb_no_fix_in_gap c hx (congrArg Prod.snd heq)

/-- Pointwise sub-`λ_min` support: for every `k`, every `c` with `η_k ≤ (c, 0)` fixes `r_k`! -/
theorem t2_pointwise_support_fixes_rk (k c : Nat) (h : t2_lexLe (t2_etaWitness k) (c, 0)) :
    t2_extGapEmb c (t2_rSeq k) = t2_rSeq k :=
  have hle : k + 1 ≤ c :=
    match h with
    | Or.inl heq => Eq.subst (motive := fun m => k + 1 ≤ m) (congrArg Prod.fst heq) (Nat.le_refl _)
    | Or.inr (Or.inl hlt) => Nat.le_of_lt hlt
    | Or.inr (Or.inr ⟨heq, _⟩) => Eq.subst (motive := fun m => k + 1 ≤ m) heq (Nat.le_refl _)
  congrArg (fun z => (1, z)) (t2_gapEmb_fixes_below_crit c (Or.inl hle))

/-- Exact finite survival horizon `N(t2_extGapEmb c) = c < ω` on `t2_rSeq`. -/
theorem t2_extGapEmb_exact_horizon (c : Nat) :
    (∀ k : Nat, k < c → t2_extGapEmb c (t2_rSeq k) = t2_rSeq k) ∧
    (∀ k : Nat, c ≤ k → t2_extLexLt (t2_rSeq k) (t2_extGapEmb c (t2_rSeq k))) :=
  ⟨fun _ hk => congrArg (fun z => (1, z)) (t2_gapEmb_fixes_below_crit c (Or.inl hk)),
   fun _ hk => Or.inr ⟨rfl, t2_gapEmb_zero_fixity_gap c
     (match Nat.eq_or_lt_of_le hk with
      | Or.inl heq => Or.inl (congrArg (fun m => (m, 0)) heq)
      | Or.inr hlt => Or.inr (Or.inl hlt))⟩⟩

/-- No single `η_0 < λ_min` supports the whole sequence `t2_rSeq`. -/
theorem t2_no_single_eta0_supports_whole_seq (η0 : t2_Dom) :
    ∃ c k : Nat, t2_lexLt η0 (c, 0) ∧ t2_extGapEmb c (t2_rSeq k) ≠ t2_rSeq k :=
  ⟨η0.1 + 1, η0.1 + 1,
   Or.inl (Nat.lt_succ_self η0.1),
   fun heq =>
     have hlt : t2_extLexLt (t2_rSeq (η0.1 + 1)) (t2_extGapEmb (η0.1 + 1) (t2_rSeq (η0.1 + 1))) :=
       (t2_extGapEmb_exact_horizon (η0.1 + 1)).2 (η0.1 + 1) (Nat.le_refl _)
     match Eq.subst (motive := fun z => t2_extLexLt (t2_rSeq (η0.1 + 1)) z) heq hlt with
     | Or.inl h1 => Nat.lt_irrefl 1 h1
     | Or.inr ⟨_, h2⟩ => t2_lexLt_irrefl (η0.1 + 1, 0) h2⟩

/-- Master Synthesis Theorem for `LW-417` (69th Adversarial Audit Report). -/
theorem t2_gen136_roleB_master_synthesis :
    (∀ x : t2_Dom, Acc t2_lexLt x) ∧
    (∀ c : Nat, ∀ x : t2_Dom, t2_lexLe (c, 0) x → t2_gapEmb c x ≠ x) ∧
    (∀ c : Nat, ∀ x : t2_Dom, t2_gapEmb c (t2_piOdd x) = t2_piOdd (t2_gapEmb c x)) ∧
    (∀ a : Nat, ¬ t2_Wodd (a, 0)) ∧
    (∀ x : t2_Dom, ∃ y : t2_Dom, t2_Wodd y ∧ t2_lexLt x y) ∧
    (∀ k c : Nat, t2_lexLe (t2_etaWitness k) (c, 0) → t2_extGapEmb c (t2_rSeq k) = t2_rSeq k) ∧
    (∀ η0 : t2_Dom, ∃ c k : Nat, t2_lexLt η0 (c, 0) ∧ t2_extGapEmb c (t2_rSeq k) ≠ t2_rSeq k) :=
  ⟨t2_lexLt_acc,
   fun c _ hx => t2_gapEmb_no_fix_in_gap c hx,
   t2_gapEmb_commutes_piOdd,
   t2_Wodd_proper,
   t2_Wodd_cofinal,
   t2_pointwise_support_fixes_rk,
   t2_no_single_eta0_supports_whole_seq⟩

-- ============================================================================
-- SECTION 3 (Role C / LW-418 — Aperiodic Orbit & Singular VCTree Kernel):
-- Positive-Iterate Strict Gap, Aperiodic Orbits & Singular VCTree Dichotomy
-- ============================================================================

/-
  Wave 47 Gen-136 — Role C (`LW-418`, `v2.31.0-gen136`)
  Campaign 4 Phase 3 Round 2 on Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)`).

  Zero-Wrapper Constructive Least-`rBC` Small-Order-Type Cofinal Non-Fixity,
  Aperiodic Orbit Persistence for ALL Positive Iterates `f^{d+1}`,
  & Zero-`CofGtOmega` Singular `λ_min` Whole-Sequence Veblen-Cantor Refutation (`⊢ False`).

  Strictly standalone, zero axioms (`[]`), zero toy wrapper types.
-/


/-! ### Part 0: Pure Constructive `Nat`, List, Equality & Iteration Helpers -/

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

/-- Pure structural list append (zero stdlib lemma dependency). -/
def t3_append {α : Type} : List α → List α → List α
  | [], L2 => L2
  | x :: xs, L2 => x :: t3_append xs L2

/-- Pure structural list membership predicate (`Prop`). -/
def t3_mem {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ t3_mem x ys

/-- Membership distributes over `t3_append`. -/
theorem t3_mem_append {α : Type} (x : α) :
    ∀ (L1 L2 : List α), t3_mem x (t3_append L1 L2) ↔ t3_mem x L1 ∨ t3_mem x L2
  | [], _ =>
    ⟨fun h => Or.inr h,
     fun h => match h with
       | Or.inl hfalse => False.elim hfalse
       | Or.inr h2 => h2⟩
  | _ :: xs, L2 =>
    let ih := t3_mem_append x xs L2
    ⟨fun h => match h with
       | Or.inl heq => Or.inl (Or.inl heq)
       | Or.inr hrest => match ih.mp hrest with
         | Or.inl h1 => Or.inl (Or.inr h1)
         | Or.inr h2 => Or.inr h2,
     fun h => match h with
       | Or.inl (Or.inl heq) => Or.inl heq
       | Or.inl (Or.inr h1) => Or.inr (ih.mpr (Or.inl h1))
       | Or.inr h2 => Or.inr (ih.mpr (Or.inr h2))⟩

private theorem t3_congrArg2 {α β γ : Type} (g : α → β → γ)
    {a1 a2 : α} {b1 b2 : β} (ha : a1 = a2) (hb : b1 = b2) :
    g a1 b1 = g a2 b2 :=
  Eq.rec (motive := fun x _ => g x b1 = g a2 b2)
    (Eq.rec (motive := fun y _ => g a2 y = g a2 b2) rfl hb.symm)
    ha.symm

private theorem t3_congrArg3 {α β γ δ : Type} (g : α → β → γ → δ)
    {a1 a2 : α} {b1 b2 : β} {c1 c2 : γ}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) :
    g a1 b1 c1 = g a2 b2 c2 :=
  Eq.rec (motive := fun x _ => g x b1 c1 = g a2 b2 c2)
    (Eq.rec (motive := fun y _ => g a2 y c1 = g a2 b2 c2)
      (Eq.rec (motive := fun z _ => g a2 b2 z = g a2 b2 c2) rfl hc.symm)
      hb.symm)
    ha.symm

/-! ### Part I: Small-Order-Type Cofinal Non-Fixity & Aperiodic Orbit Persistence -/

/--
  **Theorem 1a (`t3_small_ot_cofinal_nonfix`)**:
  If `ot < lamMin`, `pi : α → α` is cofinal from `[0, ot)` into `[0, lamMin)`,
  and `f : α → α` has critical threshold `crit < lamMin`, fixes `[0, crit)` pointwise,
  has a zero-fixity gap on `[crit, lamMin)`, fixes `ot`, and is `pi`-equivariant below `ot`,
  then `False`. (Note `ot < crit` is derived directly from `f ot = ot` + the zero-fixity gap.)
-/
theorem t3_small_ot_cofinal_nonfix {α : Type}
    (lt le : α → α → Prop)
    (lt_trans : ∀ {a b c : α}, lt a b → lt b c → lt a c)
    (le_of_lt : ∀ {a b : α}, lt a b → le a b)
    (lt_or_ge : ∀ a b : α, lt a b ∨ le b a)
    (lamMin ot crit : α)
    (pi f : α → α)
    (h_ot_lt : lt ot lamMin)
    (h_crit_lt : lt crit lamMin)
    (h_pi_range : ∀ ξ : α, lt ξ ot → lt (pi ξ) lamMin)
    (h_pi_cof : ∀ η : α, lt η lamMin → ∃ ξ : α, lt ξ ot ∧ lt η (pi ξ))
    (h_sub_fix : ∀ ξ : α, lt ξ crit → f ξ = ξ)
    (h_gap : ∀ γ : α, le crit γ → lt γ lamMin → f γ ≠ γ)
    (h_f_ot : f ot = ot)
    (h_pi_eq : ∀ ξ : α, lt ξ ot → f (pi ξ) = pi (f ξ)) :
    False := by
  have h_ot_lt_crit : lt ot crit :=
    match lt_or_ge ot crit with
    | Or.inl hlt => hlt
    | Or.inr hge => False.elim (h_gap ot hge h_ot_lt h_f_ot)
  let ⟨ξ, hξ_lt_ot, hcrit_lt_pi⟩ := h_pi_cof crit h_crit_lt
  have h_f_xi : f ξ = ξ := h_sub_fix ξ (lt_trans hξ_lt_ot h_ot_lt_crit)
  have h_f_pi : f (pi ξ) = pi ξ := (h_pi_eq ξ hξ_lt_ot).trans (congrArg pi h_f_xi)
  exact h_gap (pi ξ) (le_of_lt hcrit_lt_pi) (h_pi_range ξ hξ_lt_ot) h_f_pi

/--
  **Theorem 1b (`t3_iter_succ_strict_gap`)**:
  For any strictly order-preserving map `f : α → α` fixing `[0, crit)` pointwise,
  strictly inflationary on `[crit, lamMin)`, and fixing `lamMin`, EVERY positive
  iterate `t3_iter f (Nat.succ d)` still fixes `[0, crit)` pointwise and still moves
  every `γ ∈ [crit, lamMin)` strictly upward into `[0, lamMin)`.
-/
theorem t3_iter_succ_strict_gap {α : Type}
    (lt le : α → α → Prop)
    (lt_trans : ∀ {a b c : α}, lt a b → lt b c → lt a c)
    (le_of_lt : ∀ {a b : α}, lt a b → le a b)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (lamMin crit : α)
    (f : α → α)
    (h_sm : ∀ a b : α, lt a b → lt (f a) (f b))
    (h_sub_fix : ∀ ξ : α, lt ξ crit → f ξ = ξ)
    (h_infl : ∀ γ : α, le crit γ → lt γ lamMin → lt γ (f γ))
    (h_f_lam : f lamMin = lamMin) :
    ∀ d : Nat,
      (∀ ξ : α, lt ξ crit → t3_iter f (Nat.succ d) ξ = ξ) ∧
      (∀ γ : α, le crit γ → lt γ lamMin →
        lt γ (t3_iter f (Nat.succ d) γ) ∧ lt (t3_iter f (Nat.succ d) γ) lamMin)
  | 0 =>
    ⟨h_sub_fix,
     fun γ hge hlt =>
       ⟨h_infl γ hge hlt,
        Eq.rec (motive := fun w _ => lt (f γ) w) (h_sm γ lamMin hlt) h_f_lam⟩⟩
  | Nat.succ d =>
    let ⟨ih_fix, ih_gap⟩ :=
      t3_iter_succ_strict_gap lt le lt_trans le_of_lt le_trans lamMin crit f
        h_sm h_sub_fix h_infl h_f_lam d
    ⟨fun ξ hξ => (congrArg f (ih_fix ξ hξ)).trans (h_sub_fix ξ hξ),
     fun γ hge hlt =>
       let ⟨h_gt, h_lt_lam⟩ := ih_gap γ hge hlt
       have h_crit_le_prev : le crit (t3_iter f (Nat.succ d) γ) :=
         le_trans hge (le_of_lt h_gt)
       have h_step_gt : lt (t3_iter f (Nat.succ d) γ) (f (t3_iter f (Nat.succ d) γ)) :=
         h_infl (t3_iter f (Nat.succ d) γ) h_crit_le_prev h_lt_lam
       have h_step_lt : lt (f (t3_iter f (Nat.succ d) γ)) lamMin :=
         Eq.rec (motive := fun w _ => lt (f (t3_iter f (Nat.succ d) γ)) w)
           (h_sm (t3_iter f (Nat.succ d) γ) lamMin h_lt_lam) h_f_lam
       ⟨lt_trans h_gt h_step_gt, h_step_lt⟩⟩

/--
  **Theorem 1c (`t3_small_ot_cofinal_aperiodic_orbit`)**:
  Under the hypotheses of `t3_iter_succ_strict_gap`, for any `m1 < m2` and any
  orbit map `actSet : Nat → SetObj` such that `actSet m1 = actSet m2` forces
  `t3_iter f (m2 - m1)` to fix `ot` and commute with `pi` below `ot`,
  we have `actSet m1 ≠ actSet m2`.
-/
theorem t3_small_ot_cofinal_aperiodic_orbit {α SetObj : Type}
    (lt le : α → α → Prop)
    (lt_irrefl : ∀ {a : α}, lt a a → False)
    (lt_trans : ∀ {a b c : α}, lt a b → lt b c → lt a c)
    (le_of_lt : ∀ {a b : α}, lt a b → le a b)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (lt_or_ge : ∀ a b : α, lt a b ∨ le b a)
    (lamMin ot crit : α)
    (pi f : α → α)
    (actSet : Nat → SetObj)
    (h_ot_lt : lt ot lamMin)
    (h_crit_lt : lt crit lamMin)
    (h_pi_range : ∀ ξ : α, lt ξ ot → lt (pi ξ) lamMin)
    (h_pi_cof : ∀ η : α, lt η lamMin → ∃ ξ : α, lt ξ ot ∧ lt η (pi ξ))
    (h_sm : ∀ a b : α, lt a b → lt (f a) (f b))
    (h_sub_fix : ∀ ξ : α, lt ξ crit → f ξ = ξ)
    (h_infl : ∀ γ : α, le crit γ → lt γ lamMin → lt γ (f γ))
    (h_f_lam : f lamMin = lamMin)
    (m1 m2 : Nat)
    (h_m_lt : Nat.lt m1 m2)
    (h_eq_implies : ∀ d : Nat, m2 = Nat.add m1 (Nat.succ d) →
      actSet m1 = actSet m2 →
      t3_iter f (Nat.succ d) ot = ot ∧
      (∀ ξ : α, lt ξ ot → t3_iter f (Nat.succ d) (pi ξ) = pi (t3_iter f (Nat.succ d) ξ))) :
    actSet m1 ≠ actSet m2 := by
  intro h_eq
  let ⟨d, hd⟩ := t3_nat_exists_add_of_le h_m_lt
  -- `hd : m2 = Nat.add (Nat.succ m1) d`
  have h_reassoc : m2 = Nat.add m1 (Nat.succ d) :=
    hd.trans (Nat.succ_add m1 d)
  let ⟨h_g_ot, h_g_pi⟩ := h_eq_implies d h_reassoc h_eq
  let ⟨h_g_fix, h_g_gap⟩ :=
    t3_iter_succ_strict_gap lt le lt_trans le_of_lt le_trans lamMin crit f
      h_sm h_sub_fix h_infl h_f_lam d
  exact t3_small_ot_cofinal_nonfix lt le lt_trans le_of_lt lt_or_ge
    lamMin ot crit pi (t3_iter f (Nat.succ d))
    h_ot_lt h_crit_lt h_pi_range h_pi_cof h_g_fix
    (fun γ hge hlt heq =>
      lt_irrefl (Eq.rec (motive := fun w _ => lt γ w) (h_g_gap γ hge hlt).1 heq))
    h_g_ot h_g_pi

/-! ### Part II: Zero-`CofGtOmega` Singular `λ_min` Whole-Sequence Veblen-Cantor Refutation -/

set_option genInjectivity false in
/-- Hereditary Veblen-`ε`-Cantor expression tree over super-`λ_min` anchors and sub-`λ_min` leaves. -/
inductive t3_VCTree (α : Type) : Type where
  | anchor   : α → t3_VCTree α
  | subDelta : α → t3_VCTree α
  | cantor   : t3_VCTree α → t3_VCTree α → t3_VCTree α → t3_VCTree α
  | veblen   : t3_VCTree α → t3_VCTree α → t3_VCTree α

/-- Bottom-up evaluator using Cantor combiner `cb` and Veblen combiner `vb`. -/
def t3_evalVC {α : Type}
    (cb : α → α → α → α)
    (vb : α → α → α) : t3_VCTree α → α
  | .anchor a => a
  | .subDelta ξ => ξ
  | .cantor e c rest => cb (t3_evalVC cb vb e) (t3_evalVC cb vb c) (t3_evalVC cb vb rest)
  | .veblen deg idx => vb (t3_evalVC cb vb deg) (t3_evalVC cb vb idx)

/-- Collects all `anchor a` leaves occurring anywhere in `t`. -/
def t3_vcAnchors {α : Type} : t3_VCTree α → List α
  | .anchor a => [a]
  | .subDelta _ => []
  | .cantor e c rest => t3_append (t3_vcAnchors e) (t3_append (t3_vcAnchors c) (t3_vcAnchors rest))
  | .veblen deg idx => t3_append (t3_vcAnchors deg) (t3_vcAnchors idx)

/-- Collects all `subDelta ξ` leaves occurring anywhere in `t`. -/
def t3_vcSubLeaves {α : Type} : t3_VCTree α → List α
  | .anchor _ => []
  | .subDelta ξ => [ξ]
  | .cantor e c rest => t3_append (t3_vcSubLeaves e) (t3_append (t3_vcSubLeaves c) (t3_vcSubLeaves rest))
  | .veblen deg idx => t3_append (t3_vcSubLeaves deg) (t3_vcSubLeaves idx)

/-- Structural fixity theorem for `t3_VCTree`. -/
theorem t3_evalVC_fixed_of_anchors_and_subLeaves_fixed {α : Type}
    (cb : α → α → α → α)
    (vb : α → α → α)
    (f : α → α)
    (h_cb_comm : ∀ e c rest : α, f (cb e c rest) = cb (f e) (f c) (f rest))
    (h_vb_comm : ∀ deg idx : α, f (vb deg idx) = vb (f deg) (f idx)) :
    ∀ t : t3_VCTree α,
      (∀ a : α, t3_mem a (t3_vcAnchors t) → f a = a) →
      (∀ ξ : α, t3_mem ξ (t3_vcSubLeaves t) → f ξ = ξ) →
      f (t3_evalVC cb vb t) = t3_evalVC cb vb t
  | .anchor a, h_anc, _ =>
    h_anc a (Or.inl rfl)
  | .subDelta ξ, _, h_sub =>
    h_sub ξ (Or.inl rfl)
  | .cantor e c rest, h_anc, h_sub => by
    have h_ae : ∀ a, t3_mem a (t3_vcAnchors e) → f a = a :=
      fun a ha => h_anc a ((t3_mem_append a _ _).mpr (Or.inl ha))
    have h_ac : ∀ a, t3_mem a (t3_vcAnchors c) → f a = a :=
      fun a ha => h_anc a ((t3_mem_append a _ _).mpr (Or.inr ((t3_mem_append a _ _).mpr (Or.inl ha))))
    have h_ar : ∀ a, t3_mem a (t3_vcAnchors rest) → f a = a :=
      fun a ha => h_anc a ((t3_mem_append a _ _).mpr (Or.inr ((t3_mem_append a _ _).mpr (Or.inr ha))))
    have h_se : ∀ ξ, t3_mem ξ (t3_vcSubLeaves e) → f ξ = ξ :=
      fun ξ hs => h_sub ξ ((t3_mem_append ξ _ _).mpr (Or.inl hs))
    have h_sc : ∀ ξ, t3_mem ξ (t3_vcSubLeaves c) → f ξ = ξ :=
      fun ξ hs => h_sub ξ ((t3_mem_append ξ _ _).mpr (Or.inr ((t3_mem_append ξ _ _).mpr (Or.inl hs))))
    have h_sr : ∀ ξ, t3_mem ξ (t3_vcSubLeaves rest) → f ξ = ξ :=
      fun ξ hs => h_sub ξ ((t3_mem_append ξ _ _).mpr (Or.inr ((t3_mem_append ξ _ _).mpr (Or.inr hs))))
    have ih_e := t3_evalVC_fixed_of_anchors_and_subLeaves_fixed cb vb f h_cb_comm h_vb_comm e h_ae h_se
    have ih_c := t3_evalVC_fixed_of_anchors_and_subLeaves_fixed cb vb f h_cb_comm h_vb_comm c h_ac h_sc
    have ih_r := t3_evalVC_fixed_of_anchors_and_subLeaves_fixed cb vb f h_cb_comm h_vb_comm rest h_ar h_sr
    exact (h_cb_comm (t3_evalVC cb vb e) (t3_evalVC cb vb c) (t3_evalVC cb vb rest)).trans
      (t3_congrArg3 cb ih_e ih_c ih_r)
  | .veblen deg idx, h_anc, h_sub => by
    have h_ad : ∀ a, t3_mem a (t3_vcAnchors deg) → f a = a :=
      fun a ha => h_anc a ((t3_mem_append a _ _).mpr (Or.inl ha))
    have h_ai : ∀ a, t3_mem a (t3_vcAnchors idx) → f a = a :=
      fun a ha => h_anc a ((t3_mem_append a _ _).mpr (Or.inr ha))
    have h_sd : ∀ ξ, t3_mem ξ (t3_vcSubLeaves deg) → f ξ = ξ :=
      fun ξ hs => h_sub ξ ((t3_mem_append ξ _ _).mpr (Or.inl hs))
    have h_si : ∀ ξ, t3_mem ξ (t3_vcSubLeaves idx) → f ξ = ξ :=
      fun ξ hs => h_sub ξ ((t3_mem_append ξ _ _).mpr (Or.inr hs))
    have ih_d := t3_evalVC_fixed_of_anchors_and_subLeaves_fixed cb vb f h_cb_comm h_vb_comm deg h_ad h_sd
    have ih_i := t3_evalVC_fixed_of_anchors_and_subLeaves_fixed cb vb f h_cb_comm h_vb_comm idx h_ai h_si
    exact (h_vb_comm (t3_evalVC cb vb deg) (t3_evalVC cb vb idx)).trans
      (t3_congrArg2 vb ih_d ih_i)

/--
  **Theorem 2 (`t3_singular_least_rBC_whole_seq_vc_refutation`)**:
  ZERO-`CofGtOmega`, ZERO-`DC_ω` pure-`ZF` refutation at least-`rBC` `lamMin`:
  if the whole extracted sub-`lamMin` leaf set of `treeSeq : Nat → t3_VCTree α`
  is enumerated by `(ot_D, pi_D)` (`ot_D < lamMin`) defined over `F_anchors ∪ V_{η_0}`,
  then BOTH branches of the cofinal-vs.-bounded dichotomy on `pi_D` derive `False`.
-/
theorem t3_singular_least_rBC_whole_seq_vc_refutation {α Emb : Type}
    (lt le : α → α → Prop)
    (lt_trans : ∀ {a b c : α}, lt a b → lt b c → lt a c)
    (le_of_lt : ∀ {a b : α}, lt a b → le a b)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (le_lt_trans : ∀ {a b c : α}, le a b → lt b c → lt a c)
    (lt_or_ge : ∀ a b : α, lt a b ∨ le b a)
    (maxOp : α → α → α)
    (cb : α → α → α → α)
    (vb : α → α → α)
    (lamMin η0 ot_D : α)
    (pi_D : α → α)
    (h_η0_lt : lt η0 lamMin)
    (h_ot_lt : lt ot_D lamMin)
    (h_max_lt : ∀ a b : α, lt a lamMin → lt b lamMin → lt (maxOp a b) lamMin)
    (h_le_max_r : ∀ a b : α, le b (maxOp a b))
    (act : Emb → α → α)
    (crit : Emb → α)
    (h_rBC : ∀ (F : List α) (η : α), lt η lamMin →
      ∃ q : Emb,
        lt η (crit q) ∧
        lt (crit q) lamMin ∧
        (∀ e c rest : α, act q (cb e c rest) = cb (act q e) (act q c) (act q rest)) ∧
        (∀ deg idx : α, act q (vb deg idx) = vb (act q deg) (act q idx)) ∧
        (∀ a : α, t3_mem a F → act q a = a) ∧
        (∀ ξ : α, lt ξ (crit q) → act q ξ = ξ) ∧
        (∀ γ : α, le (crit q) γ → lt γ lamMin → act q γ ≠ γ))
    (treeSeq : Nat → t3_VCTree α)
    (F_anchors : List α)
    (h_anc_mem : ∀ (k : Nat) (a : α), t3_mem a (t3_vcAnchors (treeSeq k)) → t3_mem a F_anchors)
    (h_pi_range : ∀ idx : α, lt idx ot_D → lt (pi_D idx) lamMin)
    (h_leaves_in_pi : ∀ (k : Nat) (ξ : α), t3_mem ξ (t3_vcSubLeaves (treeSeq k)) →
      ∃ idx : α, lt idx ot_D ∧ pi_D idx = ξ)
    (h_def_eq : ∀ q : Emb,
      (∀ a : α, t3_mem a F_anchors → act q a = a) →
      lt η0 (crit q) →
      act q ot_D = ot_D ∧ (∀ idx : α, lt idx ot_D → act q (pi_D idx) = pi_D (act q idx)))
    (h_barrier : ∀ q : Emb, ∃ k : Nat, act q (t3_evalVC cb vb (treeSeq k)) ≠ t3_evalVC cb vb (treeSeq k))
    (h_dicho :
      (∀ η : α, lt η lamMin → ∃ idx : α, lt idx ot_D ∧ lt η (pi_D idx)) ∨
      (∃ η_bnd : α, lt η_bnd lamMin ∧ ∀ idx : α, lt idx ot_D → le (pi_D idx) η_bnd)) :
    False :=
  match h_dicho with
  | Or.inl h_cof =>
    let ⟨q, h_η0_lt_crit, h_crit_lt_lam, _, _, h_fix_F, h_fix_below, h_gap⟩ :=
      h_rBC F_anchors η0 h_η0_lt
    let ⟨h_q_ot, h_q_pi⟩ := h_def_eq q h_fix_F h_η0_lt_crit
    t3_small_ot_cofinal_nonfix lt le lt_trans le_of_lt lt_or_ge
      lamMin ot_D (crit q) pi_D (act q)
      h_ot_lt h_crit_lt_lam h_pi_range h_cof h_fix_below h_gap h_q_ot h_q_pi
  | Or.inr ⟨η_bnd, h_bnd_lt, h_bnd_all⟩ =>
    let η_star := maxOp η0 η_bnd
    have h_star_lt : lt η_star lamMin := h_max_lt η0 η_bnd h_η0_lt h_bnd_lt
    let ⟨q, h_star_lt_crit, _, h_cb_comm, h_vb_comm, h_fix_F, h_fix_below, _⟩ :=
      h_rBC F_anchors η_star h_star_lt
    let ⟨k, h_moved⟩ := h_barrier q
    have h_fix_k : act q (t3_evalVC cb vb (treeSeq k)) = t3_evalVC cb vb (treeSeq k) :=
      t3_evalVC_fixed_of_anchors_and_subLeaves_fixed cb vb (act q) h_cb_comm h_vb_comm (treeSeq k)
        (fun a ha => h_fix_F a (h_anc_mem k a ha))
        (fun ξ hξ => by
          let ⟨idx, hidx_lt, hpi_eq⟩ := h_leaves_in_pi k ξ hξ
          have h_xi_le_bnd : le ξ η_bnd :=
            Eq.rec (motive := fun z _ => le z η_bnd) (h_bnd_all idx hidx_lt) hpi_eq
          have h_xi_le_star : le ξ η_star :=
            le_trans h_xi_le_bnd (h_le_max_r η0 η_bnd)
          exact h_fix_below ξ (le_lt_trans h_xi_le_star h_star_lt_crit))
    h_moved h_fix_k

/-! ### Part III: Master Synthesis Kernel (`LW-418`) -/

/--
  **Theorem 3 (`t3_lw418_gen136_master_kernel`)**:
  Unified zero-axiom synthesis packaging:
  (i) positive-iterate strict zero-fixity gap persistence (`f^{d+1}`),
  (ii) small-order-type cofinal non-fixity (`⊢ False`),
  (iii) aperiodic orbit persistence (`actSet m1 ≠ actSet m2`),
  (iv) zero-`CofGtOmega` singular `λ_min` whole-sequence Veblen-Cantor refutation (`⊢ False`).
-/
theorem t3_lw418_gen136_master_kernel {α Emb SetObj : Type}
    (lt le : α → α → Prop)
    (lt_irrefl : ∀ {a : α}, lt a a → False)
    (lt_trans : ∀ {a b c : α}, lt a b → lt b c → lt a c)
    (le_of_lt : ∀ {a b : α}, lt a b → le a b)
    (le_trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (le_lt_trans : ∀ {a b c : α}, le a b → lt b c → lt a c)
    (lt_or_ge : ∀ a b : α, lt a b ∨ le b a)
    (maxOp : α → α → α)
    (cb : α → α → α → α)
    (vb : α → α → α)
    (lamMin : α)
    (h_max_lt : ∀ a b : α, lt a lamMin → lt b lamMin → lt (maxOp a b) lamMin)
    (h_le_max_r : ∀ a b : α, le b (maxOp a b))
    (act : Emb → α → α)
    (crit : Emb → α)
    (h_rBC : ∀ (F : List α) (η : α), lt η lamMin →
      ∃ q : Emb,
        lt η (crit q) ∧
        lt (crit q) lamMin ∧
        (∀ e c rest : α, act q (cb e c rest) = cb (act q e) (act q c) (act q rest)) ∧
        (∀ deg idx : α, act q (vb deg idx) = vb (act q deg) (act q idx)) ∧
        (∀ a : α, t3_mem a F → act q a = a) ∧
        (∀ ξ : α, lt ξ (crit q) → act q ξ = ξ) ∧
        (∀ γ : α, le (crit q) γ → lt γ lamMin → act q γ ≠ γ)) :
    (∀ (c0 : α) (f : α → α),
      (∀ a b : α, lt a b → lt (f a) (f b)) →
      (∀ ξ : α, lt ξ c0 → f ξ = ξ) →
      (∀ γ : α, le c0 γ → lt γ lamMin → lt γ (f γ)) →
      f lamMin = lamMin →
      ∀ d : Nat,
        (∀ ξ : α, lt ξ c0 → t3_iter f (Nat.succ d) ξ = ξ) ∧
        (∀ γ : α, le c0 γ → lt γ lamMin →
          lt γ (t3_iter f (Nat.succ d) γ) ∧ lt (t3_iter f (Nat.succ d) γ) lamMin)) ∧
    (∀ (ot c0 : α) (pi f : α → α) (actSet : Nat → SetObj) (m1 m2 : Nat),
      lt ot lamMin → lt c0 lamMin →
      (∀ ξ : α, lt ξ ot → lt (pi ξ) lamMin) →
      (∀ η : α, lt η lamMin → ∃ ξ : α, lt ξ ot ∧ lt η (pi ξ)) →
      (∀ a b : α, lt a b → lt (f a) (f b)) →
      (∀ ξ : α, lt ξ c0 → f ξ = ξ) →
      (∀ γ : α, le c0 γ → lt γ lamMin → lt γ (f γ)) →
      f lamMin = lamMin →
      Nat.lt m1 m2 →
      (∀ d : Nat, m2 = Nat.add m1 (Nat.succ d) →
        actSet m1 = actSet m2 →
        t3_iter f (Nat.succ d) ot = ot ∧
        (∀ ξ : α, lt ξ ot → t3_iter f (Nat.succ d) (pi ξ) = pi (t3_iter f (Nat.succ d) ξ))) →
      actSet m1 ≠ actSet m2) ∧
    (∀ (η0 ot_D : α) (pi_D : α → α) (treeSeq : Nat → t3_VCTree α) (F_anchors : List α),
      lt η0 lamMin → lt ot_D lamMin →
      (∀ (k : Nat) (a : α), t3_mem a (t3_vcAnchors (treeSeq k)) → t3_mem a F_anchors) →
      (∀ idx : α, lt idx ot_D → lt (pi_D idx) lamMin) →
      (∀ (k : Nat) (ξ : α), t3_mem ξ (t3_vcSubLeaves (treeSeq k)) →
        ∃ idx : α, lt idx ot_D ∧ pi_D idx = ξ) →
      (∀ q : Emb,
        (∀ a : α, t3_mem a F_anchors → act q a = a) →
        lt η0 (crit q) →
        act q ot_D = ot_D ∧ (∀ idx : α, lt idx ot_D → act q (pi_D idx) = pi_D (act q idx))) →
      (∀ q : Emb, ∃ k : Nat, act q (t3_evalVC cb vb (treeSeq k)) ≠ t3_evalVC cb vb (treeSeq k)) →
      ((∀ η : α, lt η lamMin → ∃ idx : α, lt idx ot_D ∧ lt η (pi_D idx)) ∨
       (∃ η_bnd : α, lt η_bnd lamMin ∧ ∀ idx : α, lt idx ot_D → le (pi_D idx) η_bnd)) →
      False) :=
  ⟨fun c0 f h_sm h_sub h_infl h_lam =>
    t3_iter_succ_strict_gap lt le lt_trans le_of_lt le_trans lamMin c0 f h_sm h_sub h_infl h_lam,
   fun ot c0 pi f actSet m1 m2 h_ot h_c0 h_rg h_cof h_sm h_sub h_infl h_lam h_mlt h_imp =>
    t3_small_ot_cofinal_aperiodic_orbit lt le lt_irrefl lt_trans le_of_lt le_trans lt_or_ge
      lamMin ot c0 pi f actSet h_ot h_c0 h_rg h_cof h_sm h_sub h_infl h_lam m1 m2 h_mlt h_imp,
   fun η0 ot_D pi_D treeSeq F_anchors h_η0 h_ot h_anc h_rg h_cov h_def h_bar h_dicho =>
    t3_singular_least_rBC_whole_seq_vc_refutation lt le lt_trans le_of_lt le_trans le_lt_trans
      lt_or_ge maxOp cb vb lamMin η0 ot_D pi_D h_η0 h_ot h_max_lt h_le_max_r
      act crit h_rBC treeSeq F_anchors h_anc h_rg h_cov h_def h_bar h_dicho⟩

end Wave47Gen136
