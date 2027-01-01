-- Wave47Gen141Cores.lean (TOP-CEILING C SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 4 PHASE 3 ROUND 7: UNIVERSAL CRITICAL-POINT Phi^*-CLOSURE, EXACT NORMAL FIXED-POINT LAW xi_{crit(j)} = crit(j), CONCRETE CANTOR-NORMAL-FORM MULTIPLICATIVE omega-ABSORPTION FLOOR crit(j) >= omega^omega, TRANSFINITE WITNESS-POOL DISJOINTNESS, & 74TH ADVERSARIAL AUDIT REPORT — ZERO TOY WRAPPERS!)
-- Wave 47 Gen-141 Merged Zero-Axiom Pure-ZF Cores (LW-431 .. LW-433, v2.36.0-gen141)
-- Role A / LW-431 (Top-Ceiling C Deep-Drill Inventor Phase 3 Round 7): Universal Critical-Point Phi^*-Closure (forall eta < crit(j), eta + omega <= Phi^*(eta) < crit(j)), Exact Normal Fixed-Point Law xi_{crit(j)} = crit(j) via Acc Induction, Additive omega^2-Closure, and Transfinite Minimal-Witness-Pool Disjointness
-- Role B / LW-432 (Top-Ceiling C Adversarial Prosecutor Phase 3 Round 7 — 74th Audit Report): Line-Pinned Prosecution of the Transfinite Phantom-Tower Induction Fallacy at the Exact Critical Limit lambda = crit(j) (j(xi_kappa) = xi_{j(kappa)} > kappa = xi_kappa) & Constructive CNF Model Below omega^{omega+1} Proving Sharpness of the omega^omega Floor
-- Role C / LW-433 (Zero-Wrapper Constructive Cantor-Normal-Form Multiplicative omega-Absorption & omega^omega Critical-Point Floor Kernel Phase 3 Round 7): Concrete Zero-Axiom CNF Calculus Below omega^{omega+1}, omega * omega^n = omega^{n+1}, No Non-Zero Fixed Point Below omega^omega, and Refutation of crit(j) < omega^omega (|- False)
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave47Gen141

-- ============================================================================
-- SECTION 1 (Role A / LW-431 — Campaign 4 Phase 3 Round 7):
-- Universal Critical-Point Phi^*-Closure, xi_kappa = kappa & Pool Disjointness
-- ============================================================================

/-
  Wave 47 Gen-141 — Role A Deep-Drill Round 7 (`LW-431`, `v2.36.0-gen141`)
  Campaign 4 Phase 3: Critical-Point `Φ^*`-Closure, Normal Fixed Point `ξ_κ = κ`,
                      Additive `ω²`-Closure & Transfinite Witness-Pool Disjointness
  Target: (1) Universal Critical-Point `Φ^*`-Closure (`∀ η < κ, η + ω ≤ Φ^*(η) < κ`)
              & Exact Normal Fixed-Point Law (`ξ_κ = κ`)
          (2) Additive `ω²`-Closure (`∀ α < κ, α + ω² ≤ κ`), Small-Critical-Point
              Refutations (`κ ≤ Φ^*(0)`, `κ < ω²`, `δ ≤ ω² ⊢ False`)
          (3) Transfinite Minimal-Witness-Pool Disjointness (`W^*_∞(ξ_α) ∩ W^*_∞(ξ_β) = ∅`
              & `W^*_∞(ξ_β) ∩ W_M(ξ_α, s^*) = ∅` for `α < β`)
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave47Gen141T1 (standalone, zero imports)
-/

namespace Wave47Gen141T1

-- =========================================================================
-- Section 1: Universal Critical-Point `Φ^*`-Closure & Normal Fixed Point
-- =========================================================================

theorem t1_crit_phi_strict_closure
    {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (act : Map → Ord → Ord) (j : Map) (κ : Ord)
    (hFixBelow : ∀ y : Ord, lt y κ → act j y = y)
    (hMovesCrit : act j κ ≠ κ)
    (Φ addOmega : Ord → Ord)
    (hStepOmega : ∀ η : Ord, lt η κ → le (addOmega η) (Φ η))
    (hMinByJ : ∀ η : Ord, lt η κ → le (Φ η) κ)
    (hCommPhi : ∀ η : Ord, act j (Φ η) = Φ (act j η))
    {η : Ord} (hEtaLt : lt η κ) :
    le (addOmega η) (Φ η) ∧ lt (Φ η) κ ∧ act j (Φ η) = Φ η := by
  have hFixEta : act j η = η := hFixBelow η hEtaLt
  have hFixPhi : act j (Φ η) = Φ η := by
    rw [hCommPhi η, hFixEta]
  have hPhiLt : lt (Φ η) κ := by
    cases lt_or_eq_of_le (hMinByJ η hEtaLt) with
    | inl hLt => exact hLt
    | inr hEq =>
      have hFixK : act j κ = κ := by
        rw [← hEq]
        exact hFixPhi
      exact False.elim (hMovesCrit hFixK)
  exact ⟨hStepOmega η hEtaLt, hPhiLt, hFixPhi⟩

theorem t1_tower_below_crit_and_fixed
    {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (act : Map → Ord → Ord) (j : Map) (κ zero : Ord)
    (hFixBelow : ∀ y : Ord, lt y κ → act j y = y)
    (hMovesCrit : act j κ ≠ κ)
    (Φ addOmega ξ : Ord → Ord)
    (hStepOmega : ∀ η : Ord, lt η κ → le (addOmega η) (Φ η))
    (hMinByJ : ∀ η : Ord, lt η κ → le (Φ η) κ)
    (hCommPhi : ∀ η : Ord, act j (Φ η) = Φ (act j η))
    (hZeroLt : lt (ξ zero) κ)
    (hFixZero : act j (ξ zero) = ξ zero)
    (hCases : ∀ α : Ord, lt α κ →
      α = zero ∨
      (∃ β : Ord, lt β α ∧ ξ α = Φ (ξ β)) ∨
      (act j (ξ α) = ξ α ∧ ((∀ β : Ord, lt β α → lt (ξ β) κ) → le (ξ α) κ)))
    (hAcc : ∀ α : Ord, Acc lt α) :
    ∀ α : Ord, lt α κ → lt (ξ α) κ ∧ act j (ξ α) = ξ α := by
  intro α
  induction hAcc α with
  | intro α _ ih =>
    intro hAlphaLt
    cases hCases α hAlphaLt with
    | inl hEqZ =>
      rw [hEqZ]
      exact ⟨hZeroLt, hFixZero⟩
    | inr hRest =>
      cases hRest with
      | inl hSucc =>
        match hSucc with
        | ⟨β, hBLtA, hEqPhi⟩ =>
          have hBLtK : lt β κ := lt_trans hBLtA hAlphaLt
          have hIH := ih β hBLtA hBLtK
          have hCl := t1_crit_phi_strict_closure lt le lt_or_eq_of_le act j κ
            hFixBelow hMovesCrit Φ addOmega hStepOmega hMinByJ hCommPhi hIH.1
          rw [hEqPhi]
          exact ⟨hCl.2.1, hCl.2.2⟩
      | inr hLim =>
        have hAllPrevLt : ∀ β : Ord, lt β α → lt (ξ β) κ :=
          fun β hBLtA => (ih β hBLtA (lt_trans hBLtA hAlphaLt)).1
        have hLeK : le (ξ α) κ := hLim.2 hAllPrevLt
        cases lt_or_eq_of_le hLeK with
        | inl hLt => exact ⟨hLt, hLim.1⟩
        | inr hEq =>
          have hFixK : act j κ = κ := by
            rw [← hEq]
            exact hLim.1
          exact False.elim (hMovesCrit hFixK)

theorem t1_crit_is_normal_fixed_point
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (ξ : Ord → Ord) (κ : Ord)
    (hBelow : ∀ α : Ord, lt α κ → lt (ξ α) κ)
    (hInfl : ∀ α : Ord, lt α κ → le α (ξ α))
    (hLimLe : (∀ α : Ord, lt α κ → le (ξ α) κ) → le (ξ κ) κ)
    (hLimGe : (∀ α : Ord, lt α κ → le α (ξ κ)) → le κ (ξ κ))
    (hMonoToK : ∀ α : Ord, lt α κ → le (ξ α) (ξ κ))
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c) :
    ξ κ = κ := by
  have hLe : le (ξ κ) κ := hLimLe (fun α hLt => le_of_lt (hBelow α hLt))
  have hGe : le κ (ξ κ) :=
    hLimGe (fun α hLt => le_trans (hInfl α hLt) (hMonoToK α hLt))
  exact le_antisymm hLe hGe

-- =========================================================================
-- Section 2: Additive `ω²`-Closure & Small-Critical-Point Refutations
-- =========================================================================

def t1_iter_add_omega {Ord : Type} (addOmega : Ord → Ord) : Nat → Ord → Ord
  | 0, α     => α
  | m + 1, α => addOmega (t1_iter_add_omega addOmega m α)

theorem t1_add_omega_mul_lt_crit
    {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (act : Map → Ord → Ord) (j : Map) (κ : Ord)
    (hFixBelow : ∀ y : Ord, lt y κ → act j y = y)
    (hMovesCrit : act j κ ≠ κ)
    (Φ addOmega : Ord → Ord)
    (hStepOmega : ∀ η : Ord, lt η κ → le (addOmega η) (Φ η))
    (hMinByJ : ∀ η : Ord, lt η κ → le (Φ η) κ)
    (hCommPhi : ∀ η : Ord, act j (Φ η) = Φ (act j η))
    {α : Ord} (hAlphaLt : lt α κ) (m : Nat) :
    lt (t1_iter_add_omega addOmega m α) κ := by
  induction m with
  | zero => exact hAlphaLt
  | succ m' ih =>
    have hCl := t1_crit_phi_strict_closure lt le lt_or_eq_of_le act j κ
      hFixBelow hMovesCrit Φ addOmega hStepOmega hMinByJ hCommPhi ih
    exact lt_of_le_of_lt hCl.1 hCl.2.1

theorem t1_add_omega_sq_le_crit
    {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (act : Map → Ord → Ord) (j : Map) (κ : Ord)
    (hFixBelow : ∀ y : Ord, lt y κ → act j y = y)
    (hMovesCrit : act j κ ≠ κ)
    (Φ addOmega addOmegaSq : Ord → Ord)
    (hStepOmega : ∀ η : Ord, lt η κ → le (addOmega η) (Φ η))
    (hMinByJ : ∀ η : Ord, lt η κ → le (Φ η) κ)
    (hCommPhi : ∀ η : Ord, act j (Φ η) = Φ (act j η))
    {α : Ord} (hAlphaLt : lt α κ)
    (hOmegaSqLub : (∀ m : Nat, le (t1_iter_add_omega addOmega m α) κ) →
      le (addOmegaSq α) κ) :
    le (addOmegaSq α) κ :=
  hOmegaSqLub (fun m =>
    le_of_lt (t1_add_omega_mul_lt_crit lt le lt_or_eq_of_le lt_of_le_of_lt
      act j κ hFixBelow hMovesCrit Φ addOmega hStepOmega hMinByJ hCommPhi hAlphaLt m))

theorem t1_refute_crit_le_phi_zero
    {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (act : Map → Ord → Ord) (j : Map) (zero κ : Ord)
    (hZeroLt : lt zero κ)
    (hFixBelow : ∀ y : Ord, lt y κ → act j y = y)
    (hMovesCrit : act j κ ≠ κ)
    (Φ addOmega : Ord → Ord)
    (hStepOmega : ∀ η : Ord, lt η κ → le (addOmega η) (Φ η))
    (hMinByJ : ∀ η : Ord, lt η κ → le (Φ η) κ)
    (hCommPhi : ∀ η : Ord, act j (Φ η) = Φ (act j η))
    (hLePhi0 : le κ (Φ zero)) :
    False := by
  have hCl := t1_crit_phi_strict_closure lt le lt_or_eq_of_le act j κ
    hFixBelow hMovesCrit Φ addOmega hStepOmega hMinByJ hCommPhi hZeroLt
  exact lt_irrefl (lt_of_lt_of_le hCl.2.1 hLePhi0)

theorem t1_refute_crit_below_omega_sq
    {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (lt_irrefl : ∀ {a : Ord}, ¬ lt a a)
    (lt_or_eq_of_le : ∀ {a b : Ord}, le a b → lt a b ∨ a = b)
    (lt_of_lt_of_le : ∀ {a b c : Ord}, lt a b → le b c → lt a c)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (act : Map → Ord → Ord) (j : Map) (zero κ : Ord)
    (hZeroLt : lt zero κ)
    (hFixBelow : ∀ y : Ord, lt y κ → act j y = y)
    (hMovesCrit : act j κ ≠ κ)
    (Φ addOmega : Ord → Ord)
    (hStepOmega : ∀ η : Ord, lt η κ → le (addOmega η) (Φ η))
    (hMinByJ : ∀ η : Ord, lt η κ → le (Φ η) κ)
    (hCommPhi : ∀ η : Ord, act j (Φ η) = Φ (act j η))
    (hSmall : ∃ m : Nat, le κ (t1_iter_add_omega addOmega m zero)) :
    False := by
  match hSmall with
  | ⟨m, hLe⟩ =>
    have hLt := t1_add_omega_mul_lt_crit lt le lt_or_eq_of_le lt_of_le_of_lt
      act j κ hFixBelow hMovesCrit Φ addOmega hStepOmega hMinByJ hCommPhi hZeroLt m
    exact lt_irrefl (lt_of_lt_of_le hLt hLe)

theorem t1_omega_sq_lt_delta
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (lt_of_le_of_lt : ∀ {a b c : Ord}, le a b → lt b c → lt a c)
    (omegaSq κ δ : Ord)
    (hOmegaSqLeK : le omegaSq κ)
    (hKLtDelta : lt κ δ) :
    lt omegaSq δ :=
  lt_of_le_of_lt hOmegaSqLeK hKLtDelta

-- =========================================================================
-- Section 3: Transfinite Minimal-Witness-Pool Disjointness
-- =========================================================================

def t1_MinAllPassPool {Ord Map : Type}
    (act : Map → Ord → Ord)
    (LocalGood : Ord → Map → Prop)
    (AllPass : Map → Prop)
    (Φ ξ : Ord → Ord)
    (α : Ord) (t : Map) : Prop :=
  LocalGood (ξ α) t ∧ AllPass t ∧ act t (Φ (ξ α)) ≠ Φ (ξ α)

theorem t1_transfinite_all_pass_pool_disjoint
    {Ord Map : Type}
    (le : Ord → Ord → Prop)
    (act : Map → Ord → Ord)
    (LocalGood : Ord → Map → Prop)
    (AllPass : Map → Prop)
    (Φ ξ : Ord → Ord)
    (hGoodFix : ∀ (η : Ord) (t : Map), LocalGood η t → ∀ y : Ord, le y η → act t y = y)
    {α β : Ord}
    (hPhiLeBeta : le (Φ (ξ α)) (ξ β))
    (t : Map) :
    ¬ (t1_MinAllPassPool act LocalGood AllPass Φ ξ α t ∧
       t1_MinAllPassPool act LocalGood AllPass Φ ξ β t) := by
  intro hBoth
  have hFix : act t (Φ (ξ α)) = Φ (ξ α) :=
    hGoodFix (ξ β) t hBoth.2.1 (Φ (ξ α)) hPhiLeBeta
  exact hBoth.1.2.2 hFix

theorem t1_all_pass_disjoint_from_fin_prefix_pool
    {Ord Map : Type}
    (lt le : Ord → Ord → Prop)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (act : Map → Ord → Ord)
    (LocalGood : Ord → Map → Prop)
    (AllPass : Map → Prop)
    (PassFin : Nat → Map → Prop)
    (Φ ξ : Ord → Ord)
    (xFin : Nat → Ord → Ord)
    (hGoodFix : ∀ (η : Ord) (t : Map), LocalGood η t → ∀ y : Ord, le y η → act t y = y)
    {α β : Ord} {M : Nat}
    (hFinLtPhi : lt (xFin M (ξ α)) (Φ (ξ α)))
    (hPhiLeBeta : le (Φ (ξ α)) (ξ β))
    (t : Map)
    (hInAllPass : t1_MinAllPassPool act LocalGood AllPass Φ ξ β t)
    (hInFin : LocalGood (ξ α) t ∧ PassFin M t ∧ act t (xFin M (ξ α)) ≠ xFin M (ξ α)) :
    False := by
  have hLeBeta : le (xFin M (ξ α)) (ξ β) :=
    le_trans (le_of_lt hFinLtPhi) hPhiLeBeta
  have hFix : act t (xFin M (ξ α)) = xFin M (ξ α) :=
    hGoodFix (ξ β) t hInAllPass.1 (xFin M (ξ α)) hLeBeta
  exact hInFin.2.2 hFix

end Wave47Gen141T1

-- ============================================================================
-- SECTION 2 (Role B / LW-432 — 74th Audit Report):
-- Critical-Limit Breakdown at lambda = crit(j) & CNF Model Below omega^{omega+1}
-- ============================================================================

namespace Wave47Gen141T2

/-!
  Wave 47 Gen-141 (`v2.36.0-gen141`, `LW-432` — 74th Adversarial Audit Report).
  Role B: Adversarial Prosecutor & Countermodeler on Top-Ceiling C (`ZF + rBC(δ) + UA_wf`).

  Domain: Ordinals `< ω^{ω+1}` represented as `(a, poly) : Nat × List Nat`
  denoting `ω^ω · a + ∑_{e ∈ poly} ω^e` (with `NonInc poly` for canonical CNF).

  Zero imports, zero axioms (`[]` across `env.constants.map₁` and `env.constants.map₂`).
-/

-- ============================================================================
-- Helper Nat utilities (zero axioms, propext-free)
-- ============================================================================

theorem nat_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a :=
  match Nat.lt_or_ge a b with
  | Or.inl h => Or.inl h
  | Or.inr h => Or.inr h

theorem nat_not_lt_of_ge {a b : Nat} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => Nat.lt_irrefl b (Nat.lt_of_le_of_lt h hlt)

def shiftNat (r a : Nat) : Nat :=
  if a < r then a else a + 1

theorem shiftNat_lt_eq {r a : Nat} (h : a < r) : shiftNat r a = a :=
  if_pos h

theorem shiftNat_ge_eq {r a : Nat} (h : r ≤ a) : shiftNat r a = a + 1 :=
  if_neg (nat_not_lt_of_ge h)

theorem shiftNat_strictMono (r : Nat) {a b : Nat} (h : a < b) :
    shiftNat r a < shiftNat r b :=
  match nat_lt_or_ge a r, nat_lt_or_ge b r with
  | Or.inl ha, Or.inl hb =>
      Eq.subst (motive := fun m => m < shiftNat r b) (Eq.symm (shiftNat_lt_eq ha))
        (Eq.subst (motive := fun m => a < m) (Eq.symm (shiftNat_lt_eq hb)) h)
  | Or.inl ha, Or.inr hb =>
      Eq.subst (motive := fun m => m < shiftNat r b) (Eq.symm (shiftNat_lt_eq ha))
        (Eq.subst (motive := fun m => a < m) (Eq.symm (shiftNat_ge_eq hb))
          (Nat.lt_trans h (Nat.lt_succ_self b)))
  | Or.inr ha, Or.inl hb =>
      False.elim (Nat.lt_irrefl r (Nat.lt_of_le_of_lt (Nat.le_trans ha (Nat.le_of_lt h)) hb))
  | Or.inr ha, Or.inr hb =>
      Eq.subst (motive := fun m => m < shiftNat r b) (Eq.symm (shiftNat_ge_eq ha))
        (Eq.subst (motive := fun m => a + 1 < m) (Eq.symm (shiftNat_ge_eq hb)) (Nat.succ_lt_succ h))

-- ============================================================================
-- Part 1: Ordinal Representation `< ω^{ω+1}` & Canonical Operations
-- ============================================================================

/-- Non-increasing list of finite exponents (canonical Cantor normal form `< ω^ω`). -/
def headLe (x : Nat) : List Nat → Prop
  | [] => True
  | y :: _ => y ≤ x

def NonInc : List Nat → Prop
  | [] => True
  | x :: xs => headLe x xs ∧ NonInc xs

/-- Strict lexicographic order on exponent lists. -/
def polyLt : List Nat → List Nat → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ polyLt xs ys)

theorem polyLt_irrefl : ∀ p : List Nat, ¬ polyLt p p
  | [], h => h
  | _ :: _, Or.inl h => Nat.lt_irrefl _ h
  | _ :: xs, Or.inr ⟨_, h⟩ => polyLt_irrefl xs h

/-- Ordinals `< ω^{ω+1}`: `(a, poly)` encodes `ω^ω · a + ∑_{e ∈ poly} ω^e`. -/
def Ord : Type := Nat × List Nat

/-- Strict order on `Ord`. -/
def ordLt (x y : Ord) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ polyLt x.2 y.2)

/-- Weak order on `Ord`. -/
def ordLe (x y : Ord) : Prop :=
  x = y ∨ ordLt x y

theorem ordLt_irrefl (x : Ord) : ¬ ordLt x x :=
  fun h => match h with
  | Or.inl h1 => Nat.lt_irrefl x.1 h1
  | Or.inr ⟨_, h2⟩ => polyLt_irrefl x.2 h2

def zeroOrd : Ord := (0, [])

def critOrd (k : Nat) : Ord := (k, [])

def succOrd (x : Ord) : Ord := (x.1, x.2 ++ [0])

def filterPos : List Nat → List Nat
  | [] => []
  | 0 :: xs => filterPos xs
  | (n + 1) :: xs => (n + 1) :: filterPos xs

def mapSucc : List Nat → List Nat
  | [] => []
  | n :: xs => (n + 1) :: mapSucc xs

/-- `phiStar (a, p) = (a, filterPos p ++ [1])` models `η ↦ η + ω`. -/
def phiStar (x : Ord) : Ord := (x.1, filterPos x.2 ++ [1])

/-- `xi (a, p) = (a, mapSucc p)` models exact left ordinal multiplication `ω · α`. -/
def xi (x : Ord) : Ord := (x.1, mapSucc x.2)

theorem filterPos_mapSucc : ∀ p : List Nat, filterPos (mapSucc p) = mapSucc p
  | [] => rfl
  | n :: xs => congrArg (fun rest => (n + 1) :: rest) (filterPos_mapSucc xs)

theorem mapSucc_append : ∀ p q : List Nat, mapSucc (p ++ q) = mapSucc p ++ mapSucc q
  | [], _ => rfl
  | n :: xs, q => congrArg (fun rest => (n + 1) :: rest) (mapSucc_append xs q)

theorem mapSucc_strictMono : ∀ p q : List Nat, polyLt p q → polyLt (mapSucc p) (mapSucc q)
  | [], [], h => h
  | [], _ :: _, _ => True.intro
  | _ :: _, [], h => h
  | _ :: _, _ :: _, Or.inl hlt => Or.inl (Nat.succ_lt_succ hlt)
  | _ :: xs, _ :: ys, Or.inr ⟨heq, hrest⟩ =>
      Or.inr ⟨congrArg Nat.succ heq, mapSucc_strictMono xs ys hrest⟩

theorem xi_zero : xi zeroOrd = zeroOrd := rfl

/-- Exact successor law of the tower: `ξ_{α + 1} = Φ^*(ξ_α)` for ALL `α < ω^{ω+1}`. -/
theorem xi_succ_eq_phiStar_xi (x : Ord) : xi (succOrd x) = phiStar (xi x) :=
  congrArg (fun p => (x.1, p))
    (Eq.trans (mapSucc_append x.2 [0])
              (congrArg (fun p => p ++ [1]) (Eq.symm (filterPos_mapSucc x.2))))

theorem xi_strictMono {x y : Ord} (h : ordLt x y) : ordLt (xi x) (xi y) :=
  match h with
  | Or.inl h1 => Or.inl h1
  | Or.inr ⟨h1, h2⟩ => Or.inr ⟨h1, mapSucc_strictMono x.2 y.2 h2⟩

theorem xi_fixes_critOrd (k : Nat) : xi (critOrd k) = critOrd k := rfl

/-- Sharpness of the `ω^ω` floor: EVERY non-zero ordinal `< ω^ω` is strictly moved by `ξ`
    (so no `κ ∈ (0, ω^ω)` satisfies `ω · κ = κ`). -/
theorem xi_strictly_moves_below_omegaOmega (e : Nat) (es : List Nat) :
    ordLt (0, e :: es) (xi (0, e :: es)) :=
  Or.inr ⟨rfl, Or.inl (Nat.lt_succ_self e)⟩

-- ============================================================================
-- Part 2: Cofinal Embedding Family `jMap k` (`crit_k = ω^ω · k`) & Limit Escape
-- ============================================================================

/-- Embedding `jMap k` with critical point `critOrd k = (k, []) = ω^ω · k`. -/
def jMap (k : Nat) (x : Ord) : Ord :=
  (shiftNat k x.1, x.2)

theorem jMap_strictMono (k : Nat) {x y : Ord} (h : ordLt x y) :
    ordLt (jMap k x) (jMap k y) :=
  match h with
  | Or.inl h1 => Or.inl (shiftNat_strictMono k h1)
  | Or.inr ⟨h1, h2⟩ => Or.inr ⟨congrArg (shiftNat k) h1, h2⟩

/-- Fixes `[0, critOrd k)` pointwise. -/
theorem jMap_fixes_below_crit (k : Nat) {x : Ord} (hx : ordLt x (critOrd k)) :
    jMap k x = x :=
  match hx with
  | Or.inl h1 => congrArg (fun m => (m, x.2)) (shiftNat_lt_eq h1)
  | Or.inr ⟨_, h2⟩ =>
      match x.2, h2 with
      | [], hf => False.elim hf
      | _ :: _, hf => False.elim hf

/-- Moves `critOrd k` strictly upward: `jMap k (k, []) = (k + 1, [])`. -/
theorem jMap_moves_crit (k : Nat) :
    ordLt (critOrd k) (jMap k (critOrd k)) :=
  Or.inl (Eq.subst (motive := fun m => k < m) (Eq.symm (shiftNat_ge_eq (Nat.le_refl k))) (Nat.lt_succ_self k))

/-- Universal Zero-Fixity Gap (`LeastRankBerkeley`): `Fix(jMap k) ∩ [critOrd k, ω^{ω+1}) = ∅`. -/
theorem jMap_zero_fixity_gap (k : Nat) {x : Ord} (hx : ordLe (critOrd k) x) :
    ordLt x (jMap k x) :=
  have hge : k ≤ x.1 :=
    match hx with
    | Or.inl heq => Eq.subst (motive := fun m => k ≤ m) (congrArg Prod.fst heq) (Nat.le_refl k)
    | Or.inr (Or.inl hlt) => Nat.le_of_lt hlt
    | Or.inr (Or.inr ⟨heq, _⟩) => Eq.subst (motive := fun m => k ≤ m) heq (Nat.le_refl k)
  Or.inl (Eq.subst (motive := fun m => x.1 < m) (Eq.symm (shiftNat_ge_eq hge)) (Nat.lt_succ_self x.1))

theorem jMap_no_fix_in_gap (k : Nat) {x : Ord} (hx : ordLe (critOrd k) x) :
    jMap k x ≠ x :=
  fun heq => ordLt_irrefl x (Eq.subst (motive := fun z => ordLt x z) heq (jMap_zero_fixity_gap k hx))

/-- Exact commutation with both `Φ^*` and the transfinite tower `ξ`. -/
theorem jMap_commutes_phiStar (k : Nat) (x : Ord) :
    jMap k (phiStar x) = phiStar (jMap k x) := rfl

theorem jMap_commutes_xi (k : Nat) (x : Ord) :
    jMap k (xi x) = xi (jMap k x) := rfl

/-- Sub-critical validity: for every `α < critOrd k`, `jMap k` fixes `ξ_α` and `ξ_α < critOrd k`. -/
theorem subcrit_xi_below_and_fixed (k : Nat) {α : Ord} (hα : ordLt α (critOrd k)) :
    ordLt (xi α) (critOrd k) ∧ jMap k (xi α) = xi α :=
  have hxi : ordLt (xi α) (critOrd k) := xi_strictMono hα
  ⟨hxi, jMap_fixes_below_crit k hxi⟩

/-- Exact Limit-Step Breakdown at `λ = critOrd k = ω^ω · k`:
    `ξ_κ = κ`, yet `jMap k (ξ_κ) = ξ_{jMap k κ} > κ = ξ_κ` (strict inequality `ξ_κ < κ` fails!). -/
theorem crit_limit_breakdown (k : Nat) :
    xi (critOrd k) = critOrd k ∧
    jMap k (xi (critOrd k)) = xi (jMap k (critOrd k)) ∧
    ordLt (xi (critOrd k)) (jMap k (xi (critOrd k))) :=
  ⟨xi_fixes_critOrd k,
   jMap_commutes_xi k (critOrd k),
   jMap_moves_crit k⟩

/-- Post-critical harmony: for every `α ≥ critOrd k`, `jMap k (ξ_α) = ξ_{jMap k α} > ξ_α`. -/
theorem postcrit_xi_moved (k : Nat) {α : Ord} (hα : ordLe (critOrd k) α) :
    jMap k (xi α) = xi (jMap k α) ∧ ordLt (xi α) (jMap k (xi α)) :=
  have hle : ordLe (critOrd k) (xi α) :=
    match hα with
    | Or.inl heq => Or.inl (congrArg xi heq)
    | Or.inr hlt => Or.inr (xi_strictMono hlt)
  ⟨jMap_commutes_xi k α, jMap_zero_fixity_gap k hle⟩

/-- Master Synthesis Theorem for `LW-432` (74th Adversarial Audit Report). -/
theorem gen141_roleB_master_synthesis :
    (xi zeroOrd = zeroOrd) ∧
    (∀ x : Ord, xi (succOrd x) = phiStar (xi x)) ∧
    (∀ e : Nat, ∀ es : List Nat, ordLt (0, e :: es) (xi (0, e :: es))) ∧
    (∀ k : Nat, ∀ x : Ord, ordLe (critOrd k) x → jMap k x ≠ x) ∧
    (∀ k : Nat, ∀ x : Ord, jMap k (phiStar x) = phiStar (jMap k x) ∧
                           jMap k (xi x) = xi (jMap k x)) ∧
    (∀ k : Nat, ∀ α : Ord, ordLt α (critOrd k) →
      ordLt (xi α) (critOrd k) ∧ jMap k (xi α) = xi α) ∧
    (∀ k : Nat, xi (critOrd k) = critOrd k ∧
      ordLt (xi (critOrd k)) (jMap k (xi (critOrd k)))) :=
  ⟨xi_zero,
   xi_succ_eq_phiStar_xi,
   xi_strictly_moves_below_omegaOmega,
   fun k _ hx => jMap_no_fix_in_gap k hx,
   fun k x => ⟨jMap_commutes_phiStar k x, jMap_commutes_xi k x⟩,
   fun k _ hα => subcrit_xi_below_and_fixed k hα,
   fun k => ⟨(crit_limit_breakdown k).1, (crit_limit_breakdown k).2.2⟩⟩

end Wave47Gen141T2

-- ============================================================================
-- SECTION 3 (Role C / LW-433 — Constructive CNF omega^omega Floor Kernel):
-- Multiplicative omega-Absorption & Refutation of crit(j) < omega^omega
-- ============================================================================

/-
  Wave 47 Gen-141 — Role C (`LW-433`, `v2.36.0-gen141`)
  Campaign 4 Phase 3 Round 7 on Top-Ceiling C (`ZF + rBC(δ) + UA_wf`).

  Zero-Wrapper Constructive Critical-Point `Φ^*`-Closure,
  Concrete Zero-Axiom Cantor Normal Form Calculus Below `ω^{ω+1}`,
  & Finite-Power Exponential Escalation (`∀ n, ω^n < κ`, Refuting `κ < ω^ω → False`).

  Strictly standalone, zero axioms (`[]`), zero toy wrapper types.
-/

namespace Wave47Gen141T3

/-! ### Part 0: Pure Constructive `Nat`, `Bool` & `List` Helpers (Zero Axioms) -/

private def t3_natLtB : Nat → Nat → Bool
  | _, 0 => false
  | 0, Nat.succ _ => true
  | Nat.succ a, Nat.succ b => t3_natLtB a b

private theorem t3_natLtB_irrefl : ∀ a : Nat, t3_natLtB a a = false
  | 0 => rfl
  | Nat.succ a => t3_natLtB_irrefl a

private theorem t3_natLtB_self_succ : ∀ a : Nat, t3_natLtB a (Nat.succ a) = true
  | 0 => rfl
  | Nat.succ a => t3_natLtB_self_succ a

private theorem t3_natLtB_eq_of_both_false :
    ∀ {a b : Nat}, t3_natLtB a b = false → t3_natLtB b a = false → a = b
  | 0, 0, _, _ => rfl
  | 0, Nat.succ _, h, _ => nomatch h
  | Nat.succ _, 0, _, h => nomatch h
  | Nat.succ _, Nat.succ _, h1, h2 =>
    congrArg Nat.succ (t3_natLtB_eq_of_both_false h1 h2)

private theorem t3_natLtB_trans :
    ∀ (a b c : Nat), t3_natLtB a b = true → t3_natLtB b c = true → t3_natLtB a c = true
  | 0, 0, _, h1, _ => nomatch h1
  | Nat.succ _, 0, _, h1, _ => nomatch h1
  | 0, Nat.succ _, 0, _, h2 => nomatch h2
  | Nat.succ _, Nat.succ _, 0, _, h2 => nomatch h2
  | 0, Nat.succ _, Nat.succ _, _, _ => rfl
  | Nat.succ a, Nat.succ b, Nat.succ c, h1, h2 => t3_natLtB_trans a b c h1 h2

private theorem t3_nat_exists_add_of_le :
    ∀ {r s : Nat}, Nat.le r s → ∃ d : Nat, s = Nat.add r d
  | _, _, Nat.le.refl => ⟨0, rfl⟩
  | _, _, Nat.le.step h =>
    let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
    ⟨Nat.succ d, congrArg Nat.succ hd⟩

private theorem t3_nat_not_succ_le_zero {n : Nat} (h : Nat.le (Nat.succ n) 0) : False := by
  let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
  exact Nat.noConfusion (hd.trans (Nat.succ_add n d))

private def t3_append {α : Type} : List α → List α → List α
  | [], L2 => L2
  | x :: xs, L2 => x :: t3_append xs L2

/-! ### Part I: Abstract Polymorphic Critical-Point `Φ^*`-Closure & Tower Law -/

/-- Constructive `Nat`-indexed `Phi`-iterate tower starting from `z0`. -/
def t3_tower {Ord : Type} (Phi : Ord → Ord) (z0 : Ord) : Nat → Ord
  | 0 => z0
  | Nat.succ k => Phi (t3_tower Phi z0 k)

/--
  **Theorem 1a (`t3_crit_strict_phi_closure`)**:
  If `j` fixes `[0, κ)`, moves `κ`, commutes with `Phi`, and `Phi η ≤ κ` for every
  `η < κ` (`lt (Phi η) κ ∨ Phi η = κ`), then `∀ η < κ, lt (Phi η) κ` strictly.
-/
theorem t3_crit_strict_phi_closure {Ord : Type}
    (lt : Ord → Ord → Prop)
    (j Phi : Ord → Ord)
    (κ : Ord)
    (h_fix_below : ∀ x : Ord, lt x κ → j x = x)
    (h_move_k : j κ ≠ κ)
    (h_comm : ∀ x : Ord, j (Phi x) = Phi (j x))
    (h_min_le : ∀ η : Ord, lt η κ → lt (Phi η) κ ∨ Phi η = κ) :
    ∀ η : Ord, lt η κ → lt (Phi η) κ := by
  intro η hη
  match h_min_le η hη with
  | Or.inl hlt => exact hlt
  | Or.inr heq =>
    have h_j_phi : j (Phi η) = Phi η :=
      (h_comm η).trans (congrArg Phi (h_fix_below η hη))
    exact False.elim (h_move_k (Eq.rec (motive := fun z _ => j z = z) h_j_phi heq))

/--
  **Theorem 1b (`t3_tower_below_crit_and_fixed`)**:
  For the `Nat`-indexed iterate tower `t3_tower Phi z0` starting below `κ`,
  every finite iterate stays strictly below `κ` and is fixed by `j`.
-/
theorem t3_tower_below_crit_and_fixed {Ord : Type}
    (lt : Ord → Ord → Prop)
    (j Phi : Ord → Ord)
    (z0 κ : Ord)
    (h_z0_lt : lt z0 κ)
    (h_fix_below : ∀ x : Ord, lt x κ → j x = x)
    (h_move_k : j κ ≠ κ)
    (h_comm : ∀ x : Ord, j (Phi x) = Phi (j x))
    (h_min_le : ∀ η : Ord, lt η κ → lt (Phi η) κ ∨ Phi η = κ) :
    ∀ n : Nat, lt (t3_tower Phi z0 n) κ ∧ j (t3_tower Phi z0 n) = t3_tower Phi z0 n := by
  have h_strict := t3_crit_strict_phi_closure lt j Phi κ h_fix_below h_move_k h_comm h_min_le
  intro n
  induction n with
  | zero => exact ⟨h_z0_lt, h_fix_below z0 h_z0_lt⟩
  | succ k ih =>
    have h_lt : lt (Phi (t3_tower Phi z0 k)) κ := h_strict (t3_tower Phi z0 k) ih.1
    exact ⟨h_lt, h_fix_below (Phi (t3_tower Phi z0 k)) h_lt⟩

/-! ### Part II: Concrete Zero-Axiom CNF Calculus Below `ω^{ω+1}` -/

/-- Concrete Cantor Normal Form below `ω^{ω+1}`: `(a, exps)` denotes `ω^ω · a + ∑_{e ∈ exps} ω^e`. -/
abbrev t3_CNF : Type := Nat × List Nat

/-- Non-increasing exponent list predicate for canonical CNFs. -/
def t3_NonInc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => Nat.le b a ∧ t3_NonInc (b :: rest)

private theorem t3_nonInc_tail {a : Nat} {xs : List Nat} (h : t3_NonInc (a :: xs)) :
    t3_NonInc xs :=
  match xs, h with
  | [], _ => True.intro
  | _ :: _, ⟨_, ht⟩ => ht

/-- Lexicographic strict boolean order on exponent lists. -/
def t3_listLtB : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    match t3_natLtB x y with
    | true => true
    | false =>
      match t3_natLtB y x with
      | true => false
      | false => t3_listLtB xs ys

theorem t3_listLtB_irrefl : ∀ xs : List Nat, t3_listLtB xs xs = false
  | [] => rfl
  | x :: xs => by
    dsimp only [t3_listLtB]
    rw [t3_natLtB_irrefl x]
    exact t3_listLtB_irrefl xs

theorem t3_listLtB_trans :
    ∀ {xs ys zs : List Nat}, t3_listLtB xs ys = true → t3_listLtB ys zs = true → t3_listLtB xs zs = true
  | [], [], _, h1, _ => nomatch h1
  | _ :: _, [], _, h1, _ => nomatch h1
  | [], _ :: _, [], _, h2 => nomatch h2
  | _ :: _, _ :: _, [], _, h2 => nomatch h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    dsimp only [t3_listLtB] at h1 h2 ⊢
    cases hxy : t3_natLtB x y with
    | true =>
      rw [hxy] at h1
      cases hyz : t3_natLtB y z with
      | true =>
        rw [t3_natLtB_trans x y z hxy hyz]
      | false =>
        rw [hyz] at h2
        cases hzy : t3_natLtB z y with
        | true => rw [hzy] at h2; exact nomatch h2
        | false =>
          have hy_eq_z : y = z := t3_natLtB_eq_of_both_false hyz hzy
          rw [hy_eq_z.symm, hxy]
    | false =>
      rw [hxy] at h1
      cases hyx : t3_natLtB y x with
      | true => rw [hyx] at h1; exact nomatch h1
      | false =>
        rw [hyx] at h1
        have hx_eq_y : x = y := t3_natLtB_eq_of_both_false hxy hyx
        rw [hx_eq_y]
        cases hyz : t3_natLtB y z with
        | true => rfl
        | false =>
          rw [hyz] at h2
          cases hzy : t3_natLtB z y with
          | true => rw [hzy] at h2; exact nomatch h2
          | false =>
            rw [hzy] at h2
            exact t3_listLtB_trans h1 h2

/-- Lexicographic strict boolean order on `t3_CNF`. -/
def t3_cnfLtB (p q : t3_CNF) : Bool :=
  match t3_natLtB p.1 q.1 with
  | true => true
  | false =>
    match t3_natLtB q.1 p.1 with
    | true => false
    | false => t3_listLtB p.2 q.2

theorem t3_cnfLtB_irrefl (p : t3_CNF) : t3_cnfLtB p p = false := by
  dsimp only [t3_cnfLtB]
  rw [t3_natLtB_irrefl p.1]
  exact t3_listLtB_irrefl p.2

theorem t3_cnfLtB_trans {p q r : t3_CNF}
    (h1 : t3_cnfLtB p q = true) (h2 : t3_cnfLtB q r = true) :
    t3_cnfLtB p r = true := by
  dsimp only [t3_cnfLtB] at h1 h2 ⊢
  cases hpq : t3_natLtB p.1 q.1 with
  | true =>
    cases hqr : t3_natLtB q.1 r.1 with
    | true => rw [t3_natLtB_trans p.1 q.1 r.1 hpq hqr]
    | false =>
      rw [hqr] at h2
      cases hrq : t3_natLtB r.1 q.1 with
      | true => rw [hrq] at h2; exact nomatch h2
      | false =>
        have hq_eq_r : q.1 = r.1 := t3_natLtB_eq_of_both_false hqr hrq
        rw [hq_eq_r.symm, hpq]
  | false =>
    rw [hpq] at h1
    cases hqp : t3_natLtB q.1 p.1 with
    | true => rw [hqp] at h1; exact nomatch h1
    | false =>
      rw [hqp] at h1
      have hp_eq_q : p.1 = q.1 := t3_natLtB_eq_of_both_false hpq hqp
      rw [hp_eq_q]
      cases hqr : t3_natLtB q.1 r.1 with
      | true => rfl
      | false =>
        rw [hqr] at h2
        cases hrq : t3_natLtB r.1 q.1 with
        | true => rw [hrq] at h2; exact nomatch h2
        | false =>
          rw [hrq] at h2
          exact t3_listLtB_trans h1 h2

/-- `ω^n` as a concrete CNF below `ω^ω = (1, [])`. -/
def t3_omegaPow (n : Nat) : t3_CNF := (0, [n])

/-- `ω^ω` as a concrete CNF. -/
def t3_omegaOmega : t3_CNF := (1, [])

/-- Filters exponents `≥ 1` for ordinal `+ ω`. -/
def t3_filterGe1 : List Nat → List Nat
  | [] => []
  | 0 :: xs => t3_filterGe1 xs
  | Nat.succ e :: xs => Nat.succ e :: t3_filterGe1 xs

/-- Concrete ordinal right addition `η + ω`. -/
def t3_addOmega (p : t3_CNF) : t3_CNF := (p.1, t3_append (t3_filterGe1 p.2) [1])

/-- Increments every exponent in a list for left multiplication by `ω`. -/
def t3_mapSucc : List Nat → List Nat
  | [] => []
  | e :: es => Nat.succ e :: t3_mapSucc es

/-- Concrete ordinal left multiplication `ω · α`. -/
def t3_mulOmega (p : t3_CNF) : t3_CNF := (p.1, t3_mapSucc p.2)

/-- Repeats exponent `n` exactly `m` times (`ω^n · m`). -/
def t3_rep : Nat → Nat → List Nat
  | 0, _ => []
  | Nat.succ m, n => n :: t3_rep m n

private theorem t3_nonInc_zeros_filterGe1 :
    ∀ xs : List Nat, t3_NonInc (0 :: xs) → t3_filterGe1 xs = []
  | [], _ => rfl
  | 0 :: rest, ⟨_, ht⟩ => t3_nonInc_zeros_filterGe1 rest ht
  | Nat.succ _ :: _, ⟨hle, _⟩ => False.elim (t3_nat_not_succ_le_zero hle)

private theorem t3_listLtB_addOmega :
    ∀ xs : List Nat, t3_NonInc xs → t3_listLtB xs (t3_append (t3_filterGe1 xs) [1]) = true
  | [], _ => rfl
  | 0 :: xs, hni => by
    have hf : t3_filterGe1 xs = [] := t3_nonInc_zeros_filterGe1 xs hni
    dsimp only [t3_filterGe1]
    rw [hf]
    rfl
  | Nat.succ e :: xs, hni => by
    dsimp only [t3_filterGe1, t3_append, t3_listLtB]
    rw [t3_natLtB_irrefl (Nat.succ e)]
    exact t3_listLtB_addOmega xs (t3_nonInc_tail hni)

/--
  **Theorem 2a (`t3_addOmega_strict_step`)**:
  For every canonical CNF `x`, `x < x + ω`.
-/
theorem t3_addOmega_strict_step (x : t3_CNF) (hni : t3_NonInc x.2) :
    t3_cnfLtB x (t3_addOmega x) = true := by
  dsimp only [t3_cnfLtB, t3_addOmega]
  rw [t3_natLtB_irrefl x.1]
  exact t3_listLtB_addOmega x.2 hni

private theorem t3_cnfLtB_zero_cons_succ (e : Nat) (es ds : List Nat) :
    t3_cnfLtB (0, e :: es) (0, Nat.succ e :: ds) = true := by
  dsimp only [t3_cnfLtB, t3_listLtB]
  rw [t3_natLtB_irrefl 0, t3_natLtB_self_succ e]

/--
  **Theorem 2b (`t3_mulOmega_omegaPow_shift`)**:
  `ω · ω^n = ω^{n+1}` and `ω^n < ω · ω^n`.
-/
theorem t3_mulOmega_omegaPow_shift (n : Nat) :
    t3_mulOmega (t3_omegaPow n) = t3_omegaPow (Nat.succ n) ∧
    t3_cnfLtB (t3_omegaPow n) (t3_mulOmega (t3_omegaPow n)) = true :=
  ⟨rfl, t3_cnfLtB_zero_cons_succ n [] []⟩

/--
  **Theorem 2c (`t3_no_sub_omega_omega_fixed_point`)**:
  No non-zero ordinal `< ω^ω` is fixed by left multiplication `ω · (-)`,
  while `ω^ω = (1, [])` IS fixed (`t3_mulOmega (1, []) = (1, [])`).
-/
theorem t3_no_sub_omega_omega_fixed_point :
    (∀ (e : Nat) (es : List Nat),
      t3_cnfLtB (0, e :: es) (t3_mulOmega (0, e :: es)) = true ∧
      t3_mulOmega (0, e :: es) ≠ (0, e :: es)) ∧
    t3_mulOmega t3_omegaOmega = t3_omegaOmega := by
  refine ⟨?_, rfl⟩
  intro e es
  have hlt : t3_cnfLtB (0, e :: es) (t3_mulOmega (0, e :: es)) = true :=
    t3_cnfLtB_zero_cons_succ e es (t3_mapSucc es)
  have hne : t3_mulOmega (0, e :: es) ≠ (0, e :: es) := fun heq => by
    have hbad : t3_cnfLtB (0, e :: es) (0, e :: es) = true :=
      Eq.rec (motive := fun z _ => t3_cnfLtB (0, e :: es) z = true) hlt heq
    exact Bool.noConfusion (hbad.symm.trans (t3_cnfLtB_irrefl (0, e :: es)))
  exact ⟨hlt, hne⟩

private theorem t3_nat_one_le_succ : ∀ x : Nat, Nat.le 1 (Nat.succ x)
  | 0 => Nat.le.refl
  | Nat.succ x => Nat.le.step (t3_nat_one_le_succ x)

/--
  **Theorem 2d (`t3_all_finite_omega_powers_below_crit`)**:
  Any positive `κ : t3_CNF` closed under `+ ω`, closed under `η ↦ η + ω^n`
  at each `ω^n < κ` (`t3_rep m n → t3_rep (m + 1) n`), closed under finite-exponent
  suprema, and not equal to any `ω^{n+1}` satisfies:
  (i) `∀ n : Nat, t3_omegaPow n < κ`,
  (ii) `Nat.le 1 κ.1` (i.e., `ω^ω ≤ κ`), and
  (iii) `t3_cnfLtB κ t3_omegaOmega = true → False`.
-/
theorem t3_all_finite_omega_powers_below_crit
    (κ : t3_CNF)
    (h_pos : t3_cnfLtB (0, []) κ = true)
    (h_add_closed : ∀ η : t3_CNF, t3_cnfLtB η κ = true → t3_cnfLtB (t3_addOmega η) κ = true)
    (h_rep_step : ∀ (n m : Nat),
      t3_cnfLtB (0, t3_rep m n) κ = true → t3_cnfLtB (0, t3_rep (Nat.succ m) n) κ = true)
    (h_sup_closed : ∀ n : Nat,
      (∀ m : Nat, t3_cnfLtB (0, t3_rep m n) κ = true) →
      t3_cnfLtB (t3_omegaPow (Nat.succ n)) κ = true ∨ t3_omegaPow (Nat.succ n) = κ)
    (h_not_pow : ∀ n : Nat, t3_omegaPow (Nat.succ n) ≠ κ) :
    (∀ n : Nat, t3_cnfLtB (t3_omegaPow n) κ = true) ∧
    (Nat.le 1 κ.1) ∧
    (t3_cnfLtB κ t3_omegaOmega = true → False) := by
  have h_pow1 : t3_cnfLtB (t3_omegaPow 1) κ = true := h_add_closed (0, []) h_pos
  have h_pow0 : t3_cnfLtB (t3_omegaPow 0) κ = true :=
    t3_cnfLtB_trans (t3_cnfLtB_zero_cons_succ 0 [] []) h_pow1
  have h_all : ∀ n : Nat, t3_cnfLtB (t3_omegaPow n) κ = true := by
    intro n
    induction n with
    | zero => exact h_pow0
    | succ k _ =>
      have h_reps : ∀ m : Nat, t3_cnfLtB (0, t3_rep m k) κ = true := by
        intro m
        induction m with
        | zero => exact h_pos
        | succ m' ihm => exact h_rep_step k m' ihm
      match h_sup_closed k h_reps with
      | Or.inl hlt => exact hlt
      | Or.inr heq => exact False.elim (h_not_pow k heq)
  have h_ge_one : Nat.le 1 κ.1 := by
    cases hk1 : κ.1 with
    | zero =>
      cases hk2 : κ.2 with
      | nil =>
        have hbad : t3_cnfLtB (0, []) (0, []) = true := by
          have := h_pos
          rw [show κ = (0, []) from Prod.ext hk1 hk2] at this
          exact this
        exact False.elim (Bool.noConfusion (hbad.symm.trans (t3_cnfLtB_irrefl (0, []))))
      | cons e es =>
        have h_lt_succ : t3_cnfLtB κ (t3_omegaPow (Nat.succ e)) = true := by
          rw [show κ = (0, e :: es) from Prod.ext hk1 hk2]
          exact t3_cnfLtB_zero_cons_succ e es []
        have hbad : t3_cnfLtB (t3_omegaPow (Nat.succ e)) (t3_omegaPow (Nat.succ e)) = true :=
          t3_cnfLtB_trans (h_all (Nat.succ e)) h_lt_succ
        exact False.elim (Bool.noConfusion (hbad.symm.trans (t3_cnfLtB_irrefl (t3_omegaPow (Nat.succ e)))))
    | succ a => exact t3_nat_one_le_succ a
  have h_not_lt_oo : t3_cnfLtB κ t3_omegaOmega = true → False := fun hlt => by
    have hk0 : κ.1 = 0 := by
      cases hk1 : κ.1 with
      | zero => rfl
      | succ a =>
        dsimp only [t3_cnfLtB, t3_omegaOmega] at hlt
        rw [hk1] at hlt
        have h_f1 : t3_natLtB (Nat.succ a) 1 = false := by
          cases a <;> rfl
        rw [h_f1] at hlt
        cases h_1 : t3_natLtB 1 (Nat.succ a) with
        | true => rw [h_1] at hlt; exact nomatch hlt
        | false =>
          rw [h_1] at hlt
          dsimp only [t3_listLtB] at hlt
          cases hκ2 : κ.2 with
          | nil => rw [hκ2] at hlt; exact nomatch hlt
          | cons _ _ => rw [hκ2] at hlt; exact nomatch hlt
    exact t3_nat_not_succ_le_zero (Eq.rec (motive := fun x _ => Nat.le 1 x) h_ge_one hk0)
  exact ⟨h_all, h_ge_one, h_not_lt_oo⟩

/-! ### Part III: Master Synthesis Kernel (`LW-433`) -/

/--
  **Theorem 3 (`t3_lw433_gen141_omega_to_omega_crit_floor_master_kernel`)**:
  Unified zero-axiom synthesis packaging:
  (i) abstract polymorphic strict `Φ^*`-closure below `κ`,
  (ii) `x < x + ω` and `ω · ω^n = ω^{n+1}` on concrete CNFs,
  (iii) no non-zero fixed point of `ω · (-)` below `ω^ω` (exact least fixed point `ω^ω`),
  (iv) `∀ n, ω^n < κ` and `κ < ω^ω → False`.
-/
theorem t3_lw433_gen141_omega_to_omega_crit_floor_master_kernel :
    (∀ {Ord : Type} (lt : Ord → Ord → Prop) (j Phi : Ord → Ord) (κ : Ord),
      (∀ x : Ord, lt x κ → j x = x) → j κ ≠ κ →
      (∀ x : Ord, j (Phi x) = Phi (j x)) →
      (∀ η : Ord, lt η κ → lt (Phi η) κ ∨ Phi η = κ) →
      ∀ η : Ord, lt η κ → lt (Phi η) κ) ∧
    (∀ x : t3_CNF, t3_NonInc x.2 → t3_cnfLtB x (t3_addOmega x) = true) ∧
    ((∀ (e : Nat) (es : List Nat), t3_mulOmega (0, e :: es) ≠ (0, e :: es)) ∧
      t3_mulOmega t3_omegaOmega = t3_omegaOmega) ∧
    (∀ (κ : t3_CNF),
      t3_cnfLtB (0, []) κ = true →
      (∀ η : t3_CNF, t3_cnfLtB η κ = true → t3_cnfLtB (t3_addOmega η) κ = true) →
      (∀ (n m : Nat),
        t3_cnfLtB (0, t3_rep m n) κ = true → t3_cnfLtB (0, t3_rep (Nat.succ m) n) κ = true) →
      (∀ n : Nat,
        (∀ m : Nat, t3_cnfLtB (0, t3_rep m n) κ = true) →
        t3_cnfLtB (t3_omegaPow (Nat.succ n)) κ = true ∨ t3_omegaPow (Nat.succ n) = κ) →
      (∀ n : Nat, t3_omegaPow (Nat.succ n) ≠ κ) →
      (∀ n : Nat, t3_cnfLtB (t3_omegaPow n) κ = true) ∧ (t3_cnfLtB κ t3_omegaOmega = true → False)) :=
  ⟨fun lt j Phi κ hf hm hc hle =>
    t3_crit_strict_phi_closure lt j Phi κ hf hm hc hle,
   t3_addOmega_strict_step,
   ⟨fun e es => (t3_no_sub_omega_omega_fixed_point.1 e es).2,
    t3_no_sub_omega_omega_fixed_point.2⟩,
   fun κ hp ha hr hs hnp =>
    let r := t3_all_finite_omega_powers_below_crit κ hp ha hr hs hnp
    ⟨r.1, r.2.2⟩⟩

end Wave47Gen141T3

end Wave47Gen141
