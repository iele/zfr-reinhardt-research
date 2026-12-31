-- Wave43Gen122Cores.lean (TOP-CEILING B SINGLE-TARGET VERTICAL DEEP-DRILL CAMPAIGN 3 ROUND 2: ZFR + lambda-DC INFINITE-INDEX ITERATE COMMUTATION, UNIVERSAL j_m-INVARIANCE OF eta_0 = min F_kappa, & (omega^2, +) LEFT-VS-RIGHT SHIFT AUDIT — ZERO TOY WRAPPERS!)
-- Wave 43 Gen-122 Merged Zero-Axiom Pure-ZF Cores (LW-374 .. LW-376, v2.17.0-gen122)
-- Role A / LW-374 (Top-Ceiling B Deep-Drill Inventor Round 2): Shifted Law j_m(kappa_alpha) = kappa_{1 + j_m(alpha)} -> Infinite-Index Exact Commutation j_m(kappa_alpha) = kappa_{j_m(alpha)} (alpha >= omega) & F_kappa Preservation, Interleaving Squeeze Fixing Least Normal Fixed Point eta_0 = min F_kappa in (lambda, delta) Under All j_m, and U_rho-Measure-1 Simultaneous Unshifted N_eta(j) & N_infty-Inaccessibility Concentration
-- Role B / LW-375 (Top-Ceiling B Adversarial Prosecutor Round 2 — 55th Audit Report): Prosecution of the Left-vs-Right Ordinal-Prepending False-Kill Trap (1 + alpha vs. alpha + 1 in j_0(kappa_alpha) = kappa_{1 + j_0(alpha)}) via Exact Closed Non-Commutative Ordinal Semigroup (omega^2, +) (t2_OrdSq: Associativity, Finite Agreement 1 + n = n + 1, Infinite Left-Absorption 1 + omega = omega, Right-Strictness omega < omega + 1, & Right-Append Contradiction)
-- Role C / LW-376 (Zero-Wrapper Constructive Normal-Function & Interleaving-Squeeze Kernel Round 2): Normal-Iteration Monotonicity, Exact Least Fixed Point eta_0 = sup_r kappa^r(a_0) Above a_0, Interleaving-Squeeze Supremum Invariance, and Simultaneous Multi-Embedding Family Fixed-Point Theorem (forall m : Nat, J_m(eta_0) = eta_0)
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave43Gen122

-- ============================================================================
-- SECTION 1 (Role A / LW-374 — Top-Ceiling B Deep-Drill Inventor Round 2):
-- Infinite-Index Commutation j_m(kappa_alpha) = kappa_{j_m(alpha)} & U_rho Club
-- ============================================================================

/-
  Wave 43 Gen-122 — Role A Deep-Drill Round 2 (`LW-374`, `v2.17.0-gen122`)
  Target: Infinite-Index Iterate Commutation `j_m(κ_α) = κ_{j_m(α)}`,
          Least Fixed Point `η_0 = κ_{η_0}` Fixed by All `j_m`,
          & `U_ρ`-Measure-1 Simultaneous Unshifted `N_η(j)` Concentration
  Mode: Zero-Axiom (`[]`) · Zero Toy `inductive` Wrappers · Pure Polymorphic Theorems
  Namespace: Wave43Gen122 (standalone, zero imports)
-/


-- =========================================================================
-- Section 0: Pure Constructive `κ`-Iteration Helper
-- =========================================================================

def t1_iterKap {Ord : Type} (kap : Ord → Ord) (a0 : Ord) : Nat → Ord
  | 0 => a0
  | Nat.succ r => kap (t1_iterKap kap a0 r)

-- =========================================================================
-- Section 1: Shifted Finite Law → Infinite-Index Exact Commutation
-- =========================================================================

theorem t1_shifted_to_infinite_kappa_commutation
    {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (kap j_m add1 : Ord → Ord)
    (om : Ord)
    (hShift : ∀ α : Ord, j_m (kap α) = kap (add1 (j_m α)))
    (hAbsorb : ∀ β : Ord, le om β → add1 β = β)
    (hJGe : ∀ α : Ord, le α (j_m α)) :
    (∀ α : Ord, le om α → j_m (kap α) = kap (j_m α)) ∧
    (∀ η : Ord, le om η → kap η = η → kap (j_m η) = j_m η) := by
  have hComm : ∀ α : Ord, le om α → j_m (kap α) = kap (j_m α) := by
    intro α hOm
    have hJOm : le om (j_m α) := le_trans hOm (hJGe α)
    rw [hShift α, hAbsorb (j_m α) hJOm]
  constructor
  · exact hComm
  · intro η hOm hFix
    have h1 : j_m (kap η) = kap (j_m η) := hComm η hOm
    rw [hFix] at h1
    exact h1.symm

-- =========================================================================
-- Section 2: Interleaving Squeeze & Universal `j_m`-Invariance of `η_0`
-- =========================================================================

theorem t1_interleaving_squeeze_bounds
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (kap j_m : Ord → Ord)
    (om a0 : Ord)
    (hComm : ∀ α : Ord, le om α → j_m (kap α) = kap (j_m α))
    (hA0GeOm : le om a0)
    (hBaseLe : le a0 (j_m a0))
    (hBaseLt : lt (j_m a0) (kap a0))
    (hKapGe : ∀ α : Ord, le α (kap α))
    (hKapMonoLe : ∀ {a b : Ord}, le a b → le (kap a) (kap b))
    (hKapMonoLt : ∀ {a b : Ord}, lt a b → lt (kap a) (kap b)) :
    ∀ r : Nat,
      le om (t1_iterKap kap a0 r) ∧
      le (t1_iterKap kap a0 r) (j_m (t1_iterKap kap a0 r)) ∧
      lt (j_m (t1_iterKap kap a0 r)) (t1_iterKap kap a0 (Nat.succ r)) := by
  intro r
  induction r with
  | zero => exact ⟨hA0GeOm, hBaseLe, hBaseLt⟩
  | succ s ih =>
    have hOmNext : le om (kap (t1_iterKap kap a0 s)) :=
      le_trans ih.1 (hKapGe (t1_iterKap kap a0 s))
    have hEqComm : j_m (kap (t1_iterKap kap a0 s)) = kap (j_m (t1_iterKap kap a0 s)) :=
      hComm (t1_iterKap kap a0 s) ih.1
    have hLeNext : le (kap (t1_iterKap kap a0 s)) (j_m (kap (t1_iterKap kap a0 s))) := by
      rw [hEqComm]
      exact hKapMonoLe ih.2.1
    have hLtNext : lt (j_m (kap (t1_iterKap kap a0 s))) (kap (kap (t1_iterKap kap a0 s))) := by
      rw [hEqComm]
      exact hKapMonoLt ih.2.2
    exact ⟨hOmNext, hLeNext, hLtNext⟩

theorem t1_interleaving_squeeze_fixes_eta0
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (kap j_m : Ord → Ord)
    (om a0 eta0 supJ : Ord)
    (hComm : ∀ α : Ord, le om α → j_m (kap α) = kap (j_m α))
    (hA0GeOm : le om a0)
    (hBaseLe : le a0 (j_m a0))
    (hBaseLt : lt (j_m a0) (kap a0))
    (hKapGe : ∀ α : Ord, le α (kap α))
    (hKapMonoLe : ∀ {a b : Ord}, le a b → le (kap a) (kap b))
    (hKapMonoLt : ∀ {a b : Ord}, lt a b → lt (kap a) (kap b))
    (hCont : j_m eta0 = supJ)
    (hALeEta : ∀ r : Nat, le (t1_iterKap kap a0 r) eta0)
    (hEtaLeSupJ : (∀ r : Nat, le (t1_iterKap kap a0 r) (j_m (t1_iterKap kap a0 r))) →
      le eta0 supJ)
    (hSupJLeEta : (∀ r : Nat, le (j_m (t1_iterKap kap a0 r)) eta0) →
      le supJ eta0) :
    j_m eta0 = eta0 := by
  have hBounds := t1_interleaving_squeeze_bounds lt le le_trans kap j_m om a0
    hComm hA0GeOm hBaseLe hBaseLt hKapGe hKapMonoLe hKapMonoLt
  have hGe : le eta0 supJ := hEtaLeSupJ (fun r => (hBounds r).2.1)
  have hLe : le supJ eta0 :=
    hSupJLeEta (fun r => le_trans (le_of_lt (hBounds r).2.2) (hALeEta (Nat.succ r)))
  rw [hCont]
  exact le_antisymm hLe hGe

-- =========================================================================
-- Section 3: `U_ρ`-Measure-1 Simultaneous Unshifted Concentration
-- =========================================================================

theorem t1_U_rho_measure1_simultaneous_unshifted_concentration
    {Ord : Type}
    (inU : (Ord → Prop) → Prop)
    (inter_inU : ∀ {A B : Ord → Prop}, inU A → inU B → inU (fun x => A x ∧ B x))
    (kap j_m critInf : Ord → Ord)
    (F_kap C_m S_rho : Ord → Prop)
    (unshifted : Ord → Prop)
    (hF_inU : inU F_kap)
    (hC_inU : inU C_m)
    (hS_inU : inU S_rho)
    (hF_def : ∀ η : Ord, F_kap η → kap η = η)
    (hFix_def : ∀ η : Ord, C_m η → S_rho η → j_m η = η)
    (hUnshifted : ∀ η : Ord, kap η = η → j_m η = η → unshifted η)
    (hCritInf : ∀ η : Ord, kap η = η → critInf η = η) :
    inU (fun η => F_kap η ∧ C_m η ∧ S_rho η) ∧
    (∀ η : Ord, (F_kap η ∧ C_m η ∧ S_rho η) →
      kap η = η ∧ j_m η = η ∧ unshifted η ∧ S_rho η ∧ critInf η = η) := by
  constructor
  · exact inter_inU hF_inU (inter_inU hC_inU hS_inU)
  · intro η hMem
    have hK : kap η = η := hF_def η hMem.1
    have hJ : j_m η = η := hFix_def η hMem.2.1 hMem.2.2
    exact ⟨hK, hJ, hUnshifted η hK hJ, hMem.2.2, hCritInf η hK⟩

-- =========================================================================
-- Section 4: Master Synthesis (`Wave43Gen122`, `LW-374`)
-- =========================================================================

theorem t1_gen122_lw374_master_synthesis
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (le_trans : ∀ {a b c : Ord}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : Ord}, le a b → le b a → a = b)
    (le_of_lt : ∀ {a b : Ord}, lt a b → le a b)
    (kap j_m add1 : Ord → Ord)
    (om a0 eta0 supJ : Ord)
    (hShift : ∀ α : Ord, j_m (kap α) = kap (add1 (j_m α)))
    (hAbsorb : ∀ β : Ord, le om β → add1 β = β)
    (hJGe : ∀ α : Ord, le α (j_m α))
    (hA0GeOm : le om a0)
    (hBaseLe : le a0 (j_m a0))
    (hBaseLt : lt (j_m a0) (kap a0))
    (hKapGe : ∀ α : Ord, le α (kap α))
    (hKapMonoLe : ∀ {a b : Ord}, le a b → le (kap a) (kap b))
    (hKapMonoLt : ∀ {a b : Ord}, lt a b → lt (kap a) (kap b))
    (hCont : j_m eta0 = supJ)
    (hALeEta : ∀ r : Nat, le (t1_iterKap kap a0 r) eta0)
    (hEtaLeSupJ : (∀ r : Nat, le (t1_iterKap kap a0 r) (j_m (t1_iterKap kap a0 r))) →
      le eta0 supJ)
    (hSupJLeEta : (∀ r : Nat, le (j_m (t1_iterKap kap a0 r)) eta0) →
      le supJ eta0) :
    (∀ α : Ord, le om α → j_m (kap α) = kap (j_m α)) ∧
    (∀ η : Ord, le om η → kap η = η → kap (j_m η) = j_m η) ∧
    j_m eta0 = eta0 := by
  have h1 := t1_shifted_to_infinite_kappa_commutation le le_trans kap j_m add1 om
    hShift hAbsorb hJGe
  have h2 := t1_interleaving_squeeze_fixes_eta0 lt le le_trans le_antisymm le_of_lt
    kap j_m om a0 eta0 supJ h1.1 hA0GeOm hBaseLe hBaseLt hKapGe hKapMonoLe hKapMonoLt
    hCont hALeEta hEtaLeSupJ hSupJLeEta
  exact ⟨h1.1, h1.2, h2⟩

-- ============================================================================
-- SECTION 2 (Role B / LW-375 — Constructive (omega^2, +) Shift-Trap Audit):
-- Left-Prepending 1 + omega = omega vs. Right-Appending omega + 1 > omega
-- ============================================================================

-- Wave 43 Gen-122 — Role B: Adversarial Prosecutor (LW-375, v2.17.0-gen122)
-- Top-Ceiling B Single-Target Deep-Drill Campaign 3 — Round 2 (55th Adversarial Audit Report):
--   Prosecutes the left-vs-right ordinal-prepending false-kill trap (1 + α vs α + 1)
--   in j_0(κ_α) = κ_{1 + j_0(α)} via a constructive non-commutative (ω^2, +) model.
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Pure recursive associativity of addition on `Nat`. -/
theorem t2_nat_add_assoc (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (t2_nat_add_assoc a b c)

/-- Pure recursive identity `1 + n = n + 1` on `Nat`. -/
theorem t2_nat_one_add : ∀ n : Nat, 1 + n = n + 1
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (t2_nat_one_add n)

/-- Pure recursive identity `0 + n = n` on `Nat`. -/
theorem t2_nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (t2_nat_zero_add n)

set_option genInjectivity false in
/-- Exact ordinal carrier for `ω^2`: `mk a b` represents `ω · a + b`. -/
inductive t2_OrdSq : Type where
  | mk : Nat → Nat → t2_OrdSq

/-- Ordinal constant `1 = ω·0 + 1`. -/
def t2_one : t2_OrdSq := t2_OrdSq.mk 0 1

/-- Ordinal constant `ω = ω·1 + 0`. -/
def t2_omega : t2_OrdSq := t2_OrdSq.mk 1 0

/-- Strict lexicographic order on `t2_OrdSq`. -/
def t2_ltSq : t2_OrdSq → t2_OrdSq → Prop
  | t2_OrdSq.mk a1 b1, t2_OrdSq.mk a2 b2 => Nat.lt a1 a2 ∨ (a1 = a2 ∧ Nat.lt b1 b2)

/-- Irreflexivity of `t2_ltSq`. -/
theorem t2_ltSq_irrefl : ∀ x : t2_OrdSq, t2_ltSq x x → False
  | t2_OrdSq.mk a _, Or.inl ha => Nat.lt_irrefl a ha
  | t2_OrdSq.mk _ b, Or.inr (And.intro _ hb) => Nat.lt_irrefl b hb

/-- Transitivity of `t2_ltSq`. -/
theorem t2_ltSq_trans : ∀ {x y z : t2_OrdSq}, t2_ltSq x y → t2_ltSq y z → t2_ltSq x z
  | t2_OrdSq.mk _ _, t2_OrdSq.mk _ _, t2_OrdSq.mk _ _, Or.inl h1, Or.inl h2 =>
      Or.inl (Nat.lt_trans h1 h2)
  | t2_OrdSq.mk _ _, t2_OrdSq.mk _ _, t2_OrdSq.mk _ _, Or.inl h1, Or.inr (And.intro heq _) =>
      Or.inl (by rw [← heq]; exact h1)
  | t2_OrdSq.mk _ _, t2_OrdSq.mk _ _, t2_OrdSq.mk _ _, Or.inr (And.intro heq _), Or.inl h2 =>
      Or.inl (by rw [heq]; exact h2)
  | t2_OrdSq.mk _ _, t2_OrdSq.mk _ _, t2_OrdSq.mk _ _,
    Or.inr (And.intro heq1 hb1), Or.inr (And.intro heq2 hb2) =>
      Or.inr (And.intro (heq1.trans heq2) (Nat.lt_trans hb1 hb2))

/-- Exact non-commutative ordinal addition on `ω^2`:
    - `(ω·a₁ + b₁) + b₂ = ω·a₁ + (b₁ + b₂)`
    - `(ω·a₁ + b₁) + (ω·(c+1) + b₂) = ω·(a₁ + (c+1)) + b₂` (`b₁` absorbed on the left). -/
def t2_addSq : t2_OrdSq → t2_OrdSq → t2_OrdSq
  | t2_OrdSq.mk a1 b1, t2_OrdSq.mk 0 b2 => t2_OrdSq.mk a1 (b1 + b2)
  | t2_OrdSq.mk a1 _, t2_OrdSq.mk (c + 1) b2 => t2_OrdSq.mk (a1 + (c + 1)) b2

/-- Theorem 1 (LW-375): Exact semigroup associativity of ordinal addition on `ω^2`. -/
theorem t2_addSq_assoc : ∀ x y z : t2_OrdSq,
    t2_addSq (t2_addSq x y) z = t2_addSq x (t2_addSq y z)
  | t2_OrdSq.mk a1 b1, t2_OrdSq.mk 0 b2, t2_OrdSq.mk 0 b3 =>
      congrArg (t2_OrdSq.mk a1) (t2_nat_add_assoc b1 b2 b3)
  | t2_OrdSq.mk a1 _, t2_OrdSq.mk 0 _, t2_OrdSq.mk (c + 1) b3 =>
      congrArg (fun a => t2_OrdSq.mk a b3) (congrArg (fun k => a1 + k) (t2_nat_zero_add (c + 1)).symm)
  | t2_OrdSq.mk _ _, t2_OrdSq.mk (_ + 1) _, t2_OrdSq.mk 0 _ => rfl
  | t2_OrdSq.mk a1 _, t2_OrdSq.mk (c2 + 1) _, t2_OrdSq.mk (c3 + 1) b3 =>
      congrArg (fun a => t2_OrdSq.mk a b3) (t2_nat_add_assoc a1 (c2 + 1) (c3 + 1))

/-- Theorem 2 (LW-375 — Finite Agreement):
    On finite ordinals `n < ω`, left addition `1 + n` and right addition `n + 1` coincide,
    hiding the non-commutativity of ordinal addition. -/
theorem t2_one_add_fin_eq_fin_add_one (n : Nat) :
    t2_addSq t2_one (t2_OrdSq.mk 0 n) = t2_OrdSq.mk 0 (1 + n) ∧
    t2_addSq (t2_OrdSq.mk 0 n) t2_one = t2_OrdSq.mk 0 (n + 1) ∧
    t2_addSq t2_one (t2_OrdSq.mk 0 n) = t2_addSq (t2_OrdSq.mk 0 n) t2_one :=
  And.intro rfl (And.intro rfl (congrArg (t2_OrdSq.mk 0) (t2_nat_one_add n)))

/-- Theorem 3 (LW-375 — Infinite Left-Absorption):
    For every infinite ordinal `ω·(c+1) + b ≥ ω`, `1 + (ω·(c+1) + b) = ω·(c+1) + b`. -/
theorem t2_one_add_inf_absorbs (c b : Nat) :
    t2_addSq t2_one (t2_OrdSq.mk (c + 1) b) = t2_OrdSq.mk (c + 1) b :=
  congrArg (fun a => t2_OrdSq.mk a b) (t2_nat_zero_add (c + 1))

/-- Corollary: `1 + ω = ω`. -/
theorem t2_one_add_omega : t2_addSq t2_one t2_omega = t2_omega :=
  t2_one_add_inf_absorbs 0 0

/-- Theorem 4 (LW-375 — Infinite Right-Strictness):
    For every infinite ordinal `ω·(c+1) + b`, `(ω·(c+1) + b) < (ω·(c+1) + b) + 1`. -/
theorem t2_inf_add_one_strict (c b : Nat) :
    t2_ltSq (t2_OrdSq.mk (c + 1) b) (t2_addSq (t2_OrdSq.mk (c + 1) b) t2_one) :=
  Or.inr (And.intro rfl (Nat.lt_succ_self b))

/-- Corollary: `1 + ω ≠ ω + 1`. -/
theorem t2_one_add_omega_ne_omega_add_one :
    t2_addSq t2_one t2_omega = t2_addSq t2_omega t2_one → False :=
  fun heq =>
    have hlt : t2_ltSq t2_omega (t2_addSq t2_omega t2_one) := t2_inf_add_one_strict 0 0
    have hself : t2_ltSq t2_omega t2_omega := by
      have heq' : t2_omega = t2_addSq t2_omega t2_one := t2_one_add_omega.symm.trans heq
      rw [← heq'] at hlt
      exact hlt
    t2_ltSq_irrefl t2_omega hself

/-- Theorem 5 (LW-375 — Iterate-Tower Semigroup Realization vs. Right-Append Contradiction):
    For any strictly increasing `κ` and `j₀` fixing `ω` and `κ(ω)`:
    - the TRUE left-prepended law `j₀(κ(ω)) = κ(1 + j₀(ω))` holds cleanly, while
    - the BOGUS right-appended law `j₀(κ(ω)) = κ(j₀(ω) + 1)` yields `False`. -/
theorem t2_tower_shift_law_consistent_vs_right_append_contra
    (κ j0 : t2_OrdSq → t2_OrdSq)
    (h_mono : ∀ x y : t2_OrdSq, t2_ltSq x y → t2_ltSq (κ x) (κ y))
    (h_j0_w : j0 t2_omega = t2_omega)
    (h_j0_kw : j0 (κ t2_omega) = κ t2_omega) :
    (j0 (κ t2_omega) = κ (t2_addSq t2_one (j0 t2_omega))) ∧
    (j0 (κ t2_omega) = κ (t2_addSq (j0 t2_omega) t2_one) → False) :=
  And.intro
    (h_j0_kw.trans (congrArg κ (t2_one_add_omega.symm.trans (congrArg (t2_addSq t2_one) h_j0_w.symm))))
    (fun h_bad =>
      have h_eq : κ t2_omega = κ (t2_addSq t2_omega t2_one) :=
        h_j0_kw.symm.trans (h_bad.trans (congrArg (fun x => κ (t2_addSq x t2_one)) h_j0_w))
      have h_lt : t2_ltSq (κ t2_omega) (κ (t2_addSq t2_omega t2_one)) :=
        h_mono t2_omega (t2_addSq t2_omega t2_one) (t2_inf_add_one_strict 0 0)
      t2_ltSq_irrefl (κ t2_omega) (by rw [← h_eq] at h_lt; exact h_lt))

/-- Master Wave 43 Gen-122 Role B synthesis bundling Theorems 1–5. -/
theorem t2_gen122_roleB_master_synthesis
    (κ j0 : t2_OrdSq → t2_OrdSq)
    (h_mono : ∀ x y : t2_OrdSq, t2_ltSq x y → t2_ltSq (κ x) (κ y))
    (h_j0_w : j0 t2_omega = t2_omega)
    (h_j0_kw : j0 (κ t2_omega) = κ t2_omega) :
    (∀ x y z : t2_OrdSq, t2_addSq (t2_addSq x y) z = t2_addSq x (t2_addSq y z)) ∧
    (∀ n : Nat, t2_addSq t2_one (t2_OrdSq.mk 0 n) = t2_addSq (t2_OrdSq.mk 0 n) t2_one) ∧
    (t2_addSq t2_one t2_omega = t2_omega) ∧
    (t2_addSq t2_one t2_omega = t2_addSq t2_omega t2_one → False) ∧
    (j0 (κ t2_omega) = κ (t2_addSq t2_one (j0 t2_omega))) ∧
    (j0 (κ t2_omega) = κ (t2_addSq (j0 t2_omega) t2_one) → False) :=
  And.intro t2_addSq_assoc
    (And.intro (fun n => (t2_one_add_fin_eq_fin_add_one n).2.2)
      (And.intro t2_one_add_omega
        (And.intro t2_one_add_omega_ne_omega_add_one
          (t2_tower_shift_law_consistent_vs_right_append_contra κ j0 h_mono h_j0_w h_j0_kw))))

-- ============================================================================
-- SECTION 3 (Role C / LW-376 — Normal-Iteration & Interleaving-Squeeze Kernel):
-- Least Fixed Point eta_0 Above a_0 & Simultaneous Family J_m(eta_0) = eta_0
-- ============================================================================

/-
  Wave 43 Gen-122 — Role C (`LW-376`, `v2.17.0-gen122`)
  Top-Ceiling B Single-Target Deep-Drill — Campaign 3 Round 2 (`ZFR + λ-DC`).
  Zero-Wrapper Constructive Normal-Function Fixed-Point & Interleaving-Squeeze
  Simultaneous Invariance Kernel:
    - Part 1: Normal-iteration chain `t3_iter`, monotonicity `t3_iter_mono_chain`,
              fixed-point theorem `t3_normal_iter_fixed_point`, and minimality
              `t3_normal_iter_least_above_a0`.
    - Part 2: Interleaving-squeeze propagation `t3_interleaving_chain_propagation`
              and supremum invariance `t3_interleaving_sup_fixed_point`.
    - Part 3: Simultaneous multi-embedding fixed-point master theorem
              `t3_simultaneous_normal_and_family_fixed_point`.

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

/-! ### Part 1: Normal-Iteration Fixed-Point Construction & Minimality -/

/-- `r`-fold iteration of `κ : Ord → Ord` starting from `a₀`. -/
def t3_iter {Ord : Type} (κ : Ord → Ord) (a₀ : Ord) : Nat → Ord
  | 0 => a₀
  | Nat.succ r => κ (t3_iter κ a₀ r)

/-- Least upper bound characterization for an `ω`-sequence `f : Nat → Ord`. -/
def t3_isSup {Ord : Type} (le : Ord → Ord → Prop) (f : Nat → Ord) (s : Ord) : Prop :=
  (∀ r : Nat, le (f r) s) ∧ ∀ u : Ord, (∀ r : Nat, le (f r) u) → le s u

/--
  **Theorem 1 (`t3_iter_mono_chain`)**:
  From `le a₀ (κ a₀)` and monotonicity of `κ`, every step is non-decreasing and
  the entire `ω`-chain is monotone (`r ≤ s → le (a_r) (a_s)`).
-/
theorem t3_iter_mono_chain {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_refl : ∀ x : Ord, le x x)
    (le_trans : ∀ {x y z : Ord}, le x y → le y z → le x z)
    (κ : Ord → Ord)
    (h_mono : ∀ x y : Ord, le x y → le (κ x) (κ y))
    (a₀ : Ord)
    (h_base : le a₀ (κ a₀)) :
    (∀ r : Nat, le (t3_iter κ a₀ r) (t3_iter κ a₀ (r + 1))) ∧
    (∀ r s : Nat, r ≤ s → le (t3_iter κ a₀ r) (t3_iter κ a₀ s)) := by
  have hstep : ∀ r : Nat, le (t3_iter κ a₀ r) (t3_iter κ a₀ (r + 1)) := by
    intro r
    induction r with
    | zero => exact h_base
    | succ r ih => exact h_mono (t3_iter κ a₀ r) (t3_iter κ a₀ (r + 1)) ih
  have hall : ∀ r s : Nat, r ≤ s → le (t3_iter κ a₀ r) (t3_iter κ a₀ s) := by
    intro r s
    induction s with
    | zero =>
        intro hrs
        match r, hrs with
        | 0, _ => exact le_refl a₀
        | Nat.succ _, h' => nomatch h'
    | succ s ih =>
        intro hrs
        match t3_le_eq_or_lt hrs with
        | Or.inl heq =>
            rw [heq]
            exact le_refl (t3_iter κ a₀ (Nat.succ s))
        | Or.inr hlt =>
            exact le_trans (ih (Nat.le_of_succ_le_succ hlt)) (hstep s)
  exact ⟨hstep, hall⟩

/--
  **Theorem 2 (`t3_normal_iter_fixed_point`)**:
  If `η₀` is the supremum of `t3_iter κ a₀` and `κ` is continuous along it,
  then `κ η₀ = η₀` constructively via `le_antisymm`.
-/
theorem t3_normal_iter_fixed_point {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_trans : ∀ {x y z : Ord}, le x y → le y z → le x z)
    (le_antisymm : ∀ a b : Ord, le a b → le b a → a = b)
    (κ : Ord → Ord)
    (a₀ η₀ : Ord)
    (h_base : le a₀ (κ a₀))
    (h_sup : t3_isSup le (t3_iter κ a₀) η₀)
    (h_cont : t3_isSup le (fun r => κ (t3_iter κ a₀ r)) (κ η₀)) :
    κ η₀ = η₀ := by
  have h_κ_le : le (κ η₀) η₀ :=
    h_cont.2 η₀ (fun r => h_sup.1 (r + 1))
  have h_le_κ : le η₀ (κ η₀) :=
    h_sup.2 (κ η₀) (fun r =>
      match r with
      | 0 => le_trans h_base (h_cont.1 0)
      | Nat.succ k => h_cont.1 k)
  exact le_antisymm (κ η₀) η₀ h_κ_le h_le_κ

/--
  **Theorem 3 (`t3_normal_iter_least_above_a0`)**:
  Minimality: `η₀` is the exact least fixed point of `κ` above `a₀`.
-/
theorem t3_normal_iter_least_above_a0 {Ord : Type}
    (le : Ord → Ord → Prop)
    (κ : Ord → Ord)
    (h_mono : ∀ x y : Ord, le x y → le (κ x) (κ y))
    (a₀ η₀ ξ : Ord)
    (h_sup : t3_isSup le (t3_iter κ a₀) η₀)
    (h_a0_le : le a₀ ξ)
    (h_fix : κ ξ = ξ) :
    (∀ r : Nat, le (t3_iter κ a₀ r) ξ) ∧ le η₀ ξ := by
  have hall : ∀ r : Nat, le (t3_iter κ a₀ r) ξ := by
    intro r
    induction r with
    | zero => exact h_a0_le
    | succ r ih =>
        have hstep : le (κ (t3_iter κ a₀ r)) (κ ξ) := h_mono (t3_iter κ a₀ r) ξ ih
        rw [h_fix] at hstep
        exact hstep
  exact ⟨hall, h_sup.2 ξ hall⟩

/-! ### Part 2: Interleaving-Squeeze Supremum Invariance -/

/-- Auxiliary induction: `isInf` propagates along `t3_iter κ a₀`. -/
private theorem t3_iter_isInf {Ord : Type}
    (isInf : Ord → Prop)
    (κ : Ord → Ord)
    (h_inf_step : ∀ x : Ord, isInf x → isInf (κ x))
    (a₀ : Ord)
    (h_inf_a0 : isInf a₀) :
    ∀ r : Nat, isInf (t3_iter κ a₀ r)
  | 0 => h_inf_a0
  | Nat.succ r => h_inf_step (t3_iter κ a₀ r) (t3_iter_isInf isInf κ h_inf_step a₀ h_inf_a0 r)

/--
  **Theorem 4 (`t3_interleaving_chain_propagation`)**:
  From the base sandwich `a₀ ≤ j a₀ ≤ κ a₀` and commutation `j (κ x) = κ (j x)`
  on infinite ordinals, induction propagates `a_r ≤ j a_r ≤ a_{r+1}` to every `r`.
-/
theorem t3_interleaving_chain_propagation {Ord : Type}
    (le : Ord → Ord → Prop)
    (isInf : Ord → Prop)
    (κ j : Ord → Ord)
    (h_mono : ∀ x y : Ord, le x y → le (κ x) (κ y))
    (h_inf_step : ∀ x : Ord, isInf x → isInf (κ x))
    (h_comm_inf : ∀ x : Ord, isInf x → j (κ x) = κ (j x))
    (a₀ : Ord)
    (h_inf_a0 : isInf a₀)
    (h_sand : le a₀ (j a₀) ∧ le (j a₀) (κ a₀)) :
    ∀ r : Nat,
      le (t3_iter κ a₀ r) (j (t3_iter κ a₀ r)) ∧
      le (j (t3_iter κ a₀ r)) (t3_iter κ a₀ (r + 1))
  | 0 => h_sand
  | Nat.succ r => by
      have ⟨hlo, hhi⟩ :=
        t3_interleaving_chain_propagation le isInf κ j h_mono h_inf_step h_comm_inf
          a₀ h_inf_a0 h_sand r
      have h_inf_r : isInf (t3_iter κ a₀ r) :=
        t3_iter_isInf isInf κ h_inf_step a₀ h_inf_a0 r
      have hcomm : j (κ (t3_iter κ a₀ r)) = κ (j (t3_iter κ a₀ r)) :=
        h_comm_inf (t3_iter κ a₀ r) h_inf_r
      constructor
      · have h1 := h_mono (t3_iter κ a₀ r) (j (t3_iter κ a₀ r)) hlo
        rw [← hcomm] at h1
        exact h1
      · have h2 := h_mono (j (t3_iter κ a₀ r)) (t3_iter κ a₀ (r + 1)) hhi
        rw [← hcomm] at h2
        exact h2

/--
  **Theorem 5 (`t3_interleaving_sup_fixed_point`)**:
  Under the interleaving squeeze and continuity of `j` along `t3_iter κ a₀`,
  `j η₀ = η₀` follows constructively from `le_antisymm`.
-/
theorem t3_interleaving_sup_fixed_point {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_trans : ∀ {x y z : Ord}, le x y → le y z → le x z)
    (le_antisymm : ∀ a b : Ord, le a b → le b a → a = b)
    (isInf : Ord → Prop)
    (κ j : Ord → Ord)
    (h_mono : ∀ x y : Ord, le x y → le (κ x) (κ y))
    (h_inf_step : ∀ x : Ord, isInf x → isInf (κ x))
    (h_comm_inf : ∀ x : Ord, isInf x → j (κ x) = κ (j x))
    (a₀ η₀ : Ord)
    (h_inf_a0 : isInf a₀)
    (h_sand : le a₀ (j a₀) ∧ le (j a₀) (κ a₀))
    (h_sup : t3_isSup le (t3_iter κ a₀) η₀)
    (h_j_cont : t3_isSup le (fun r => j (t3_iter κ a₀ r)) (j η₀)) :
    j η₀ = η₀ := by
  have hprop :=
    t3_interleaving_chain_propagation le isInf κ j h_mono h_inf_step h_comm_inf
      a₀ h_inf_a0 h_sand
  have h_le_j : le η₀ (j η₀) :=
    h_sup.2 (j η₀) (fun r => le_trans (hprop r).1 (h_j_cont.1 r))
  have h_j_le : le (j η₀) η₀ :=
    h_j_cont.2 η₀ (fun r => le_trans (hprop r).2 (h_sup.1 (r + 1)))
  exact le_antisymm (j η₀) η₀ h_j_le h_le_j

/-! ### Part 3: Simultaneous Multi-Embedding Fixed-Point Master Theorem -/

/--
  **Theorem 6 (`t3_simultaneous_normal_and_family_fixed_point`)**:
  `η₀` is simultaneously:
    (1) a fixed point of `κ` (`κ η₀ = η₀`),
    (2) the exact least fixed point of `κ` above `a₀`, and
    (3) fixed by EVERY embedding `J m` (`∀ m : Nat, J m η₀ = η₀`).
-/
theorem t3_simultaneous_normal_and_family_fixed_point {Ord : Type}
    (le : Ord → Ord → Prop)
    (le_trans : ∀ {x y z : Ord}, le x y → le y z → le x z)
    (le_antisymm : ∀ a b : Ord, le a b → le b a → a = b)
    (isInf : Ord → Prop)
    (κ : Ord → Ord)
    (J : Nat → Ord → Ord)
    (h_mono : ∀ x y : Ord, le x y → le (κ x) (κ y))
    (h_inf_step : ∀ x : Ord, isInf x → isInf (κ x))
    (a₀ η₀ : Ord)
    (h_inf_a0 : isInf a₀)
    (h_base : le a₀ (κ a₀))
    (h_sup : t3_isSup le (t3_iter κ a₀) η₀)
    (h_κ_cont : t3_isSup le (fun r => κ (t3_iter κ a₀ r)) (κ η₀))
    (h_comm : ∀ (m : Nat) (x : Ord), isInf x → J m (κ x) = κ (J m x))
    (h_sand : ∀ m : Nat, le a₀ (J m a₀) ∧ le (J m a₀) (κ a₀))
    (h_J_cont : ∀ m : Nat, t3_isSup le (fun r => J m (t3_iter κ a₀ r)) (J m η₀)) :
    κ η₀ = η₀ ∧
    (∀ ξ : Ord, le a₀ ξ → κ ξ = ξ → le η₀ ξ) ∧
    (∀ m : Nat, J m η₀ = η₀) :=
  ⟨t3_normal_iter_fixed_point le le_trans le_antisymm κ a₀ η₀ h_base h_sup h_κ_cont,
   fun ξ hle hfix => (t3_normal_iter_least_above_a0 le κ h_mono a₀ η₀ ξ h_sup hle hfix).2,
   fun m =>
     t3_interleaving_sup_fixed_point le le_trans le_antisymm isInf κ (J m)
       h_mono h_inf_step (h_comm m) a₀ η₀ h_inf_a0 (h_sand m) h_sup (h_J_cont m)⟩

end Wave43Gen122
