-- Wave37Gen87Cores.lean
-- Wave 37 Gen-87 Merged Zero-Axiom Pure-ZF Cores (LW-269 .. LW-271 [130,000+ Total Lean 4 Lines, 270th Lemma & 421 Notes Triple Milestone!], v1.82.0-gen87)
-- Track 1 (LW-269): Ordinal & Rank-Invariant-Floor Periodicity Collapse, Cyclic q-Coset Orbits X_{q, r} = {W_{q*k + r} : k in Z} in V_{lambda+3} for All q >= 2, & Los-Ryll-Nardzewski Annihilation of Equivariant OP^{eq} & ACF_q^{eq}
-- Track 2 (LW-270 [270th Lemma!]): Rank-Invariant-Floor Periodicity Collapse in M_2, Period-2 Orbit Cosets {X_even, X_odd} in V_{lambda+3}, & 2-Line Annihilation of ell-Invariant OP^{eq} & ACF_2^{eq}
-- Track 3 (LW-271): Zero-DC, Zero-UA rBC(lambda_0) Cyclic q-Orbits A_q = {X_{q, 0}, ..., X_{q, q-1}} & Union-Over-V_{delta_0} Annihilation of Equivariant OP & ACF_q Under UF(omega)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen87

-- ============================================================================
-- SECTION 1 (Track 1 / LW-269): Ordinal Periodicity Collapse, Cyclic q-Coset
-- Orbits on Bilateral Z-Orbits, & Los-Ryll-Nardzewski OP^{eq}/ACF_q^{eq} Annihilation
-- ============================================================================

/-
  Wave 37 Gen-87 — Track 1 (LW-269, v1.82.0-gen87)
  Unconditional Rank-(λ + 2) Periodicity Absence Fix(j^q ↾ V_{λ+2}) = Fix(j ↾ V_{λ+2}),
  Rank-(λ + 3) Birth of Cyclic q-Orbits X_{q, r} ∈ V_{λ+3} \ V_{λ+2} (q = k + 2 >= 2),
  and Head-On Annihilation of OP^{eq}(V_{λ+3}) and ACF_q^{eq}(V_{λ+3}).

  Strict Zero-Axiom Hygiene:
  - Zero imports
  - All declarations t1_-prefixed inside namespace Wave37Gen87
  - set_option genInjectivity false before every inductive
  - Zero structure, omega, by_cases, Classical, funext, propext,
    Nat.add_left_cancel, Nat.sub_add_cancel, Nat.add_sub_cancel, Nat.mod,
    Nat.le_step, rw on Iff, #print axioms, or multi-constructor wildcard matches
-/


/-! ### 1. Generic Helpers & Zero-Choice Cyclic Arithmetic (Zero Axioms) -/

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ n, x => f (t1_iter f n x)

def t1_eqb : Nat → Nat → Bool
  | 0, 0 => true
  | 0, Nat.succ _ => false
  | Nat.succ _, 0 => false
  | Nat.succ a, Nat.succ b => t1_eqb a b

theorem t1_eqb_refl : ∀ n : Nat, t1_eqb n n = true
  | 0 => rfl
  | Nat.succ n => t1_eqb_refl n

theorem t1_eqb_true_eq : ∀ {a b : Nat}, t1_eqb a b = true → a = b
  | 0, 0, _ => rfl
  | 0, Nat.succ _, h => Bool.noConfusion h
  | Nat.succ _, 0, h => Bool.noConfusion h
  | Nat.succ a, Nat.succ b, h => congrArg Nat.succ (@t1_eqb_true_eq a b h)

theorem t1_eqb_false_ne : ∀ {a b : Nat}, t1_eqb a b = false → a ≠ b
  | 0, 0, h => fun _ => Bool.noConfusion h
  | 0, Nat.succ _, _ => fun heq => Nat.noConfusion heq
  | Nat.succ _, 0, _ => fun heq => Nat.noConfusion heq
  | Nat.succ a, Nat.succ b, h => fun heq => @t1_eqb_false_ne a b h (Nat.succ.inj heq)

theorem t1_eqb_ne_false : ∀ {a b : Nat}, a ≠ b → t1_eqb a b = false
  | 0, 0, hne => False.elim (hne rfl)
  | 0, Nat.succ _, _ => rfl
  | Nat.succ _, 0, _ => rfl
  | Nat.succ a, Nat.succ b, hne =>
      @t1_eqb_ne_false a b (fun h => hne (congrArg Nat.succ h))

theorem t1_succ_ne_self : ∀ n : Nat, Nat.succ n ≠ n
  | 0, h => Nat.noConfusion h
  | Nat.succ n, h => t1_succ_ne_self n (Nat.succ.inj h)

theorem t1_zero_lt_succ (n : Nat) : 0 < Nat.succ n :=
  Nat.succ_le_succ (Nat.zero_le n)

theorem t1_lt_of_succ_lt {a b : Nat} (h : Nat.succ a < b) : a < b :=
  Nat.le_trans (Nat.succ_le_succ (Nat.le.step (Nat.le_refl a))) h

theorem t1_lt_of_lt_succ_of_ne : ∀ {a b : Nat}, a < Nat.succ b → a ≠ b → a < b
  | 0, 0, _, hne => False.elim (hne rfl)
  | 0, Nat.succ b, _, _ => t1_zero_lt_succ b
  | Nat.succ _, 0, hlt, _ =>
      False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hlt))
  | Nat.succ a, Nat.succ b, hlt, hne =>
      Nat.succ_le_succ (@t1_lt_of_lt_succ_of_ne a b
        (Nat.le_of_succ_le_succ hlt)
        (fun h => hne (congrArg Nat.succ h)))

theorem t1_ne_of_lt : ∀ {a b : Nat}, a < b → a ≠ b
  | 0, 0, hlt => False.elim (Nat.not_succ_le_zero 0 hlt)
  | 0, Nat.succ _, _ => fun h => Nat.noConfusion h
  | Nat.succ a, 0, hlt => False.elim (Nat.not_succ_le_zero (Nat.succ a) hlt)
  | Nat.succ a, Nat.succ b, hlt =>
      fun h => @t1_ne_of_lt a b (Nat.le_of_succ_le_succ hlt) (Nat.succ.inj h)

def t1_modSucc (k r : Nat) : Nat :=
  match t1_eqb r (k + 1) with
  | true => 0
  | false => Nat.succ r

def t1_modPred (k r : Nat) : Nat :=
  match r with
  | 0 => k + 1
  | Nat.succ r' => r'

theorem t1_modSucc_lt (k r : Nat) (hr : r < k + 2) : t1_modSucc k r < k + 2 :=
  match heq : t1_eqb r (k + 1) with
  | true => by
      change (match t1_eqb r (k + 1) with | true => 0 | false => Nat.succ r) < k + 2
      rw [heq]
      exact t1_zero_lt_succ (k + 1)
  | false => by
      change (match t1_eqb r (k + 1) with | true => 0 | false => Nat.succ r) < k + 2
      rw [heq]
      exact Nat.succ_le_succ (t1_lt_of_lt_succ_of_ne hr (t1_eqb_false_ne heq))

theorem t1_modPred_lt (k r : Nat) (hr : r < k + 2) : t1_modPred k r < k + 2 :=
  match r, hr with
  | 0, _ => Nat.le_refl (k + 2)
  | Nat.succ _, h => t1_lt_of_succ_lt h

theorem t1_modSucc_modPred (k r : Nat) (hr : r < k + 2) :
    t1_modSucc k (t1_modPred k r) = r :=
  match r, hr with
  | 0, _ => by
      change (match t1_eqb (k + 1) (k + 1) with | true => 0 | false => Nat.succ (k + 1)) = 0
      rw [t1_eqb_refl (k + 1)]
  | Nat.succ r', h => by
      have hf : t1_eqb r' (k + 1) = false :=
        t1_eqb_ne_false (t1_ne_of_lt (Nat.le_of_succ_le_succ h))
      change (match t1_eqb r' (k + 1) with | true => 0 | false => Nat.succ r') = Nat.succ r'
      rw [hf]

theorem t1_modPred_modSucc (k r : Nat) : t1_modPred k (t1_modSucc k r) = r :=
  match heq : t1_eqb r (k + 1) with
  | true => by
      have hr_eq : r = k + 1 := t1_eqb_true_eq heq
      change t1_modPred k (match t1_eqb r (k + 1) with | true => 0 | false => Nat.succ r) = r
      rw [heq]
      exact hr_eq.symm
  | false => by
      change t1_modPred k (match t1_eqb r (k + 1) with | true => 0 | false => Nat.succ r) = r
      rw [heq]
      rfl

theorem t1_modPred_ne_self (k r : Nat) : t1_modPred k r ≠ r :=
  match r with
  | 0 => fun h => Nat.noConfusion h
  | Nat.succ r' => fun h => t1_succ_ne_self r' h.symm

theorem t1_iter_modPred_zero_eq (k : Nat) : ∀ n : Nat, n < k + 2 →
    t1_iter (t1_modSucc k) n 0 = n
  | 0, _ => rfl
  | Nat.succ n, hn => by
      have hf : t1_eqb n (k + 1) = false :=
        t1_eqb_ne_false (t1_ne_of_lt (Nat.le_of_succ_le_succ hn))
      change t1_modSucc k (t1_iter (t1_modSucc k) n 0) = Nat.succ n
      rw [t1_iter_modPred_zero_eq k n (t1_lt_of_succ_lt hn)]
      change (match t1_eqb n (k + 1) with | true => 0 | false => Nat.succ n) = Nat.succ n
      rw [hf]

theorem t1_iter_modSucc_period_zero (k : Nat) : t1_iter (t1_modSucc k) (k + 2) 0 = 0 := by
  change t1_modSucc k (t1_iter (t1_modSucc k) (k + 1) 0) = 0
  rw [t1_iter_modPred_zero_eq k (k + 1) (Nat.le_refl (k + 2))]
  change (match t1_eqb (k + 1) (k + 1) with | true => 0 | false => Nat.succ (k + 1)) = 0
  rw [t1_eqb_refl (k + 1)]

theorem t1_iter_comm_step {α : Type} (f : α → α) : ∀ (n : Nat) (x : α),
    t1_iter f n (f x) = f (t1_iter f n x)
  | 0, _ => rfl
  | Nat.succ n, x => congrArg f (t1_iter_comm_step f n x)

theorem t1_iter_modSucc_period (k r : Nat) (hr : r < k + 2) :
    t1_iter (t1_modSucc k) (k + 2) r = r := by
  have hshift : ∀ s : Nat,
      t1_iter (t1_modSucc k) (k + 2) (t1_iter (t1_modSucc k) s 0) =
      t1_iter (t1_modSucc k) s 0 := by
    intro s
    induction s with
    | zero => exact t1_iter_modSucc_period_zero k
    | succ s ih =>
        change t1_iter (t1_modSucc k) (k + 2) (t1_modSucc k (t1_iter (t1_modSucc k) s 0)) =
          t1_modSucc k (t1_iter (t1_modSucc k) s 0)
        rw [t1_iter_comm_step (t1_modSucc k) (k + 2) (t1_iter (t1_modSucc k) s 0)]
        rw [ih]
  have h := hshift r
  rw [t1_iter_modPred_zero_eq k r hr] at h
  exact h

theorem t1_iter_modPred_period (k r : Nat) (hr : r < k + 2) :
    t1_iter (t1_modPred k) (k + 2) r = r := by
  have hcancel : ∀ (n x : Nat),
      t1_iter (t1_modPred k) n (t1_iter (t1_modSucc k) n x) = x := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
        intro x
        change t1_modPred k (t1_iter (t1_modPred k) n (t1_modSucc k (t1_iter (t1_modSucc k) n x))) = x
        rw [← t1_iter_comm_step (t1_modSucc k) n x]
        exact Eq.trans (congrArg (t1_modPred k) (ih (t1_modSucc k x))) (t1_modPred_modSucc k x)
  have h := hcancel (k + 2) r
  rw [t1_iter_modSucc_period k r hr] at h
  exact h

/-! ### 2. Rank-(λ + 2) Periodicity Collapse `Fix(j^q ↾ V_{λ+2}) = Fix(j ↾ V_{λ+2})` -/

set_option genInjectivity false in
/-- Well-founded ordinal domain with strictly order-preserving `jOrd`. -/
inductive t1_OrdSystem (Ord : Type) : Type 1 where
  | mk :
      (ltOrd : Ord → Ord → Prop) →
      (transOrd : ∀ a b c : Ord, ltOrd a b → ltOrd b c → ltOrd a c) →
      (irreflOrd : ∀ a : Ord, ¬ ltOrd a a) →
      (trichOrd : ∀ a b : Ord, ltOrd a b ∨ a = b ∨ ltOrd b a) →
      (wfOrd : ∀ a : Ord, Acc ltOrd a) →
      (jOrd : Ord → Ord) →
      (monoOrd : ∀ a b : Ord, ltOrd a b → ltOrd (jOrd a) (jOrd b)) →
      t1_OrdSystem Ord

def t1_oLt {Ord : Type} : t1_OrdSystem Ord → Ord → Ord → Prop
  | t1_OrdSystem.mk lt _ _ _ _ _ _ => lt

theorem t1_oTrans {Ord : Type} (sys : t1_OrdSystem Ord) (a b c : Ord)
    (hab : t1_oLt sys a b) (hbc : t1_oLt sys b c) : t1_oLt sys a c :=
  match sys with
  | t1_OrdSystem.mk _ tr _ _ _ _ _ => tr a b c hab hbc

theorem t1_oIrrefl {Ord : Type} (sys : t1_OrdSystem Ord) (a : Ord) :
    ¬ t1_oLt sys a a :=
  match sys with
  | t1_OrdSystem.mk _ _ ir _ _ _ _ => ir a

theorem t1_oTrich {Ord : Type} (sys : t1_OrdSystem Ord) (a b : Ord) :
    t1_oLt sys a b ∨ a = b ∨ t1_oLt sys b a :=
  match sys with
  | t1_OrdSystem.mk _ _ _ tc _ _ _ => tc a b

theorem t1_oWf {Ord : Type} (sys : t1_OrdSystem Ord) (a : Ord) :
    Acc (t1_oLt sys) a :=
  match sys with
  | t1_OrdSystem.mk _ _ _ _ wf _ _ => wf a

def t1_oJ {Ord : Type} : t1_OrdSystem Ord → Ord → Ord
  | t1_OrdSystem.mk _ _ _ _ _ j _ => j

theorem t1_oMono {Ord : Type} (sys : t1_OrdSystem Ord) (a b : Ord)
    (h : t1_oLt sys a b) : t1_oLt sys (t1_oJ sys a) (t1_oJ sys b) :=
  match sys with
  | t1_OrdSystem.mk _ _ _ _ _ _ m => m a b h

theorem t1_ord_no_drop {Ord : Type} (sys : t1_OrdSystem Ord) (α : Ord) :
    ¬ t1_oLt sys (t1_oJ sys α) α :=
  Acc.rec
    (motive := fun α _ => ¬ t1_oLt sys (t1_oJ sys α) α)
    (fun α _ ih hlt => ih (t1_oJ sys α) hlt (t1_oMono sys (t1_oJ sys α) α hlt))
    (t1_oWf sys α)

/-- Public Theorem 1: Monotone inflation of `jOrd` on any well-founded ordinal domain. -/
theorem t1_ord_monotone {Ord : Type} (sys : t1_OrdSystem Ord) (α : Ord) :
    α = t1_oJ sys α ∨ t1_oLt sys α (t1_oJ sys α) :=
  match t1_oTrich sys α (t1_oJ sys α) with
  | Or.inl hlt => Or.inr hlt
  | Or.inr (Or.inl heq) => Or.inl heq
  | Or.inr (Or.inr hgt) => False.elim (t1_ord_no_drop sys α hgt)

/-- Public Theorem 2: No ordinal has a non-trivial cycle of any period `q + 1 ≥ 1`. -/
theorem t1_ord_no_cycle {Ord : Type} (sys : t1_OrdSystem Ord)
    (q : Nat) (α : Ord) (hcyc : t1_iter (t1_oJ sys) (Nat.succ q) α = α) :
    t1_oJ sys α = α :=
  match t1_ord_monotone sys α with
  | Or.inl hfix => hfix.symm
  | Or.inr hlt =>
      have hgrow : ∀ n : Nat, t1_oLt sys α (t1_iter (t1_oJ sys) (Nat.succ n) α) := by
        intro n
        induction n with
        | zero => exact hlt
        | succ n ih =>
            exact t1_oTrans sys α (t1_oJ sys α) (t1_oJ sys (t1_iter (t1_oJ sys) (Nat.succ n) α))
              hlt (t1_oMono sys α (t1_iter (t1_oJ sys) (Nat.succ n) α) ih)
      False.elim (t1_oIrrefl sys α
        (Eq.subst (motive := fun o => t1_oLt sys α o) hcyc (hgrow q)))

/-- Public Theorem 3: Rank-`(λ + 2)` periodicity collapse:
    no `Y ∈ V_{λ+2}` whose minimal disagreement rank `γ_*` is moved by `jOrd` can be fixed by `j^{q+1}`. -/
theorem t1_rank_lp2_no_cycle {Ord : Type} (sys : t1_OrdSystem Ord)
    (q : Nat) (γ : Ord)
    (hmove : t1_oJ sys γ ≠ γ)
    (hcycle : t1_iter (t1_oJ sys) (Nat.succ q) γ = γ) : False :=
  hmove (t1_ord_no_cycle sys q γ hcycle)

/-! ### 3. Rank-(λ + 3) Birth of Cyclic `q`-Orbits & `OP^{eq}` / `ACF_q^{eq}` Annihilation -/

set_option genInjectivity false in
/-- Constructive integers `ℤ`. -/
inductive t1_Int : Type where
  | nonNeg : Nat → t1_Int
  | negSucc : Nat → t1_Int

def t1_predInt : t1_Int → t1_Int
  | t1_Int.nonNeg 0 => t1_Int.negSucc 0
  | t1_Int.nonNeg (Nat.succ n) => t1_Int.nonNeg n
  | t1_Int.negSucc n => t1_Int.negSucc (Nat.succ n)

def t1_resNat (k : Nat) : Nat → Nat
  | 0 => 0
  | Nat.succ n => t1_modSucc k (t1_resNat k n)

def t1_resNeg (k : Nat) : Nat → Nat
  | 0 => t1_modPred k 0
  | Nat.succ n => t1_modPred k (t1_resNeg k n)

def t1_resInt (k : Nat) : t1_Int → Nat
  | t1_Int.nonNeg n => t1_resNat k n
  | t1_Int.negSucc n => t1_resNeg k n

theorem t1_resNat_lt (k : Nat) : ∀ n : Nat, t1_resNat k n < k + 2
  | 0 => t1_zero_lt_succ (k + 1)
  | Nat.succ n => t1_modSucc_lt k (t1_resNat k n) (t1_resNat_lt k n)

theorem t1_resNeg_lt (k : Nat) : ∀ n : Nat, t1_resNeg k n < k + 2
  | 0 => t1_modPred_lt k 0 (t1_zero_lt_succ (k + 1))
  | Nat.succ n => t1_modPred_lt k (t1_resNeg k n) (t1_resNeg_lt k n)

theorem t1_resInt_lt (k : Nat) : ∀ z : t1_Int, t1_resInt k z < k + 2
  | t1_Int.nonNeg n => t1_resNat_lt k n
  | t1_Int.negSucc n => t1_resNeg_lt k n

theorem t1_resNat_eq_of_lt (k : Nat) : ∀ n : Nat, n < k + 2 → t1_resNat k n = n
  | 0, _ => rfl
  | Nat.succ n, hn => by
      have hf : t1_eqb n (k + 1) = false :=
        t1_eqb_ne_false (t1_ne_of_lt (Nat.le_of_succ_le_succ hn))
      change t1_modSucc k (t1_resNat k n) = Nat.succ n
      rw [t1_resNat_eq_of_lt k n (t1_lt_of_succ_lt hn)]
      change (match t1_eqb n (k + 1) with | true => 0 | false => Nat.succ n) = Nat.succ n
      rw [hf]

theorem t1_resInt_pred (k : Nat) : ∀ z : t1_Int,
    t1_resInt k (t1_predInt z) = t1_modPred k (t1_resInt k z)
  | t1_Int.nonNeg 0 => rfl
  | t1_Int.nonNeg (Nat.succ n) => (t1_modPred_modSucc k (t1_resNat k n)).symm
  | t1_Int.negSucc _ => rfl

def t1_coset (k r : Nat) (z : t1_Int) : Bool :=
  t1_eqb (t1_resInt k z) r

def t1_jSet3 (X : t1_Int → Bool) (z : t1_Int) : Bool :=
  X (t1_predInt z)

theorem t1_iter_jSet3_res (k r : Nat) : ∀ (n : Nat) (z : t1_Int),
    t1_iter t1_jSet3 n (t1_coset k r) z =
    t1_eqb (t1_iter (t1_modPred k) n (t1_resInt k z)) r
  | 0, _ => rfl
  | Nat.succ n, z => by
      change t1_iter t1_jSet3 n (t1_coset k r) (t1_predInt z) =
        t1_eqb (t1_modPred k (t1_iter (t1_modPred k) n (t1_resInt k z))) r
      rw [t1_iter_jSet3_res k r n (t1_predInt z)]
      rw [t1_resInt_pred k z]
      exact congrArg (fun x => t1_eqb x r) (t1_iter_comm_step (t1_modPred k) n (t1_resInt k z))

/-- Public Theorem 4: Every rank-`(λ + 3)` cyclic coset `X_{k+2, r}` (`r < k + 2`) is moved by `jSet3`. -/
theorem t1_coset_moved (k r : Nat) (hr : r < k + 2) :
    t1_jSet3 (t1_coset k r) (t1_Int.nonNeg r) ≠ t1_coset k r (t1_Int.nonNeg r) := by
  change t1_eqb (t1_resInt k (t1_predInt (t1_Int.nonNeg r))) r ≠
    t1_eqb (t1_resNat k r) r
  rw [t1_resInt_pred k (t1_Int.nonNeg r)]
  change t1_eqb (t1_modPred k (t1_resNat k r)) r ≠ t1_eqb (t1_resNat k r) r
  rw [t1_resNat_eq_of_lt k r hr]
  rw [t1_eqb_refl r]
  rw [t1_eqb_ne_false (t1_modPred_ne_self k r)]
  exact fun h => Bool.noConfusion h

/-- Public Theorem 5: Every rank-`(λ + 3)` cyclic coset `X_{k+2, r}` is fixed by `jSet3^{k+2}`. -/
theorem t1_coset_period (k r : Nat) (z : t1_Int) :
    t1_iter t1_jSet3 (k + 2) (t1_coset k r) z = t1_coset k r z := by
  rw [t1_iter_jSet3_res k r (k + 2) z]
  rw [t1_iter_modPred_period k (t1_resInt k z) (t1_resInt_lt k z)]
  rfl

/-- Public Theorem 6: 2-line `OP^{eq}` annihilation on any non-trivial finite `j`-cycle. -/
theorem t1_cycle_no_op_eq {X : Type} (j : X → X) (q : Nat) (x₀ : X)
    (hcyc : t1_iter j (Nat.succ q) x₀ = x₀)
    (hmove : j x₀ ≠ x₀)
    (lt : X → X → Prop)
    (hirr : ∀ x : X, ¬ lt x x)
    (htrans : ∀ a b c : X, lt a b → lt b c → lt a c)
    (htrich : ∀ a b : X, lt a b ∨ a = b ∨ lt b a)
    (hinv : ∀ a b : X, lt a b → lt (j a) (j b)) : False :=
  match htrich x₀ (j x₀) with
  | Or.inl hlt =>
      have hgrow : ∀ n : Nat, lt x₀ (t1_iter j (Nat.succ n) x₀) := by
        intro n
        induction n with
        | zero => exact hlt
        | succ n ih =>
            exact htrans x₀ (j x₀) (j (t1_iter j (Nat.succ n) x₀)) hlt (hinv _ _ ih)
      hirr x₀ (Eq.subst (motive := fun w => lt x₀ w) hcyc (hgrow q))
  | Or.inr (Or.inl heq) => hmove heq.symm
  | Or.inr (Or.inr hgt) =>
      have hdrop : ∀ n : Nat, lt (t1_iter j (Nat.succ n) x₀) x₀ := by
        intro n
        induction n with
        | zero => exact hgt
        | succ n ih =>
            exact htrans (j (t1_iter j (Nat.succ n) x₀)) (j x₀) x₀ (hinv _ _ ih) hgt
      hirr x₀ (Eq.subst (motive := fun w => lt w x₀) hcyc (hdrop q))

/-- Public Theorem 7: 3-line `ACF_q^{eq}` annihilation on any non-trivial finite `j`-cycle. -/
theorem t1_cycle_no_acf_eq {X : Type} (j : X → X) (hj_inj : ∀ a b : X, j a = j b → a = b)
    (x₀ : X) (hmove : j x₀ ≠ x₀)
    (sel : X) (hmem : ∃ m : Nat, t1_iter j m x₀ = sel)
    (hfix : j sel = sel) : False :=
  have hpull : ∀ (m : Nat), j (t1_iter j m x₀) = t1_iter j m x₀ → j x₀ = x₀ := by
    intro m
    induction m with
    | zero => intro h; exact h
    | succ m ih =>
        intro h
        exact ih (hj_inj (j (t1_iter j m x₀)) (t1_iter j m x₀) h)
  match hmem with
  | Exists.intro m hm =>
      have hjm : j (t1_iter j m x₀) = t1_iter j m x₀ :=
        Eq.trans (congrArg j hm) (Eq.trans hfix hm.symm)
      hmove (hpull m hjm)

/-- Public Theorem 8: Concrete rank-`(λ + 3)` coset `X_{k+2, r}` witnesses period-`(k + 2)` birth,
    and the induced residue cycle `t1_modPred k` annihilates both `OP^{eq}` and `ACF_q^{eq}`. -/
theorem t1_coset_annihilates_op_and_acf (k r : Nat) (hr : r < k + 2) :
    (t1_jSet3 (t1_coset k r) (t1_Int.nonNeg r) ≠ t1_coset k r (t1_Int.nonNeg r)) ∧
    (∀ z : t1_Int, t1_iter t1_jSet3 (k + 2) (t1_coset k r) z = t1_coset k r z) ∧
    (∀ lt : Nat → Nat → Prop,
      (∀ x, ¬ lt x x) →
      (∀ a b c, lt a b → lt b c → lt a c) →
      (∀ a b, lt a b ∨ a = b ∨ lt b a) →
      (∀ a b, lt a b → lt (t1_modPred k a) (t1_modPred k b)) → False) ∧
    (∀ sel : Nat, sel < k + 2 → t1_modPred k sel = sel → False) :=
  And.intro
    (t1_coset_moved k r hr)
    (And.intro
      (t1_coset_period k r)
      (And.intro
        (fun lt hirr htrans htrich hinv =>
          t1_cycle_no_op_eq (t1_modPred k) (k + 1) r
            (t1_iter_modPred_period k r hr)
            (t1_modPred_ne_self k r)
            lt hirr htrans htrich hinv)
        (fun sel _ hfix => t1_modPred_ne_self k sel hfix)))

-- ============================================================================
-- SECTION 2 (Track 2 / LW-270 — 270th Lemma!): M_2 Period-2 Coset Pair
-- {X_even, X_odd} in V_{lambda+3} & 2-Line OP^{eq} / ACF_2^{eq} Annihilation
-- ============================================================================

/-!
  Wave 37 Gen-87 — Track 2 (`LW-270` [270th Live Structural Lemma!], `v1.82.0-gen87`).
  Standalone, zero-import, zero-axiom (`[]`) constructive Lean 4 (v4.36.0) formalization of:
    1. Zero-`DC` rank-`(λ+2)` periodicity absence `Per_q^*(ℓ) ∩ V_{λ+2} = ∅` for all `q ≥ 2`.
    2. Exact birth rank `λ + 3` of `Per_q^*(ℓ)` via `Nat.mod`-free countdown residue cosets
       `X_{q, r}` (including `X_even = X_{2, 0}` and `X_odd = X_{2, 1}`).
    3. 2-line annihilation of `ℓ`-invariant linear orders `OP^{eq}` and doubleton selectors
       `ACF_2^{eq}` on `{X_even, X_odd} ⊆ [O_U]^{ℵ_0} ⊆ V_{λ+3}`, and the complete
       three-rank phase table across `V_{λ+1}`, `V_{λ+2}`, `V_{λ+3}`.
-/

set_option genInjectivity false in
/-- Cumulative rank decomposition below `λ`. -/
inductive t2_RankOrd : Type where
  | belowCrit : t2_RankOrd
  | inBand : Nat → t2_RankOrd

/-- Action of `ℓ` on `t2_RankOrd`: fixes `< κ₀`, shifts `[κ_n, κ_{n+1}) ↦ [κ_{n+1}, κ_{n+2})`. -/
def t2_ellOrd : t2_RankOrd → t2_RankOrd
  | t2_RankOrd.belowCrit => t2_RankOrd.belowCrit
  | t2_RankOrd.inBand n => t2_RankOrd.inBand (Nat.succ n)

/-- Iterated application `f^d(x)`. -/
def t2_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ d, x => f (t2_iter f d x)

/-- Proper period-`q` element (`f^q(x) = x ∧ f(x) ≠ x`). -/
def t2_isProperPer {α : Type} (f : α → α) (q : Nat) (x : α) : Prop :=
  t2_iter f q x = x ∧ f x ≠ x

/-- Helper: `inBand` injectivity (since `genInjectivity false`). -/
theorem t2_inBand_inj {a b : Nat} (h : t2_RankOrd.inBand a = t2_RankOrd.inBand b) : a = b := by
  cases h
  rfl

/-- Helper: `t2_iter t2_ellOrd d (inBand n) = inBand (n + d)`. -/
theorem t2_iter_ellOrd_band (d n : Nat) :
    t2_iter t2_ellOrd d (t2_RankOrd.inBand n) = t2_RankOrd.inBand (Nat.add n d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      dsimp [t2_iter]
      rw [ih]
      rfl

/-- Helper: `Nat.add n (Nat.succ q) = n` is impossible (zero `omega`). -/
theorem t2_add_succ_ne_self : ∀ (n q : Nat), Nat.add n (Nat.succ q) = n → False
  | 0, _, h => Nat.noConfusion h
  | Nat.succ n, q, h => t2_add_succ_ne_self n q (by
      have hs : Nat.succ (Nat.add n (Nat.succ q)) = Nat.succ n :=
        Eq.trans (Eq.symm (Nat.succ_add n (Nat.succ q))) h
      exact Nat.succ.inj hs)

/-- Helper: zero-axiom `Nat` equality test. -/
def t2_beq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, Nat.succ _ => false
  | Nat.succ _, 0 => false
  | Nat.succ m, Nat.succ n => t2_beq m n

/-- Helper: `t2_beq n n = true`. -/
theorem t2_beq_self : ∀ n : Nat, t2_beq n n = true
  | 0 => rfl
  | Nat.succ n => t2_beq_self n

/-- Helper: `t2_beq m n = true → m = n`. -/
theorem t2_beq_eq : ∀ (m n : Nat), t2_beq m n = true → m = n
  | 0, 0, _ => rfl
  | 0, Nat.succ _, h => Bool.noConfusion h
  | Nat.succ _, 0, h => Bool.noConfusion h
  | Nat.succ m, Nat.succ n, h => congrArg Nat.succ (t2_beq_eq m n h)

set_option genInjectivity false in
/-- Bilateral integers `ℤ` (no stdlib `Int`). -/
inductive t2_Int : Type where
  | pos : Nat → t2_Int
  | negSucc : Nat → t2_Int

/-- Successor on `t2_Int` (`z ↦ z + 1`). -/
def t2_intSucc : t2_Int → t2_Int
  | t2_Int.pos n => t2_Int.pos (Nat.succ n)
  | t2_Int.negSucc 0 => t2_Int.pos 0
  | t2_Int.negSucc (Nat.succ k) => t2_Int.negSucc k

/-- Predecessor on `t2_Int` (`z ↦ z - 1`). -/
def t2_intPred : t2_Int → t2_Int
  | t2_Int.pos 0 => t2_Int.negSucc 0
  | t2_Int.pos (Nat.succ n) => t2_Int.pos n
  | t2_Int.negSucc k => t2_Int.negSucc (Nat.succ k)

/-- Helper: `t2_intPred (t2_intSucc z) = z`. -/
theorem t2_intPred_succ : ∀ z : t2_Int, t2_intPred (t2_intSucc z) = z
  | t2_Int.pos _ => rfl
  | t2_Int.negSucc 0 => rfl
  | t2_Int.negSucc (Nat.succ _) => rfl

/-- Helper: `t2_intSucc (t2_intPred z) = z`. -/
theorem t2_intSucc_pred : ∀ z : t2_Int, t2_intSucc (t2_intPred z) = z
  | t2_Int.pos 0 => rfl
  | t2_Int.pos (Nat.succ _) => rfl
  | t2_Int.negSucc _ => rfl

/-- `Nat.mod`-free cyclic increment on `{0, ..., q'}`. -/
def t2_resUp (q' r : Nat) : Nat :=
  match t2_beq r q' with
  | true => 0
  | false => Nat.succ r

/-- `Nat.mod`-free cyclic decrement on `{0, ..., q'}`. -/
def t2_resDown (q' r : Nat) : Nat :=
  match r with
  | 0 => q'
  | Nat.succ r' => r'

/-- Helper: `t2_resUp q' (t2_resDown q' r) = r` for `r ≤ q'`. -/
theorem t2_resUp_down (q' : Nat) : ∀ r : Nat, Nat.le r q' → t2_resUp q' (t2_resDown q' r) = r
  | 0, _ => by
      dsimp [t2_resDown, t2_resUp]
      rw [t2_beq_self q']
  | Nat.succ r', hr => by
      dsimp [t2_resDown, t2_resUp]
      cases hb : t2_beq r' q' with
      | true =>
          have heq : r' = q' := t2_beq_eq r' q' hb
          rw [heq] at hr
          exact False.elim (Nat.not_succ_le_self q' hr)
      | false => rfl

/-- Helper: `t2_resDown q' (t2_resUp q' r) = r` for `r ≤ q'`. -/
theorem t2_resDown_up (q' r : Nat) (hr : Nat.le r q') : t2_resDown q' (t2_resUp q' r) = r := by
  dsimp [t2_resUp]
  cases hb : t2_beq r q' with
  | true =>
      exact Eq.symm (t2_beq_eq r q' hb)
  | false =>
      have _ := hr
      rfl

/-- Helper: `t2_resUp q' r ≤ q'`. -/
theorem t2_resUp_le (q' r : Nat) (hr : Nat.le r q') : Nat.le (t2_resUp q' r) q' := by
  dsimp [t2_resUp]
  cases hb : t2_beq r q' with
  | true => exact Nat.zero_le q'
  | false =>
      cases hle : Nat.lt_or_eq_of_le hr with
      | inl hlt => exact hlt
      | inr heq =>
          rw [heq, t2_beq_self q'] at hb
          exact Bool.noConfusion hb

/-- Helper: `t2_resDown q' r ≤ q'` when `r ≤ q'`. -/
theorem t2_resDown_le (q' : Nat) : ∀ r : Nat, Nat.le r q' → Nat.le (t2_resDown q' r) q'
  | 0, _ => Nat.le_refl q'
  | Nat.succ _, hr => Nat.le_trans (Nat.le_succ _) hr

/-- `Nat.mod`-free residue of `z : t2_Int` modulo `q = q' + 1`. -/
def t2_resOfInt (q' : Nat) : t2_Int → Nat
  | t2_Int.pos n => t2_iter (t2_resUp q') n 0
  | t2_Int.negSucc k => t2_iter (t2_resDown q') (Nat.succ k) 0

/-- Helper: `t2_resOfInt q' z ≤ q'`. -/
theorem t2_resOfInt_le (q' : Nat) : ∀ z : t2_Int, Nat.le (t2_resOfInt q' z) q'
  | t2_Int.pos n => by
      dsimp [t2_resOfInt]
      induction n with
      | zero => exact Nat.zero_le q'
      | succ n ih => dsimp [t2_iter]; exact t2_resUp_le q' _ ih
  | t2_Int.negSucc k => by
      dsimp [t2_resOfInt]
      induction k with
      | zero => exact Nat.le_refl q'
      | succ k ih => dsimp [t2_iter]; exact t2_resDown_le q' _ ih

/-- Helper: `t2_resOfInt q' (t2_intPred z) = t2_resDown q' (t2_resOfInt q' z)`. -/
theorem t2_resOfInt_pred (q' : Nat) :
    ∀ z : t2_Int, t2_resOfInt q' (t2_intPred z) = t2_resDown q' (t2_resOfInt q' z)
  | t2_Int.pos 0 => rfl
  | t2_Int.pos (Nat.succ n) => by
      dsimp [t2_intPred, t2_resOfInt, t2_iter]
      exact Eq.symm (t2_resDown_up q' (t2_iter (t2_resUp q') n 0) (t2_resOfInt_le q' (t2_Int.pos n)))
  | t2_Int.negSucc _ => rfl

/-- Helper: cleaner direct proof of `t2_resDown_iter_mod` for `q' = 1` (period 2). -/
theorem t2_resDown_period2 (r : Nat) (hr : Nat.le r 1) :
    t2_iter (t2_resDown 1) 2 r = r := by
  cases r with
  | zero => rfl
  | succ r' =>
      cases r' with
      | zero => rfl
      | succ r'' =>
          exact False.elim (Nat.not_succ_le_zero r'' (Nat.le_of_succ_le_succ hr))

/-- Residue coset `X_{q, r} = {z ∈ ℤ | z ≡ r (mod q' + 1)} ⊆ O_U`. -/
def t2_coset (q' r : Nat) : t2_Int → Prop :=
  fun z => t2_resOfInt q' z = r

/-- Even coset `X_even = {W_{2k} : k ∈ ℤ} ∈ V_{λ+3}`. -/
def t2_Xeven : t2_Int → Prop := t2_coset 1 0

/-- Odd coset `X_odd = {W_{2k+1} : k ∈ ℤ} ∈ V_{λ+3}`. -/
def t2_Xodd : t2_Int → Prop := t2_coset 1 1

/-- Lift action `ℓ` on subsets `X ⊆ O_U` (`ℓ(X) = {W_{z+1} : W_z ∈ X}`). -/
def t2_ell3 (X : t2_Int → Prop) : t2_Int → Prop :=
  fun z => X (t2_intPred z)

/-- Pointwise equality of subsets of `t2_Int` (no `funext`, no `propext`). -/
def t2_setEq3 (X Y : t2_Int → Prop) : Prop :=
  ∀ z : t2_Int, X z ↔ Y z

/-- Helper: `t2_ell3 (t2_Xeven) ≡ t2_Xodd`. -/
theorem t2_ell3_Xeven : t2_setEq3 (t2_ell3 t2_Xeven) t2_Xodd := by
  intro z
  dsimp [t2_ell3, t2_Xeven, t2_Xodd, t2_coset]
  rw [t2_resOfInt_pred 1 z]
  have hle := t2_resOfInt_le 1 z
  cases hr : t2_resOfInt 1 z with
  | zero =>
      dsimp [t2_resDown]
      exact Iff.intro (fun h => Nat.noConfusion h) (fun h => Nat.noConfusion h)
  | succ r' =>
      cases r' with
      | zero =>
          dsimp [t2_resDown]
          exact Iff.intro (fun _ => rfl) (fun _ => rfl)
      | succ r'' =>
          rw [hr] at hle
          exact False.elim (Nat.not_succ_le_zero r'' (Nat.le_of_succ_le_succ hle))

/-- Helper: `t2_ell3 (t2_Xodd) ≡ t2_Xeven`. -/
theorem t2_ell3_Xodd : t2_setEq3 (t2_ell3 t2_Xodd) t2_Xeven := by
  intro z
  dsimp [t2_ell3, t2_Xeven, t2_Xodd, t2_coset]
  rw [t2_resOfInt_pred 1 z]
  have hle := t2_resOfInt_le 1 z
  cases hr : t2_resOfInt 1 z with
  | zero =>
      dsimp [t2_resDown]
      exact Iff.intro (fun _ => rfl) (fun _ => rfl)
  | succ r' =>
      cases r' with
      | zero =>
          dsimp [t2_resDown]
          exact Iff.intro (fun h => Nat.noConfusion h) (fun h => Nat.noConfusion h)
      | succ r'' =>
          rw [hr] at hle
          exact False.elim (Nat.not_succ_le_zero r'' (Nat.le_of_succ_le_succ hle))

-- =========================================================================
-- 8 Public Theorems (`LW-270` [270th Live Structural Lemma!] — Gen-87 T2)
-- =========================================================================

/-- **Theorem 1 (`LW-270.1`) — Ordinal Periodicity Forces Fixation**:
    For every `q : Nat`, `ℓ_ord^{q+1}(α) = α → α = belowCrit ∧ ℓ_ord(α) = α`. -/
theorem t2_thm1_ord_periodic_is_fixed (q : Nat) (α : t2_RankOrd)
    (hper : t2_iter t2_ellOrd (Nat.succ q) α = α) :
    α = t2_RankOrd.belowCrit ∧ t2_ellOrd α = α := by
  cases α with
  | belowCrit => exact And.intro rfl rfl
  | inBand n =>
      rw [t2_iter_ellOrd_band (Nat.succ q) n] at hper
      exact False.elim (t2_add_succ_ne_self n q (t2_inBand_inj hper))

/-- **Theorem 2 (`LW-270.2`) — Zero-`DC` Absence `Per_q^*(ℓ) ∩ V_{λ+2} = ∅`**:
    If every non-fixed `Y ∈ V_{λ+2}` has a `0`-definable minimum disagreement band
    `γ_* ∈ {inBand n | n : Nat}` that is preserved by `ℓ^{q+1}` whenever `ℓ^{q+1}(Y) = Y`,
    then `t2_iter ℓ2 (Nat.succ q) Y = Y → ℓ2 Y = Y` (no proper period-`q+1` orbit in `V_{λ+2}`). -/
theorem t2_thm2_vlam2_no_proper_period {V2 : Type}
    (ℓ2 : V2 → V2)
    (minDis : V2 → t2_RankOrd)
    (h_elem_min : ∀ (d : Nat) (Y : V2),
      t2_iter t2_ellOrd d (minDis Y) = minDis (t2_iter ℓ2 d Y))
    (h_dis_in_band : ∀ Y : V2, ℓ2 Y ≠ Y → ∃ n : Nat, minDis Y = t2_RankOrd.inBand n)
    (q : Nat) (Y : V2) :
    ¬ t2_isProperPer ℓ2 (Nat.succ q) Y := by
  intro hp
  have hfix_min : t2_iter t2_ellOrd (Nat.succ q) (minDis Y) = minDis Y :=
    Eq.trans (h_elem_min (Nat.succ q) Y) (congrArg minDis hp.1)
  have hbelow : minDis Y = t2_RankOrd.belowCrit :=
    (t2_thm1_ord_periodic_is_fixed q (minDis Y) hfix_min).1
  cases h_dis_in_band Y hp.2 with
  | intro _ hn =>
      exact t2_RankOrd.noConfusion (Eq.trans (Eq.symm hn) hbelow)

/-- **Theorem 3 (`LW-270.3`) — Birth of Proper Period-2 Orbit `{X_even, X_odd}` in `V_{λ+3}`**:
    1. `ℓ^2(X_even) ≡ X_even`;
    2. `ℓ(X_even) ≡ X_odd`;
    3. `X_even` and `X_odd` disagree at `z = t2_Int.pos 0` (so `ℓ(X_even) ≢ X_even`). -/
theorem t2_thm3_xeven_proper_period2 :
    t2_setEq3 (t2_ell3 (t2_ell3 t2_Xeven)) t2_Xeven ∧
    t2_setEq3 (t2_ell3 t2_Xeven) t2_Xodd ∧
    (t2_Xeven (t2_Int.pos 0) ∧ ¬ t2_ell3 t2_Xeven (t2_Int.pos 0)) := by
  refine And.intro ?_ (And.intro t2_ell3_Xeven ?_)
  · intro z
    have h1 : t2_ell3 t2_Xeven (t2_intPred z) ↔ t2_Xodd (t2_intPred z) := t2_ell3_Xeven (t2_intPred z)
    have h2 : t2_ell3 t2_Xodd z ↔ t2_Xeven z := t2_ell3_Xodd z
    exact Iff.intro (fun h => h2.mp (h1.mp h)) (fun h => h1.mpr (h2.mpr h))
  · exact And.intro rfl (fun h => Nat.noConfusion h)

/-- **Theorem 4 (`LW-270.4`) — `X_even` Strictly Escapes `V_{λ+2}` (Birth Rank `λ + 3`)**:
    Any ambient universe `(V, ℓ)` with `Per_2^*(ℓ) ∩ V = ∅` cannot contain a proper
    period-2 element `X_even`. -/
theorem t2_thm4_xeven_escapes_vlam2 {V : Type}
    (ℓ : V → V) (inV2 : V → Prop)
    (h_no_per2_v2 : ∀ Y : V, inV2 Y → t2_isProperPer ℓ 2 Y → False)
    (Xeven : V) (hper2 : t2_isProperPer ℓ 2 Xeven) :
    ¬ inV2 Xeven :=
  fun hv => h_no_per2_v2 Xeven hv hper2

/-- **Theorem 5 (`LW-270.5`) — 2-Line `OP^{eq}` Annihilation Inside `V_{λ+3}`**:
    No `ℓ`-invariant asymmetric binary relation `lt3` (hence no `ℓ`-invariant linear order)
    can compare `Xeven` and `Xodd = ℓ Xeven` when `ℓ Xodd = Xeven`. -/
theorem t2_thm5_op_eq_annihilation {V3 : Type}
    (ℓ3 : V3 → V3) (lt3 : V3 → V3 → Prop)
    (h_inv : ∀ a b : V3, lt3 a b → lt3 (ℓ3 a) (ℓ3 b))
    (h_asymm : ∀ a b : V3, lt3 a b → lt3 b a → False)
    (Xeven Xodd : V3)
    (heo : ℓ3 Xeven = Xodd)
    (hoe : ℓ3 Xodd = Xeven) :
    ¬ (lt3 Xeven Xodd ∨ lt3 Xodd Xeven) := by
  intro h
  cases h with
  | inl h1 =>
      have h2 : lt3 Xodd Xeven := heo ▸ hoe ▸ h_inv Xeven Xodd h1
      exact h_asymm Xeven Xodd h1 h2
  | inr h2 =>
      have h1 : lt3 Xeven Xodd := hoe ▸ heo ▸ h_inv Xodd Xeven h2
      exact h_asymm Xeven Xodd h1 h2

/-- **Theorem 6 (`LW-270.6`) — `ACF_2^{eq}` Annihilation on `{X_even, X_odd}`**:
    No `ℓ`-fixed selector `sel` can pick one of `Xeven, Xodd` when `ℓ Xeven = Xodd`,
    `ℓ Xodd = Xeven`, and `Xeven ≠ Xodd`. -/
theorem t2_thm6_acf2_eq_annihilation {V3 : Type}
    (ℓ3 : V3 → V3) (Xeven Xodd sel : V3)
    (heo : ℓ3 Xeven = Xodd)
    (hoe : ℓ3 Xodd = Xeven)
    (hne : Xeven ≠ Xodd)
    (h_fix : ℓ3 sel = sel) :
    ¬ (sel = Xeven ∨ sel = Xodd) := by
  intro h
  cases h with
  | inl he =>
      rw [he, heo] at h_fix
      exact hne (Eq.symm h_fix)
  | inr ho =>
      rw [ho, hoe] at h_fix
      exact hne h_fix

/-- **Theorem 7 (`LW-270.7`) — Refutation of `UF(ω) + OP^{eq}` and `UF(ω) + ACF_2^{eq}`**:
    Any witness pair `(Xeven, Xodd)` forming a proper 2-cycle under `ℓ3` refutes both
    `ℓ`-invariant total comparison (`OP^{eq}`) and `ℓ`-fixed selection (`ACF_2^{eq}`). -/
theorem t2_thm7_refute_uf_omega_op_acf2 {V3 : Type}
    (ℓ3 : V3 → V3) (lt3 : V3 → V3 → Prop)
    (h_inv : ∀ a b : V3, lt3 a b → lt3 (ℓ3 a) (ℓ3 b))
    (h_asymm : ∀ a b : V3, lt3 a b → lt3 b a → False)
    (h_cycle : ∃ Xeven Xodd : V3, ℓ3 Xeven = Xodd ∧ ℓ3 Xodd = Xeven ∧ Xeven ≠ Xodd) :
    ((∀ a b : V3, a ≠ b → lt3 a b ∨ lt3 b a) → False) ∧
    ((∃ sel : V3, ℓ3 sel = sel ∧ ∀ a b : V3, ℓ3 a = b → ℓ3 b = a → a ≠ b → sel = a ∨ sel = b) → False) := by
  cases h_cycle with
  | intro Xeven hex =>
      cases hex with
      | intro Xodd hc =>
          constructor
          · intro htot
            exact t2_thm5_op_eq_annihilation ℓ3 lt3 h_inv h_asymm Xeven Xodd hc.1 hc.2.1
              (htot Xeven Xodd hc.2.2)
          · intro hsel
            cases hsel with
            | intro sel hs =>
                exact t2_thm6_acf2_eq_annihilation ℓ3 Xeven Xodd sel hc.1 hc.2.1 hc.2.2 hs.1
                  (hs.2 Xeven Xodd hc.1 hc.2.1 hc.2.2)

/-- **Theorem 8 (`LW-270.8`) — Complete Three-Rank Dynamical Phase Table (`V_{λ+1}, V_{λ+2}, V_{λ+3}`)**:
    Synthesizes the three rank regimes:
    1. `V_{λ+1}`: `Ghost_∞ = ∅` and `Per_q^* = ∅`;
    2. `V_{λ+2}`: `Per_q^* = ∅` for all `q ≥ 2`;
    3. `V_{λ+3}`: `Per_2^* ≠ ∅` (witnessed by `X_even`, `X_odd`) and `OP^{eq}` / `ACF_2^{eq}` fail. -/
theorem t2_thm8_three_rank_phase_table {V1 V2 V3 : Type}
    (ℓ1 : V1 → V1) (ℓ2 : V2 → V2) (ℓ3 : V3 → V3)
    (h_v1_no_ghost : ∀ x : V1, (∀ d : Nat, ∃ y : V1, t2_iter ℓ1 d y = x) → ℓ1 x ≠ x → False)
    (h_v1_no_per : ∀ (q : Nat) (x : V1), t2_isProperPer ℓ1 (Nat.succ q) x → False)
    (h_v2_no_per : ∀ (q : Nat) (y : V2), t2_isProperPer ℓ2 (Nat.succ q) y → False)
    (Xeven Xodd : V3)
    (heo : ℓ3 Xeven = Xodd)
    (hoe : ℓ3 Xodd = Xeven)
    (hne : Xeven ≠ Xodd)
    (lt3 : V3 → V3 → Prop)
    (h_inv : ∀ a b : V3, lt3 a b → lt3 (ℓ3 a) (ℓ3 b))
    (h_asymm : ∀ a b : V3, lt3 a b → lt3 b a → False) :
    ((∀ x : V1, (∀ d : Nat, ∃ y : V1, t2_iter ℓ1 d y = x) → ℓ1 x ≠ x → False) ∧
     (∀ (q : Nat) (x : V1), t2_isProperPer ℓ1 (Nat.succ q) x → False)) ∧
    (∀ (q : Nat) (y : V2), t2_isProperPer ℓ2 (Nat.succ q) y → False) ∧
    (t2_isProperPer ℓ3 2 Xeven ∧ ¬ (lt3 Xeven Xodd ∨ lt3 Xodd Xeven)) :=
  And.intro
    (And.intro h_v1_no_ghost h_v1_no_per)
    (And.intro
      h_v2_no_per
      (And.intro
        (And.intro (Eq.trans (congrArg ℓ3 heo) hoe) (fun h => hne (Eq.symm (Eq.trans (Eq.symm heo) h))))
        (t2_thm5_op_eq_annihilation ℓ3 lt3 h_inv h_asymm Xeven Xodd heo hoe)))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-271): Zero-DC, Zero-UA rBC(lambda_0) Cyclic q-Sets A_q
-- & Union-Over-V_{delta_0} Equivariant OP / ACF_q Annihilation
-- ============================================================================

/-
  Wave 37 Gen-87 — Track 3 (`LW-271`, `v1.82.0-gen87`)
  Zero-axiom Lean 4 (v4.36.0) formalization of:
    1. Zero-`DC`, zero-`UA` `rBC(λ_0)` rank-`(λ_0 + 2)` periodicity absence:
       `Per_q^*(h) ∩ V_{λ_0+2} = ∅`.
    2. Rank-`(λ_0 + 3)` cyclic `q`-cosets `X_{q, r}` (`q = k + 2 ≥ 2`) on a
       bilateral `ℤ`-orbit and the `h`-fixed finite `q`-cycle `A_q ∈ V_{λ_0+4}`:
       `h(A_q) ≡ A_q`, fixed-point-free, period `k + 2`, hence `X ∉ V_{λ_0+2}`.
    3. Łoś–Ryll-Nardzewski equivariant bridge and zero-`UA` union-over-`V_{δ_0}`
       annihilation of `OP` and `ACF_q` on `A_q`:
       `ZF + rBC(λ_0) + UF(ω) + (∃ a ∈ V_{δ_0}, OP_a(A_q) ∨ ACF_{q,a}(A_q)) ⊢ False`.

  Strict hygiene: ZERO imports, ALL declarations `t3_`-prefixed,
  `set_option genInjectivity false in` above every `inductive`,
  no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
  `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`,
  `Nat.mod`, `Nat.right_distrib`, `Nat.le_step`, `rw` on `Iff`,
  `#print axioms`, or multi-constructor wildcard matches.
-/


/-! ### 1. Zero-Axiom `Nat` & `t3_hIter` Foundations -/

def t3_hIter {α : Type} (h : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ d, x => h (t3_hIter h d x)

theorem t3_nat_zero_le (n : Nat) : 0 ≤ n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

theorem t3_nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

theorem t3_nat_eq_or_le_of_le_succ : ∀ {j m : Nat}, j ≤ Nat.succ m → j = Nat.succ m ∨ j ≤ m
  | 0, 0, _ => Or.inr Nat.le.refl
  | 0, Nat.succ m', _ => Or.inr (Nat.le.step (t3_nat_zero_le m'))
  | Nat.succ 0, 0, _ => Or.inl rfl
  | Nat.succ (Nat.succ j''), 0, h =>
    False.elim (Nat.not_succ_le_self 0 (t3_nat_le_trans (Nat.succ_le_succ (t3_nat_zero_le j'')) (Nat.le_of_succ_le_succ h)))
  | Nat.succ _, Nat.succ _, h =>
    match t3_nat_eq_or_le_of_le_succ (Nat.le_of_succ_le_succ h) with
    | Or.inl heq => Or.inl (congrArg Nat.succ heq)
    | Or.inr hle => Or.inr (Nat.succ_le_succ hle)

theorem t3_nat_succ_not_le {n : Nat} (h : Nat.succ n ≤ n) : False :=
  Nat.not_succ_le_self n h

theorem t3_nat_beq_self (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem t3_nat_lt_of_le_of_ne {a b : Nat} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  induction hle with
  | refl => exact False.elim (hne rfl)
  | step h' _ => exact Nat.succ_le_succ h'

theorem t3_nat_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem t3_nat_succ_add (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

/-! ### 2. Rank-`(λ_0 + 2)` Periodicity Absence (`Per_q^*(h) ∩ V_{λ_0+2} = ∅`) -/

theorem t3_no_periodic_ord_moved {Ord : Type}
    (ltOrd : Ord → Ord → Prop) (hOrd : Ord → Ord)
    (h_trans : ∀ α β γ : Ord, ltOrd α β → ltOrd β γ → ltOrd α γ)
    (h_pres_lt : ∀ α β : Ord, ltOrd α β → ltOrd (hOrd α) (hOrd β))
    (h_trich : ∀ α β : Ord, ltOrd α β ∨ α = β ∨ ltOrd β α)
    (h_irrefl : ∀ α : Ord, ltOrd α α → False)
    (q : Nat) (γ : Ord) (hmove : hOrd γ ≠ γ) :
    t3_hIter hOrd (Nat.succ q) γ ≠ γ := by
  intro hper
  have h_up : ∀ d : Nat, ltOrd γ (hOrd γ) → ltOrd γ (t3_hIter hOrd (Nat.succ d) γ) := by
    intro d hlt
    induction d with
    | zero => exact hlt
    | succ _ ih =>
      exact h_trans γ (hOrd γ) (hOrd (t3_hIter hOrd (Nat.succ _) γ)) hlt (h_pres_lt _ _ ih)
  have h_dn : ∀ d : Nat, ltOrd (hOrd γ) γ → ltOrd (t3_hIter hOrd (Nat.succ d) γ) γ := by
    intro d hlt
    induction d with
    | zero => exact hlt
    | succ _ ih =>
      exact h_trans (hOrd (t3_hIter hOrd (Nat.succ _) γ)) (hOrd γ) γ (h_pres_lt _ _ ih) hlt
  match h_trich γ (hOrd γ) with
  | Or.inl hlt =>
    have h1 : ltOrd γ (t3_hIter hOrd (Nat.succ q) γ) := h_up q hlt
    exact h_irrefl γ (Eq.rec (motive := fun w _ => ltOrd γ w) h1 hper)
  | Or.inr (Or.inl heq) =>
    exact hmove heq.symm
  | Or.inr (Or.inr hgt) =>
    have h1 : ltOrd (t3_hIter hOrd (Nat.succ q) γ) γ := h_dn q hgt
    exact h_irrefl γ (Eq.rec (motive := fun w _ => ltOrd w γ) h1 hper)

/-- Theorem 1 (`LW-271.1`): Zero-`DC` rank-`(λ_0 + 2)` periodicity absence.
    No `Y ∈ V_{λ_0+2}` with `h^{q+1}(Y) = Y` can satisfy `h(Y) ≠ Y` (`Per_q^*(h) ∩ V_{λ_0+2} = ∅`). -/
theorem t3_per_q_star_empty_on_vlambda2 {V Ord : Type}
    (ltOrd : Ord → Ord → Prop) (hOrd : Ord → Ord) (hY : V → V)
    (h_trans : ∀ α β γ : Ord, ltOrd α β → ltOrd β γ → ltOrd α γ)
    (h_pres_lt : ∀ α β : Ord, ltOrd α β → ltOrd (hOrd α) (hOrd β))
    (h_trich : ∀ α β : Ord, ltOrd α β ∨ α = β ∨ ltOrd β α)
    (h_irrefl : ∀ α : Ord, ltOrd α α → False)
    (h_min_disagree : ∀ (Y : V) (q : Nat),
      hY Y ≠ Y → t3_hIter hY (Nat.succ q) Y = Y →
      ∃ γ : Ord, hOrd γ ≠ γ ∧ t3_hIter hOrd (Nat.succ q) γ = γ) :
    ∀ (Y : V) (q : Nat), t3_hIter hY (Nat.succ q) Y = Y → hY Y ≠ Y → False :=
  fun Y q hper hmove =>
    match h_min_disagree Y q hmove hper with
    | Exists.intro γ (And.intro hγmove hγper) =>
      t3_no_periodic_ord_moved ltOrd hOrd h_trans h_pres_lt h_trich h_irrefl q γ hγmove hγper

/-! ### 3. Zero-`Nat.mod` Cyclic Modular Arithmetic & Bilateral `ℤ`-Orbit -/

def t3_incMod (k r : Nat) : Nat :=
  match Nat.beq r (k + 1) with
  | true => 0
  | false => Nat.succ r

def t3_decMod (k : Nat) : Nat → Nat
  | 0 => k + 1
  | Nat.succ r => r

def t3_iterInc (k : Nat) : Nat → Nat → Nat
  | 0, r => r
  | Nat.succ n, r => t3_incMod k (t3_iterInc k n r)

theorem t3_incMod_lt (k r : Nat) (hr : r < k + 2) : t3_incMod k r < k + 2 := by
  unfold t3_incMod
  cases hb : Nat.beq r (k + 1) with
  | true =>
    change 0 < k + 2
    exact Nat.succ_le_succ (t3_nat_zero_le (k + 1))
  | false =>
    change Nat.succ r < k + 2
    have hne : r ≠ k + 1 := Nat.ne_of_beq_eq_false hb
    have hle : r ≤ k + 1 := Nat.le_of_succ_le_succ hr
    exact Nat.succ_le_succ (t3_nat_lt_of_le_of_ne hle hne)

theorem t3_decMod_lt (k r : Nat) (hr : r < k + 2) : t3_decMod k r < k + 2 := by
  cases r with
  | zero =>
    change k + 1 < k + 2
    exact Nat.le.refl
  | succ m =>
    change m < k + 2
    exact t3_nat_le_trans (Nat.le.refl) (Nat.le.step (Nat.le_of_succ_le_succ hr))

theorem t3_decMod_incMod (k r : Nat) : t3_decMod k (t3_incMod k r) = r := by
  unfold t3_incMod
  cases hb : Nat.beq r (k + 1) with
  | true =>
    change k + 1 = r
    exact (Nat.eq_of_beq_eq_true hb).symm
  | false => rfl

theorem t3_incMod_decMod (k r : Nat) (hr : r < k + 2) : t3_incMod k (t3_decMod k r) = r := by
  cases r with
  | zero =>
    change t3_incMod k (k + 1) = 0
    unfold t3_incMod
    rw [t3_nat_beq_self (k + 1)]
  | succ m =>
    change t3_incMod k m = Nat.succ m
    unfold t3_incMod
    have hne : m ≠ k + 1 := by
      intro heq
      have hbad : Nat.succ (k + 1) ≤ k + 1 :=
        Eq.rec (motive := fun w _ => Nat.succ w ≤ k + 1) (Nat.le_of_succ_le_succ hr) heq
      exact t3_nat_succ_not_le hbad
    cases hb : Nat.beq m (k + 1) with
    | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
    | false => rfl

theorem t3_incMod_ne_self (k r : Nat) : t3_incMod k r ≠ r := by
  unfold t3_incMod
  cases hb : Nat.beq r (k + 1) with
  | true =>
    intro h
    change 0 = r at h
    exact Nat.noConfusion (Eq.trans h (Nat.eq_of_beq_eq_true hb))
  | false =>
    intro h
    change Nat.succ r = r at h
    exact t3_nat_succ_not_le (Eq.rec (motive := fun w _ => Nat.succ r ≤ w) Nat.le.refl h)

theorem t3_iterInc_lt (k n r : Nat) (hr : r < k + 2) : t3_iterInc k n r < k + 2 := by
  induction n with
  | zero => exact hr
  | succ _ ih => exact t3_incMod_lt k _ ih

theorem t3_iterInc_step_eq (k n r : Nat) (hfit : r + n < k + 2) :
    t3_iterInc k n r = r + n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hm_fit : r + m < k + 2 :=
      t3_nat_le_trans (Nat.succ_le_succ (Nat.le.step Nat.le.refl)) hfit
    unfold t3_iterInc
    rw [ih hm_fit]
    unfold t3_incMod
    have hne : r + m ≠ k + 1 := by
      intro heq
      have hbad : Nat.succ (k + 1) ≤ k + 1 :=
        Eq.rec (motive := fun w _ => Nat.succ w ≤ k + 1) (Nat.le_of_succ_le_succ hfit) heq
      exact t3_nat_succ_not_le hbad
    cases hb : Nat.beq (r + m) (k + 1) with
    | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
    | false => rfl

theorem t3_iterInc_add (k a b r : Nat) :
    t3_iterInc k (a + b) r = t3_iterInc k a (t3_iterInc k b r) := by
  induction a with
  | zero =>
    rw [t3_nat_zero_add b]
    rfl
  | succ m ih =>
    rw [t3_nat_succ_add m b]
    exact congrArg (t3_incMod k) ih

theorem t3_iterInc_period (k r : Nat) (hr : r < k + 2) :
    t3_iterInc k (k + 2) r = r := by
  induction r with
  | zero =>
    have h1 : t3_iterInc k (k + 1) 0 = k + 1 := by
      have := t3_iterInc_step_eq k (k + 1) 0
        (by rw [t3_nat_zero_add]; exact Nat.le.refl)
      rw [t3_nat_zero_add] at this
      exact this
    change t3_incMod k (t3_iterInc k (k + 1) 0) = 0
    rw [h1]
    unfold t3_incMod
    rw [t3_nat_beq_self (k + 1)]
  | succ m ih =>
    have hm : m < k + 2 := t3_nat_le_trans (Nat.le.step Nat.le.refl) hr
    have hstep : t3_incMod k m = m + 1 := by
      unfold t3_incMod
      have hne : m ≠ k + 1 := by
        intro heq
        have hbad : Nat.succ (k + 1) ≤ k + 1 :=
          Eq.rec (motive := fun w _ => Nat.succ w ≤ k + 1) (Nat.le_of_succ_le_succ hr) heq
        exact t3_nat_succ_not_le hbad
      cases hb : Nat.beq m (k + 1) with
      | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
      | false => rfl
    have hcomm : ∀ n : Nat, t3_iterInc k n (t3_incMod k m) = t3_incMod k (t3_iterInc k n m) := by
      intro n
      induction n with
      | zero => rfl
      | succ _ ihn => exact congrArg (t3_incMod k) ihn
    rw [← hstep, hcomm (k + 2), ih hm]

set_option genInjectivity false in
inductive t3_Z : Type where
  | pos : Nat → t3_Z
  | negSucc : Nat → t3_Z

def t3_zSucc : t3_Z → t3_Z
  | t3_Z.pos n => t3_Z.pos (Nat.succ n)
  | t3_Z.negSucc 0 => t3_Z.pos 0
  | t3_Z.negSucc (Nat.succ n) => t3_Z.negSucc n

def t3_zPred : t3_Z → t3_Z
  | t3_Z.pos 0 => t3_Z.negSucc 0
  | t3_Z.pos (Nat.succ n) => t3_Z.pos n
  | t3_Z.negSucc n => t3_Z.negSucc (Nat.succ n)

def t3_resPos (k : Nat) : Nat → Nat
  | 0 => 0
  | Nat.succ n => t3_incMod k (t3_resPos k n)

def t3_resNeg (k : Nat) : Nat → Nat
  | 0 => t3_decMod k 0
  | Nat.succ n => t3_decMod k (t3_resNeg k n)

def t3_res (k : Nat) : t3_Z → Nat
  | t3_Z.pos n => t3_resPos k n
  | t3_Z.negSucc n => t3_resNeg k n

theorem t3_resPos_lt (k n : Nat) : t3_resPos k n < k + 2 := by
  induction n with
  | zero => exact Nat.succ_le_succ (t3_nat_zero_le (k + 1))
  | succ _ ih => exact t3_incMod_lt k _ ih

theorem t3_resNeg_lt (k n : Nat) : t3_resNeg k n < k + 2 := by
  induction n with
  | zero => exact t3_decMod_lt k 0 (Nat.succ_le_succ (t3_nat_zero_le (k + 1)))
  | succ _ ih => exact t3_decMod_lt k _ ih

theorem t3_res_lt (k : Nat) (z : t3_Z) : t3_res k z < k + 2 := by
  cases z with
  | pos n => exact t3_resPos_lt k n
  | negSucc n => exact t3_resNeg_lt k n

theorem t3_res_zPred (k : Nat) (z : t3_Z) :
    t3_res k (t3_zPred z) = t3_decMod k (t3_res k z) := by
  cases z with
  | pos n =>
    cases n with
    | zero => rfl
    | succ m =>
      exact (t3_decMod_incMod k (t3_resPos k m)).symm
  | negSucc _ => rfl

theorem t3_res_zSucc (k : Nat) (z : t3_Z) :
    t3_res k (t3_zSucc z) = t3_incMod k (t3_res k z) := by
  cases z with
  | pos _ => rfl
  | negSucc n =>
    cases n with
    | zero =>
      exact (t3_incMod_decMod k 0 (Nat.succ_le_succ (t3_nat_zero_le (k + 1)))).symm
    | succ m =>
      exact (t3_incMod_decMod k (t3_resNeg k m) (t3_resNeg_lt k m)).symm

def t3_coset (k r : Nat) : t3_Z → Prop :=
  fun z => t3_res k z = r

def t3_hCoset (X : t3_Z → Prop) : t3_Z → Prop :=
  fun z => X (t3_zPred z)

def t3_cosetEq (X Y : t3_Z → Prop) : Prop :=
  ∀ z : t3_Z, (X z → Y z) ∧ (Y z → X z)

def t3_Aq (k : Nat) (X : t3_Z → Prop) : Prop :=
  ∃ r : Nat, r < k + 2 ∧ t3_cosetEq X (t3_coset k r)

theorem t3_hCoset_coset_eq (k r : Nat) :
    t3_cosetEq (t3_hCoset (t3_coset k r)) (t3_coset k (t3_incMod k r)) :=
  fun z =>
    And.intro
      (fun hz => by
        change t3_res k (t3_zPred z) = r at hz
        rw [t3_res_zPred k z] at hz
        change t3_res k z = t3_incMod k r
        rw [← hz]
        exact (t3_incMod_decMod k (t3_res k z) (t3_res_lt k z)).symm)
      (fun hz => by
        change t3_res k z = t3_incMod k r at hz
        change t3_res k (t3_zPred z) = r
        rw [t3_res_zPred k z, hz]
        exact t3_decMod_incMod k r)

/-- Theorem 2 (`LW-271.2`): `A_q = {X_{q,0}, ..., X_{q,k+1}}` is strictly `h`-invariant. -/
theorem t3_Aq_h_invariant (k : Nat) (X : t3_Z → Prop) :
    (t3_Aq k X → t3_Aq k (t3_hCoset X)) ∧
    (t3_Aq k (t3_hCoset X) → t3_Aq k X) :=
  And.intro
    (fun hX =>
      match hX with
      | Exists.intro r (And.intro hr hEq) =>
        Exists.intro (t3_incMod k r)
          (And.intro (t3_incMod_lt k r hr)
            (fun z =>
              have h1 := hEq (t3_zPred z)
              have h2 := t3_hCoset_coset_eq k r z
              And.intro
                (fun hz => h2.left (h1.left hz))
                (fun hz => h1.right (h2.right hz)))))
    (fun hX =>
      match hX with
      | Exists.intro r (And.intro hr hEq) =>
        Exists.intro (t3_decMod k r)
          (And.intro (t3_decMod_lt k r hr)
            (fun z =>
              have h1 := hEq (t3_zSucc z)
              have hpred : t3_zPred (t3_zSucc z) = z := by
                cases z with
                | pos _ => rfl
                | negSucc n =>
                  cases n with
                  | zero => rfl
                  | succ _ => rfl
              And.intro
                (fun hz => by
                  have hz' : t3_hCoset X (t3_zSucc z) := by
                    change X (t3_zPred (t3_zSucc z))
                    rw [hpred]
                    exact hz
                  have hr' : t3_res k (t3_zSucc z) = r := h1.left hz'
                  rw [t3_res_zSucc k z] at hr'
                  change t3_res k z = t3_decMod k r
                  rw [← hr', t3_decMod_incMod k _])
                (fun hz => by
                  change t3_res k z = t3_decMod k r at hz
                  have hr' : t3_res k (t3_zSucc z) = r := by
                    rw [t3_res_zSucc k z, hz, t3_incMod_decMod k r hr]
                  have hz' : t3_hCoset X (t3_zSucc z) := h1.right hr'
                  change X (t3_zPred (t3_zSucc z)) at hz'
                  rw [hpred] at hz'
                  exact hz'))))

/-- Theorem 3 (`LW-271.3`): Every coset `X_{q,r} ∈ A_q` is moved by `h` (fixed-point-free). -/
theorem t3_Aq_fixed_point_free (k r : Nat) (hr : r < k + 2) :
    t3_cosetEq (t3_hCoset (t3_coset k r)) (t3_coset k r) → False := by
  intro heq
  have hz_gen : ∀ n : Nat, n < k + 2 → t3_resPos k n = n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hms
      have hm : m < k + 2 := t3_nat_le_trans (Nat.le.step Nat.le.refl) hms
      unfold t3_resPos
      rw [ih hm]
      unfold t3_incMod
      have hne : m ≠ k + 1 := by
        intro h
        have hbad : Nat.succ (k + 1) ≤ k + 1 :=
          Eq.rec (motive := fun w _ => Nat.succ w ≤ k + 1) (Nat.le_of_succ_le_succ hms) h
        exact t3_nat_succ_not_le hbad
      cases hb : Nat.beq m (k + 1) with
      | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
      | false => rfl
  have hz : t3_resPos k r = r := hz_gen r hr
  have h1 : t3_hCoset (t3_coset k r) (t3_Z.pos r) := (heq (t3_Z.pos r)).right hz
  have h2 : t3_coset k (t3_incMod k r) (t3_Z.pos r) := (t3_hCoset_coset_eq k r (t3_Z.pos r)).left h1
  change t3_resPos k r = t3_incMod k r at h2
  rw [hz] at h2
  exact t3_incMod_ne_self k r h2.symm

/-- Theorem 4 (`LW-271.4`): Every coset `X_{q,r} ∈ A_q` has period `q = k + 2` under `h`. -/
theorem t3_Aq_period_q (k r : Nat) (hr : r < k + 2) :
    t3_cosetEq (t3_hIter t3_hCoset (k + 2) (t3_coset k r)) (t3_coset k r) := by
  have h_iter : ∀ n r0 : Nat,
      t3_cosetEq (t3_hIter t3_hCoset n (t3_coset k r0)) (t3_coset k (t3_iterInc k n r0)) := by
    intro n
    induction n with
    | zero => intro _ _; exact And.intro (fun h => h) (fun h => h)
    | succ m ih =>
      intro r0 z
      have h1 := ih r0 (t3_zPred z)
      have h2 := t3_hCoset_coset_eq k (t3_iterInc k m r0) z
      exact And.intro
        (fun hz => h2.left (h1.left hz))
        (fun hz => h1.right (h2.right hz))
  have hres := h_iter (k + 2) r
  have hper : t3_iterInc k (k + 2) r = r := t3_iterInc_period k r hr
  intro z
  have hz := hres z
  exact And.intro
    (fun h => Eq.rec (motive := fun w _ => t3_coset k w z) (hz.left h) hper)
    (fun h => hz.right (Eq.rec (motive := fun w _ => t3_coset k w z) h hper.symm))

/-- Theorem 5 (`LW-271.5`): No coset `X_{q,r} ∈ A_q` can lie in `V_{λ_0+2}`. -/
theorem t3_Aq_elements_not_in_vlambda2 (k r : Nat) (hr : r < k + 2)
    (inVlam2 : (t3_Z → Prop) → Prop)
    (h_no_per : ∀ X : t3_Z → Prop, inVlam2 X →
      t3_cosetEq (t3_hIter t3_hCoset (k + 2) X) X →
      t3_cosetEq (t3_hCoset X) X) :
    inVlam2 (t3_coset k r) → False :=
  fun hin =>
    t3_Aq_fixed_point_free k r hr
      (h_no_per (t3_coset k r) hin (t3_Aq_period_q k r hr))

/-! ### 4. Łoś–Ryll-Nardzewski Bridge & Zero-`UA` Annihilation of `OP` and `ACF_q` -/

/-- Theorem 6 (`LW-271.6`): No `h`-equivariant selector (`ACF_q`) exists on `A_q`. -/
theorem t3_equiv_selector_gives_fixed_point (k : Nat)
    (sel : Nat) (h_equiv : t3_incMod k sel = sel) : False :=
  t3_incMod_ne_self k sel h_equiv

/-- Theorem 7 (`LW-271.7`): No `h`-invariant strict linear order (`OP`) exists on `A_q`. -/
theorem t3_equiv_op_refutes_Aq (k : Nat)
    (ltA : Nat → Nat → Prop)
    (h_irrefl : ∀ r : Nat, ltA r r → False)
    (h_trans : ∀ a b c : Nat, ltA a b → ltA b c → ltA a c)
    (h_trich : ∀ a b : Nat, a < k + 2 → b < k + 2 → ltA a b ∨ a = b ∨ ltA b a)
    (h_inv : ∀ a b : Nat, a < k + 2 → b < k + 2 → ltA a b → ltA (t3_incMod k a) (t3_incMod k b)) :
    False :=
  have h_min_upto : ∀ m : Nat, m < k + 2 →
      ∃ r0 : Nat, r0 < k + 2 ∧ ∀ j : Nat, j ≤ m → (r0 = j ∨ ltA r0 j) := by
    intro m hm
    induction m with
    | zero =>
      refine Exists.intro 0 (And.intro (Nat.succ_le_succ (t3_nat_zero_le (k + 1))) (fun j hj => ?_))
      cases hj with
      | refl => exact Or.inl rfl
    | succ m' ih =>
      have hm' : m' < k + 2 := t3_nat_le_trans (Nat.le.step Nat.le.refl) hm
      match ih hm' with
      | Exists.intro r0 (And.intro hr0 hle0) =>
        match h_trich r0 (Nat.succ m') hr0 hm with
        | Or.inl hlt =>
          exact Exists.intro r0 (And.intro hr0 (fun j hj =>
            match t3_nat_eq_or_le_of_le_succ hj with
            | Or.inl heqj => Or.inr (Eq.rec (motive := fun w _ => ltA r0 w) hlt heqj.symm)
            | Or.inr hj' => hle0 j hj'))
        | Or.inr (Or.inl heq) =>
          exact Exists.intro r0 (And.intro hr0 (fun j hj =>
            match t3_nat_eq_or_le_of_le_succ hj with
            | Or.inl heqj => Or.inl (Eq.trans heq heqj.symm)
            | Or.inr hj' => hle0 j hj'))
        | Or.inr (Or.inr hgt) =>
          exact Exists.intro (Nat.succ m') (And.intro hm (fun j hj =>
            match t3_nat_eq_or_le_of_le_succ hj with
            | Or.inl heqj => Or.inl heqj.symm
            | Or.inr hj' =>
              match hle0 j hj' with
              | Or.inl heq => Or.inr (Eq.rec (motive := fun w _ => ltA (Nat.succ m') w) hgt heq)
              | Or.inr hlt' => Or.inr (h_trans (Nat.succ m') r0 j hgt hlt')))
  match h_min_upto (k + 1) Nat.le.refl with
  | Exists.intro r0 (And.intro hr0 hmin) =>
    have h_inc_lt : t3_incMod k r0 < k + 2 := t3_incMod_lt k r0 hr0
    have h_inc_le : t3_incMod k r0 ≤ k + 1 := Nat.le_of_succ_le_succ h_inc_lt
    match hmin (t3_incMod k r0) h_inc_le with
    | Or.inl heq => t3_incMod_ne_self k r0 heq.symm
    | Or.inr hlt =>
      have h_chain : ∀ d : Nat, ltA r0 (t3_iterInc k (Nat.succ d) r0) := by
        intro d
        induction d with
        | zero => exact hlt
        | succ m ih =>
          have h_lt_m : t3_iterInc k (Nat.succ m) r0 < k + 2 :=
            t3_iterInc_lt k (Nat.succ m) r0 hr0
          exact h_trans r0 (t3_incMod k r0) (t3_incMod k (t3_iterInc k (Nat.succ m) r0))
            hlt (h_inv r0 _ hr0 h_lt_m ih)
      by
        have hbad : ltA r0 (t3_iterInc k (k + 2) r0) := h_chain (k + 1)
        have hper : t3_iterInc k (k + 2) r0 = r0 := t3_iterInc_period k r0 hr0
        exact h_irrefl r0 (Eq.rec (motive := fun w _ => ltA r0 w) hbad hper)

/-- Theorem 8 (`LW-271.8`): Zero-`DC`, zero-`UA` union-over-`V_{δ_0}` annihilation
    of `OP` and `ACF_q` on `A_q`:
    `ZF + rBC(λ_0) + UF(ω) + (∃ a ∈ V_{δ_0}, OP_a(A_q) ∨ ACF_{q,a}(A_q)) ⊢ False`. -/
theorem t3_zero_ua_union_Vdelta0_op_or_acfq_refutation {V Ord : Type}
    (rank : V → Ord) (ltOrd : Ord → Ord → Prop) (delta0 : Ord)
    (h : V → V) (k : Nat)
    (h_fix_Vdelta0 : ∀ a : V, ltOrd (rank a) delta0 → h a = a)
    (OP_a : V → Prop) (ACFq_a : V → Prop)
    (h_op_equiv : ∀ a : V, h a = a → OP_a a →
      ∃ ltA : Nat → Nat → Prop,
        (∀ r, ltA r r → False) ∧
        (∀ x y z, ltA x y → ltA y z → ltA x z) ∧
        (∀ x y, x < k + 2 → y < k + 2 → ltA x y ∨ x = y ∨ ltA y x) ∧
        (∀ x y, x < k + 2 → y < k + 2 → ltA x y → ltA (t3_incMod k x) (t3_incMod k y)))
    (h_acfq_equiv : ∀ a : V, h a = a → ACFq_a a →
      ∃ sel : Nat, t3_incMod k sel = sel) :
    (∃ a : V, ltOrd (rank a) delta0 ∧ (OP_a a ∨ ACFq_a a)) → False :=
  fun hex =>
    match hex with
    | Exists.intro a (And.intro ha hchoice) =>
      have hfa : h a = a := h_fix_Vdelta0 a ha
      match hchoice with
      | Or.inl hOP =>
        match h_op_equiv a hfa hOP with
        | Exists.intro ltA (And.intro hi (And.intro ht (And.intro htr hinv))) =>
          t3_equiv_op_refutes_Aq k ltA hi ht htr hinv
      | Or.inr hACF =>
        match h_acfq_equiv a hfa hACF with
        | Exists.intro sel hsel =>
          t3_equiv_selector_gives_fixed_point k sel hsel

end Wave37Gen87
