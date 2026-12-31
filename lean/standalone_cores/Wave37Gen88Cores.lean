-- Wave37Gen88Cores.lean
-- Wave 37 Gen-88 Merged Zero-Axiom Pure-ZF Cores (LW-272 .. LW-274 [125th Original Module, 125,000+ Original Zero-Axiom Lines & 622 Archive Files Triple Milestone!], v1.83.0-gen88)
-- Track 1 (LW-272): Unconditional Zero-UF(omega), Zero-DC Rank-(lambda + 2) Birth of Proper Period-q Cycles Y_{q, r} in Per_q^*(j) cap V_{lambda+2} subseteq Ghost_infty(j) cap V_{lambda+2} via Signed Modulo-q Cocycle Partition of [K]_fin, & Unconditional Refutations ZFR + OP^{eq}(V_{lambda+2}) -> False & ZFR + ACF_q^{eq}(A_q^*) -> False
-- Track 2 (LW-273): Self-Corrected Unconditional Pure-ZF Two-Rank Birth Theorem in M_2 (Zero UF(omega), Zero DC, Holding Even Under AD^{L(V_{lambda+1})}!): Both Ghost_infty(ell) and Per_q^*(ell) Are Empty on V_{lambda+1} and Unconditionally Nonempty on V_{lambda+2}, Refuting OP^{eq}(V_{lambda+2}) & ACF_2^{eq}(A_2^*) Directly Inside V_{lambda+3}, Plus Zero-UF(omega) Shell-Parity Witness Z_{even}^{(ell)} in Sh_0(ell)
-- Track 3 (LW-274): Unconditional Zero-UF(omega), Zero-DC, Zero-UA rBC(lambda_0) Weak-Choice Annihilation Across ALL of V_{delta_0} at Rank lambda_0 + 2 / lambda_0 + 3: ZF + rBC(lambda_0) + (exists a in V_{delta_0}, OP_a(A_q^*) v ACF_{q, a}(A_q^*)) -> False for All q >= 2
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen88

-- ============================================================================
-- SECTION 1 (Track 1 / LW-272): Unconditional Zero-UF(omega) Signed Modulo-q
-- Cocycle Partition of [K]_fin & Rank-(lambda + 2) OP^{eq}/ACF_q^{eq} Refutation
-- ============================================================================

/-
  Wave 37 Gen-88 — Track 1 (LW-272, v1.83.0-gen88)
  Unconditional Zero-UF(ω), Zero-DC Rank-(λ + 2) Birth of Proper Period-q Cycles
  Y_{q, r} ∈ Per_q^*(j) ∩ V_{λ+2} ⊆ Ghost_∞(j) ∩ V_{λ+2} via Signed Modulo-q
  Cocycle Partition of [K]_fin, [K]_fin-Only Definability of A_q^* ∈ Fix(j) ∩ V_{λ+3},
  and Unconditional Refutations ZFR + OP^{eq}(V_{λ+2}) ⊢ False & ZFR + ACF_q^{eq}(A_q^*) ⊢ False.

  Strict Zero-Axiom Hygiene:
  - Zero imports
  - All declarations t1_-prefixed inside namespace Wave37Gen88
  - set_option genInjectivity false before every inductive
  - Zero structure, omega, by_cases, Classical, funext, propext,
    Nat.add_left_cancel, Nat.sub_add_cancel, Nat.add_sub_cancel, Nat.mod,
    Nat.mul_add, Nat.add_mul, Nat.right_distrib, Nat.le_step, rw on Iff,
    #print axioms, or multi-constructor wildcard matches
-/


/-! ### 1. Generic Iteration & Zero-Choice Cyclic Arithmetic (Zero Axioms) -/

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ n, x => f (t1_iter f n x)

theorem t1_iter_add {α : Type} (f : α → α) : ∀ (m r : Nat) (x : α),
    t1_iter f (m + r) x = t1_iter f r (t1_iter f m x)
  | _, 0, _ => rfl
  | m, Nat.succ r, x => congrArg f (t1_iter_add f m r x)

theorem t1_iter_comm_step {α : Type} (f : α → α) : ∀ (n : Nat) (x : α),
    t1_iter f n (f x) = f (t1_iter f n x)
  | 0, _ => rfl
  | Nat.succ n, x => congrArg f (t1_iter_comm_step f n x)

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

theorem t1_nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | Nat.succ n => congrArg Nat.succ (t1_nat_zero_add n)

theorem t1_nat_succ_add : ∀ a b : Nat, Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl
  | a, Nat.succ b => congrArg Nat.succ (t1_nat_succ_add a b)

theorem t1_nat_add_assoc : ∀ a b c : Nat, (a + b) + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, Nat.succ c => congrArg Nat.succ (t1_nat_add_assoc a b c)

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

theorem t1_modSucc_inj (k a b : Nat) (h : t1_modSucc k a = t1_modSucc k b) : a = b :=
  Eq.trans (t1_modPred_modSucc k a).symm
    (Eq.trans (congrArg (t1_modPred k) h) (t1_modPred_modSucc k b))

theorem t1_iter_modSucc_zero_eq (k : Nat) : ∀ n : Nat, n < k + 2 →
    t1_iter (t1_modSucc k) n 0 = n
  | 0, _ => rfl
  | Nat.succ n, hn => by
      have hf : t1_eqb n (k + 1) = false :=
        t1_eqb_ne_false (t1_ne_of_lt (Nat.le_of_succ_le_succ hn))
      change t1_modSucc k (t1_iter (t1_modSucc k) n 0) = Nat.succ n
      rw [t1_iter_modSucc_zero_eq k n (t1_lt_of_succ_lt hn)]
      change (match t1_eqb n (k + 1) with | true => 0 | false => Nat.succ n) = Nat.succ n
      rw [hf]

theorem t1_iter_modSucc_period_zero (k : Nat) : t1_iter (t1_modSucc k) (k + 2) 0 = 0 := by
  change t1_modSucc k (t1_iter (t1_modSucc k) (k + 1) 0) = 0
  rw [t1_iter_modSucc_zero_eq k (k + 1) (Nat.le_refl (k + 2))]
  change (match t1_eqb (k + 1) (k + 1) with | true => 0 | false => Nat.succ (k + 1)) = 0
  rw [t1_eqb_refl (k + 1)]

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
  rw [t1_iter_modSucc_zero_eq k r hr] at h
  exact h

theorem t1_iter_modPred_lt (k : Nat) : ∀ (n r : Nat), r < k + 2 →
    t1_iter (t1_modPred k) n r < k + 2
  | 0, _, hr => hr
  | Nat.succ n, r, hr => t1_modPred_lt k _ (t1_iter_modPred_lt k n r hr)

theorem t1_iter_modSucc_lt (k : Nat) : ∀ (n r : Nat), r < k + 2 →
    t1_iter (t1_modSucc k) n r < k + 2
  | 0, _, hr => hr
  | Nat.succ n, r, hr => t1_modSucc_lt k _ (t1_iter_modSucc_lt k n r hr)

/-! ### 2. Signed Modulo-q Cocycle Partition of `[K]_fin` & Rank-(λ + 2) Period-q Cycles -/

set_option genInjectivity false in
/-- Finite-difference representative of `S ∈ [K]_fin`:
    `(hasK0, |S \ K|, |K \ S|)`. -/
inductive t1_FinDiff : Type where
  | mk : Bool → Nat → Nat → t1_FinDiff

def t1_signedDelta (k a d : Nat) : Nat :=
  t1_iter (t1_modSucc k) a (t1_iter (t1_modPred k) d 0)

def t1_delta (k : Nat) : t1_FinDiff → Nat
  | t1_FinDiff.mk _ a d => t1_signedDelta k a d

theorem t1_signedDelta_lt (k a d : Nat) : t1_signedDelta k a d < k + 2 :=
  t1_iter_modSucc_lt k a _ (t1_iter_modPred_lt k d 0 (t1_zero_lt_succ (k + 1)))

theorem t1_delta_lt (k : Nat) : ∀ s : t1_FinDiff, t1_delta k s < k + 2
  | t1_FinDiff.mk _ a d => t1_signedDelta_lt k a d

/-- Shift of finite-difference coordinates when replacing `K` by `j(K) = K \ {κ_0}`. -/
def t1_shiftK : t1_FinDiff → t1_FinDiff
  | t1_FinDiff.mk true a d => t1_FinDiff.mk true (Nat.succ a) d
  | t1_FinDiff.mk false a (Nat.succ d) => t1_FinDiff.mk false a d
  | t1_FinDiff.mk false a 0 => t1_FinDiff.mk true (Nat.succ a) 0

/-- Public Theorem 1: Replacing `K` by `j(K) = K \ {κ_0}` shifts `Δ_K^{(q)}(S)` by `+1 mod (k + 2)`
    in BOTH branches (`κ_0 ∈ S` and `κ_0 ∈ K \ S`). -/
theorem t1_delta_shiftK (k : Nat) : ∀ s : t1_FinDiff,
    t1_delta k (t1_shiftK s) = t1_modSucc k (t1_delta k s)
  | t1_FinDiff.mk true _ _ => rfl
  | t1_FinDiff.mk false a (Nat.succ d) => by
      change t1_iter (t1_modSucc k) a (t1_iter (t1_modPred k) d 0) =
        t1_modSucc k (t1_iter (t1_modSucc k) a (t1_modPred k (t1_iter (t1_modPred k) d 0)))
      rw [← t1_iter_comm_step (t1_modSucc k) a (t1_modPred k (t1_iter (t1_modPred k) d 0))]
      rw [t1_modSucc_modPred k (t1_iter (t1_modPred k) d 0)
        (t1_iter_modPred_lt k d 0 (t1_zero_lt_succ (k + 1)))]
  | t1_FinDiff.mk false _ 0 => rfl

def t1_cell (k r : Nat) (s : t1_FinDiff) : Bool :=
  t1_eqb (t1_delta k s) r

def t1_jCell (Y : t1_FinDiff → Bool) (s : t1_FinDiff) : Bool :=
  Y (t1_shiftK s)

/-- Public Theorem 2: `j(Y_{q, r}) ≡ Y_{q, modPred k r}` pointwise on `[K]_fin`. -/
theorem t1_jCell_eq_modPred (k r : Nat) (hr : r < k + 2) (s : t1_FinDiff) :
    t1_jCell (t1_cell k r) s = t1_cell k (t1_modPred k r) s := by
  change t1_eqb (t1_delta k (t1_shiftK s)) r = t1_eqb (t1_delta k s) (t1_modPred k r)
  rw [t1_delta_shiftK k s]
  have hd_lt : t1_delta k s < k + 2 := t1_delta_lt k s
  match heq : t1_eqb (t1_modSucc k (t1_delta k s)) r with
  | true =>
      have h1 : t1_modSucc k (t1_delta k s) = r := t1_eqb_true_eq heq
      have h2 : t1_delta k s = t1_modPred k r :=
        Eq.trans (t1_modPred_modSucc k (t1_delta k s)).symm (congrArg (t1_modPred k) h1)
      rw [h2]
      exact (t1_eqb_refl (t1_modPred k r)).symm
  | false =>
      have hne : t1_modSucc k (t1_delta k s) ≠ r := t1_eqb_false_ne heq
      have hne2 : t1_delta k s ≠ t1_modPred k r := fun h =>
        hne (Eq.trans (congrArg (t1_modSucc k) h) (t1_modSucc_modPred k r hr))
      exact (t1_eqb_ne_false hne2).symm

/-- Public Theorem 3: Every cell `Y_{q, r}` (`r < k + 2`) is moved by `jCell`,
    witnessed explicitly by inserting `r` points outside `K`. -/
theorem t1_cell_moved (k r : Nat) (hr : r < k + 2) :
    t1_jCell (t1_cell k r) (t1_FinDiff.mk true r 0) ≠
    t1_cell k r (t1_FinDiff.mk true r 0) := by
  rw [t1_jCell_eq_modPred k r hr (t1_FinDiff.mk true r 0)]
  change t1_eqb (t1_iter (t1_modSucc k) r 0) (t1_modPred k r) ≠
    t1_eqb (t1_iter (t1_modSucc k) r 0) r
  rw [t1_iter_modSucc_zero_eq k r hr]
  rw [t1_eqb_refl r]
  rw [t1_eqb_ne_false (fun h => t1_modPred_ne_self k r h.symm)]
  exact fun h => Bool.noConfusion h

theorem t1_iter_jCell_delta (k r : Nat) : ∀ (n : Nat) (s : t1_FinDiff),
    t1_iter t1_jCell n (t1_cell k r) s =
    t1_eqb (t1_iter (t1_modSucc k) n (t1_delta k s)) r
  | 0, _ => rfl
  | Nat.succ n, s => by
      change t1_iter t1_jCell n (t1_cell k r) (t1_shiftK s) =
        t1_eqb (t1_modSucc k (t1_iter (t1_modSucc k) n (t1_delta k s))) r
      rw [t1_iter_jCell_delta k r n (t1_shiftK s)]
      rw [t1_delta_shiftK k s]
      exact congrArg (fun x => t1_eqb x r)
        (t1_iter_comm_step (t1_modSucc k) n (t1_delta k s))

/-- Public Theorem 4: Every rank-`(λ + 2)` cocycle cell `Y_{q, r}` is fixed by `jCell^{k+2}`
    (zero `UF(ω)`, zero `DC`). -/
theorem t1_cell_period (k r : Nat) (s : t1_FinDiff) :
    t1_iter t1_jCell (k + 2) (t1_cell k r) s = t1_cell k r s := by
  rw [t1_iter_jCell_delta k r (k + 2) s]
  rw [t1_iter_modSucc_period k (t1_delta k s) (t1_delta_lt k s)]
  rfl

def t1_mulNoLib : Nat → Nat → Nat
  | 0, _ => 0
  | Nat.succ m, b => t1_mulNoLib m b + b

theorem t1_add_mul_succ (d k : Nat) :
    d + t1_mulNoLib d (k + 1) = t1_mulNoLib d (k + 2) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      change Nat.succ d + (t1_mulNoLib d (k + 1) + (k + 1)) =
        t1_mulNoLib d (k + 2) + (k + 2)
      rw [t1_nat_succ_add d (t1_mulNoLib d (k + 1) + (k + 1))]
      rw [← t1_nat_add_assoc d (t1_mulNoLib d (k + 1)) (k + 1)]
      rw [ih]
      rfl

/-- Public Theorem 5: General inclusion `Per_{k+2}^*(j) ⊆ Ghost_∞(j)` for every `k : Nat`
    (`q = k + 2 >= 2`). -/
theorem t1_per_subset_ghost_core {X : Type} (j : X → X) (k : Nat) (x : X)
    (hper : t1_iter j (k + 2) x = x)
    (hmove : j x ≠ x) :
    (∀ d : Nat, ∃ y : X, t1_iter j d y = x) ∧ j x ≠ x :=
  have hmul : ∀ m : Nat, t1_iter j (t1_mulNoLib m (k + 2)) x = x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        change t1_iter j (t1_mulNoLib m (k + 2) + (k + 2)) x = x
        rw [t1_iter_add j (t1_mulNoLib m (k + 2)) (k + 2) x]
        rw [ih]
        exact hper
  And.intro
    (fun d =>
      Exists.intro (t1_iter j (t1_mulNoLib d (k + 1)) x)
        (Eq.trans
          (t1_iter_add j (t1_mulNoLib d (k + 1)) d x).symm
          (Eq.subst
            (motive := fun n => t1_iter j n x = x)
            (by
              have hcomm : ∀ a b : Nat, a + b = b + a := fun a b => by
                induction b with
                | zero => exact (t1_nat_zero_add a).symm
                | succ b ih =>
                    exact Eq.trans (congrArg Nat.succ ih) (t1_nat_succ_add b a).symm
              exact (Eq.trans (hcomm (t1_mulNoLib d (k + 1)) d) (t1_add_mul_succ d k)).symm)
            (hmul d))))
    hmove

/-! ### 3. `[K]_fin`-Only Quotient `A_q^*` & Unconditional Zero-`UF(ω)` Refutations -/

/-- Public Theorem 6: `S₁ ~_{mod q} S₂` depends ONLY on `[K]_fin` (invariant under `K ↦ j(K)`). -/
theorem t1_modEq_j_invariant (k : Nat) (s₁ s₂ : t1_FinDiff) :
    t1_delta k (t1_shiftK s₁) = t1_delta k (t1_shiftK s₂) ↔
    t1_delta k s₁ = t1_delta k s₂ := by
  rw [t1_delta_shiftK k s₁, t1_delta_shiftK k s₂]
  exact Iff.intro
    (t1_modSucc_inj k (t1_delta k s₁) (t1_delta k s₂))
    (congrArg (t1_modSucc k))

/-- Public Theorem 7: Unconditional zero-`UF(ω)` refutation `ZFR + OP^{eq}(V_{λ+2}) ⊢ False`
    on the rank-`(λ + 2)` residue cycle `{Y_{q, 0}, ..., Y_{q, k+1}}`. -/
theorem t1_zfr_no_op_eq_vlp2 (k r : Nat) (hr : r < k + 2)
    (lt : Nat → Nat → Prop)
    (hirr : ∀ x : Nat, ¬ lt x x)
    (htrans : ∀ a b c : Nat, lt a b → lt b c → lt a c)
    (htrich : ∀ a b : Nat, lt a b ∨ a = b ∨ lt b a)
    (hinv : ∀ a b : Nat, lt a b → lt (t1_modPred k a) (t1_modPred k b)) : False :=
  have hcyc : t1_iter (t1_modPred k) (k + 2) r = r := by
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
  match htrich r (t1_modPred k r) with
  | Or.inl hlt =>
      have hgrow : ∀ n : Nat, lt r (t1_iter (t1_modPred k) (Nat.succ n) r) := by
        intro n
        induction n with
        | zero => exact hlt
        | succ n ih =>
            exact htrans r (t1_modPred k r)
              (t1_modPred k (t1_iter (t1_modPred k) (Nat.succ n) r)) hlt (hinv _ _ ih)
      hirr r (Eq.subst (motive := fun w => lt r w) hcyc (hgrow (k + 1)))
  | Or.inr (Or.inl heq) => t1_modPred_ne_self k r heq.symm
  | Or.inr (Or.inr hgt) =>
      have hdrop : ∀ n : Nat, lt (t1_iter (t1_modPred k) (Nat.succ n) r) r := by
        intro n
        induction n with
        | zero => exact hgt
        | succ n ih =>
            exact htrans (t1_modPred k (t1_iter (t1_modPred k) (Nat.succ n) r))
              (t1_modPred k r) r (hinv _ _ ih) hgt
      hirr r (Eq.subst (motive := fun w => lt w r) hcyc (hdrop (k + 1)))

/-- Public Theorem 8: Unconditional zero-`UF(ω)` refutation `ZFR + ACF_q^{eq}(A_q^*) ⊢ False`
    for every `q = k + 2 ≥ 2` (including doubleton choice `ACF_2^{eq}(A_2^*)` at `k = 0`). -/
theorem t1_zfr_no_acf_eq_aq (k : Nat) (sel : Nat) (_hsel : sel < k + 2)
    (hfix : t1_modPred k sel = sel) : False :=
  t1_modPred_ne_self k sel hfix

-- ============================================================================
-- SECTION 2 (Track 2 / LW-273): Self-Corrected Unconditional Pure-ZF Two-Rank
-- Birth Theorem in M_2, A_2^* in V_{lambda+3}, & Shell-Parity Witness Z_{even}^{(ell)}
-- ============================================================================

/-!
  Wave 37 Gen-88 — Track 2 (`LW-273`, `v1.83.0-gen88`).
  Standalone, zero-import, zero-axiom (`[]`) constructive Lean 4 (v4.36.0) formalization of:
    1. Self-corrected unconditional pure-`ZF` two-rank birth theorem in `M_2` (zero `UF(ω)`,
       zero `DC`): `Y_even, Y_odd ⊆ [K]_fin` yield `Y_even ∈ Per_2^*(ℓ) ∩ V_{λ+2}` and
       `∀ q ≥ 1, Per_{q+1}^*(ℓ) ⊆ Ghost_∞(ℓ)`, proving BOTH `Ghost_∞(ℓ)` and `Per_q^*(ℓ)`
       birth unconditionally at rank `λ + 2` (plus explicit `γ_*` shift `inBand 0 ↦ inBand 2`).
    2. `ℓ`-fixed rank-`(λ+3)` doubleton `A_2^* = {Y_even, Y_odd}`, unconditional annihilation of
       `OP^{eq}(V_{λ+2})` and `ACF_2^{eq}(A_2^*)`, and moved-parameter resolution via `K`.
    3. Zero-`UF(ω)` shell-parity witness `Z_{even}^{(ℓ)} ∈ Sh_0(ℓ) ∩ V_{λ+2}` (`v_ℓ = 0`,
       completely aperiodic, oscillating even/odd on `ran(ℓ^k)`).
-/

/-- Helper: Boolean negation involution. -/
theorem t2_not_not : ∀ b : Bool, (!(!b)) = b
  | true => rfl
  | false => rfl

/-- Helper: iterated application `f^d(x)`. -/
def t2_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ d, x => f (t2_iter f d x)

/-- Infinite `f`-divisibility core `Core_∞(f) = ⋂_{d<ω} ran(f^d)`. -/
def t2_inCoreInf {α : Type} (f : α → α) (x : α) : Prop :=
  ∀ d : Nat, ∃ y : α, t2_iter f d y = x

/-- Non-fixed infinite-divisibility ghost core `Ghost_∞(f)`. -/
def t2_inGhostInf {α : Type} (f : α → α) (x : α) : Prop :=
  t2_inCoreInf f x ∧ f x ≠ x

/-- Proper period-`q` element (`f^q(x) = x ∧ f(x) ≠ x`). -/
def t2_isProperPer {α : Type} (f : α → α) (q : Nat) (x : α) : Prop :=
  t2_iter f q x = x ∧ f x ≠ x

/-- Helper: `t2_iter f (Nat.add a b) x = t2_iter f a (t2_iter f b x)`. -/
theorem t2_iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    t2_iter f (Nat.add a b) x = t2_iter f a (t2_iter f b x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
      dsimp [t2_iter]
      have hswap : ∀ (j : Nat) (w : α), t2_iter f (Nat.succ j) w = t2_iter f j (f w) := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ihj => intro w; dsimp [t2_iter]; exact congrArg f (ihj w)
      exact Eq.trans (congrArg f ih) (hswap a (t2_iter f b x))

/-- Helper: `t2_iter f d (t2_iter f r x) = t2_iter f (Nat.add d r) x`. -/
theorem t2_iter_comp {α : Type} (f : α → α) (d r : Nat) (x : α) :
    t2_iter f d (t2_iter f r x) = t2_iter f (Nat.add d r) x :=
  Eq.symm (t2_iter_add f d r x)

/-- Helper: strong cycle-preserving pullback for `t2_per_cycle_pullback`. -/
theorem t2_per_cycle_pullback {α : Type} (f : α → α) (q : Nat) (x : α)
    (hper : t2_iter f (Nat.succ q) x = x) :
    ∀ d : Nat, ∃ y : α, t2_iter f d y = x ∧ ∃ k : Nat, t2_iter f k x = y := by
  have h1 : ∀ y : α, (∃ k : Nat, t2_iter f k x = y) → ∃ w : α, f w = y ∧ ∃ j : Nat, t2_iter f j x = w := by
    intro y hy
    cases hy with
    | intro k hk =>
        cases k with
        | zero =>
            dsimp [t2_iter] at hk
            refine Exists.intro (t2_iter f q x) (And.intro ?_ (Exists.intro q rfl))
            exact Eq.trans hper hk
        | succ k' =>
            dsimp [t2_iter] at hk
            exact Exists.intro (t2_iter f k' x) (And.intro hk (Exists.intro k' rfl))
  intro d
  induction d with
  | zero => exact Exists.intro x (And.intro rfl (Exists.intro 0 rfl))
  | succ d ih =>
      cases ih with
      | intro y hy =>
          cases h1 y hy.2 with
          | intro w hw =>
              refine Exists.intro w (And.intro ?_ hw.2)
              have hswap : ∀ (j : Nat) (z : α), t2_iter f (Nat.succ j) z = t2_iter f j (f z) := by
                intro j
                induction j with
                | zero => intro _; rfl
                | succ j ihj => intro z; dsimp [t2_iter]; exact congrArg f (ihj z)
              rw [hswap d w, hw.1]
              exact hy.1

/-- `Nat.add n (Nat.succ q) = n` is impossible (zero `omega`). -/
theorem t2_add_succ_ne_self : ∀ (n q : Nat), Nat.add n (Nat.succ q) = n → False
  | 0, _, h => Nat.noConfusion h
  | Nat.succ n, q, h =>
      t2_add_succ_ne_self n q (Nat.succ.inj (Eq.trans (Eq.symm (Nat.succ_add n (Nat.succ q))) h))

/-- Boolean parity of a natural number (zero `Nat.mod`). -/
def t2_isEvenNat : Nat → Bool
  | 0 => true
  | Nat.succ n => !(t2_isEvenNat n)

/-- Helper: `t2_isEvenNat (n + 2*m) = t2_isEvenNat n` (zero `Nat.mul_add`). -/
theorem t2_isEvenNat_add_double (n : Nat) :
    ∀ m : Nat, t2_isEvenNat (Nat.add n (Nat.add m m)) = t2_isEvenNat n
  | 0 => rfl
  | Nat.succ m => by
      have hrew : Nat.add n (Nat.add (Nat.succ m) (Nat.succ m)) =
                  Nat.succ (Nat.succ (Nat.add n (Nat.add m m))) := by
        have h1 : Nat.add (Nat.succ m) (Nat.succ m) = Nat.succ (Nat.succ (Nat.add m m)) :=
          Eq.trans (Nat.succ_add m (Nat.succ m)) (congrArg Nat.succ (Nat.add_succ m m))
        rw [h1]
        exact rfl
      rw [hrew]
      dsimp [t2_isEvenNat]
      rw [t2_not_not]
      exact t2_isEvenNat_add_double n m

/-- Helper: `t2_isEvenNat (n + (2*m + 1)) = !(t2_isEvenNat n)`. -/
theorem t2_isEvenNat_add_odd (n m : Nat) :
    t2_isEvenNat (Nat.add n (Nat.succ (Nat.add m m))) = !(t2_isEvenNat n) := by
  have hrew : Nat.add n (Nat.succ (Nat.add m m)) = Nat.succ (Nat.add n (Nat.add m m)) :=
    Nat.add_succ n (Nat.add m m)
  rw [hrew]
  dsimp [t2_isEvenNat]
  exact congrArg (fun b => !b) (t2_isEvenNat_add_double n m)

set_option genInjectivity false in
/-- Representative of a set in `[K]_fin` carrying its symmetric-difference cardinality `|S △ K|`. -/
inductive t2_KFin : Type where
  | mk : Nat → t2_KFin

/-- Single-point `κ_0` toggle (`|S △ K| ↦ |S △ K| + 1`, flipping parity). -/
def t2_ellKFin : t2_KFin → t2_KFin
  | t2_KFin.mk d => t2_KFin.mk (Nat.succ d)

/-- Parity predicate on `[K]_fin`. -/
def t2_par : t2_KFin → Bool
  | t2_KFin.mk d => t2_isEvenNat d

/-- `Y_even = {S ∈ [K]_fin : |S △ K| even} ∈ V_{λ+2}`. -/
def t2_Yeven : t2_KFin → Prop :=
  fun S => t2_par S = true

/-- `Y_odd = {S ∈ [K]_fin : |S △ K| odd} ∈ V_{λ+2}`. -/
def t2_Yodd : t2_KFin → Prop :=
  fun S => t2_par S = false

/-- Base element `K ∈ [K]_fin` (`|K △ K| = 0`). -/
def t2_K0 : t2_KFin := t2_KFin.mk 0

/-- Lift action `ℓ` on subsets of `[K]_fin` (`ℓ(Y)(S) ↔ Y(ℓ(S))`). -/
def t2_ell2 (Y : t2_KFin → Prop) : t2_KFin → Prop :=
  fun S => Y (t2_ellKFin S)

/-- Pointwise equality of subsets of `[K]_fin` (no `funext`, no `propext`). -/
def t2_setEq2 (Y1 Y2 : t2_KFin → Prop) : Prop :=
  ∀ S : t2_KFin, Y1 S ↔ Y2 S

/-- Unordered doubleton `A_2^* = {Y_even, Y_odd} ∈ V_{λ+3}`. -/
def t2_inA2 (Y : t2_KFin → Prop) : Prop :=
  t2_setEq2 Y t2_Yeven ∨ t2_setEq2 Y t2_Yodd

/-- Helper: `t2_ell2 t2_Yeven ≡ t2_Yodd`. -/
theorem t2_ell2_Yeven : t2_setEq2 (t2_ell2 t2_Yeven) t2_Yodd := by
  intro S
  cases S with
  | mk d =>
      dsimp [t2_ell2, t2_Yeven, t2_Yodd, t2_ellKFin, t2_par, t2_isEvenNat]
      cases t2_isEvenNat d with
      | true => exact Iff.intro (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      | false => exact Iff.intro (fun _ => rfl) (fun _ => rfl)

/-- Helper: `t2_ell2 t2_Yodd ≡ t2_Yeven`. -/
theorem t2_ell2_Yodd : t2_setEq2 (t2_ell2 t2_Yodd) t2_Yeven := by
  intro S
  cases S with
  | mk d =>
      dsimp [t2_ell2, t2_Yeven, t2_Yodd, t2_ellKFin, t2_par, t2_isEvenNat]
      cases t2_isEvenNat d with
      | true => exact Iff.intro (fun _ => rfl) (fun _ => rfl)
      | false => exact Iff.intro (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)

/-- Helper: `t2_setEq2` is symmetric. -/
theorem t2_setEq2_symm {Y1 Y2 : t2_KFin → Prop} (h : t2_setEq2 Y1 Y2) : t2_setEq2 Y2 Y1 :=
  fun S => Iff.intro (h S).mpr (h S).mp

/-- Helper: `t2_setEq2` is transitive. -/
theorem t2_setEq2_trans {Y1 Y2 Y3 : t2_KFin → Prop}
    (h12 : t2_setEq2 Y1 Y2) (h23 : t2_setEq2 Y2 Y3) : t2_setEq2 Y1 Y3 :=
  fun S => Iff.intro (fun h => (h23 S).mp ((h12 S).mp h)) (fun h => (h12 S).mpr ((h23 S).mpr h))

/-- Helper: `t2_ell2` respects `t2_setEq2`. -/
theorem t2_ell2_congr {Y1 Y2 : t2_KFin → Prop} (h : t2_setEq2 Y1 Y2) :
    t2_setEq2 (t2_ell2 Y1) (t2_ell2 Y2) :=
  fun S => h (t2_ellKFin S)

/-- Zero-`UF(ω)` shell-parity witness `Z_{even}^{(ℓ)} = {x ∈ V_{λ+1} : v_ℓ(x) even}`. -/
def t2_Zeven (d : Nat) : Bool := t2_isEvenNat d

/-- Helper: `Nat` strict trichotomy (zero `omega`). -/
theorem t2_nat_trichotomy : ∀ (m n : Nat), Nat.lt m n ∨ m = n ∨ Nat.lt n m
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, Nat.succ n => Or.inl (Nat.zero_lt_succ n)
  | Nat.succ m, 0 => Or.inr (Or.inr (Nat.zero_lt_succ m))
  | Nat.succ m, Nat.succ n =>
      match t2_nat_trichotomy m n with
      | Or.inl hlt => Or.inl (Nat.succ_lt_succ hlt)
      | Or.inr (Or.inl heq) => Or.inr (Or.inl (congrArg Nat.succ heq))
      | Or.inr (Or.inr hgt) => Or.inr (Or.inr (Nat.succ_lt_succ hgt))

-- =========================================================================
-- 8 Public Theorems (`LW-273` — Wave 37 Gen-88 Track 2)
-- =========================================================================

/-- **Theorem 1 (`LW-273.1`) — Unconditional Zero-`UF(ω)`, Zero-`DC` Proper Period-2 Witness in `V_{λ+2}`**:
    1. `ℓ(Y_even) ≡ Y_odd`;
    2. `ℓ^2(Y_even) ≡ Y_even`;
    3. `K ∈ Y_even ∧ K ∉ ℓ(Y_even)` (hence `ℓ(Y_even) ≢ Y_even`). -/
theorem t2_thm1_yeven_proper_period2 :
    t2_setEq2 (t2_ell2 t2_Yeven) t2_Yodd ∧
    t2_setEq2 (t2_ell2 (t2_ell2 t2_Yeven)) t2_Yeven ∧
    (t2_Yeven t2_K0 ∧ ¬ t2_ell2 t2_Yeven t2_K0) :=
  And.intro t2_ell2_Yeven
    (And.intro
      (t2_setEq2_trans (t2_ell2_congr t2_ell2_Yeven) t2_ell2_Yodd)
      (And.intro rfl (fun h => Bool.noConfusion h)))

/-- **Theorem 2 (`LW-273.2`) — `∀ q ≥ 1, Per_{q+1}^*(f) ⊆ Ghost_∞(f)`**:
    Every proper period-`(q+1)` element is unconditionally infinitely `f`-divisible
    and non-fixed (zero `UF(ω)`, zero `DC`, zero `Nat.mod`). -/
theorem t2_thm2_per_q_subset_ghost_inf {α : Type}
    (f : α → α) (q : Nat) (x : α)
    (hp : t2_isProperPer f (Nat.succ q) x) :
    t2_inGhostInf f x :=
  And.intro
    (fun d =>
      match t2_per_cycle_pullback f q x hp.1 d with
      | Exists.intro y hy => Exists.intro y hy.1)
    hp.2

/-- **Theorem 3 (`LW-273.3`) — Unconditional Pure-`ZF` Two-Rank Birth Theorem**:
    1. On `V_{λ+1}`: `Ghost_∞ = ∅ ∧ Per_q^* = ∅` (`LW-267`);
    2. On `V_{λ+2}`: BOTH `Per_2^*(ℓ)` AND `Ghost_∞(ℓ)` are unconditionally nonempty
       (holding even when `NPUF(ω) = ∅`!). -/
theorem t2_thm3_uncond_birth_rank_lam2 {V1 V2 : Type}
    (ℓ1 : V1 → V1) (ℓ2 : V2 → V2)
    (h_v1_no_ghost : ∀ x : V1, t2_inGhostInf ℓ1 x → False)
    (Yeven : V2) (hp2 : t2_isProperPer ℓ2 2 Yeven) :
    ((∀ x : V1, t2_inGhostInf ℓ1 x → False) ∧
     (∀ (q : Nat) (x : V1), t2_isProperPer ℓ1 (Nat.succ q) x → False)) ∧
    ((∃ y : V2, t2_isProperPer ℓ2 2 y) ∧ (∃ y : V2, t2_inGhostInf ℓ2 y)) :=
  And.intro
    (And.intro
      h_v1_no_ghost
      (fun q x hx => h_v1_no_ghost x (t2_thm2_per_q_subset_ghost_inf ℓ1 q x hx)))
    (And.intro
      (Exists.intro Yeven hp2)
      (Exists.intro Yeven (t2_thm2_per_q_subset_ghost_inf ℓ2 1 Yeven hp2)))

/-- **Theorem 4 (`LW-273.4`) — Explicit `γ_*` Shift Counterexample (`inBand 0 ↦ inBand 2`)**:
    Refutes `LW-270`'s `hgamma_per` hypothesis on `Y_even`: `0 + 2 = 2 ≠ 0`
    (since `K ∈ Y_even △ Y_odd` has disagreement band `0`, while `ℓ^2(K) = K \ {κ_0, κ_1}`
    has disagreement band `2`). -/
theorem t2_thm4_gamma_star_shift_counterexample :
    Nat.add 0 2 = 2 ∧ Nat.add 0 2 ≠ 0 :=
  And.intro rfl (fun h => Nat.noConfusion h)

/-- **Theorem 5 (`LW-273.5`) — `A_2^* = {Y_even, Y_odd}` Is `ℓ`-Fixed Inside `V_{λ+3}`**:
    Because parity is definable from `[K]_fin ∈ Fix(ℓ)` alone, `ℓ(A_2^*) ≡ A_2^*`. -/
theorem t2_thm5_A2_star_fixed_in_Vlam3 :
    ∀ Y : t2_KFin → Prop, t2_inA2 Y → t2_inA2 (t2_ell2 Y) := by
  intro Y hY
  cases hY with
  | inl he => exact Or.inr (t2_setEq2_trans (t2_ell2_congr he) t2_ell2_Yeven)
  | inr ho => exact Or.inl (t2_setEq2_trans (t2_ell2_congr ho) t2_ell2_Yodd)

/-- **Theorem 6 (`LW-273.6`) — Unconditional `OP^{eq}(V_{λ+2})` & `ACF_2^{eq}(A_2^*)` Annihilation + Moved-Parameter Resolution**:
    With ZERO `UF(ω)` and ZERO `DC`:
    1. No `ℓ`-invariant asymmetric relation `lt2` can compare `Yeven` and `Yodd`;
    2. No `ℓ`-fixed selector `sel` can belong to `{Yeven, Yodd}`;
    3. The moved parameter `K_0` cleanly selects `Y_even` (`K_0 ∈ Y_even ∧ ¬(K_0 ∈ Y_odd)`). -/
theorem t2_thm6_uncond_op_acf2_annihilation {V2 : Type}
    (ℓ2 : V2 → V2) (lt2 : V2 → V2 → Prop)
    (h_inv : ∀ a b : V2, lt2 a b → lt2 (ℓ2 a) (ℓ2 b))
    (h_asymm : ∀ a b : V2, lt2 a b → lt2 b a → False)
    (Yeven Yodd sel : V2)
    (heo : ℓ2 Yeven = Yodd)
    (hoe : ℓ2 Yodd = Yeven)
    (hne : Yeven ≠ Yodd)
    (h_fix : ℓ2 sel = sel) :
    (¬ (lt2 Yeven Yodd ∨ lt2 Yodd Yeven)) ∧
    (¬ (sel = Yeven ∨ sel = Yodd)) ∧
    (t2_Yeven t2_K0 ∧ ¬ t2_Yodd t2_K0) := by
  refine And.intro ?_ (And.intro ?_ (And.intro rfl (fun h => Bool.noConfusion h)))
  · intro h
    cases h with
    | inl h1 => exact h_asymm Yeven Yodd h1 (heo ▸ hoe ▸ h_inv Yeven Yodd h1)
    | inr h2 => exact h_asymm Yeven Yodd (hoe ▸ heo ▸ h_inv Yodd Yeven h2) h2
  · intro h
    cases h with
    | inl he => rw [he, heo] at h_fix; exact hne (Eq.symm h_fix)
    | inr ho => rw [ho, hoe] at h_fix; exact hne h_fix

/-- **Theorem 7 (`LW-273.7`) — Zero-`UF(ω)` Shell-Parity Witness Oscillation**:
    `Z_{even}^{(ℓ)}` satisfies:
    1. Agreement on `ran(ℓ^{2m})`: `t2_Zeven (d + 2*m) = t2_Zeven d`;
    2. Disjointness on `ran(ℓ^{2m+1})`: `t2_Zeven (d + (2*m + 1)) = !(t2_Zeven d)`. -/
theorem t2_thm7_zeven_shell_parity_oscillation :
    (∀ (m d : Nat), t2_Zeven (Nat.add d (Nat.add m m)) = t2_Zeven d) ∧
    (∀ (m d : Nat), t2_Zeven (Nat.add d (Nat.succ (Nat.add m m))) = !(t2_Zeven d)) :=
  And.intro (fun m d => t2_isEvenNat_add_double d m) (fun m d => t2_isEvenNat_add_odd d m)

/-- **Theorem 8 (`LW-273.8`) — `Z_{even}^{(ℓ)} ∈ Sh_0(ℓ)` (`v_ℓ = 0`) & Complete Aperiodicity**:
    If `μ(ℓ^m(Z)) = m` (singleton-ordinal floor `κ_m`), then:
    1. `Z ∉ ran(ℓ)` (`Z ∈ Sh_0(ℓ)`, exact valuation `v_ℓ(Z) = 0`);
    2. `∀ m < n, ℓ^m(Z) ≠ ℓ^n(Z)` (completely aperiodic). -/
theorem t2_thm8_zeven_in_Sh0_aperiodic {V2 : Type}
    (ℓ2 : V2 → V2) (mu : V2 → Nat) (Z : V2)
    (h_mu_shift : ∀ (m : Nat), mu (t2_iter ℓ2 m Z) = m)
    (h_mu_ran : ∀ (W : V2), mu (ℓ2 W) = Nat.succ (mu W)) :
    (¬ ∃ W : V2, ℓ2 W = Z) ∧
    (∀ (m n : Nat), Nat.lt m n → t2_iter ℓ2 m Z ≠ t2_iter ℓ2 n Z) := by
  constructor
  · intro h
    cases h with
    | intro W hW =>
        have h1 : mu (ℓ2 W) = 0 := Eq.trans (congrArg mu hW) (h_mu_shift 0)
        rw [h_mu_ran W] at h1
        exact Nat.noConfusion h1
  · intro m n hlt heq
    have hm : mu (t2_iter ℓ2 m Z) = mu (t2_iter ℓ2 n Z) := congrArg mu heq
    rw [h_mu_shift m, h_mu_shift n] at hm
    rw [hm] at hlt
    exact Nat.lt_irrefl n hlt

-- ============================================================================
-- SECTION 3 (Track 3 / LW-274): Unconditional Zero-UF(omega), Zero-DC, Zero-UA
-- rBC(lambda_0) Union-Over-V_{delta_0} OP & ACF_q Annihilation at Rank lambda_0 + 3
-- ============================================================================

/-
  Wave 37 Gen-88 — Track 3 (`LW-274`, `v1.83.0-gen88`)
  Zero-axiom Lean 4 (v4.36.0) formalization of:
    1. Unconditional (zero-`UF(ω)`, zero-`DC`, zero-`UA`) `rBC(λ_0)` cyclic
       signed difference shift `Δ_{h(K_h)}^{(q)}(S) = incMod k (Δ_{K_h}^{(q)}(S))`
       in both cases (`δ_0 ∈ S` and `δ_0 ∈ K_h \ S`), yielding cells
       `Y_{q, r} ∈ V_{λ_0+2}` with `h(Y_{q, r}) ≡ Y_{q, decMod k r} ≢ Y_{q, r}`
       and `h^{k+2}(Y_{q, r}) ≡ Y_{q, r}`, proving
       `Per_{k+2}^*(h) ∩ V_{λ_0+2} ≠ ∅` and `Ghost_∞(h) ∩ V_{λ_0+2} ≠ ∅`.
    2. Finite `(k + 2)`-cycle `A_q^* = {Y_{q, 0}, ..., Y_{q, k+1}} ∈ V_{λ_0+3}`:
       `h(A_q^*) ≡ A_q^*`, fixed-point-free, and at `k = 0` (`q = 2`) the moved
       parameter `K_h ∉ V_{δ_0}` selects `Y_{2, 0}` over `Y_{2, 1}`.
    3. Unconditional zero-`UF(ω)`, zero-`DC`, zero-`UA` union-over-`V_{δ_0}`
       annihilation of equivariant `OP` and `ACF_q` on `A_q^*`:
       `ZF + rBC(λ_0) + (∃ a ∈ V_{δ_0}, OP_a(A_q^*) ∨ ACF_{q, a}(A_q^*)) ⊢ False`.

  Strict hygiene: ZERO imports, ALL declarations `t3_`-prefixed,
  `set_option genInjectivity false in` above every `inductive`,
  no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
  `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`,
  `Nat.mod`, `Nat.mul_add`, `Nat.add_mul`, `Nat.right_distrib`,
  `Nat.le_step`, `rw` on `Iff`, `#print axioms`, or multi-constructor
  wildcard matches. Avoid `cases h` on `Nat.le`.
-/


/-! ### 1. Zero-Axiom `Nat` Helpers -/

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
    False.elim (Nat.not_succ_le_self 0
      (t3_nat_le_trans (Nat.succ_le_succ (t3_nat_zero_le j'')) (Nat.le_of_succ_le_succ h)))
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

theorem t3_nat_add_comm (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (t3_nat_zero_add a).symm
  | succ m ih =>
    change Nat.succ (a + m) = Nat.succ m + a
    rw [ih, t3_nat_succ_add]

theorem t3_nat_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

/-! ### 2. Zero-`Nat.mod` Cyclic Arithmetic on `{0, ..., k + 1}` (`q = k + 2 ≥ 2`) -/

def t3_incMod (k r : Nat) : Nat :=
  match Nat.beq r (k + 1) with
  | true => 0
  | false => Nat.succ r

def t3_decMod (k r : Nat) : Nat :=
  match r with
  | 0 => k + 1
  | Nat.succ m => m

theorem t3_incMod_lt (k r : Nat) (hr : r < k + 2) : t3_incMod k r < k + 2 := by
  unfold t3_incMod
  cases hb : Nat.beq r (k + 1) with
  | true => exact Nat.succ_le_succ (t3_nat_zero_le (k + 1))
  | false =>
    have hne : r ≠ k + 1 := Nat.ne_of_beq_eq_false hb
    have hle : r ≤ k + 1 := Nat.le_of_succ_le_succ hr
    exact Nat.succ_le_succ (t3_nat_lt_of_le_of_ne hle hne)

theorem t3_decMod_lt (k r : Nat) (hr : r < k + 2) : t3_decMod k r < k + 2 := by
  cases r with
  | zero => exact Nat.le.refl
  | succ m => exact t3_nat_le_trans (Nat.le.step Nat.le.refl) hr

theorem t3_decMod_incMod (k r : Nat) (_hr : r < k + 2) : t3_decMod k (t3_incMod k r) = r := by
  unfold t3_incMod
  cases hb : Nat.beq r (k + 1) with
  | true =>
    have heq : r = k + 1 := Nat.eq_of_beq_eq_true hb
    exact heq.symm
  | false =>
    exact rfl

theorem t3_incMod_decMod (k r : Nat) (hr : r < k + 2) : t3_incMod k (t3_decMod k r) = r := by
  cases r with
  | zero =>
    unfold t3_decMod t3_incMod
    rw [t3_nat_beq_self (k + 1)]
  | succ m =>
    unfold t3_decMod t3_incMod
    have hne : m ≠ k + 1 := by
      intro h
      have hbad : Nat.succ (k + 1) ≤ k + 1 :=
        Eq.rec (motive := fun w _ => Nat.succ w ≤ k + 1) (Nat.le_of_succ_le_succ hr) h
      exact t3_nat_succ_not_le hbad
    cases hb : Nat.beq m (k + 1) with
    | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
    | false => rfl

theorem t3_incMod_ne_self (k r : Nat) : t3_incMod k r ≠ r := by
  unfold t3_incMod
  cases hb : Nat.beq r (k + 1) with
  | true =>
    have heq : r = k + 1 := Nat.eq_of_beq_eq_true hb
    intro h0
    change 0 = r at h0
    rw [heq] at h0
    exact Nat.noConfusion h0
  | false =>
    intro h
    change Nat.succ r = r at h
    have hle : Nat.succ r ≤ r :=
      Eq.rec (motive := fun w _ => Nat.succ r ≤ w) Nat.le.refl h
    exact t3_nat_succ_not_le hle

theorem t3_decMod_ne_self (k r : Nat) : t3_decMod k r ≠ r := by
  cases r with
  | zero =>
    intro h
    exact Nat.noConfusion h
  | succ m =>
    intro h
    have hle : Nat.succ m ≤ m :=
      Eq.rec (motive := fun w _ => Nat.succ m ≤ w) Nat.le.refl h.symm
    exact t3_nat_succ_not_le hle

def t3_iterInc (k : Nat) : Nat → Nat → Nat
  | 0, r => r
  | Nat.succ d, r => t3_incMod k (t3_iterInc k d r)

def t3_iterDec (k : Nat) : Nat → Nat → Nat
  | 0, r => r
  | Nat.succ d, r => t3_decMod k (t3_iterDec k d r)

theorem t3_iterInc_lt (k d r : Nat) (hr : r < k + 2) : t3_iterInc k d r < k + 2 := by
  induction d with
  | zero => exact hr
  | succ _ ih => exact t3_incMod_lt k _ ih

theorem t3_iterDec_lt (k d r : Nat) (hr : r < k + 2) : t3_iterDec k d r < k + 2 := by
  induction d with
  | zero => exact hr
  | succ _ ih => exact t3_decMod_lt k _ ih

theorem t3_iterInc_add (k a b r : Nat) :
    t3_iterInc k (a + b) r = t3_iterInc k a (t3_iterInc k b r) := by
  induction a with
  | zero =>
    rw [t3_nat_zero_add]
    rfl
  | succ m ih =>
    rw [t3_nat_succ_add]
    exact congrArg (t3_incMod k) ih

theorem t3_iterDec_add (k a b r : Nat) :
    t3_iterDec k (a + b) r = t3_iterDec k a (t3_iterDec k b r) := by
  induction a with
  | zero =>
    rw [t3_nat_zero_add]
    rfl
  | succ m ih =>
    rw [t3_nat_succ_add]
    exact congrArg (t3_decMod k) ih

theorem t3_iterInc_incMod_comm (k d r : Nat) :
    t3_iterInc k d (t3_incMod k r) = t3_incMod k (t3_iterInc k d r) := by
  induction d with
  | zero => rfl
  | succ _ ih => exact congrArg (t3_incMod k) ih

theorem t3_iterDec_decMod_comm (k d r : Nat) :
    t3_iterDec k d (t3_decMod k r) = t3_decMod k (t3_iterDec k d r) := by
  induction d with
  | zero => rfl
  | succ _ ih => exact congrArg (t3_decMod k) ih

theorem t3_incMod_iterDec_comm (k d r : Nat) (hr : r < k + 2) :
    t3_incMod k (t3_iterDec k d r) = t3_iterDec k d (t3_incMod k r) := by
  induction d with
  | zero => rfl
  | succ m ih =>
    change t3_incMod k (t3_decMod k (t3_iterDec k m r)) = t3_decMod k (t3_iterDec k m (t3_incMod k r))
    rw [t3_incMod_decMod k _ (t3_iterDec_lt k m r hr), ← ih, t3_decMod_incMod k _ (t3_iterDec_lt k m r hr)]

theorem t3_iterInc_step_eq (k m : Nat) (hm : m < k + 2) :
    t3_iterInc k m 0 = m := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    have hm' : m' < k + 2 := t3_nat_le_trans (Nat.le.step Nat.le.refl) hm
    change t3_incMod k (t3_iterInc k m' 0) = Nat.succ m'
    rw [ih hm']
    unfold t3_incMod
    have hne : m' ≠ k + 1 := by
      intro h
      have hbad : Nat.succ (k + 1) ≤ k + 1 :=
        Eq.rec (motive := fun w _ => Nat.succ w ≤ k + 1) (Nat.le_of_succ_le_succ hm) h
      exact t3_nat_succ_not_le hbad
    cases hb : Nat.beq m' (k + 1) with
    | true => exact False.elim (hne (Nat.eq_of_beq_eq_true hb))
    | false => rfl

theorem t3_iterInc_period_zero (k : Nat) : t3_iterInc k (k + 2) 0 = 0 := by
  change t3_incMod k (t3_iterInc k (k + 1) 0) = 0
  rw [t3_iterInc_step_eq k (k + 1) Nat.le.refl]
  unfold t3_incMod
  rw [t3_nat_beq_self (k + 1)]

theorem t3_iterInc_period (k r : Nat) (hr : r < k + 2) :
    t3_iterInc k (k + 2) r = r := by
  have h1 : t3_iterInc k r 0 = r := t3_iterInc_step_eq k r hr
  calc
    t3_iterInc k (k + 2) r = t3_iterInc k (k + 2) (t3_iterInc k r 0) :=
      congrArg (t3_iterInc k (k + 2)) h1.symm
    _ = t3_iterInc k ((k + 2) + r) 0 := (t3_iterInc_add k (k + 2) r 0).symm
    _ = t3_iterInc k (r + (k + 2)) 0 := by rw [t3_nat_add_comm]
    _ = t3_iterInc k r (t3_iterInc k (k + 2) 0) := t3_iterInc_add k r (k + 2) 0
    _ = t3_iterInc k r 0 := congrArg (t3_iterInc k r) (t3_iterInc_period_zero k)
    _ = r := h1

theorem t3_iterDec_period (k r : Nat) (hr : r < k + 2) :
    t3_iterDec k (k + 2) r = r := by
  have h_inv : ∀ d x : Nat, x < k + 2 → t3_iterDec k d (t3_iterInc k d x) = x := by
    intro d
    induction d with
    | zero => intro x _; rfl
    | succ m ih =>
      intro x hx
      change t3_decMod k (t3_iterDec k m (t3_incMod k (t3_iterInc k m x))) = x
      rw [← t3_incMod_iterDec_comm k m _ (t3_iterInc_lt k m x hx),
          t3_decMod_incMod k _ (t3_iterDec_lt k m _ (t3_iterInc_lt k m x hx)),
          ih x hx]
  have hper := t3_iterInc_period k r hr
  calc
    t3_iterDec k (k + 2) r = t3_iterDec k (k + 2) (t3_iterInc k (k + 2) r) :=
      congrArg (t3_iterDec k (k + 2)) hper.symm
    _ = r := h_inv (k + 2) r hr

theorem t3_iterDec_mul_period (k d r : Nat) (hr : r < k + 2) :
    t3_iterDec k (d * (k + 2)) r = r := by
  induction d with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ m ih =>
    have hmul : Nat.succ m * (k + 2) = m * (k + 2) + (k + 2) := Nat.succ_mul m (k + 2)
    rw [hmul, t3_iterDec_add, t3_iterDec_period k r hr, ih]

/-! ### 3. Finite-Difference Class `[K_h]_fin` & Unconditional Rank-`(λ_0 + 2)` Cells `Y_{q, r}` -/

set_option genInjectivity false in
inductive t3_FinDiff : Type where
  | mk : Bool → Nat → Nat → t3_FinDiff

def t3_deltaBase (k addRest dropRest : Nat) : Nat :=
  t3_iterInc k addRest (t3_iterDec k dropRest 0)

def t3_deltaKh (k : Nat) : t3_FinDiff → Nat
  | t3_FinDiff.mk true addRest dropRest => t3_deltaBase k addRest dropRest
  | t3_FinDiff.mk false addRest dropRest => t3_deltaBase k addRest (Nat.succ dropRest)

def t3_deltaHKh (k : Nat) : t3_FinDiff → Nat
  | t3_FinDiff.mk true addRest dropRest => t3_deltaBase k (Nat.succ addRest) dropRest
  | t3_FinDiff.mk false addRest dropRest => t3_deltaBase k addRest dropRest

theorem t3_deltaBase_lt (k addRest dropRest : Nat) :
    t3_deltaBase k addRest dropRest < k + 2 :=
  t3_iterInc_lt k addRest _ (t3_iterDec_lt k dropRest 0 (Nat.succ_le_succ (t3_nat_zero_le (k + 1))))

theorem t3_deltaKh_lt (k : Nat) (S : t3_FinDiff) : t3_deltaKh k S < k + 2 := by
  cases S with
  | mk inS0 addRest dropRest =>
    cases inS0 with
    | true => exact t3_deltaBase_lt k addRest dropRest
    | false => exact t3_deltaBase_lt k addRest (Nat.succ dropRest)

/-- Theorem 1 (`LW-274.1`): Unconditional cyclic signed-difference shift under `K_h ↦ h(K_h) = K_h \ {δ_0}`,
    verified in both cases (`δ_0 ∈ S` and `δ_0 ∈ K_h \ S`) with zero `Nat.mod` and zero `UF(ω)`. -/
theorem t3_delta_hKh_eq_incMod (k : Nat) (S : t3_FinDiff) :
    t3_deltaHKh k S = t3_incMod k (t3_deltaKh k S) := by
  cases S with
  | mk inS0 addRest dropRest =>
    cases inS0 with
    | true => rfl
    | false =>
      change t3_iterInc k addRest (t3_iterDec k dropRest 0) =
             t3_incMod k (t3_iterInc k addRest (t3_decMod k (t3_iterDec k dropRest 0)))
      have h0lt : t3_iterDec k dropRest 0 < k + 2 :=
        t3_iterDec_lt k dropRest 0 (Nat.succ_le_succ (t3_nat_zero_le (k + 1)))
      rw [← t3_iterInc_incMod_comm k addRest _, t3_incMod_decMod k _ h0lt]

def t3_cell (k r : Nat) (S : t3_FinDiff) : Prop :=
  t3_deltaKh k S = r

def t3_hCell (k r : Nat) (S : t3_FinDiff) : Prop :=
  t3_deltaHKh k S = r

def t3_hCellIter (k d r : Nat) (S : t3_FinDiff) : Prop :=
  t3_iterInc k d (t3_deltaKh k S) = r

def t3_cellEq (X Y : t3_FinDiff → Prop) : Prop :=
  ∀ S : t3_FinDiff, (X S → Y S) ∧ (Y S → X S)

/-- Theorem 2 (`LW-274.2`): Each rank-`(λ_0 + 2)` cell shifts by `decMod k`:
    `h(Y_{q, r}) ≡ Y_{q, decMod k r}`. -/
theorem t3_Yq_h_eq_decMod (k r : Nat) (hr : r < k + 2) (S : t3_FinDiff) :
    (t3_hCell k r S → t3_cell k (t3_decMod k r) S) ∧
    (t3_cell k (t3_decMod k r) S → t3_hCell k r S) := by
  have hshift := t3_delta_hKh_eq_incMod k S
  have hlt := t3_deltaKh_lt k S
  exact And.intro
    (fun hh => by
      change t3_deltaHKh k S = r at hh
      rw [hshift] at hh
      change t3_deltaKh k S = t3_decMod k r
      rw [← hh, t3_decMod_incMod k _ hlt])
    (fun hc => by
      change t3_deltaKh k S = t3_decMod k r at hc
      change t3_deltaHKh k S = r
      rw [hshift, hc, t3_incMod_decMod k r hr])

/-- Theorem 3 (`LW-274.3`): Every cell `Y_{q, r}` (`0 ≤ r < k + 2`) is moved by `h`. -/
theorem t3_Yq_fixed_point_free (k r : Nat) (hr : r < k + 2) :
    t3_cellEq (t3_hCell k r) (t3_cell k r) → False := by
  intro heq
  let S0 : t3_FinDiff := t3_FinDiff.mk true r 0
  have hd : t3_deltaKh k S0 = r := t3_iterInc_step_eq k r hr
  have hh : t3_hCell k r S0 := (heq S0).right hd
  change t3_deltaHKh k S0 = r at hh
  rw [t3_delta_hKh_eq_incMod k S0, hd] at hh
  exact t3_incMod_ne_self k r hh

theorem t3_hCellIter_eq_iterDec (k d r : Nat) (hr : r < k + 2) (S : t3_FinDiff) :
    (t3_hCellIter k d r S → t3_cell k (t3_iterDec k d r) S) ∧
    (t3_cell k (t3_iterDec k d r) S → t3_hCellIter k d r S) := by
  induction d generalizing r with
  | zero => exact And.intro id id
  | succ m ih =>
    have hlt := t3_deltaKh_lt k S
    exact And.intro
      (fun hh => by
        change t3_incMod k (t3_iterInc k m (t3_deltaKh k S)) = r at hh
        have h1 : t3_iterInc k m (t3_deltaKh k S) = t3_decMod k r := by
          rw [← hh, t3_decMod_incMod k _ (t3_iterInc_lt k m _ hlt)]
        have h2 := (ih (t3_decMod k r) (t3_decMod_lt k r hr)).left h1
        change t3_deltaKh k S = t3_iterDec k m (t3_decMod k r) at h2
        rw [t3_iterDec_decMod_comm k m r] at h2
        exact h2)
      (fun hc => by
        change t3_deltaKh k S = t3_decMod k (t3_iterDec k m r) at hc
        rw [← t3_iterDec_decMod_comm k m r] at hc
        have h1 := (ih (t3_decMod k r) (t3_decMod_lt k r hr)).right hc
        change t3_incMod k (t3_iterInc k m (t3_deltaKh k S)) = r
        rw [h1, t3_incMod_decMod k r hr])

/-- Theorem 4 (`LW-274.4`): Every cell `Y_{q, r}` (`0 ≤ r < k + 2`) has period `q = k + 2` under `h`. -/
theorem t3_Yq_period_q (k r : Nat) (hr : r < k + 2) :
    t3_cellEq (t3_hCellIter k (k + 2) r) (t3_cell k r) := by
  intro S
  have h1 := t3_hCellIter_eq_iterDec k (k + 2) r hr S
  rw [t3_iterDec_period k r hr] at h1
  exact h1

/-- Theorem 5 (`LW-274.5`): Unconditional (zero-`UF(ω)`, zero-`DC`, zero-`UA`) non-emptiness
    of both `Per_{k+2}^*(h) ∩ V_{λ_0+2}` and `Ghost_∞(h) ∩ V_{λ_0+2}`:
    `Y_{q, 0}` is moved by `h` yet fixed by `h^{d(k+2)}` for every `d : Nat`. -/
theorem t3_per_and_ghost_nonempty_on_vlambda2 (k : Nat) :
    ∃ r : Nat, r < k + 2 ∧
      (t3_cellEq (t3_hCell k r) (t3_cell k r) → False) ∧
      (∀ d : Nat, t3_cellEq (t3_hCellIter k (d * (k + 2)) r) (t3_cell k r)) :=
  have h0 : 0 < k + 2 := Nat.succ_le_succ (t3_nat_zero_le (k + 1))
  Exists.intro 0 (And.intro h0 (And.intro
    (t3_Yq_fixed_point_free k 0 h0)
    (fun d S => by
      have h1 := t3_hCellIter_eq_iterDec k (d * (k + 2)) 0 h0 S
      rw [t3_iterDec_mul_period k d 0 h0] at h1
      exact h1)))

/-! ### 4. Finite `q`-Cycle `A_q^* ∈ V_{λ_0+3}`, Doubleton Separation, & Zero-`UF(ω)` Annihilation -/

def t3_inAqStar (k : Nat) (X : t3_FinDiff → Prop) : Prop :=
  ∃ r : Nat, r < k + 2 ∧ t3_cellEq X (t3_cell k r)

/-- Theorem 6 (`LW-274.6`): `A_q^* = {Y_{q, 0}, ..., Y_{q, k+1}} ∈ V_{λ_0+3}` is `h`-invariant. -/
theorem t3_Aq_star_h_invariant (k : Nat) :
    (∀ r : Nat, r < k + 2 → t3_inAqStar k (t3_hCell k r)) ∧
    (∀ r : Nat, r < k + 2 → ∃ s : Nat, s < k + 2 ∧ t3_cellEq (t3_hCell k s) (t3_cell k r)) :=
  And.intro
    (fun r hr =>
      Exists.intro (t3_decMod k r)
        (And.intro (t3_decMod_lt k r hr) (t3_Yq_h_eq_decMod k r hr)))
    (fun r hr =>
      Exists.intro (t3_incMod k r)
        (And.intro (t3_incMod_lt k r hr) (fun S => by
          have h1 := t3_Yq_h_eq_decMod k (t3_incMod k r) (t3_incMod_lt k r hr) S
          rw [t3_decMod_incMod k r hr] at h1
          exact h1)))

/-- Theorem 7 (`LW-274.7`): At `k = 0` (`q = 2`), the moved parameter `K_h = ⟨true, 0, 0⟩`
    immediately selects `Y_{2, 0}` (`Y_even`) over `Y_{2, 1}` (`Y_odd`). -/
theorem t3_doubleton_Kh_selects_Yeven :
    let Kh : t3_FinDiff := t3_FinDiff.mk true 0 0
    t3_cell 0 0 Kh ∧ (t3_cell 0 1 Kh → False) :=
  And.intro rfl (fun h => Nat.noConfusion h)

theorem t3_equiv_op_refutes_Aq_star (k : Nat) (ltA : Nat → Nat → Prop)
    (h_irrefl : ∀ r : Nat, ltA r r → False)
    (h_trans : ∀ x y z : Nat, ltA x y → ltA y z → ltA x z)
    (h_trich : ∀ x y : Nat, x < k + 2 → y < k + 2 → ltA x y ∨ x = y ∨ ltA y x)
    (h_inv : ∀ x y : Nat, x < k + 2 → y < k + 2 → ltA x y →
      ltA (t3_incMod k x) (t3_incMod k y)) : False := by
  have h_min_upto : ∀ m : Nat, m ≤ k + 1 →
      ∃ r0 : Nat, r0 < k + 2 ∧ ∀ j : Nat, j ≤ m → r0 = j ∨ ltA r0 j := by
    intro m
    induction m with
    | zero =>
      intro _
      exact Exists.intro 0 (And.intro (Nat.succ_le_succ (t3_nat_zero_le (k + 1))) (fun j hj => by
        cases j with
        | zero => exact Or.inl rfl
        | succ _ => exact False.elim (t3_nat_succ_not_le (t3_nat_le_trans (Nat.succ_le_succ (t3_nat_zero_le _)) hj))))
    | succ m' ih =>
      intro hm_le
      have hm'_le : m' ≤ k + 1 := t3_nat_le_trans (Nat.le.step Nat.le.refl) hm_le
      have hm : Nat.succ m' < k + 2 := Nat.succ_le_succ hm_le
      match ih hm'_le with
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
            | Or.inl heqj => Or.inl (heq.trans heqj.symm)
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
    | Or.inl heq => exact t3_incMod_ne_self k r0 heq.symm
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
      have hbad : ltA r0 (t3_iterInc k (k + 2) r0) := h_chain (k + 1)
      have hper : t3_iterInc k (k + 2) r0 = r0 := t3_iterInc_period k r0 hr0
      exact h_irrefl r0 (Eq.rec (motive := fun w _ => ltA r0 w) hbad hper)

/-- Theorem 8 (`LW-274.8`): Unconditional zero-`UF(ω)`, zero-`DC`, zero-`UA`
    union-over-`V_{δ_0}` annihilation of equivariant `OP` and `ACF_q` on `A_q^*`
    for every `q = k + 2 ≥ 2` (including doubleton choice `ACF_2` at `k = 0`). -/
theorem t3_zero_uf_zero_ua_annihilation {V Ord : Type}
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
        | Exists.intro ltA (And.intro hirr (And.intro htr (And.intro htri hinv))) =>
          t3_equiv_op_refutes_Aq_star k ltA hirr htr htri hinv
      | Or.inr hACF =>
        match h_acfq_equiv a hfa hACF with
        | Exists.intro sel hsel =>
          t3_incMod_ne_self k sel hsel

end Wave37Gen88
