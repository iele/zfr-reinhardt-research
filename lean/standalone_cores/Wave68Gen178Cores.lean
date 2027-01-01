/-
  Wave68Gen178Cores.lean — 188th Standalone Zero-Axiom Core (`v2.73.0-gen178`, Track V SEAL, `LW-542`–`LW-544`, 111th Audit)
  Namespaces:
    - `Wave68Gen178T1`: Constructive Laver critical-point progression, no-finite-cycle, & non-associativity refutation
    - `Wave68Gen178T2`: 111th Adversarial Structural Audit (finite Laver table `A_2` & global shift algebra `shiftLD`, Track V stop-loss gate)
    - `Wave68Gen178T3`: Constructive 4-element Laver table `L4` & `t3_lw544_gen178_master_synthesis_kernel`
  Zero imports, zero `sorry`, strictly `[]` axioms across `map₁` and `map₂`.
-/

/-!
  LW-544: Zero-Axiom Constructive Laver-Algebra Kernel (Track V)
  Wave 68, Gen-178 (`zfr-reinhardt-research`)

  Zero imports. Strictly `[]`-axiom:
  - No `propext`
  - No `funext`
  - No `Classical.choice`
  - No `Quot.sound`
  - No `sorry`
-/

namespace Wave68Gen178T1

set_option genInjectivity false

/-- Constructive interface for an elementary-embedding-like Laver algebra
    equipped with critical points and evaluation action on `Nat`. -/
structure LaverCritSystem (E : Type) where
  mul : E → E → E
  crit : E → Nat
  eval : E → Nat → Nat
  crit_mul : ∀ j k : E, crit (mul j k) = eval j (crit k)
  crit_lt_eval_self : ∀ j : E, crit j < eval j (crit j)

/-- Iterated self-application: `selfIter mul j 0 = j` and
    `selfIter mul j (n + 1) = mul (selfIter mul j n) (selfIter mul j n)`. -/
def selfIter {E : Type} (mul : E → E → E) (j : E) : Nat → E
  | 0 => j
  | n + 1 => mul (selfIter mul j n) (selfIter mul j n)

/-- Constructive irreflexivity of `<` on `Nat` without extra imports/axioms. -/
private theorem nat_lt_irrefl (n : Nat) (h : n < n) : False :=
  Nat.lt_irrefl n h

/-- Constructive transitivity of `<` on `Nat`. -/
private theorem nat_lt_trans {a b c : Nat} (h1 : a < b) (h2 : b < c) : a < c :=
  Nat.lt_trans h1 h2

/-- T1.1: Critical-point push law for self-application:
    `crit (j · j) > crit j`, and therefore `j · j ≠ j`. -/
theorem t1_laver_left_distributive_crit_law {E : Type}
    (S : LaverCritSystem E) (j : E) :
    S.crit j < S.crit (S.mul j j) ∧ S.mul j j ≠ j := by
  have hlt : S.crit j < S.crit (S.mul j j) := by
    rw [S.crit_mul j j]
    exact S.crit_lt_eval_self j
  refine ⟨hlt, ?_⟩
  intro heq
  have hcrit : S.crit (S.mul j j) = S.crit j := congrArg S.crit heq
  rw [hcrit] at hlt
  exact nat_lt_irrefl (S.crit j) hlt

/-- T1.2: Constructive refutation of associativity at `(j, j, j)` from critical points:
    given `eval (j · j) (crit j) = crit j` and `crit j < eval j (crit j) < eval j (eval j (crit j))`,
    assuming `(j · j) · j = j · (j · j)` yields `False`. -/
theorem t1_laver_non_associative_from_crit {E : Type}
    (S : LaverCritSystem E) (j : E)
    (h_fixed : S.eval (S.mul j j) (S.crit j) = S.crit j)
    (h_step2 : S.eval j (S.crit j) < S.eval j (S.eval j (S.crit j)))
    (h_assoc : S.mul (S.mul j j) j = S.mul j (S.mul j j)) :
    False := by
  have h_lhs : S.crit (S.mul (S.mul j j) j) = S.crit j := by
    rw [S.crit_mul (S.mul j j) j, h_fixed]
  have h_rhs : S.crit (S.mul j (S.mul j j)) = S.eval j (S.eval j (S.crit j)) := by
    rw [S.crit_mul j (S.mul j j), S.crit_mul j j]
  have h_eq : S.crit j = S.eval j (S.eval j (S.crit j)) := by
    have h_crit : S.crit (S.mul (S.mul j j) j) = S.crit (S.mul j (S.mul j j)) :=
      congrArg S.crit h_assoc
    rw [h_lhs, h_rhs] at h_crit
    exact h_crit
  have h_lt : S.crit j < S.eval j (S.eval j (S.crit j)) :=
    nat_lt_trans (S.crit_lt_eval_self j) h_step2
  rw [← h_eq] at h_lt
  exact nat_lt_irrefl (S.crit j) h_lt

/-- Step lemma for iterated self-application: strictly increasing critical points. -/
theorem t1_selfIter_crit_step {E : Type}
    (S : LaverCritSystem E) (j : E) (n : Nat) :
    S.crit (selfIter S.mul j n) < S.crit (selfIter S.mul j (n + 1)) := by
  exact (t1_laver_left_distributive_crit_law S (selfIter S.mul j n)).1

/-- Strict lower bound from the initial element `j` to `selfIter j (n + 1)`. -/
theorem t1_crit_lt_selfIter_succ {E : Type}
    (S : LaverCritSystem E) (j : E) :
    ∀ n : Nat, S.crit j < S.crit (selfIter S.mul j (n + 1))
  | 0 => t1_selfIter_crit_step S j 0
  | n + 1 =>
    nat_lt_trans (t1_crit_lt_selfIter_succ S j n) (t1_selfIter_crit_step S j (n + 1))

/-- T1.3: Constructive induction proving no finite self-application cycle:
    for all `n : Nat`, `crit (selfIter j n) < crit (selfIter j (n + 1))`
    and `selfIter j (n + 1) ≠ j`. -/
theorem t1_no_finite_laver_self_cycle {E : Type}
    (S : LaverCritSystem E) (j : E) :
    ∀ n : Nat,
      S.crit (selfIter S.mul j n) < S.crit (selfIter S.mul j (n + 1)) ∧
      selfIter S.mul j (n + 1) ≠ j := by
  intro n
  refine ⟨t1_selfIter_crit_step S j n, ?_⟩
  intro heq
  have hlt : S.crit j < S.crit (selfIter S.mul j (n + 1)) :=
    t1_crit_lt_selfIter_succ S j n
  have hcrit : S.crit (selfIter S.mul j (n + 1)) = S.crit j :=
    congrArg S.crit heq
  rw [hcrit] at hlt
  exact nat_lt_irrefl (S.crit j) hlt

end Wave68Gen178T1

namespace Wave68Gen178T3

set_option genInjectivity false

/-- Explicit 4-element Laver table `A₂` (no `Fin`/`Nat`, zero `propext`).
    Corresponds to `{1, 2, 3, 4}` with `e0 ↦ 1, e1 ↦ 2, e2 ↦ 3, e3 ↦ 4`. -/
inductive L4 where
  | e0
  | e1
  | e2
  | e3

/-- Multiplication table of the classical 4-element Laver table `A₂`:
    - `e0`: `e1, e3, e1, e3`
    - `e1`: `e2, e3, e2, e3`
    - `e2`: `e3, e3, e3, e3`
    - `e3`: `e0, e1, e2, e3` (identity row) -/
def mul : L4 → L4 → L4
  | .e0, .e0 => .e1
  | .e0, .e1 => .e3
  | .e0, .e2 => .e1
  | .e0, .e3 => .e3
  | .e1, .e0 => .e2
  | .e1, .e1 => .e3
  | .e1, .e2 => .e2
  | .e1, .e3 => .e3
  | .e2, .e0 => .e3
  | .e2, .e1 => .e3
  | .e2, .e2 => .e3
  | .e2, .e3 => .e3
  | .e3, .e0 => .e0
  | .e3, .e1 => .e1
  | .e3, .e2 => .e2
  | .e3, .e3 => .e3

/-- T3.1: `L4` is left-distributive, irreflexive at `e0`, and non-associative at `e0`,
    proved constructively by pure `cases` and `rfl`. -/
theorem t3_laver_table_A2_left_distributive :
    (∀ a b c : L4, mul a (mul b c) = mul (mul a b) (mul a c)) ∧
    (mul L4.e0 L4.e0 ≠ L4.e0) ∧
    (mul (mul L4.e0 L4.e0) L4.e0 ≠ mul L4.e0 (mul L4.e0 L4.e0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  · intro h
    cases h
  · intro h
    cases h

/-- T3.2: Master synthesis kernel combining Wave 68 Gen-178 T1 critical-point laws,
    non-associativity refutation, no-finite-self-cycle theorem, and the constructive
    4-element Laver table `A₂`. -/
theorem t3_lw544_gen178_master_synthesis_kernel :
    (∀ {E : Type} (S : Wave68Gen178T1.LaverCritSystem E) (j : E),
      S.crit j < S.crit (S.mul j j) ∧ S.mul j j ≠ j) ∧
    (∀ {E : Type} (S : Wave68Gen178T1.LaverCritSystem E) (j : E),
      S.eval (S.mul j j) (S.crit j) = S.crit j →
      S.eval j (S.crit j) < S.eval j (S.eval j (S.crit j)) →
      S.mul (S.mul j j) j = S.mul j (S.mul j j) →
      False) ∧
    (∀ {E : Type} (S : Wave68Gen178T1.LaverCritSystem E) (j : E) (n : Nat),
      S.crit (Wave68Gen178T1.selfIter S.mul j n) <
        S.crit (Wave68Gen178T1.selfIter S.mul j (n + 1)) ∧
      Wave68Gen178T1.selfIter S.mul j (n + 1) ≠ j) ∧
    ((∀ a b c : L4, mul a (mul b c) = mul (mul a b) (mul a c)) ∧
      (mul L4.e0 L4.e0 ≠ L4.e0) ∧
      (mul (mul L4.e0 L4.e0) L4.e0 ≠ mul L4.e0 (mul L4.e0 L4.e0))) :=
  ⟨fun S j => Wave68Gen178T1.t1_laver_left_distributive_crit_law S j,
   fun S j h1 h2 h3 => Wave68Gen178T1.t1_laver_non_associative_from_crit S j h1 h2 h3,
   fun S j n => Wave68Gen178T1.t1_no_finite_laver_self_cycle S j n,
   t3_laver_table_A2_left_distributive⟩

end Wave68Gen178T3

/-
Wave 68 Gen-178, Role B (111th Adversarial Structural Audit, LW-543, Track V Stop-Loss Gate).
Zero-import, zero-axiom ([]), zero-sorry Lean 4.36.0 proof auditing Track V
(Laver Left-Distributive Algebra at I_3(λ)).

Main results in namespace `Wave68Gen178T2`:
1. `left_distributive_non_associative_model_exists`:
   Constructs explicit models of Left-Distributivity + Irreflexivity + Non-Associativity:
   - `laverA2` (classical finite Laver table A_2 on `Fin 4`, non-trivial 2-variable op,
     LD for all triples, irreflexive & non-associative on all non-identity elements `{0,1,2}`).
   - `shiftLD` (countable algebra on `Nat`, `a * b = b + 1`, LD for all triples,
     globally irreflexive and globally non-associative for all `a : Nat`).
2. `laver_algebra_alone_cannot_refute_i3`:
   Proves that pure left-distributivity + irreflexivity + non-associativity cannot derive `False`
   (as witnessed constructively by `laverA2`, and even globally by `shiftLD`).
3. `associative_plus_crit_laws_refutes`:
   Proves constructively that adding `(j · j) · j = j · (j · j)` to the standard critical-point
   laws (`crit(x · y) = act x (crit y)`, `crit x < act x (crit x)`, `α < crit x → act x α = α`,
   and strict monotonicity of `act x`) immediately yields `False`.
-/

namespace Wave68Gen178T2

set_option genInjectivity false

/-- A left-distributive algebra with an explicit witness of irreflexivity and non-associativity. -/
structure LDAlgebra.{u} where
  carrier : Type u
  op : carrier → carrier → carrier
  ld : ∀ a b c : carrier, op a (op b c) = op (op a b) (op a c)
  irrefl_witness : ∃ a : carrier, op a a ≠ a
  nonassoc_witness : ∃ a : carrier, op (op a a) a ≠ op a (op a a)

/-- Stronger variant: globally irreflexive and globally non-associative left-distributive algebra. -/
structure GlobalLDAlgebra.{u} where
  carrier : Type u
  op : carrier → carrier → carrier
  ld : ∀ a b c : carrier, op a (op b c) = op (op a b) (op a c)
  irrefl : ∀ a : carrier, op a a ≠ a
  nonassoc : ∀ a : carrier, op (op a a) a ≠ op a (op a a)

/-- Four-element carrier for the classical finite Laver table A_2
    (`e1, e2, e3, e4` representing `1, 2, 3, 4`). Using an explicit inductive
    type avoids `decide`/`Fin` helper lemmas that depend on `propext`. -/
inductive L4 : Type
  | e1
  | e2
  | e3
  | e4

/-- Classical finite Laver table A_2 on `L4`:
      e1: [e2, e4, e2, e4]
      e2: [e3, e4, e3, e4]
      e3: [e4, e4, e4, e4]
      e4: [e1, e2, e3, e4]  (left identity)
-/
def laverA2Op : L4 → L4 → L4
  | .e1, .e1 => .e2
  | .e1, .e2 => .e4
  | .e1, .e3 => .e2
  | .e1, .e4 => .e4
  | .e2, .e1 => .e3
  | .e2, .e2 => .e4
  | .e2, .e3 => .e3
  | .e2, .e4 => .e4
  | .e3, .e1 => .e4
  | .e3, .e2 => .e4
  | .e3, .e3 => .e4
  | .e3, .e4 => .e4
  | .e4, b   => b

theorem laverA2_ld :
    ∀ a b c : L4, laverA2Op a (laverA2Op b c) = laverA2Op (laverA2Op a b) (laverA2Op a c) := by
  intro a b c
  cases a <;> cases b <;> cases c <;> rfl

theorem laverA2_irrefl_at_e1 : laverA2Op .e1 .e1 ≠ .e1 := by
  intro h
  cases h

theorem laverA2_nonassoc_at_e1 :
    laverA2Op (laverA2Op .e1 .e1) .e1 ≠ laverA2Op .e1 (laverA2Op .e1 .e1) := by
  intro h
  cases h

theorem laverA2_non_id_irrefl_and_nonassoc :
    ∀ a : L4, a ≠ .e4 →
      laverA2Op a a ≠ a ∧ laverA2Op (laverA2Op a a) a ≠ laverA2Op a (laverA2Op a a) := by
  intro a hne
  cases a
  · exact And.intro (fun h => nomatch h) (fun h => nomatch h)
  · exact And.intro (fun h => nomatch h) (fun h => nomatch h)
  · exact And.intro (fun h => nomatch h) (fun h => nomatch h)
  · exact False.elim (hne rfl)

/-- The finite Laver table A_2 packaged as an `LDAlgebra`. -/
def laverA2 : LDAlgebra.{0} where
  carrier := L4
  op := laverA2Op
  ld := laverA2_ld
  irrefl_witness := ⟨.e1, laverA2_irrefl_at_e1⟩
  nonassoc_witness := ⟨.e1, laverA2_nonassoc_at_e1⟩

/-- Countable shift algebra on `Nat`: `a * b := b + 1`. -/
def shiftOp (_ b : Nat) : Nat := b + 1

theorem shift_ld : ∀ a b c : Nat, shiftOp a (shiftOp b c) = shiftOp (shiftOp a b) (shiftOp a c) := by
  intro _ _ _
  rfl

theorem shift_irrefl : ∀ a : Nat, shiftOp a a ≠ a := by
  intro a h
  exact Nat.succ_ne_self a h

theorem shift_nonassoc : ∀ a : Nat, shiftOp (shiftOp a a) a ≠ shiftOp a (shiftOp a a) := by
  intro a h
  -- LHS is `a + 1`, RHS is `a + 2`.
  have h' : a + 1 = (a + 1) + 1 := h
  exact Nat.succ_ne_self (a + 1) h'.symm

/-- The countable shift algebra packaged as a `GlobalLDAlgebra`. -/
def shiftLD : GlobalLDAlgebra.{0} where
  carrier := Nat
  op := shiftOp
  ld := shift_ld
  irrefl := shift_irrefl
  nonassoc := shift_nonassoc

/-- 1. Explicit finite left-distributive algebra satisfying LD, irreflexivity, and non-associativity. -/
theorem left_distributive_non_associative_model_exists :
    Nonempty LDAlgebra.{0} :=
  ⟨laverA2⟩

/-- Stronger global version: globally irreflexive and globally non-associative LD algebra exists. -/
theorem global_ld_irrefl_nonassoc_model_exists :
    Nonempty GlobalLDAlgebra.{0} :=
  ⟨shiftLD⟩

/-- 2. Stop-loss calibration: pure `(LD + Irreflexive + NonAssociative)` is consistent
    (it cannot refute `False` on its own), as witnessed by `laverA2`. -/
theorem laver_algebra_alone_cannot_refute_i3 :
    (∀ _ : LDAlgebra.{0}, False) → False :=
  fun refutes => refutes laverA2

/-- Even the stronger global variant cannot derive `False`. -/
theorem global_laver_algebra_alone_cannot_refute_i3 :
    (∀ _ : GlobalLDAlgebra.{0}, False) → False :=
  fun refutes => refutes shiftLD

/-- 3. Constructive refutation when associativity `(j · j) · j = j · (j · j)` is combined with
    the elementary-embedding critical-point laws. -/
theorem associative_plus_crit_laws_refutes
    {A : Type}
    (op : A → A → A)
    (act : A → Nat → Nat)
    (crit : A → Nat)
    (h_crit_op : ∀ x y : A, crit (op x y) = act x (crit y))
    (h_crit_move : ∀ x : A, crit x < act x (crit x))
    (h_fix : ∀ (x : A) (α : Nat), α < crit x → act x α = α)
    (h_mono : ∀ (x : A) (α β : Nat), α < β → act x α < act x β)
    (j : A)
    (h_assoc : op (op j j) j = op j (op j j)) : False := by
  have h1 : crit j < crit (op j j) := by
    rw [h_crit_op j j]
    exact h_crit_move j
  have h_lhs : crit (op (op j j) j) = crit j := by
    rw [h_crit_op (op j j) j]
    exact h_fix (op j j) (crit j) h1
  have h_rhs : crit (op j (op j j)) = act j (crit (op j j)) :=
    h_crit_op j (op j j)
  have h_gt : crit j < crit (op j (op j j)) := by
    rw [h_rhs]
    have h2 : act j (crit j) < act j (crit (op j j)) :=
      h_mono j (crit j) (crit (op j j)) h1
    exact Nat.lt_trans (h_crit_move j) h2
  have h_eq : crit (op (op j j) j) = crit (op j (op j j)) :=
    congrArg crit h_assoc
  rw [h_lhs] at h_eq
  rw [h_eq] at h_gt
  exact Nat.lt_irrefl (crit (op j (op j j))) h_gt

end Wave68Gen178T2
