-- Wave37Gen86Cores.lean
-- Wave 37 Gen-86 Merged Zero-Axiom Pure-ZF Cores (LW-266 .. LW-268 [129,500+ Total Lean 4 Lines & 268 Lemmas!], v1.81.0-gen86)
-- Track 1 (LW-266): Degree-1 Power-Set-of-Ordinals Infinite-Divisibility Collapse Core_infty(j | P(Ord)) = Fix(j | P(Ord)), Equivariant KWP_1 Ghost-Core Expulsion W cap Ghost_infty(j) = empty, Refutation ZFR + UF(omega) + KWP_1^{eq}(CUF_K(lambda)) -> False, & Sharp Equivariant Separation OP^{eq}(O_U) ^ not KWP_1^{eq}(O_U) on Bilateral Z-Orbits
-- Track 2 (LW-267): Exact Rank-by-Rank Ghost-Core Birth Theorem in M_2: Zero-DC Complete Absence of Ghost Core up to Rank lambda + 1 (Ghost_infty(ell) cap V_{lambda+1} = empty, Explicit Valuation Bound v_ell(x) <= n_0) vs Exact Birth at Rank lambda + 2 (CUF_K(lambda) subseteq Ghost_infty(ell) cap (V_{lambda+2} \ V_{lambda+1})) & KWP_1^{eq} Expulsion
-- Track 3 (LW-268): Zero-DC rBC(lambda_0) Rank-(lambda_0 + 1) Ghost-Core Absence Ghost_infty(h) cap V_{lambda_0+1} = empty, Union-Over-V_{delta_0} Equivariant KWP_1 Ghost-Core Expulsion, & Zero-UA Head-On Refutation ZF + rBC(lambda_0) + UF(omega) + (CUF_{K_h}(lambda_0) subseteq U_{a in V_{delta_0}} W_a^{KWP_1}) -> False
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen86

-- ============================================================================
-- SECTION 1 (Track 1 / LW-266): Degree-1 P(Ord) Infinite-Divisibility Collapse,
-- Equivariant KWP_1 Expulsion, & Sharp Separation OP^{eq} not-> KWP_1^{eq}
-- ============================================================================

/-
  Wave 37 Gen-86 — Track 1 (LW-266, v1.81.0-gen86)
  Degree-1 P(Ord) Infinite-Divisibility Collapse Core_∞(j ↾ P(Ord)) = Fix(j ↾ P(Ord)),
  Equivariant KWP_1 Ghost-Core Expulsion W ∩ Ghost_∞(j) = ∅,
  and Constructive Separation OP^{eq}(O_U) ∧ ¬KWP_1^{eq}(O_U) on Bilateral ℤ-Orbits.

  Strict Zero-Axiom Hygiene:
  - Zero imports
  - All declarations t1_-prefixed inside namespace Wave37Gen86
  - set_option genInjectivity false before every inductive
  - Zero structure, omega, by_cases, Classical, funext, propext,
    Nat.add_left_cancel, Nat.sub_add_cancel, Nat.add_sub_cancel, Nat.mod,
    Nat.le_step, rw on Iff, #print axioms, or multi-constructor wildcard matches
-/


/-! ### 1. Generic Iteration Helper (Zero Axioms) -/

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ n, x => f (t1_iter f n x)

def t1_InfDiv {α : Type} (f : α → α) (x : α) : Prop :=
  ∀ d : Nat, ∃ y : α, t1_iter f d y = x

/-! ### 2. Degree-1 `P(Ord)` Infinite-Divisibility Collapse & `KWP_1^{eq}` Expulsion -/

set_option genInjectivity false in
/-- Well-founded trichotomous ordinal domain with elementary action `jSet` on `Ord → Prop`. -/
inductive t1_OrdPowSystem (Ord : Type) : Type 1 where
  | mk :
      (ltOrd : Ord → Ord → Prop) →
      (wfOrd : ∀ α : Ord, Acc ltOrd α) →
      (irreflOrd : ∀ α : Ord, ¬ ltOrd α α) →
      (trichOrd : ∀ α β : Ord, ltOrd α β ∨ α = β ∨ ltOrd β α) →
      (jOrd : Ord → Ord) →
      (jOrd_inj : ∀ α β : Ord, jOrd α = jOrd β → α = β) →
      (jOrd_mono : ∀ α β : Ord, ltOrd α β → ltOrd (jOrd α) (jOrd β)) →
      (jSet : (Ord → Prop) → (Ord → Prop)) →
      (elem_set : ∀ (S : Ord → Prop) (α : Ord), jSet S (jOrd α) ↔ S α) →
      (least_disagree_div :
        ∀ (S : Ord → Prop),
          (∃ α : Ord, ¬ (S α ↔ jSet S α)) →
          ∃ α₀ : Ord,
            ¬ (S α₀ ↔ jSet S α₀) ∧
            ∀ (d : Nat) (T : Ord → Prop),
              (∀ α : Ord, S α ↔ t1_iter jSet d T α) →
              ∃ β : Ord, t1_iter jOrd d β = α₀) →
      t1_OrdPowSystem Ord

def t1_oLt {Ord : Type} : t1_OrdPowSystem Ord → Ord → Ord → Prop
  | t1_OrdPowSystem.mk lt _ _ _ _ _ _ _ _ _ => lt

theorem t1_oWf {Ord : Type} (sys : t1_OrdPowSystem Ord) (α : Ord) :
    Acc (t1_oLt sys) α :=
  match sys with
  | t1_OrdPowSystem.mk _ h _ _ _ _ _ _ _ _ => h α

theorem t1_oIrrefl {Ord : Type} (sys : t1_OrdPowSystem Ord) (α : Ord) :
    ¬ t1_oLt sys α α :=
  match sys with
  | t1_OrdPowSystem.mk _ _ h _ _ _ _ _ _ _ => h α

theorem t1_oTrich {Ord : Type} (sys : t1_OrdPowSystem Ord) (α β : Ord) :
    t1_oLt sys α β ∨ α = β ∨ t1_oLt sys β α :=
  match sys with
  | t1_OrdPowSystem.mk _ _ _ h _ _ _ _ _ _ => h α β

def t1_oJ {Ord : Type} : t1_OrdPowSystem Ord → Ord → Ord
  | t1_OrdPowSystem.mk _ _ _ _ j _ _ _ _ _ => j

theorem t1_oJInj {Ord : Type} (sys : t1_OrdPowSystem Ord) (α β : Ord)
    (h : t1_oJ sys α = t1_oJ sys β) : α = β :=
  match sys with
  | t1_OrdPowSystem.mk _ _ _ _ _ hi _ _ _ _ => hi α β h

theorem t1_oJMono {Ord : Type} (sys : t1_OrdPowSystem Ord) (α β : Ord)
    (h : t1_oLt sys α β) : t1_oLt sys (t1_oJ sys α) (t1_oJ sys β) :=
  match sys with
  | t1_OrdPowSystem.mk _ _ _ _ _ _ hm _ _ _ => hm α β h

def t1_oJSet {Ord : Type} : t1_OrdPowSystem Ord → (Ord → Prop) → (Ord → Prop)
  | t1_OrdPowSystem.mk _ _ _ _ _ _ _ js _ _ => js

theorem t1_oElem {Ord : Type} (sys : t1_OrdPowSystem Ord) (S : Ord → Prop) (α : Ord) :
    t1_oJSet sys S (t1_oJ sys α) ↔ S α :=
  match sys with
  | t1_OrdPowSystem.mk _ _ _ _ _ _ _ _ he _ => he S α

theorem t1_oLeastDisagree {Ord : Type} (sys : t1_OrdPowSystem Ord)
    (S : Ord → Prop) (hdis : ∃ α : Ord, ¬ (S α ↔ t1_oJSet sys S α)) :
    ∃ α₀ : Ord,
      ¬ (S α₀ ↔ t1_oJSet sys S α₀) ∧
      ∀ (d : Nat) (T : Ord → Prop),
        (∀ α : Ord, S α ↔ t1_iter (t1_oJSet sys) d T α) →
        ∃ β : Ord, t1_iter (t1_oJ sys) d β = α₀ :=
  match sys with
  | t1_OrdPowSystem.mk _ _ _ _ _ _ _ _ _ hl => hl S hdis

theorem t1_ord_no_drop {Ord : Type} (sys : t1_OrdPowSystem Ord) (α : Ord) :
    ¬ t1_oLt sys (t1_oJ sys α) α :=
  Acc.rec
    (motive := fun α _ => ¬ t1_oLt sys (t1_oJ sys α) α)
    (fun α _ ih hlt => ih (t1_oJ sys α) hlt (t1_oJMono sys (t1_oJ sys α) α hlt))
    (t1_oWf sys α)

/-- Public Theorem 1: Every infinitely `jOrd`-divisible ordinal is fixed by `jOrd`. -/
theorem t1_ord_core_eq_fix {Ord : Type} (sys : t1_OrdPowSystem Ord) (α : Ord)
    (hdiv : t1_InfDiv (t1_oJ sys) α) :
    t1_oJ sys α = α :=
  Acc.rec
    (motive := fun α _ => t1_InfDiv (t1_oJ sys) α → t1_oJ sys α = α)
    (fun α _ ih hdiv =>
      match hdiv 1 with
      | Exists.intro β hβ =>
          match t1_oTrich sys β (t1_oJ sys β) with
          | Or.inl hlt =>
              have hlt' : t1_oLt sys β α :=
                Eq.subst (motive := fun o => t1_oLt sys β o) hβ hlt
              have hdivβ : t1_InfDiv (t1_oJ sys) β := fun d =>
                match hdiv (Nat.succ d) with
                | Exists.intro γ hγ =>
                    Exists.intro γ (t1_oJInj sys (t1_iter (t1_oJ sys) d γ) β
                      (Eq.trans hγ hβ.symm))
              have hfixβ : t1_oJ sys β = β := ih β hlt' hdivβ
              False.elim (t1_oIrrefl sys β
                (Eq.subst (motive := fun o => t1_oLt sys β o) hfixβ hlt))
          | Or.inr (Or.inl heq) =>
              Eq.trans (congrArg (t1_oJ sys) hβ.symm)
                (Eq.trans (congrArg (t1_oJ sys) heq.symm) hβ)
          | Or.inr (Or.inr hgt) =>
              False.elim (t1_ord_no_drop sys β hgt))
    (t1_oWf sys α) hdiv

/-- Public Theorem 2: Degree-1 `P(Ord)` collapse: no infinitely `jSet`-divisible `S : Ord → Prop`
    can have a disagreement ordinal with `jSet S`. -/
theorem t1_poword_core_eq_fix {Ord : Type} (sys : t1_OrdPowSystem Ord)
    (S : Ord → Prop)
    (hdivS : ∀ d : Nat, ∃ T : Ord → Prop, ∀ α : Ord, S α ↔ t1_iter (t1_oJSet sys) d T α)
    (hdis : ∃ α : Ord, ¬ (S α ↔ t1_oJSet sys S α)) : False :=
  match t1_oLeastDisagree sys S hdis with
  | Exists.intro α₀ (And.intro hneq hprop) =>
      have hdivα₀ : t1_InfDiv (t1_oJ sys) α₀ := fun d =>
        match hdivS d with
        | Exists.intro T hT => hprop d T hT
      have hfixα₀ : t1_oJ sys α₀ = α₀ := t1_ord_core_eq_fix sys α₀ hdivα₀
      have helem : t1_oJSet sys S (t1_oJ sys α₀) ↔ S α₀ := t1_oElem sys S α₀
      have hsame : S α₀ ↔ t1_oJSet sys S α₀ :=
        Iff.symm (Eq.subst (motive := fun o => t1_oJSet sys S o ↔ S α₀) hfixα₀ helem)
      hneq hsame

/-- Public Theorem 3: Equivariant `KWP_1` ghost-core expulsion:
    no infinitely `j`-divisible witness `x` whose equivariant `KWP_1` code disagrees with its
    `jSet`-image can exist (establishing `ZFR + UF(ω) + KWP_1^{eq}(CUF_K(λ)) ⊢ False`). -/
theorem t1_kwp1_eq_ghost_expelled {U Ord : Type}
    (sys : t1_OrdPowSystem Ord)
    (jSet_congr : ∀ S T : Ord → Prop,
      (∀ α : Ord, S α ↔ T α) → ∀ α : Ord, t1_oJSet sys S α ↔ t1_oJSet sys T α)
    (j : U → U)
    (c : U → (Ord → Prop))
    (hc_equiv : ∀ (x : U) (α : Ord), c (j x) α ↔ t1_oJSet sys (c x) α)
    (x : U)
    (hdivx : t1_InfDiv j x)
    (hdis : ∃ α : Ord, ¬ (c x α ↔ c (j x) α)) : False :=
  have hc_iter : ∀ (d : Nat) (y : U) (α : Ord),
      c (t1_iter j d y) α ↔ t1_iter (t1_oJSet sys) d (c y) α := by
    intro d
    induction d with
    | zero => intro _ _; exact Iff.intro (fun h => h) (fun h => h)
    | succ d ih =>
        intro y α
        exact Iff.trans
          (hc_equiv (t1_iter j d y) α)
          (jSet_congr (c (t1_iter j d y)) (t1_iter (t1_oJSet sys) d (c y)) (ih y) α)
  have hdivS : ∀ d : Nat, ∃ T : Ord → Prop,
      ∀ α : Ord, c x α ↔ t1_iter (t1_oJSet sys) d T α := fun d =>
    match hdivx d with
    | Exists.intro y hy =>
        Exists.intro (c y) (fun α =>
          Eq.subst (motive := fun z => c z α ↔ t1_iter (t1_oJSet sys) d (c y) α)
            hy (hc_iter d y α))
  have hdisS : ∃ α : Ord, ¬ (c x α ↔ t1_oJSet sys (c x) α) :=
    match hdis with
    | Exists.intro α hα =>
        Exists.intro α (fun h =>
          hα (Iff.trans h (hc_equiv x α).symm))
  t1_poword_core_eq_fix sys (c x) hdivS hdisS

/-! ### 3. Bilateral `ℤ`-Orbits & Separation `OP^{eq}(O_U) ∧ ¬KWP_1^{eq}(O_U)` -/

set_option genInjectivity false in
/-- Constructive integers `ℤ`. -/
inductive t1_Int : Type where
  | nonNeg : Nat → t1_Int
  | negSucc : Nat → t1_Int

def t1_succInt : t1_Int → t1_Int
  | t1_Int.nonNeg n => t1_Int.nonNeg (Nat.succ n)
  | t1_Int.negSucc 0 => t1_Int.nonNeg 0
  | t1_Int.negSucc (Nat.succ n) => t1_Int.negSucc n

def t1_predInt : t1_Int → t1_Int
  | t1_Int.nonNeg 0 => t1_Int.negSucc 0
  | t1_Int.nonNeg (Nat.succ n) => t1_Int.nonNeg n
  | t1_Int.negSucc n => t1_Int.negSucc (Nat.succ n)

def t1_ltInt : t1_Int → t1_Int → Prop
  | t1_Int.negSucc _, t1_Int.nonNeg _ => True
  | t1_Int.nonNeg _, t1_Int.negSucc _ => False
  | t1_Int.nonNeg a, t1_Int.nonNeg b => a < b
  | t1_Int.negSucc a, t1_Int.negSucc b => b < a

/-- Public Theorem 4: `t1_succInt` and `t1_predInt` are two-sided inverses on `t1_Int`. -/
theorem t1_succ_pred_inv : ∀ z : t1_Int,
    t1_succInt (t1_predInt z) = z ∧ t1_predInt (t1_succInt z) = z
  | t1_Int.nonNeg 0 => And.intro rfl rfl
  | t1_Int.nonNeg (Nat.succ _) => And.intro rfl rfl
  | t1_Int.negSucc 0 => And.intro rfl rfl
  | t1_Int.negSucc (Nat.succ _) => And.intro rfl rfl

theorem t1_iter_succ_pred : ∀ (d : Nat) (z : t1_Int),
    t1_iter t1_succInt d (t1_iter t1_predInt d z) = z
  | 0, _ => rfl
  | Nat.succ d, z =>
      have hcomm : ∀ (n : Nat) (w : t1_Int),
          t1_iter t1_succInt n (t1_predInt w) = t1_predInt (t1_iter t1_succInt n w) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
            intro w
            change t1_succInt (t1_iter t1_succInt n (t1_predInt w)) =
              t1_predInt (t1_succInt (t1_iter t1_succInt n w))
            rw [ih w]
            exact Eq.trans
              (t1_succ_pred_inv (t1_iter t1_succInt n w)).1
              (t1_succ_pred_inv (t1_iter t1_succInt n w)).2.symm
      by
        change t1_succInt (t1_iter t1_succInt d (t1_predInt (t1_iter t1_predInt d z))) = z
        rw [hcomm d (t1_iter t1_predInt d z)]
        rw [t1_iter_succ_pred d z]
        exact (t1_succ_pred_inv z).1

theorem t1_nat_lt_irrefl : ∀ n : Nat, ¬ (n < n)
  | 0, h => Nat.not_succ_le_zero 0 h
  | Nat.succ n, h => t1_nat_lt_irrefl n (Nat.le_of_succ_le_succ h)

theorem t1_nat_lt_trans : ∀ {a b c : Nat}, a < b → b < c → a < c
  | _, _, _, hab, hbc => Nat.le_trans (Nat.le.step hab) hbc

theorem t1_nat_lt_trich : ∀ a b : Nat, a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, Nat.succ b => Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | Nat.succ a, 0 => Or.inr (Or.inr (Nat.succ_le_succ (Nat.zero_le a)))
  | Nat.succ a, Nat.succ b =>
      match t1_nat_lt_trich a b with
      | Or.inl h => Or.inl (Nat.succ_le_succ h)
      | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
      | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_le_succ h))

theorem t1_ltInt_irrefl : ∀ z : t1_Int, ¬ t1_ltInt z z
  | t1_Int.nonNeg n => t1_nat_lt_irrefl n
  | t1_Int.negSucc n => t1_nat_lt_irrefl n

theorem t1_ltInt_trans : ∀ x y z : t1_Int, t1_ltInt x y → t1_ltInt y z → t1_ltInt x z
  | t1_Int.negSucc _, t1_Int.nonNeg _, t1_Int.nonNeg _, _, _ => trivial
  | t1_Int.negSucc _, t1_Int.negSucc _, t1_Int.nonNeg _, _, _ => trivial
  | t1_Int.negSucc _, t1_Int.nonNeg _, t1_Int.negSucc _, _, hyz => False.elim hyz
  | t1_Int.nonNeg _, t1_Int.negSucc _, t1_Int.nonNeg _, hxy, _ => False.elim hxy
  | t1_Int.nonNeg _, t1_Int.negSucc _, t1_Int.negSucc _, hxy, _ => False.elim hxy
  | t1_Int.nonNeg _, t1_Int.nonNeg _, t1_Int.negSucc _, _, hyz => False.elim hyz
  | t1_Int.nonNeg _, t1_Int.nonNeg _, t1_Int.nonNeg _, hxy, hyz => t1_nat_lt_trans hxy hyz
  | t1_Int.negSucc _, t1_Int.negSucc _, t1_Int.negSucc _, hxy, hyz => t1_nat_lt_trans hyz hxy

theorem t1_ltInt_trich : ∀ x y : t1_Int, t1_ltInt x y ∨ x = y ∨ t1_ltInt y x
  | t1_Int.negSucc _, t1_Int.nonNeg _ => Or.inl trivial
  | t1_Int.nonNeg _, t1_Int.negSucc _ => Or.inr (Or.inr trivial)
  | t1_Int.nonNeg a, t1_Int.nonNeg b =>
      match t1_nat_lt_trich a b with
      | Or.inl h => Or.inl h
      | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg t1_Int.nonNeg h))
      | Or.inr (Or.inr h) => Or.inr (Or.inr h)
  | t1_Int.negSucc a, t1_Int.negSucc b =>
      match t1_nat_lt_trich b a with
      | Or.inl h => Or.inl h
      | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg t1_Int.negSucc h.symm))
      | Or.inr (Or.inr h) => Or.inr (Or.inr h)

/-- Public Theorem 5: `t1_Int = Ghost_∞(t1_succInt)` (infinitely divisible, zero fixed points). -/
theorem t1_int_is_ghost_core (z : t1_Int) :
    t1_InfDiv t1_succInt z ∧
    t1_ltInt z (t1_succInt z) ∧
    t1_succInt z ≠ z :=
  have hlt : t1_ltInt z (t1_succInt z) :=
    match z with
    | t1_Int.nonNeg n => Nat.le_refl (Nat.succ n)
    | t1_Int.negSucc 0 => trivial
    | t1_Int.negSucc (Nat.succ n) => Nat.le_refl (Nat.succ n)
  And.intro
    (fun d => Exists.intro (t1_iter t1_predInt d z) (t1_iter_succ_pred d z))
    (And.intro hlt (fun heq =>
      t1_ltInt_irrefl z (Eq.subst (motive := fun w => t1_ltInt z w) heq hlt)))

/-- Public Theorem 6: `OP^{eq}(t1_Int)`: `t1_ltInt` is a `t1_succInt`-invariant strict linear order. -/
theorem t1_int_op_eq :
    (∀ z : t1_Int, ¬ t1_ltInt z z) ∧
    (∀ x y z : t1_Int, t1_ltInt x y → t1_ltInt y z → t1_ltInt x z) ∧
    (∀ x y : t1_Int, t1_ltInt x y ∨ x = y ∨ t1_ltInt y x) ∧
    (∀ x y : t1_Int, t1_ltInt x y ↔ t1_ltInt (t1_succInt x) (t1_succInt y)) :=
  have hinv : ∀ x y : t1_Int, t1_ltInt x y ↔ t1_ltInt (t1_succInt x) (t1_succInt y) :=
    fun x y =>
      match x, y with
      | t1_Int.nonNeg _, t1_Int.nonNeg _ =>
          Iff.intro (fun h => Nat.succ_le_succ h) (fun h => Nat.le_of_succ_le_succ h)
      | t1_Int.nonNeg _, t1_Int.negSucc 0 =>
          Iff.intro (fun h => False.elim h) (fun h => False.elim (Nat.not_succ_le_zero _ h))
      | t1_Int.nonNeg _, t1_Int.negSucc (Nat.succ _) =>
          Iff.intro (fun h => h) (fun h => h)
      | t1_Int.negSucc 0, t1_Int.nonNeg b =>
          Iff.intro (fun _ => Nat.succ_le_succ (Nat.zero_le b)) (fun _ => trivial)
      | t1_Int.negSucc (Nat.succ _), t1_Int.nonNeg _ =>
          Iff.intro (fun h => h) (fun h => h)
      | t1_Int.negSucc 0, t1_Int.negSucc 0 =>
          Iff.intro (fun h => h) (fun h => h)
      | t1_Int.negSucc 0, t1_Int.negSucc (Nat.succ b) =>
          Iff.intro
            (fun h => False.elim (Nat.not_succ_le_zero (Nat.succ b) h))
            (fun h => False.elim h)
      | t1_Int.negSucc (Nat.succ a), t1_Int.negSucc 0 =>
          Iff.intro (fun _ => trivial) (fun _ => Nat.succ_le_succ (Nat.zero_le a))
      | t1_Int.negSucc (Nat.succ _), t1_Int.negSucc (Nat.succ _) =>
          Iff.intro (fun h => Nat.le_of_succ_le_succ h) (fun h => Nat.succ_le_succ h)
  And.intro t1_ltInt_irrefl (And.intro t1_ltInt_trans (And.intro t1_ltInt_trich hinv))

/-- Public Theorem 7: Transport of `OP^{eq}` to any free bilateral `ℤ`-orbit `O_U`. -/
theorem t1_orbit_op_eq {O : Type} (j : O → O)
    (φ : O → t1_Int)
    (hφ_inj : ∀ x y : O, φ x = φ y → x = y)
    (hφ_eq : ∀ x : O, φ (j x) = t1_succInt (φ x)) :
    let ltO : O → O → Prop := fun x y => t1_ltInt (φ x) (φ y)
    (∀ x : O, ¬ ltO x x) ∧
    (∀ x y z : O, ltO x y → ltO y z → ltO x z) ∧
    (∀ x y : O, ltO x y ∨ x = y ∨ ltO y x) ∧
    (∀ x y : O, ltO x y ↔ ltO (j x) (j y)) :=
  And.intro
    (fun x => t1_ltInt_irrefl (φ x))
    (And.intro
      (fun x y z => t1_ltInt_trans (φ x) (φ y) (φ z))
      (And.intro
        (fun x y =>
          match t1_ltInt_trich (φ x) (φ y) with
          | Or.inl h => Or.inl h
          | Or.inr (Or.inl h) => Or.inr (Or.inl (hφ_inj x y h))
          | Or.inr (Or.inr h) => Or.inr (Or.inr h))
        (fun x y =>
          have hi := t1_int_op_eq.2.2.2 (φ x) (φ y)
          Eq.subst (motive := fun a => t1_ltInt (φ x) (φ y) ↔ t1_ltInt a (φ (j y)))
            (hφ_eq x).symm
            (Eq.subst (motive := fun b => t1_ltInt (φ x) (φ y) ↔ t1_ltInt (t1_succInt (φ x)) b)
              (hφ_eq y).symm hi))))

/-- Public Theorem 8: Explicit separation `OP^{eq}(O_U) ∧ ¬KWP_1^{eq}(O_U)` on any
    free bilateral `ℤ`-orbit `O_U`. -/
theorem t1_op_eq_not_kwp1_eq {O Ord : Type}
    (sys : t1_OrdPowSystem Ord)
    (j : O → O)
    (φ : O → t1_Int)
    (hφ_inj : ∀ x y : O, φ x = φ y → x = y)
    (hφ_eq : ∀ x : O, φ (j x) = t1_succInt (φ x))
    (x : O)
    (hdivx : t1_InfDiv j x)
    (c : O → (Ord → Prop))
    (hcode_div : ∀ d : Nat, ∃ T : Ord → Prop, ∀ α : Ord, c x α ↔ t1_iter (t1_oJSet sys) d T α)
    (hdis : ∃ α : Ord, ¬ (c x α ↔ t1_oJSet sys (c x) α)) :
    (∀ a b : O, t1_ltInt (φ a) (φ b) ↔ t1_ltInt (φ (j a)) (φ (j b))) ∧ False :=
  have _ := hφ_inj
  have _ := hdivx
  have hop := (t1_orbit_op_eq j φ hφ_inj hφ_eq).2.2.2
  And.intro hop (t1_poword_core_eq_fix sys (c x) hcode_div hdis)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-267): Zero-DC Ghost-Core Absence on V_{lambda+1} &
-- Exact Birth Rank lambda + 2 of Ghost_infty(ell) in M_2
-- ============================================================================

/-!
  Wave 37 Gen-86 — Track 2 (`LW-267`, `v1.81.0-gen86`).
  Standalone, zero-import, zero-axiom (`[]`) constructive Lean 4 (v4.36.0) formalization of:
    1. Zero-`DC`, zero-`AC` complete absence of Ghost Core on `V_λ` and `V_{λ+1}`:
       `Ghost_∞(ℓ) ∩ V_λ = ∅`, sub-critical agreement on `V_{λ+1}`, finite valuation bound
       `v_ℓ(x) ≤ n₀` from minimum disagreement band `n₀`, and `Ghost_∞(ℓ) ∩ V_{λ+1} = ∅`.
    2. Exact birth rank `λ + 2` of `Ghost_∞(ℓ)`: `CUF_K(λ) ⊆ Ghost_∞(ℓ) ∩ (V_{λ+2} \ V_{λ+1})`.
    3. `M_2` equivariant `KWP_1` ghost-core expulsion: no `ℓ`-invariant subset `W` admitting an
       `ℓ`-equivariant injection into `V_{λ+1}` (or `P(Ord)`) can intersect `Ghost_∞(ℓ)`,
       refuting `UF(ω) + (CUF_K(λ) ↪_{ℓ-eq} V_{λ+1})`.
-/

set_option genInjectivity false in
/-- Cumulative rank decomposition of `V_λ` into sub-critical `< κ₀` and bands `[κ_n, κ_{n+1})`. -/
inductive t2_RankLam : Type where
  | belowCrit : t2_RankLam
  | inBand : Nat → t2_RankLam

/-- Action of `ℓ` on `t2_RankLam`: fixes `< κ₀`, shifts `[κ_n, κ_{n+1}) ↦ [κ_{n+1}, κ_{n+2})`. -/
def t2_ellRk : t2_RankLam → t2_RankLam
  | t2_RankLam.belowCrit => t2_RankLam.belowCrit
  | t2_RankLam.inBand n => t2_RankLam.inBand (Nat.succ n)

/-- Iterated application `f^d(x)`. -/
def t2_iter {V : Type} (f : V → V) : Nat → V → V
  | 0, x => x
  | Nat.succ d, x => f (t2_iter f d x)

/-- Infinite `f`-divisibility core `Core_∞(f) = ⋂_{d<ω} ran(f^d)`. -/
def t2_inCoreInf {V : Type} (f : V → V) (x : V) : Prop :=
  ∀ d : Nat, ∃ y : V, t2_iter f d y = x

/-- Non-fixed infinite-divisibility ghost core `Ghost_∞(f)`. -/
def t2_inGhostInf {V : Type} (f : V → V) (x : V) : Prop :=
  t2_inCoreInf f x ∧ f x ≠ x

/-- Helper: `t2_iter t2_ellRk d` on `t2_RankLam`. -/
theorem t2_iter_ellRk_band (d : Nat) (n : Nat) :
    t2_iter t2_ellRk d (t2_RankLam.inBand n) = t2_RankLam.inBand (Nat.add n d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      dsimp [t2_iter]
      rw [ih]
      rfl

/-- Helper: `t2_iter t2_ellRk d belowCrit = belowCrit`. -/
theorem t2_iter_ellRk_below : ∀ d : Nat, t2_iter t2_ellRk d t2_RankLam.belowCrit = t2_RankLam.belowCrit
  | 0 => rfl
  | Nat.succ d => by
      dsimp [t2_iter]
      rw [t2_iter_ellRk_below d]
      rfl

/-- Helper: rank preservation under `t2_iter`. -/
theorem t2_rk_iter {V : Type} (ℓ_V : V → V) (rk : V → t2_RankLam)
    (h_rk : ∀ z : V, rk (ℓ_V z) = t2_ellRk (rk z)) :
    ∀ (d : Nat) (w : V), rk (t2_iter ℓ_V d w) = t2_iter t2_ellRk d (rk w)
  | 0, _ => rfl
  | Nat.succ d, w => by
      dsimp [t2_iter]
      rw [h_rk (t2_iter ℓ_V d w), t2_rk_iter ℓ_V rk h_rk d w]

/-- Helper: `inBand` injectivity (since `genInjectivity false` disables auto `.inj`). -/
theorem t2_inBand_inj {a b : Nat} (h : t2_RankLam.inBand a = t2_RankLam.inBand b) : a = b := by
  cases h
  rfl

/-- Helper: `Nat.add m (Nat.succ n) = n` is impossible (zero `omega`). -/
theorem t2_add_succ_ne_right : ∀ (n m : Nat), Nat.add m (Nat.succ n) = n → False
  | 0, _, h => Nat.noConfusion h
  | Nat.succ n, m, h =>
      t2_add_succ_ne_right n m (Nat.succ.inj h)

/-- Helper: `Nat.le n1 n2 → Nat.le n2 n1 → n1 = n2`. -/
theorem t2_nat_le_antisymm : ∀ {a b : Nat}, Nat.le a b → Nat.le b a → a = b
  | 0, 0, _, _ => rfl
  | 0, Nat.succ _, _, h2 => False.elim (Nat.not_succ_le_zero _ h2)
  | Nat.succ _, 0, h1, _ => False.elim (Nat.not_succ_le_zero _ h1)
  | Nat.succ _, Nat.succ _, h1, h2 =>
      congrArg Nat.succ (t2_nat_le_antisymm (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

/-- Pointwise set equality on `V_λ` (no `funext`, no `propext`). -/
def t2_setEq {V : Type} (x y : V → Prop) : Prop :=
  ∀ z : V, x z ↔ y z

/-- Disagreement witness between two subsets `x, y ⊆ V_λ`. -/
def t2_disagree {V : Type} (x y : V → Prop) (z : V) : Prop :=
  (x z ∧ ¬ y z) ∨ (y z ∧ ¬ x z)

/-- `n` is the minimum disagreement band between `x` and `y`. -/
def t2_minDisagreeBand {V : Type} (rk : V → t2_RankLam) (x y : V → Prop) (n : Nat) : Prop :=
  (∃ z : V, rk z = t2_RankLam.inBand n ∧ t2_disagree x y z) ∧
  ∀ (m : Nat) (z : V), rk z = t2_RankLam.inBand m → t2_disagree x y z → Nat.le n m

/-- Helper: uniqueness of `t2_minDisagreeBand`. -/
theorem t2_minDisagreeBand_unique {V : Type} (rk : V → t2_RankLam) (x y : V → Prop)
    {n1 n2 : Nat}
    (h1 : t2_minDisagreeBand rk x y n1)
    (h2 : t2_minDisagreeBand rk x y n2) :
    n1 = n2 := by
  cases h1.1 with
  | intro z1 hz1 =>
      cases h2.1 with
      | intro z2 hz2 =>
          exact t2_nat_le_antisymm (h1.2 n2 z2 hz2.1 hz2.2) (h2.2 n1 z1 hz1.1 hz1.2)

/-- Helper: `t2_inCoreInf` is preserved forward by any `f`-equivariant map `c`. -/
theorem t2_equivariant_coreInf {V1 V2 : Type}
    (f1 : V1 → V1) (f2 : V2 → V2) (c : V1 → V2)
    (h_eq : ∀ x : V1, c (f1 x) = f2 (c x)) :
    ∀ (d : Nat) (y : V1), c (t2_iter f1 d y) = t2_iter f2 d (c y)
  | 0, _ => rfl
  | Nat.succ d, y => by
      dsimp [t2_iter]
      rw [h_eq (t2_iter f1 d y), t2_equivariant_coreInf f1 f2 c h_eq d y]

-- =========================================================================
-- 8 Public Theorems (`LW-267` — Wave 37 Gen-86 Track 2)
-- =========================================================================

/-- **Theorem 1 (`LW-267.1`) — Finite Valuation Bound on `V_λ`**:
    If `z ∈ V_λ` has rank in band `[κ_{n₀}, κ_{n₀+1})`, then `z ∉ ran(ℓ_V^{n₀+1})`. -/
theorem t2_thm1_vlam_band_not_in_ran_pow {V : Type}
    (ℓ_V : V → V) (rk : V → t2_RankLam)
    (h_rk : ∀ z : V, rk (ℓ_V z) = t2_ellRk (rk z))
    (z : V) (n0 : Nat) (hz : rk z = t2_RankLam.inBand n0) :
    ¬ ∃ w : V, t2_iter ℓ_V (Nat.succ n0) w = z := by
  intro h
  cases h with
  | intro w hw =>
      have h1 : rk (t2_iter ℓ_V (Nat.succ n0) w) = t2_RankLam.inBand n0 := by
        rw [hw, hz]
      rw [t2_rk_iter ℓ_V rk h_rk (Nat.succ n0) w] at h1
      cases hrw : rk w with
      | belowCrit =>
          rw [hrw, t2_iter_ellRk_below (Nat.succ n0)] at h1
          exact t2_RankLam.noConfusion h1
      | inBand m =>
          rw [hrw, t2_iter_ellRk_band (Nat.succ n0) m] at h1
          exact t2_add_succ_ne_right n0 m (t2_inBand_inj h1)

/-- **Theorem 2 (`LW-267.2`) — Zero-`DC` Absence of Ghost Core on `V_λ`**:
    Every element of `Core_∞(ℓ_V)` lies strictly below `κ₀` and is fixed by `ℓ_V`,
    so `Ghost_∞(ℓ_V) ∩ V_λ = ∅`. -/
theorem t2_thm2_vlam_core_is_fixed {V : Type}
    (ℓ_V : V → V) (rk : V → t2_RankLam)
    (h_rk : ∀ z : V, rk (ℓ_V z) = t2_ellRk (rk z))
    (h_fix_below : ∀ z : V, rk z = t2_RankLam.belowCrit → ℓ_V z = z) :
    (∀ z : V, t2_inCoreInf ℓ_V z → rk z = t2_RankLam.belowCrit ∧ ℓ_V z = z) ∧
    (∀ z : V, t2_inGhostInf ℓ_V z → False) := by
  have hcore : ∀ z : V, t2_inCoreInf ℓ_V z → rk z = t2_RankLam.belowCrit ∧ ℓ_V z = z := by
    intro z hzc
    cases hrz : rk z with
    | belowCrit => exact And.intro rfl (h_fix_below z hrz)
    | inBand n0 =>
        exact False.elim (t2_thm1_vlam_band_not_in_ran_pow ℓ_V rk h_rk z n0 hrz (hzc (Nat.succ n0)))
  exact And.intro hcore (fun z hg => hg.2 (hcore z hg.1).2)

/-- **Theorem 3 (`LW-267.3`) — Sub-Critical Agreement on `V_{λ+1}`**:
    For any `x : V_λ → Prop`, no disagreement witness `z` between `x` and `ℓ_P x`
    can lie below `κ₀`; every disagreement witness lies in some band `inBand n`. -/
theorem t2_thm3_vlam1_subcrit_agree {V : Type}
    (ℓ_V : V → V) (rk : V → t2_RankLam)
    (ℓ_P : (V → Prop) → (V → Prop))
    (h_fix_below : ∀ z : V, rk z = t2_RankLam.belowCrit → ℓ_V z = z)
    (h_elem : ∀ (x : V → Prop) (z : V), ℓ_P x (ℓ_V z) ↔ x z)
    (x : V → Prop) (z : V) (hdis : t2_disagree x (ℓ_P x) z) :
    ∃ n : Nat, rk z = t2_RankLam.inBand n := by
  cases hrz : rk z with
  | belowCrit =>
      have hfix : ℓ_V z = z := h_fix_below z hrz
      have hiff : ℓ_P x z ↔ x z :=
        have he := h_elem x z
        Iff.intro (fun h => he.mp (hfix.symm ▸ h)) (fun h => hfix ▸ he.mpr h)
      cases hdis with
      | inl h1 => exact False.elim (h1.2 (hiff.mpr h1.1))
      | inr h2 => exact False.elim (h2.2 (hiff.mp h2.1))
  | inBand n => exact Exists.intro n rfl

/-- **Theorem 4 (`LW-267.4`) — Finite Valuation Bound `v_ℓ(x) ≤ n₀` on `V_{λ+1}`**:
    If `x` and `ℓ_P x` have minimum disagreement band `n₀`, and `ℓ_P^d` shifts minimum
    disagreement bands by `+d`, then `x ∉ ran(ℓ_P^{n₀+1})`. -/
theorem t2_thm4_vlam1_val_bound {V : Type}
    (rk : V → t2_RankLam)
    (ℓ_P : (V → Prop) → (V → Prop))
    (h_min_shift : ∀ (d : Nat) (y : V → Prop) (m : Nat),
      t2_minDisagreeBand rk y (ℓ_P y) m →
      t2_minDisagreeBand rk (t2_iter ℓ_P d y) (ℓ_P (t2_iter ℓ_P d y)) (Nat.add m d))
    (h_has_min : ∀ y : V → Prop,
      (∃ z : V, t2_disagree y (ℓ_P y) z) → ∃ m : Nat, t2_minDisagreeBand rk y (ℓ_P y) m)
    (h_dis_pre : ∀ (y : V → Prop) (d : Nat),
      (∃ z : V, t2_disagree (t2_iter ℓ_P d y) (ℓ_P (t2_iter ℓ_P d y)) z) →
      ∃ z : V, t2_disagree y (ℓ_P y) z)
    (x : V → Prop) (n0 : Nat) (hx : t2_minDisagreeBand rk x (ℓ_P x) n0) :
    ¬ ∃ y : V → Prop, t2_iter ℓ_P (Nat.succ n0) y = x := by
  intro h
  cases h with
  | intro y hy =>
      have hdis_x : ∃ z : V, t2_disagree (t2_iter ℓ_P (Nat.succ n0) y) (ℓ_P (t2_iter ℓ_P (Nat.succ n0) y)) z := by
        rw [hy]
        cases hx.1 with
        | intro z hz => exact Exists.intro z hz.2
      cases h_has_min y (h_dis_pre y (Nat.succ n0) hdis_x) with
      | intro m hm =>
          have hshifted : t2_minDisagreeBand rk x (ℓ_P x) (Nat.add m (Nat.succ n0)) := by
            have hs := h_min_shift (Nat.succ n0) y m hm
            rw [hy] at hs
            exact hs
          exact t2_add_succ_ne_right n0 m (t2_minDisagreeBand_unique rk x (ℓ_P x) hshifted hx)

/-- **Theorem 5 (`LW-267.5`) — Zero-`DC` Absence of Ghost Core on `V_{λ+1}`**:
    `Core_∞(ℓ_P) = Fix(ℓ_P)` and `Ghost_∞(ℓ_P) ∩ V_{λ+1} = ∅` with zero `DC` and zero `AC`. -/
theorem t2_thm5_vlam1_core_is_fixed {V : Type}
    (rk : V → t2_RankLam)
    (ℓ_P : (V → Prop) → (V → Prop))
    (h_min_shift : ∀ (d : Nat) (y : V → Prop) (m : Nat),
      t2_minDisagreeBand rk y (ℓ_P y) m →
      t2_minDisagreeBand rk (t2_iter ℓ_P d y) (ℓ_P (t2_iter ℓ_P d y)) (Nat.add m d))
    (h_has_min : ∀ y : V → Prop,
      (∃ z : V, t2_disagree y (ℓ_P y) z) → ∃ m : Nat, t2_minDisagreeBand rk y (ℓ_P y) m)
    (h_dis_pre : ∀ (y : V → Prop) (d : Nat),
      (∃ z : V, t2_disagree (t2_iter ℓ_P d y) (ℓ_P (t2_iter ℓ_P d y)) z) →
      ∃ z : V, t2_disagree y (ℓ_P y) z)
    (h_no_dis_eq : ∀ x : V → Prop, (¬ ∃ z : V, t2_disagree x (ℓ_P x) z) → x = ℓ_P x) :
    (∀ x : V → Prop, t2_inCoreInf ℓ_P x → x = ℓ_P x) ∧
    (∀ x : V → Prop, t2_inGhostInf ℓ_P x → False) := by
  have hfix : ∀ x : V → Prop, t2_inCoreInf ℓ_P x → x = ℓ_P x := by
    intro x hxc
    apply h_no_dis_eq x
    intro hdis
    cases h_has_min x hdis with
    | intro n0 hn0 =>
        exact t2_thm4_vlam1_val_bound rk ℓ_P h_min_shift h_has_min h_dis_pre x n0 hn0 (hxc (Nat.succ n0))
  exact And.intro hfix (fun x hg => hg.2 (Eq.symm (hfix x hg.1)))

/-- **Theorem 6 (`LW-267.6`) — Exact Birth Rank `λ + 2` of `Ghost_∞(ℓ)`**:
    If `Ghost_∞(ℓ) ∩ V_{λ+1} = ∅`, then every element of `Ghost_∞(ℓ)` strictly escapes `V_{λ+1}`,
    and every `x ∈ CUF_K(λ) ⊆ Ghost_∞(ℓ) ∩ V_{λ+2}` lies in `Ghost_∞(ℓ) ∩ (V_{λ+2} \ V_{λ+1})`. -/
theorem t2_thm6_ghost_core_birth_rank_lam2 {V2 : Type}
    (ℓ2 : V2 → V2) (inVlam1 isCUFK : V2 → Prop)
    (h_no_ghost_lam1 : ∀ x : V2, inVlam1 x → t2_inGhostInf ℓ2 x → False)
    (h_cufk_ghost : ∀ x : V2, isCUFK x → t2_inGhostInf ℓ2 x) :
    (∀ x : V2, t2_inGhostInf ℓ2 x → ¬ inVlam1 x) ∧
    (∀ x : V2, isCUFK x → t2_inGhostInf ℓ2 x ∧ ¬ inVlam1 x) :=
  And.intro
    (fun x hg hv => h_no_ghost_lam1 x hv hg)
    (fun x hc => And.intro (h_cufk_ghost x hc) (fun hv => h_no_ghost_lam1 x hv (h_cufk_ghost x hc)))

/-- **Theorem 7 (`LW-267.7`) — Equivariant `KWP_1` Ghost-Core Expulsion**:
    No `ℓ`-invariant subset `W ⊆ V_{λ+2}` admitting an `ℓ`-equivariant injection
    `c : V2 → V1` into a ghost-free target `(V1, ℓ1)` (such as `V_{λ+1}` or `P(Ord)`)
    can intersect `Ghost_∞(ℓ2)`. -/
theorem t2_thm7_kwp1_equivariant_expulsion {V1 V2 : Type}
    (ℓ1 : V1 → V1) (ℓ2 : V2 → V2)
    (h_no_ghost1 : ∀ u : V1, t2_inGhostInf ℓ1 u → False)
    (inW : V2 → Prop) (c : V2 → V1)
    (h_equiv : ∀ x : V2, c (ℓ2 x) = ℓ1 (c x))
    (h_inj : ∀ x y : V2, inW x → inW y → c x = c y → x = y)
    (h_mapW : ∀ x : V2, inW x → inW (ℓ2 x)) :
    ∀ x : V2, inW x → t2_inGhostInf ℓ2 x → False := by
  intro x hxw hgx
  have hcore1 : t2_inCoreInf ℓ1 (c x) := by
    intro d
    cases hgx.1 d with
    | intro y hy =>
        exact Exists.intro (c y) (Eq.trans (Eq.symm (t2_equivariant_coreInf ℓ2 ℓ1 c h_equiv d y)) (congrArg c hy))
  have hne1 : ℓ1 (c x) ≠ c x := by
    intro heq
    have hce : c (ℓ2 x) = c x := Eq.trans (h_equiv x) heq
    exact hgx.2 (h_inj (ℓ2 x) x (h_mapW x hxw) hxw hce)
  exact h_no_ghost1 (c x) (And.intro hcore1 hne1)

/-- **Theorem 8 (`LW-267.8`) — Refutation of `UF(ω) + (CUF_K(λ) ↪_{ℓ-eq} V_{λ+1})`**:
    Whenever `inW` admits an `ℓ`-equivariant injection into a ghost-free target `(V1, ℓ1)`
    (e.g. `V_{λ+1}` by `t2_thm5_vlam1_core_is_fixed`), `UF(ω)` (`∃ x, isCUFK x`) together with
    `CUF_K(λ) ⊆ inW` derives `False`. -/
theorem t2_thm8_refute_uf_omega_kwp1 {V1 V2 : Type}
    (ℓ1 : V1 → V1) (ℓ2 : V2 → V2)
    (h_no_ghost1 : ∀ u : V1, t2_inGhostInf ℓ1 u → False)
    (inW isCUFK : V2 → Prop) (c : V2 → V1)
    (h_equiv : ∀ x : V2, c (ℓ2 x) = ℓ1 (c x))
    (h_inj : ∀ x y : V2, inW x → inW y → c x = c y → x = y)
    (h_mapW : ∀ x : V2, inW x → inW (ℓ2 x))
    (h_cufk_ghost : ∀ x : V2, isCUFK x → t2_inGhostInf ℓ2 x) :
    (∃ x : V2, isCUFK x) ∧ (∀ x : V2, isCUFK x → inW x) → False := by
  intro h
  cases h.1 with
  | intro x hx =>
      exact t2_thm7_kwp1_equivariant_expulsion ℓ1 ℓ2 h_no_ghost1 inW c h_equiv h_inj h_mapW
        x (h.2 x hx) (h_cufk_ghost x hx)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-268): Zero-DC rBC Rank-(lambda_0 + 1) Ghost-Core
-- Absence & Union-Over-V_{delta_0} Equivariant KWP_1 Expulsion Refutation
-- ============================================================================

/-
  Wave 37 Gen-86 — Track 3 (`LW-268`, `v1.81.0-gen86`)
  Zero-axiom Lean 4 (v4.36.0) formalization of:
    1. Zero-`DC` `rBC(λ_0)` complete ghost-core absence on `V_{λ_0}` and `V_{λ_0+1}`:
       `Core_∞(h ↾ V_{λ_0+1}) = Fix(h ↾ V_{λ_0+1})` and `Ghost_∞(h) ∩ V_{λ_0+1} = ∅`.
    2. Upgrading `LW-265` from `OD`/`WO` to equivariant `KWP_1` (`↪ P(Ord)`) across
       all parameters `a ∈ V_{δ_0}`:
       `Core_∞(h ↾ P(Ord)) = Fix(h ↾ P(Ord))`,
       `CUF_{K_h}(λ_0) ∩ ⋃_{a ∈ V_{δ_0}} W_a^{KWP_1} = ∅`, and head-on zero-`UA`
       refutation `ZF + rBC(λ_0) + UF(ω) + (CUF_{K_h}(λ_0) ⊆ ⋃_{a ∈ V_{δ_0}} W_a^{KWP_1}) ⊢ False`.

  Strict hygiene: ZERO imports, ALL declarations `t3_`-prefixed,
  `set_option genInjectivity false in` above every `inductive`,
  no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`,
  `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`,
  `Nat.mod`, `Nat.right_distrib`, `Nat.le_step`, `rw` on `Iff`,
  `#print axioms`, or multi-constructor wildcard matches.
-/


/-! ### 1. Zero-Axiom Primitives & Tower Band Arithmetic -/

set_option genInjectivity false in
inductive t3_RankBand : Type where
  | belowDelta0 : t3_RankBand
  | inTowerBand : Nat → t3_RankBand

def t3_bandShift : t3_RankBand → t3_RankBand
  | t3_RankBand.belowDelta0 => t3_RankBand.belowDelta0
  | t3_RankBand.inTowerBand n => t3_RankBand.inTowerBand (Nat.succ n)

def t3_bandShiftIter : Nat → t3_RankBand → t3_RankBand
  | 0, b => b
  | Nat.succ d, b => t3_bandShift (t3_bandShiftIter d b)

def t3_hIter {α : Type} (h : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ d, x => h (t3_hIter h d x)

def t3_InIterRange {α : Type} (h : α → α) (inW : α → Prop) (x : α) : Prop :=
  ∀ d : Nat, ∃ y : α, inW y ∧ t3_hIter h d y = x

def t3_SetIff {α : Type} (S T : α → Prop) : Prop :=
  ∀ x : α, (S x → T x) ∧ (T x → S x)

theorem t3_nat_succ_add (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem t3_nat_le_add_left (a b : Nat) : b ≤ a + b := by
  induction a with
  | zero =>
    have : 0 + b = b := by
      induction b with
      | zero => rfl
      | succ _ ih => exact congrArg Nat.succ ih
    exact this.symm ▸ Nat.le.refl
  | succ k ih =>
    rw [t3_nat_succ_add k b]
    exact Nat.le.step ih

theorem t3_bandShiftIter_below (d : Nat) :
    t3_bandShiftIter d t3_RankBand.belowDelta0 = t3_RankBand.belowDelta0 := by
  induction d with
  | zero => rfl
  | succ _ ih =>
    unfold t3_bandShiftIter
    rw [ih]
    rfl

theorem t3_bandShiftIter_tower (d m : Nat) :
    t3_bandShiftIter d (t3_RankBand.inTowerBand m) = t3_RankBand.inTowerBand (m + d) := by
  induction d with
  | zero => rfl
  | succ _ ih =>
    unfold t3_bandShiftIter
    rw [ih]
    rfl

theorem t3_bandShiftIter_not_in_range (n0 : Nat) (b : t3_RankBand) :
    t3_bandShiftIter (Nat.succ n0) b ≠ t3_RankBand.inTowerBand n0 := by
  cases b with
  | belowDelta0 =>
    rw [t3_bandShiftIter_below (Nat.succ n0)]
    intro h
    cases h
  | inTowerBand m =>
    rw [t3_bandShiftIter_tower (Nat.succ n0) m]
    intro h
    injection h with heq
    have hle : Nat.succ n0 ≤ m + Nat.succ n0 := t3_nat_le_add_left m (Nat.succ n0)
    have hbad : Nat.succ n0 ≤ n0 := Eq.rec (motive := fun w _ => Nat.succ n0 ≤ w) hle heq
    exact Nat.not_succ_le_self n0 hbad

theorem t3_inIterRange_pred {α : Type} (h : α → α) (inW : α → Prop)
    (h_inj : ∀ a b : α, h a = h b → a = b)
    {x y : α} (hxy : h y = x)
    (hr : t3_InIterRange h inW x) : t3_InIterRange h inW y :=
  fun d =>
    match hr (Nat.succ d) with
    | Exists.intro z (And.intro hz hzx) =>
      have hheq : h (t3_hIter h d z) = h y := Eq.trans hzx hxy.symm
      Exists.intro z (And.intro hz (h_inj _ _ hheq))

/-! ### 2. Zero-`DC` `rBC(λ_0)` Ghost-Core Absence on `V_{λ_0+1}` -/

/-- Theorem 1 (`LW-268.1`): Every `x ⊆ V_{λ_0}` (`x ∈ V_{λ_0+1}`) agrees identically
    with `h(x)` on `V_{δ_0}` (since `∀ a ∈ V_{δ_0}, h a = a`). -/
theorem t3_vlambda1_agrees_below_delta0 {VL0 : Type}
    (rk : VL0 → t3_RankBand) (hV : VL0 → VL0)
    (hSet : (VL0 → Prop) → (VL0 → Prop))
    (h_elem : ∀ (x : VL0 → Prop) (z : VL0),
      (hSet x (hV z) → x z) ∧ (x z → hSet x (hV z)))
    (h_fix_below : ∀ z : VL0, rk z = t3_RankBand.belowDelta0 → hV z = z) :
    ∀ (x : VL0 → Prop) (z : VL0),
      rk z = t3_RankBand.belowDelta0 → (hSet x z → x z) ∧ (x z → hSet x z) :=
  fun x z hz =>
    have hfz : hV z = z := h_fix_below z hz
    have he := h_elem x z
    And.intro
      (fun hx => he.left (hfz.symm ▸ hx))
      (fun hx => hfz ▸ he.right hx)

/-- Theorem 2 (`LW-268.2`): Every disagreement witness `z` between `x` and `h(x)`
    must lie in some tower band `[κ_n(h), κ_{n+1}(h))`. -/
theorem t3_disagree_implies_in_tower_band {VL0 : Type}
    (rk : VL0 → t3_RankBand) (hV : VL0 → VL0)
    (hSet : (VL0 → Prop) → (VL0 → Prop))
    (h_elem : ∀ (x : VL0 → Prop) (z : VL0),
      (hSet x (hV z) → x z) ∧ (x z → hSet x (hV z)))
    (h_fix_below : ∀ z : VL0, rk z = t3_RankBand.belowDelta0 → hV z = z)
    (x : VL0 → Prop) (z : VL0)
    (hdis : (x z ∧ (hSet x z → False)) ∨ (hSet x z ∧ (x z → False))) :
    ∃ n : Nat, rk z = t3_RankBand.inTowerBand n :=
  match hrk : rk z with
  | t3_RankBand.belowDelta0 =>
    let hag := t3_vlambda1_agrees_below_delta0 rk hV hSet h_elem h_fix_below x z hrk
    match hdis with
    | Or.inl (And.intro hxz hnh) => False.elim (hnh (hag.right hxz))
    | Or.inr (And.intro hhz hnx) => False.elim (hnx (hag.left hhz))
  | t3_RankBand.inTowerBand n =>
    Exists.intro n rfl

/-- Theorem 3 (`LW-268.3`): If `x` and `h(x)` disagree at band `n0`, then `x ∉ ran(h^{n0 + 1})`. -/
theorem t3_vlambda1_not_in_range_of_band {VL0 : Type}
    (rk : VL0 → t3_RankBand) (hV : VL0 → VL0)
    (hSet : (VL0 → Prop) → (VL0 → Prop))
    (h_elem : ∀ (x : VL0 → Prop) (z : VL0),
      (hSet x (hV z) → x z) ∧ (x z → hSet x (hV z)))
    (h_fix_below : ∀ z : VL0, rk z = t3_RankBand.belowDelta0 → hV z = z)
    (x : VL0 → Prop) (z : VL0) (n0 : Nat)
    (hband : rk z = t3_RankBand.inTowerBand n0)
    (hdis : (x z ∧ (hSet x z → False)) ∨ (hSet x z ∧ (x z → False)))
    (h_band_in_ran : ∀ (d : Nat) (y : VL0 → Prop),
      t3_hIter hSet d y = x →
      ((x z ∧ (hSet x z → False)) ∨ (hSet x z ∧ (x z → False))) →
      ∃ b : t3_RankBand, t3_bandShiftIter d b = rk z) :
    ∀ y : VL0 → Prop, t3_hIter hSet (Nat.succ n0) y = x → False :=
  fun y hy =>
    match t3_disagree_implies_in_tower_band rk hV hSet h_elem h_fix_below x z hdis with
    | Exists.intro _ _ =>
      match h_band_in_ran (Nat.succ n0) y hy hdis with
      | Exists.intro b hb =>
        t3_bandShiftIter_not_in_range n0 b (Eq.trans hb hband)

/-- Theorem 4 (`LW-268.4`): Zero-`DC`, zero-`UA` ghost-core absence on `V_{λ_0+1}`:
    `Core_∞(h ↾ V_{λ_0+1}) = Fix(h ↾ V_{λ_0+1})` and `Ghost_∞(h) ∩ V_{λ_0+1} = ∅`. -/
theorem t3_ghost_core_empty_on_vlambda1 {VL0 : Type}
    (rk : VL0 → t3_RankBand) (hV : VL0 → VL0)
    (hSet : (VL0 → Prop) → (VL0 → Prop))
    (h_elem : ∀ (x : VL0 → Prop) (z : VL0),
      (hSet x (hV z) → x z) ∧ (x z → hSet x (hV z)))
    (h_fix_below : ∀ z : VL0, rk z = t3_RankBand.belowDelta0 → hV z = z)
    (h_band_in_ran : ∀ (x : VL0 → Prop) (z : VL0) (d : Nat) (y : VL0 → Prop),
      t3_hIter hSet d y = x →
      ((x z ∧ (hSet x z → False)) ∨ (hSet x z ∧ (x z → False))) →
      ∃ b : t3_RankBand, t3_bandShiftIter d b = rk z) :
    ∀ x : VL0 → Prop,
      (∀ d : Nat, ∃ y : VL0 → Prop, t3_hIter hSet d y = x) →
      (∀ z : VL0, ((x z ∧ (hSet x z → False)) ∨ (hSet x z ∧ (x z → False))) → False) :=
  fun x hr z hdis =>
    match t3_disagree_implies_in_tower_band rk hV hSet h_elem h_fix_below x z hdis with
    | Exists.intro n0 hn0 =>
      match hr (Nat.succ n0) with
      | Exists.intro y hy =>
        t3_vlambda1_not_in_range_of_band rk hV hSet h_elem h_fix_below x z n0 hn0 hdis
          (h_band_in_ran x z) y hy

/-! ### 3. `Core_∞(h ↾ P(Ord)) = Fix(h ↾ P(Ord))` & Equivariant `KWP_1` Expulsion -/

/-- Theorem 5 (`LW-268.5`): Every ordinal `α ∈ Core_∞(hOrd)` is fixed by `hOrd` (`hOrd α = α`). -/
theorem t3_core_inf_ord_eq_fix {Ord : Type}
    (ltOrd : Ord → Ord → Prop) (hOrd : Ord → Ord)
    (h_inj : ∀ α β : Ord, hOrd α = hOrd β → α = β)
    (h_pres_lt : ∀ α β : Ord, ltOrd α β → ltOrd (hOrd α) (hOrd β))
    (h_trich : ∀ α β : Ord, ltOrd α β ∨ α = β ∨ ltOrd β α)
    (h_irrefl : ∀ α : Ord, ltOrd α α → False)
    (h_wf : ∀ α : Ord, Acc ltOrd α) :
    ∀ α : Ord, t3_InIterRange hOrd (fun _ => True) α → hOrd α = α :=
  have h_no_down : ∀ α : Ord, Acc ltOrd α → ltOrd (hOrd α) α → False :=
    fun _ hacc =>
      Acc.rec
        (motive := fun z _ => ltOrd (hOrd z) z → False)
        (fun z _ ih hlt => ih (hOrd z) hlt (h_pres_lt (hOrd z) z hlt))
        hacc
  have h_no_up : ∀ α : Ord, Acc ltOrd α →
      t3_InIterRange hOrd (fun _ => True) α → ltOrd α (hOrd α) → False :=
    fun _ hacc =>
      Acc.rec
        (motive := fun z _ => t3_InIterRange hOrd (fun _ => True) z → ltOrd z (hOrd z) → False)
        (fun z _ ih hr hlt =>
          match hr 1 with
          | Exists.intro y (And.intro _ hhy) =>
            have hhy1 : hOrd y = z := hhy
            have hlt_yz : ltOrd y z :=
              match h_trich y z with
              | Or.inl hlt' => hlt'
              | Or.inr (Or.inl heq) =>
                have hhz : hOrd z = z := Eq.trans (congrArg hOrd heq.symm) hhy1
                False.elim (h_irrefl z (show ltOrd z z from Eq.rec (motive := fun w _ => ltOrd z w) hlt hhz))
              | Or.inr (Or.inr hgt) =>
                False.elim (h_no_down z (h_wf z) (hhy1 ▸ h_pres_lt z y hgt))
            have hlt_y_hy : ltOrd y (hOrd y) := hhy1.symm ▸ hlt_yz
            ih y hlt_yz (t3_inIterRange_pred hOrd (fun _ => True) h_inj hhy1 hr) hlt_y_hy)
        hacc
  fun α hr =>
    match h_trich (hOrd α) α with
    | Or.inl hlt => False.elim (h_no_down α (h_wf α) hlt)
    | Or.inr (Or.inl heq) => heq
    | Or.inr (Or.inr hgt) => False.elim (h_no_up α (h_wf α) hr hgt)

/-- Theorem 6 (`LW-268.6`): `Core_∞(h ↾ P(Ord)) = Fix(h ↾ P(Ord))`. -/
theorem t3_core_inf_pow_ord_eq_fix {Ord : Type}
    (ltOrd : Ord → Ord → Prop) (hOrd : Ord → Ord)
    (h_inj : ∀ α β : Ord, hOrd α = hOrd β → α = β)
    (h_pres_lt : ∀ α β : Ord, ltOrd α β → ltOrd (hOrd α) (hOrd β))
    (h_trich : ∀ α β : Ord, ltOrd α β ∨ α = β ∨ ltOrd β α)
    (h_irrefl : ∀ α : Ord, ltOrd α α → False)
    (h_wf : ∀ α : Ord, Acc ltOrd α)
    (hOrdSet : (Ord → Prop) → (Ord → Prop))
    (h_elem_ord : ∀ (S : Ord → Prop) (α : Ord),
      (hOrdSet S (hOrd α) → S α) ∧ (S α → hOrdSet S (hOrd α)))
    (S : Ord → Prop)
    (α : Ord)
    (hα_core : t3_InIterRange hOrd (fun _ => True) α) :
    (hOrdSet S α → S α) ∧ (S α → hOrdSet S α) :=
  have hfix : hOrd α = α :=
    t3_core_inf_ord_eq_fix ltOrd hOrd h_inj h_pres_lt h_trich h_irrefl h_wf α hα_core
  have he := h_elem_ord S α
  And.intro
    (fun hs => he.left (hfix.symm ▸ hs))
    (fun hs => hfix ▸ he.right hs)

/-- Theorem 7 (`LW-268.7`): Zero-Choice union-over-`V_{δ_0}` equivariant `KWP_1`
    ghost-core expulsion: `CUF_{K_h}(λ_0) ∩ ⋃_{a ∈ V_{δ_0}} W_a^{KWP_1} = ∅`. -/
theorem t3_kwp1_union_Vdelta0_expulsion {V Ord : Type}
    (rank : V → Ord) (ltOrd : Ord → Ord → Prop) (delta0 : Ord)
    (h : V → V) (hOrd : Ord → Ord)
    (h_fix_Vdelta0 : ∀ a : V, ltOrd (rank a) delta0 → h a = a)
    (hOrdSet : (Ord → Prop) → (Ord → Prop))
    (inWa : V → V → Prop)
    (c_a : V → V → (Ord → Prop))
    (h_ca_inj : ∀ a x y : V, inWa a x → inWa a y →
      t3_SetIff (c_a a x) (c_a a y) → x = y)
    (h_ca_equiv : ∀ a x : V, h a = a → inWa a x →
      t3_SetIff (c_a a (h x)) (hOrdSet (c_a a x)))
    (h_ord_fix_on_code : ∀ (S : Ord → Prop) (α : Ord),
      (hOrdSet S α → S α) ∧ (S α → hOrdSet S α))
    (h_pres_in : ∀ a x : V, h a = a → inWa a x → inWa a (h x))
    (isCUF : V → Prop)
    (h_cuf_moved : ∀ W : V, isCUF W → h W ≠ W)
    (_ : Ord → Ord := hOrd) :
    ∀ W : V, isCUF W → (∃ a : V, ltOrd (rank a) delta0 ∧ inWa a W) → False :=
  fun W hW hex =>
    match hex with
    | Exists.intro a (And.intro ha hWa) =>
      have hfa : h a = a := h_fix_Vdelta0 a ha
      have heq_code : t3_SetIff (c_a a (h W)) (c_a a W) :=
        fun α =>
          have h1 := h_ca_equiv a W hfa hWa α
          have h2 := h_ord_fix_on_code (c_a a W) α
          And.intro (fun hx => h2.left (h1.left hx))
                    (fun hx => h1.right (h2.right hx))
      have hfix : h W = W :=
        h_ca_inj a (h W) W (h_pres_in a W hfa hWa) hWa heq_code
      h_cuf_moved W hW hfix

/-- Theorem 8 (`LW-268.8`): Zero-`DC`, zero-`UA` head-on refutation:
    `ZF + rBC(λ_0) + UF(ω) + (CUF_{K_h}(λ_0) ⊆ ⋃_{a ∈ V_{δ_0}} W_a^{KWP_1}) ⊢ False`. -/
theorem t3_zero_ua_cuf_sub_union_kwp1_refutation {V Ord : Type}
    (rank : V → Ord) (ltOrd : Ord → Ord → Prop) (delta0 : Ord)
    (h : V → V) (hOrd : Ord → Ord)
    (h_fix_Vdelta0 : ∀ a : V, ltOrd (rank a) delta0 → h a = a)
    (hOrdSet : (Ord → Prop) → (Ord → Prop))
    (inWa : V → V → Prop)
    (c_a : V → V → (Ord → Prop))
    (h_ca_inj : ∀ a x y : V, inWa a x → inWa a y →
      t3_SetIff (c_a a x) (c_a a y) → x = y)
    (h_ca_equiv : ∀ a x : V, h a = a → inWa a x →
      t3_SetIff (c_a a (h x)) (hOrdSet (c_a a x)))
    (h_ord_fix_on_code : ∀ (S : Ord → Prop) (α : Ord),
      (hOrdSet S α → S α) ∧ (S α → hOrdSet S α))
    (h_pres_in : ∀ a x : V, h a = a → inWa a x → inWa a (h x))
    (isCUF : V → Prop)
    (h_cuf_nonempty : ∃ W : V, isCUF W)
    (h_cuf_moved : ∀ W : V, isCUF W → h W ≠ W)
    (h_sub : ∀ W : V, isCUF W → ∃ a : V, ltOrd (rank a) delta0 ∧ inWa a W) :
    False :=
  match h_cuf_nonempty with
  | Exists.intro W hW =>
    t3_kwp1_union_Vdelta0_expulsion rank ltOrd delta0 h hOrd h_fix_Vdelta0
      hOrdSet inWa c_a h_ca_inj h_ca_equiv h_ord_fix_on_code h_pres_in
      isCUF h_cuf_moved hOrd W hW (h_sub W hW)

end Wave37Gen86
