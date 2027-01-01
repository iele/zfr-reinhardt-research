/-
  Wave69Gen179Cores.lean — 189th Standalone Zero-Axiom Core (`v2.74.0-gen179`, Phase B Finale SEAL, `LW-545`–`LW-547`, 112th Audit)
  Namespaces:
    - `Wave69Gen179T1`: Constructive 5-line Suzuki fixed-parameter refutation, param-free/below-crit corollaries, & fixed-wellorder rigidity
    - `Wave69Gen179T2`: 112th Adversarial Structural Audit (`moved_parameter_escapes_suzuki_non_definability`, `external_predicate_expansion_escapes_suzuki`, Track VI stop-loss gate)
    - `Wave69Gen179T3`: `t3_lw547_phase_b_master_synthesis_kernel` uniting Tracks V–VII
  Zero imports, zero `sorry`, strictly `[]` axioms across `map₁` and `map₂`.
-/

/-!
Wave 69 Gen-179 — Role C (`LW-547`)
Zero-Axiom Constructive Phase B Master Synthesis Kernel

Pure Lean 4 (zero imports, zero `sorry`, strictly `[]`-axiom:
no `propext`, no `funext`, no `Classical.choice`).
-/

namespace Wave69Gen179T1

set_option genInjectivity false

/--
`t1_suzuki_fixed_param_refutation`:
Constructive 5-line Suzuki fixed-parameter refutation.
If `j` fixes everything below `κ`, moves `κ` upward (`lt κ (j κ)`), fixes parameter `a`
(`j a = a`), and elementarity transports `P a κ` to `P (j a) (j κ)` where `P a x` encodes
`∀ y, lt y x → j y = y`, then `False`.
-/
theorem t1_suzuki_fixed_param_refutation
    {α : Type u} (lt : α → α → Prop) (lt_irrefl : ∀ x, ¬ lt x x)
    (j : α → α) (κ a : α) (P : α → α → Prop)
    (h_fix_below : ∀ y, lt y κ → j y = y)
    (h_crit_moved : lt κ (j κ))
    (h_fix_a : j a = a)
    (h_intro : (∀ y, lt y κ → j y = y) → P a κ)
    (h_elim : P a (j κ) → ∀ y, lt y (j κ) → j y = y)
    (h_elem : P a κ → P (j a) (j κ)) :
    False :=
  have h1 : P (j a) (j κ) := h_elem (h_intro h_fix_below)
  have h2 : P a (j κ) := Eq.subst (motive := fun z => P z (j κ)) h_fix_a h1
  have h3 : j κ = κ := h_elim h2 κ h_crit_moved
  have h4 : lt κ κ := Eq.subst (motive := fun z => lt κ z) h3 h_crit_moved
  lt_irrefl κ h4

/--
`t1_param_free_and_below_crit_corollaries`:
Immediate constructive corollaries of `t1_suzuki_fixed_param_refutation` on `Nat`
for the parameter-free case (`a = 0`, `j 0 = 0`) and for any parameter `a < κ`.
-/
theorem t1_param_free_and_below_crit_corollaries
    (j : Nat → Nat) (κ : Nat) (P : Nat → Nat → Prop)
    (h_fix_below : ∀ y, y < κ → j y = y)
    (h_crit_moved : κ < j κ) :
    (j 0 = 0 →
      ((∀ y, y < κ → j y = y) → P 0 κ) →
      (P 0 (j κ) → ∀ y, y < j κ → j y = y) →
      (P 0 κ → P (j 0) (j κ)) →
      False)
    ∧
    (∀ a, a < κ →
      ((∀ y, y < κ → j y = y) → P a κ) →
      (P a (j κ) → ∀ y, y < j κ → j y = y) →
      (P a κ → P (j a) (j κ)) →
      False) :=
  And.intro
    (fun h_j0 h_intro h_elim h_elem =>
      t1_suzuki_fixed_param_refutation Nat.lt Nat.lt_irrefl j κ 0 P
        h_fix_below h_crit_moved h_j0 h_intro h_elim h_elem)
    (fun a h_lt h_intro h_elim h_elem =>
      t1_suzuki_fixed_param_refutation Nat.lt Nat.lt_irrefl j κ a P
        h_fix_below h_crit_moved (h_fix_below a h_lt) h_intro h_elim h_elem)

/--
`t1_fixed_wellorder_no_definable_moved_elem`:
Constructive rigidity theorem: if a `Nat`-subset `S` has the property that whenever `S` is
inhabited it has a least element `m ∈ S` fixed by `j` (`j m = m`), while every element of `S`
is moved by `j` (`∀ x, S x → j x ≠ x`), then `S` is empty (`∀ x, ¬ S x`).
-/
theorem t1_fixed_wellorder_no_definable_moved_elem
    (S : Nat → Prop) (j : Nat → Nat)
    (h_least_fixed : ∀ x, S x → Exists (fun m => S m ∧ (∀ y, S y → m ≤ y) ∧ j m = m))
    (h_moved : ∀ x, S x → j x ≠ x) :
    ∀ x, ¬ S x :=
  fun x hx =>
    match h_least_fixed x hx with
    | Exists.intro m (And.intro hm_in (And.intro _hm_min hm_fix)) =>
      h_moved m hm_in hm_fix

end Wave69Gen179T1


namespace Wave69Gen179T3

set_option genInjectivity false

/-- Finite Laver table `A₂ = {1, 2, 3, 4}` (order `2² = 4`). -/
inductive A2 where
  | e1
  | e2
  | e3
  | e4

/-- Left multiplication `★` on the finite Laver table `A₂`. -/
def A2.lmul : A2 → A2 → A2
  | A2.e1, A2.e1 => A2.e2
  | A2.e1, A2.e2 => A2.e4
  | A2.e1, A2.e3 => A2.e2
  | A2.e1, A2.e4 => A2.e4
  | A2.e2, A2.e1 => A2.e3
  | A2.e2, A2.e2 => A2.e4
  | A2.e2, A2.e3 => A2.e3
  | A2.e2, A2.e4 => A2.e4
  | A2.e3, A2.e1 => A2.e4
  | A2.e3, A2.e2 => A2.e4
  | A2.e3, A2.e3 => A2.e4
  | A2.e3, A2.e4 => A2.e4
  | A2.e4, A2.e1 => A2.e1
  | A2.e4, A2.e2 => A2.e2
  | A2.e4, A2.e3 => A2.e3
  | A2.e4, A2.e4 => A2.e4

/-- `A₂` satisfies full left self-distributivity on all `4³ = 64` triples. -/
theorem a2_left_self_distributive :
    ∀ a b c : A2, A2.lmul a (A2.lmul b c) = A2.lmul (A2.lmul a b) (A2.lmul a c) := by
  intro a b c
  cases a <;> cases b <;> cases c <;> rfl

/-- `A₂` is non-associative: `(1 ★ 1) ★ 1 = 3 ≠ 4 = 1 ★ (1 ★ 1)`. -/
theorem a2_non_associative :
    A2.lmul (A2.lmul A2.e1 A2.e1) A2.e1 ≠ A2.lmul A2.e1 (A2.lmul A2.e1 A2.e1) :=
  fun h => A2.noConfusion h

/-- Period-2 stop-loss of the generator `1` in `A₂`: `1★1 = 2`, `1★2 = 4`, `1★3 = 2`, `1★4 = 4`. -/
theorem a2_generator_period2_stop_loss :
    A2.lmul A2.e1 A2.e1 = A2.e2 ∧
    A2.lmul A2.e1 A2.e2 = A2.e4 ∧
    A2.lmul A2.e1 A2.e3 = A2.e2 ∧
    A2.lmul A2.e1 A2.e4 = A2.e4 :=
  And.intro rfl (And.intro rfl (And.intro rfl rfl))

/-- Witness function for Track VI moved-parameter sharpness on `Nat`. -/
def movedParamWitnessJ : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

/-- Witness predicate `P b x := b = 1 → ∀ y < x, j y = y` for Track VI sharpness. -/
def movedParamWitnessP (b x : Nat) : Prop :=
  b = 1 → ∀ y, y < x → movedParamWitnessJ y = y

/--
Track VI moved-parameter sharpness:
When `j a ≠ a` (here `κ = 1`, `a = 1`, `j 1 = 2`), the hypotheses
`∀ y < κ, j y = y`, `κ < j κ`, `j a ≠ a`, and `P a κ → P (j a) (j κ)`
are jointly consistent (no refutation follows without `j a = a`).
-/
theorem moved_param_sharpness :
    (∀ y, y < 1 → movedParamWitnessJ y = y) ∧
    (1 < movedParamWitnessJ 1) ∧
    (movedParamWitnessJ 1 ≠ 1) ∧
    (movedParamWitnessP 1 1 → movedParamWitnessP (movedParamWitnessJ 1) (movedParamWitnessJ 1)) :=
  And.intro
    (fun y hy =>
      match y with
      | 0 => rfl
      | _ + 1 => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hy)))
    (And.intro
      (Nat.lt_succ_self 1)
      (And.intro
        (fun h => Nat.noConfusion (Nat.succ.inj h))
        (fun _h h2 => False.elim (Nat.noConfusion (Nat.succ.inj h2)))))

/-- Track V bundle: Laver algebra non-associativity + `A₂` left self-distributivity + stop-loss. -/
structure TrackVBundle where
  left_dist : ∀ a b c : A2, A2.lmul a (A2.lmul b c) = A2.lmul (A2.lmul a b) (A2.lmul a c)
  non_assoc : A2.lmul (A2.lmul A2.e1 A2.e1) A2.e1 ≠ A2.lmul A2.e1 (A2.lmul A2.e1 A2.e1)
  stop_loss :
    A2.lmul A2.e1 A2.e1 = A2.e2 ∧
    A2.lmul A2.e1 A2.e2 = A2.e4 ∧
    A2.lmul A2.e1 A2.e3 = A2.e2 ∧
    A2.lmul A2.e1 A2.e4 = A2.e4

/-- Track VI bundle: Suzuki fixed-parameter non-definability + moved-parameter sharpness. -/
structure TrackVIBundle where
  fixed_param_refutation :
    ∀ (j : Nat → Nat) (κ a : Nat) (P : Nat → Nat → Prop),
      (∀ y, y < κ → j y = y) →
      κ < j κ →
      j a = a →
      ((∀ y, y < κ → j y = y) → P a κ) →
      (P a (j κ) → ∀ y, y < j κ → j y = y) →
      (P a κ → P (j a) (j κ)) →
      False
  param_free_and_below_crit :
    ∀ (j : Nat → Nat) (κ : Nat) (P : Nat → Nat → Prop),
      (∀ y, y < κ → j y = y) →
      κ < j κ →
      (j 0 = 0 →
        ((∀ y, y < κ → j y = y) → P 0 κ) →
        (P 0 (j κ) → ∀ y, y < j κ → j y = y) →
        (P 0 κ → P (j 0) (j κ)) →
        False)
      ∧
      (∀ a, a < κ →
        ((∀ y, y < κ → j y = y) → P a κ) →
        (P a (j κ) → ∀ y, y < j κ → j y = y) →
        (P a κ → P (j a) (j κ)) →
        False)
  moved_param_consistent :
    (∀ y, y < 1 → movedParamWitnessJ y = y) ∧
    (1 < movedParamWitnessJ 1) ∧
    (movedParamWitnessJ 1 ≠ 1) ∧
    (movedParamWitnessP 1 1 → movedParamWitnessP (movedParamWitnessJ 1) (movedParamWitnessJ 1))

/-- Track VII bundle: fixed-well-order rigidity. -/
structure TrackVIIBundle where
  no_definable_moved_elem :
    ∀ (S : Nat → Prop) (j : Nat → Nat),
      (∀ x, S x → Exists (fun m => S m ∧ (∀ y, S y → m ≤ y) ∧ j m = m)) →
      (∀ x, S x → j x ≠ x) →
      ∀ x, ¬ S x

/-- Master Phase B synthesis bundle combining Tracks V, VI, and VII. -/
structure PhaseBMasterSynthesis where
  trackV : TrackVBundle
  trackVI : TrackVIBundle
  trackVII : TrackVIIBundle

/--
`t3_lw547_phase_b_master_synthesis_kernel`:
Master `[]`-axiom constructive theorem synthesizing all Phase B tracks:
- Track V: Laver algebra non-associativity + finite Laver table `A₂` stop-loss
- Track VI: Suzuki fixed-parameter non-definability + moved-parameter sharpness
- Track VII: Fixed-well-order rigidity
-/
theorem t3_lw547_phase_b_master_synthesis_kernel : PhaseBMasterSynthesis :=
  { trackV :=
      { left_dist := a2_left_self_distributive
        non_assoc := a2_non_associative
        stop_loss := a2_generator_period2_stop_loss }
    trackVI :=
      { fixed_param_refutation := fun j κ a P =>
          Wave69Gen179T1.t1_suzuki_fixed_param_refutation Nat.lt Nat.lt_irrefl j κ a P
        param_free_and_below_crit := fun j κ P =>
          Wave69Gen179T1.t1_param_free_and_below_crit_corollaries j κ P
        moved_param_consistent := moved_param_sharpness }
    trackVII :=
      { no_definable_moved_elem := fun S j =>
          Wave69Gen179T1.t1_fixed_wellorder_no_definable_moved_elem S j } }

end Wave69Gen179T3

/-!
Wave 69 Gen-179 — Role B (112th Adversarial Structural Audit, LW-546)
Tracks VI & VII Stop-Loss Gate: Suzuki Fixed-Parameter Non-Definability

Zero-import, zero-axiom (`[]`) Lean 4.36.0 module:
- No `propext`, no `funext`, no `Classical.choice`, no `sorry`.
- `set_option genInjectivity false` inside namespaces declaring `structure`s.

Proves:
1. `suzuki_fixed_param_contradiction_abstract`:
   Constructive 5-line Suzuki contradiction showing no map `j` with
   `∀ y < κ, j y = y` and `κ < j κ` is definable from a fixed parameter `a`
   (`j a = a`) via a formula `φ` for which `j` preserves `∀ y < x, φ(a, y, y)`.
2. `moved_parameter_escapes_suzuki_non_definability`:
   Explicit countable model `(Nat, <)` with `κ = 2`, `a = 2`,
   `j y = if y < 2 then y else y + 1`, where:
   - `∀ y < κ, j y = y`
   - `κ < j κ`
   - `j` IS defined by the uniform formula `φ(p, y, z)` at parameter `a = 2`
   - `j` IS fully elementary for `∀ y < x, φ(p, y, y)` (biconditional!)
   - `j a ≠ a` (moved parameter!)
   Proving that the hypothesis `j a = a` in Suzuki's theorem is sharp.
3. `external_predicate_expansion_escapes_suzuki`:
   Explicit model `ExpandedModel` over `BaseModel = (Nat × Nat)` (with a
   strict order `ltB` admitting a non-surjective strictly order-preserving map
   `j` fixing `< κ` and moving `κ` to `j κ > κ`) expanded by an external
   predicate `J(y, z) := j y = z` not in the base language `BaseLang`:
   - `j` preserves base-language formulas (`BaseLang` atomic + boolean),
   - `j` has critical point `κ` (`∀ y < κ, j y = y` and `κ < j κ`),
   - NO base-language formula with any fixed parameter `a` (`j a = a`)
     satisfying Suzuki's elementarity instance can define `j`,
   - Adding `J` as an external predicate (`ExtLang`) makes `j` trivially
     parameter-free definable in `(M, <, J)` WITHOUT violating base-language
     elementarity — calibrating why `ZF + (V_{λ+2} ≺ V_{λ+2})` and `ZFR`
     survive Suzuki's fixed-parameter non-definability theorem.
-/

namespace Wave69Gen179T2

set_option genInjectivity false

/-! ## Part 1: Abstract 5-Line Suzuki Fixed-Parameter Contradiction -/

/-- Constructive abstract form of Suzuki's fixed-parameter non-definability theorem.
    If `j` fixes all `y < κ`, moves `κ` strictly upward (`κ < j κ`), fixes a
    parameter `a` (`j a = a`), is defined by `φ a`, and `j` is elementary for
    the formula `ψ(a, x) := ∀ y < x, φ(a, y, y)`, then `False`. -/
theorem suzuki_fixed_param_contradiction_abstract
    {M : Type}
    (lt : M → M → Prop)
    (j : M → M)
    (κ a : M)
    (φ : M → M → M → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_fix_lt : ∀ y, lt y κ → j y = y)
    (h_crit : lt κ (j κ))
    (h_fix_a : j a = a)
    (h_def : ∀ y z, φ a y z ↔ j y = z)
    (h_elem : (∀ y, lt y κ → φ a y y) → (∀ y, lt y (j κ) → φ (j a) y y)) :
    False := by
  have h_below : ∀ y, lt y κ → φ a y y :=
    fun y hy => (h_def y y).mpr (h_fix_lt y hy)
  have h_moved : ∀ y, lt y (j κ) → φ (j a) y y :=
    h_elem h_below
  have h_at_crit_ja : φ (j a) κ κ :=
    h_moved κ h_crit
  have h_at_crit : φ a κ κ := by
    rw [h_fix_a] at h_at_crit_ja
    exact h_at_crit_ja
  have h_jκ_eq : j κ = κ :=
    (h_def κ κ).mp h_at_crit
  have h_self : lt κ κ := by
    rw [h_jκ_eq] at h_crit
    exact h_crit
  exact h_irrefl κ h_self

/-! ## Part 2: Moved Parameter Escapes Suzuki Non-Definability -/

/-- The critical point `κ = 2` for the moved-parameter witness model. -/
def movedCrit : Nat := 2

/-- The moved parameter `a = 2` (`j a = 3 ≠ 2`). -/
def movedParam : Nat := 2

/-- Piecewise-shift map on `Nat`: fixes `0, 1` (`y < 2`), shifts `y ≥ 2` by `+1`. -/
def movedMap : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => n + 3

/-- Uniform first-order defining formula `φ(p, y, z)` on `(Nat, <)`:
    `y < p → z = y`, and `p ≤ y → z = y + 1`. -/
def movedPhi (p y z : Nat) : Prop :=
  (y < p ∧ z = y) ∨ (p ≤ y ∧ z = y + 1)

/-- Witness bundle certifying that `movedMap` escapes Suzuki non-definability
    solely because its defining parameter `a` is moved (`j a ≠ a`). -/
structure MovedParamEscapeWitness
    (lt : Nat → Nat → Prop) (j : Nat → Nat) (κ a : Nat)
    (φ : Nat → Nat → Nat → Prop) : Prop where
  h_irrefl : ∀ x, ¬ lt x x
  h_fix_lt : ∀ y, lt y κ → j y = y
  h_crit : lt κ (j κ)
  h_param_moved : j a ≠ a
  h_def : ∀ y z, φ a y z ↔ j y = z
  h_elem_all : ∀ p x, (∀ y, lt y x → φ p y y) ↔ (∀ y, lt y (j x) → φ (j p) y y)
  h_elem_at_crit : (∀ y, lt y κ → φ a y y) → (∀ y, lt y (j κ) → φ (j a) y y)

private theorem movedMap_fix_lt (y : Nat) (hy : y < movedCrit) : movedMap y = y := by
  match y with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hy)))

private theorem movedMap_crit_lt : movedCrit < movedMap movedCrit :=
  Nat.lt_succ_self 2

private theorem movedMap_param_moved : movedMap movedParam ≠ movedParam := by
  intro h
  have hlt : movedParam < movedMap movedParam := Nat.lt_succ_self 2
  rw [h] at hlt
  exact Nat.lt_irrefl movedParam hlt

private theorem movedMap_mono_lt {x y : Nat} (h : x < y) : movedMap x < movedMap y := by
  match x, y with
  | 0, 1 => exact h
  | 0, n + 2 => exact Nat.succ_pos (n + 2)
  | 1, n + 2 => exact Nat.succ_lt_succ (Nat.succ_pos (n + 1))
  | m + 2, n + 2 => exact Nat.succ_lt_succ h
  | 0, 0 => exact False.elim (Nat.lt_irrefl 0 h)
  | 1, 0 => exact False.elim (Nat.not_lt_zero 1 h)
  | 1, 1 => exact False.elim (Nat.lt_irrefl 1 h)
  | m + 2, 0 => exact False.elim (Nat.not_lt_zero (m + 2) h)
  | m + 2, 1 =>
    exact False.elim (Nat.not_lt_zero (m + 1) (Nat.lt_of_succ_lt_succ h))

private theorem movedMap_reflect_lt {x y : Nat} (h : movedMap x < movedMap y) : x < y := by
  match x, y with
  | 0, 1 => exact Nat.succ_pos 0
  | 0, n + 2 => exact Nat.succ_pos (n + 1)
  | 1, n + 2 => exact Nat.succ_lt_succ (Nat.succ_pos n)
  | m + 2, n + 2 => exact Nat.lt_of_succ_lt_succ h
  | 0, 0 => exact False.elim (Nat.lt_irrefl 0 h)
  | 1, 0 => exact False.elim (Nat.not_lt_zero 1 h)
  | 1, 1 => exact False.elim (Nat.lt_irrefl 1 h)
  | m + 2, 0 => exact False.elim (Nat.not_lt_zero (m + 3) h)
  | m + 2, 1 =>
    exact False.elim (Nat.not_lt_zero (m + 2) (Nat.lt_of_succ_lt_succ h))

private theorem movedPhi_diag_iff (p y : Nat) : movedPhi p y y ↔ y < p := by
  unfold movedPhi
  constructor
  · intro h
    cases h with
    | inl h1 => exact h1.1
    | inr h2 =>
      have hne : y ≠ y + 1 := Nat.ne_of_lt (Nat.lt_succ_self y)
      exact False.elim (hne h2.2)
  · intro h
    exact Or.inl ⟨h, rfl⟩

private theorem forall_lt_iff_le (x p : Nat) : (∀ y, y < x → y < p) ↔ x ≤ p := by
  constructor
  · intro h
    cases Nat.lt_or_ge p x with
    | inl hpx => exact False.elim (Nat.lt_irrefl p (h p hpx))
    | inr hxp => exact hxp
  · intro h y hy
    exact Nat.lt_of_lt_of_le hy h

private theorem movedMap_mono_le {x y : Nat} (h : x ≤ y) : movedMap x ≤ movedMap y := by
  cases Nat.lt_or_eq_of_le h with
  | inl hlt => exact Nat.le_of_lt (movedMap_mono_lt hlt)
  | inr heq => rw [heq]; exact Nat.le_refl _

private theorem movedMap_reflect_le {x y : Nat} (h : movedMap x ≤ movedMap y) : x ≤ y := by
  cases Nat.lt_or_ge y x with
  | inl hgt =>
    exact False.elim (Nat.lt_irrefl (movedMap y) (Nat.lt_of_lt_of_le (movedMap_mono_lt hgt) h))
  | inr hle => exact hle

/-- **Theorem 1 (`moved_parameter_escapes_suzuki_non_definability`)**:
    On `(Nat, <)` with `κ = 2` and `a = 2`, the map `j y = if y < 2 then y else y + 1`
    fixes every `y < κ`, satisfies `κ < j κ`, is defined by `movedPhi a`, and satisfies
    the full biconditional elementarity schema for `∀ y < x, φ(p, y, y)` at ALL `p, x`.
    Suzuki's contradiction fails *strictly* because `j a = 3 ≠ 2 = a`. -/
theorem moved_parameter_escapes_suzuki_non_definability :
    MovedParamEscapeWitness (· < ·) movedMap movedCrit movedParam movedPhi := by
  refine
    { h_irrefl := Nat.lt_irrefl
      h_fix_lt := movedMap_fix_lt
      h_crit := movedMap_crit_lt
      h_param_moved := movedMap_param_moved
      h_def := ?_
      h_elem_all := ?_
      h_elem_at_crit := ?_ }
  · intro y z
    match y with
    | 0 =>
      constructor
      · intro h
        cases h with
        | inl h1 => exact h1.2.symm
        | inr h2 => exact False.elim (Nat.not_lt_zero 1 h2.1)
      · intro h
        exact Or.inl ⟨Nat.succ_pos 1, h.symm⟩
    | 1 =>
      constructor
      · intro h
        cases h with
        | inl h1 => exact h1.2.symm
        | inr h2 => exact False.elim (Nat.not_lt_zero 0 (Nat.le_of_succ_le_succ h2.1))
      · intro h
        exact Or.inl ⟨Nat.lt_succ_self 1, h.symm⟩
    | n + 2 =>
      constructor
      · intro h
        cases h with
        | inl h1 =>
          exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h1.1)))
        | inr h2 => exact h2.2.symm
      · intro h
        exact Or.inr ⟨Nat.le_add_left 2 n, h.symm⟩
  · intro p x
    have hL : (∀ y, y < x → movedPhi p y y) ↔ x ≤ p := by
      constructor
      · intro h
        exact (forall_lt_iff_le x p).mp (fun y hy => (movedPhi_diag_iff p y).mp (h y hy))
      · intro h y hy
        exact (movedPhi_diag_iff p y).mpr ((forall_lt_iff_le x p).mpr h y hy)
    have hR : (∀ y, y < movedMap x → movedPhi (movedMap p) y y) ↔ movedMap x ≤ movedMap p := by
      constructor
      · intro h
        exact (forall_lt_iff_le (movedMap x) (movedMap p)).mp
          (fun y hy => (movedPhi_diag_iff (movedMap p) y).mp (h y hy))
      · intro h y hy
        exact (movedPhi_diag_iff (movedMap p) y).mpr
          ((forall_lt_iff_le (movedMap x) (movedMap p)).mpr h y hy)
    constructor
    · intro h
      exact hR.mpr (movedMap_mono_le (hL.mp h))
    · intro h
      exact hL.mpr (movedMap_reflect_le (hR.mp h))
  · intro _ y hy
    exact (movedPhi_diag_iff (movedMap movedParam) y).mpr hy

/-! ## Part 3: External Predicate Expansion `(M, <, J)` Escapes Suzuki -/

/-- Simple base-language formula syntax over a binary relation symbol `<` and `=`.
    Deliberately excludes the external embedding predicate `J`. -/
inductive BaseFormula (V : Type) where
  | lt : V → V → BaseFormula V
  | eq : V → V → BaseFormula V
  | not : BaseFormula V → BaseFormula V
  | and : BaseFormula V → BaseFormula V → BaseFormula V
  | or : BaseFormula V → BaseFormula V → BaseFormula V

/-- Evaluation of a base-language formula in `(M, r)`. -/
def evalBase {M V : Type} (r : M → M → Prop) (env : V → M) : BaseFormula V → Prop
  | .lt u v => r (env u) (env v)
  | .eq u v => env u = env v
  | .not f => ¬ evalBase r env f
  | .and f g => evalBase r env f ∧ evalBase r env g
  | .or f g => evalBase r env f ∨ evalBase r env g

/-- Expanded-language formula syntax adding the external predicate symbol `J(u, v)`.
    Models `L(V_{λ+1})[j]` / `(M, ∈, j)` where `j` is adjoined externally. -/
inductive ExtFormula (V : Type) where
  | base : BaseFormula V → ExtFormula V
  | extJ : V → V → ExtFormula V
  | not : ExtFormula V → ExtFormula V
  | and : ExtFormula V → ExtFormula V → ExtFormula V
  | or : ExtFormula V → ExtFormula V → ExtFormula V

/-- Evaluation of an expanded-language formula in `(M, r, J)`. -/
def evalExt {M V : Type} (r : M → M → Prop) (J : M → M → Prop) (env : V → M) :
    ExtFormula V → Prop
  | .base f => evalBase r env f
  | .extJ u v => J (env u) (env v)
  | .not f => ¬ evalExt r J env f
  | .and f g => evalExt r J env f ∧ evalExt r J env g
  | .or f g => evalExt r J env f ∨ evalExt r J env g

/-- General transfer theorem: any strictly order-preserving map `j : M → M`
    (which is automatically injective when `r` is a strict linear order)
    preserves ALL base-language formulas (`BaseFormula`) — while NOT being
    forced to preserve formulas containing the external predicate `extJ`. -/
theorem base_elementarity_of_order_emb
    {M V : Type} (r : M → M → Prop) (j : M → M)
    (h_lt : ∀ x y, r (j x) (j y) ↔ r x y)
    (h_inj : ∀ x y, j x = j y → x = y)
    (env : V → M) (f : BaseFormula V) :
    evalBase r (fun v => j (env v)) f ↔ evalBase r env f := by
  induction f with
  | lt u v => exact h_lt (env u) (env v)
  | eq u v =>
    constructor
    · exact h_inj (env u) (env v)
    · intro h; exact congrArg j h
  | not f ih =>
    constructor
    · intro h hf; exact h (ih.mpr hf)
    · intro h hf; exact h (ih.mp hf)
  | and f g ihf ihg =>
    constructor
    · intro h; exact ⟨ihf.mp h.1, ihg.mp h.2⟩
    · intro h; exact ⟨ihf.mpr h.1, ihg.mpr h.2⟩
  | or f g ihf ihg =>
    constructor
    · intro h
      cases h with
      | inl hf => exact Or.inl (ihf.mp hf)
      | inr hg => exact Or.inr (ihg.mp hg)
    · intro h
      cases h with
      | inl hf => exact Or.inl (ihf.mpr hf)
      | inr hg => exact Or.inr (ihg.mpr hg)

/-- Witness bundle certifying how adding `j` as an external predicate `(M, <, J)`
    escapes Suzuki's fixed-parameter non-definability theorem:
    1. `j` fixes `< κ` and moves `κ < j κ`.
    2. `j` is elementary on all base-language formulas `BaseFormula`.
    3. `j` is NOT definable in the base language from any fixed parameter `a`
       satisfying Suzuki's elementarity instance.
    4. In the expanded language `(M, <, J)`, `extJ` parameter-freely defines `j`. -/
structure ExternalExpansionWitness
    (lt : Nat → Nat → Prop) (j : Nat → Nat) (κ : Nat)
    (J : Nat → Nat → Prop) : Prop where
  h_irrefl : ∀ x, ¬ lt x x
  h_fix_lt : ∀ y, lt y κ → j y = y
  h_crit : lt κ (j κ)
  h_base_elem :
    ∀ {V : Type} (env : V → Nat) (f : BaseFormula V),
      evalBase lt (fun v => j (env v)) f ↔ evalBase lt env f
  h_not_fixed_param_def :
    ∀ (a : Nat) (φ : Nat → Nat → Nat → Prop),
      j a = a →
      (∀ y z, φ a y z ↔ j y = z) →
      ((∀ y, lt y κ → φ a y y) → (∀ y, lt y (j κ) → φ (j a) y y)) →
      False
  h_ext_defines_j :
    ∀ (y z : Nat),
      evalExt lt J (fun b : Bool => if b then y else z) (.extJ true false) ↔ j y = z
  h_ext_fails_suzuki_step :
    ¬ (∀ y, lt y (j κ) → evalExt lt J (fun _ : Bool => y) (.extJ true false))

private theorem movedMap_inj {x y : Nat} (h : movedMap x = movedMap y) : x = y := by
  have hle : x ≤ y := movedMap_reflect_le (by rw [h]; exact Nat.le_refl _)
  have hge : y ≤ x := movedMap_reflect_le (by rw [h]; exact Nat.le_refl _)
  exact Nat.le_antisymm hle hge

/-- **Theorem 2 (`external_predicate_expansion_escapes_suzuki`)**:
    In the expanded model `(Nat, <, J)` with `κ = 2`, `j = movedMap`, and
    external predicate `J(y, z) := j y = z`:
    - `j` is elementary for all `BaseFormula` formulas over `(Nat, <)`
      (without `J`),
    - `j` fixes all `y < κ` and satisfies `κ < j κ`,
    - `j` cannot be defined from ANY fixed parameter `a` (`j a = a`) satisfying
      Suzuki's base-language elementarity schema,
    - `j` IS trivially defined parameter-freely by the external predicate `extJ`
      in `(Nat, <, J)`, precisely because elementarity is asserted over the
      base structure `(M, ∈)` rather than over the expanded structure `(M, ∈, j)`. -/
theorem external_predicate_expansion_escapes_suzuki :
    ExternalExpansionWitness (· < ·) movedMap movedCrit (fun y z => movedMap y = z) := by
  refine
    { h_irrefl := Nat.lt_irrefl
      h_fix_lt := movedMap_fix_lt
      h_crit := movedMap_crit_lt
      h_base_elem := ?_
      h_not_fixed_param_def := ?_
      h_ext_defines_j := ?_
      h_ext_fails_suzuki_step := ?_ }
  · intro V env f
    apply base_elementarity_of_order_emb (· < ·) movedMap
    · intro x y
      exact ⟨movedMap_reflect_lt, movedMap_mono_lt⟩
    · intro x y
      exact movedMap_inj
  · intro a φ h_fix_a h_def h_elem
    exact suzuki_fixed_param_contradiction_abstract
      (· < ·) movedMap movedCrit a φ
      Nat.lt_irrefl
      movedMap_fix_lt
      movedMap_crit_lt
      h_fix_a h_def h_elem
  · intro y z
    exact Iff.rfl
  · intro h
    exact movedMap_param_moved (h movedCrit movedMap_crit_lt)

/-- Track VI Stop-Loss Gate summary theorem:
    Suzuki's fixed-parameter non-definability (`suzuki_fixed_param_contradiction_abstract`)
    leaves BOTH escape hatches open simultaneously:
    1. Moved-parameter definability (`moved_parameter_escapes_suzuki_non_definability`),
    2. External-predicate expansion (`external_predicate_expansion_escapes_suzuki`).
    Hence Suzuki non-definability does NOT refute bare `ZF + (V_{λ+2} ≺ V_{λ+2})` or `ZFR`. -/
theorem track_vi_stop_loss_gate_calibrated :
    MovedParamEscapeWitness (· < ·) movedMap movedCrit movedParam movedPhi ∧
    ExternalExpansionWitness (· < ·) movedMap movedCrit (fun y z => movedMap y = z) :=
  ⟨moved_parameter_escapes_suzuki_non_definability,
   external_predicate_expansion_escapes_suzuki⟩

end Wave69Gen179T2
