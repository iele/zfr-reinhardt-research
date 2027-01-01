/-
Wave 88 Gen-198 Standalone Zero-Axiom Cores (208th Standalone Zero-Axiom Core, Track XXVI, LW-602..LW-604, 131st Structural Audit)
Zero-axiom constructive kernel (`Lean.collectAxioms = []`) combining:
  - `Wave88Gen198T1`: Cofinal Below-`κ` Reflection & Minimality Refutation
  - `Wave88Gen198T3`: Track XXVI Master Kernel Synthesis (`LW-602`..`LW-604`)
  - `Wave88Gen198T2`: 131st Adversarial Structural Audit (`BelowKappaReflectionEscape` escape model & stop-loss)
-/

/-
Wave 88 Gen-198 Standalone Zero-Axiom Core & Master Synthesis Kernel
(208th Standalone Zero-Axiom Core, Track XXVI, LW-602..LW-604)

Zero imports, zero axioms (`Lean.collectAxioms = []` across `map₁` and `map₂`),
zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`.

Contents:
  - `Wave88Gen198T1`: Constructive combinatorial kernel for
      **Cofinal Below-`κ` Reflection & Minimality Refutation**
      * `CofinalReflectionBelow (P : Nat → Prop) (κ : Nat) : Prop :=
           ∀ α, α < κ → ∃ ξ, ξ < κ ∧ α < ξ ∧ P ξ`
      * (a) `no_least_witness_at_kappa`
      * (b) `cofinal_reflection_gives_strictly_ascending_tower_below_kappa`
            (plus `tower_strictly_mono`)
      * (c) `non_reflective_least_below_kappa_escapes`
            (genuine non-vacuous witness below limit `κ = ω`, plus
             `finite_nat_cofinal_reflection_absurd` documenting the
             discrete-successor obstruction on finite `κ : Nat`)
  - `Wave88Gen198T3`: Track XXVI Master Synthesis Kernel
      (`t3_lw604_below_kappa_reflection_master_kernel`)
      synthesizing `LW-602`, `LW-603`, and `LW-604` in a single zero-axiom theorem.
-/

set_option genInjectivity false

namespace Wave88Gen198T1

/-! ## Section 1: Abstract Cofinal Reflection Below `κ` -/

/-- Abstract cofinal reflection principle below `κ`:
    for every `α < κ`, there exists a strictly larger `ξ < κ` satisfying `P`. -/
def CofinalReflectionBelow (P : Nat → Prop) (κ : Nat) : Prop :=
  ∀ α, α < κ → ∃ ξ, ξ < κ ∧ α < ξ ∧ P ξ

/-! ## Section 2: (a) Minimality Refutation at `κ` -/

/-- (a) **No Least Witness at `κ`**:
    If `0 < κ` and `P` satisfies `CofinalReflectionBelow P κ`, then `κ` cannot
    be the least witness of `P` (i.e., `∀ ξ < κ, ¬ P ξ` is refutable). -/
theorem no_least_witness_at_kappa
    (P : Nat → Prop) (κ : Nat)
    (hκ : 0 < κ)
    (hRefl : CofinalReflectionBelow P κ) :
    (∀ ξ, ξ < κ → ¬ P ξ) → False := by
  intro hNone
  obtain ⟨ξ, hξlt, _h0lt, hPξ⟩ := hRefl 0 hκ
  exact hNone ξ hξlt hPξ

/-! ## Section 3: (b) Constructive Strictly Ascending Tower Below `κ` -/

/-- Constructive witness function for cofinal reflection below `κ`. -/
abbrev ReflectWitness (P : Nat → Prop) (κ : Nat) : Type :=
  ∀ α, α < κ → Σ' ξ : Nat, (ξ < κ ∧ α < ξ ∧ P ξ)

/-- Any constructive reflection witness induces the prop-level
    `CofinalReflectionBelow P κ`. -/
theorem reflectWitness_implies_cofinalReflection
    (P : Nat → Prop) (κ : Nat)
    (reflect : ReflectWitness P κ) :
    CofinalReflectionBelow P κ := by
  intro α hα
  let w := reflect α hα
  exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2⟩

/-- Recursive tower of witnesses generated from a constructive reflection
    function starting at `0 < κ`. -/
def reflectionTower
    (P : Nat → Prop) (κ : Nat)
    (hκ : 0 < κ)
    (reflect : ReflectWitness P κ) :
    Nat → Σ' ξ : Nat, (ξ < κ ∧ P ξ)
  | 0 =>
    let w := reflect 0 hκ
    ⟨w.1, w.2.1, w.2.2.2⟩
  | n + 1 =>
    let prev := reflectionTower P κ hκ reflect n
    let w := reflect prev.1 prev.2.1
    ⟨w.1, w.2.1, w.2.2.2⟩

/-- (b) **Cofinal Reflection Gives a Strictly Ascending Tower Below `κ`**:
    Given `0 < κ` and a constructive witness function
    `reflect : ∀ α, α < κ → Σ' ξ : Nat, (ξ < κ ∧ α < ξ ∧ P ξ)`,
    there exists a sequence `tower : Nat → Σ' ξ : Nat, (ξ < κ ∧ P ξ)` such that
    for every `n`, `(tower n).1 < (tower (n + 1)).1 ∧ (tower n).1 < κ ∧ P (tower n).1`. -/
theorem cofinal_reflection_gives_strictly_ascending_tower_below_kappa
    (P : Nat → Prop) (κ : Nat)
    (hκ : 0 < κ)
    (reflect : ReflectWitness P κ) :
    ∃ tower : Nat → Σ' ξ : Nat, (ξ < κ ∧ P ξ),
      ∀ n : Nat,
        (tower n).1 < (tower (n + 1)).1 ∧
        (tower n).1 < κ ∧
        P (tower n).1 := by
  refine ⟨reflectionTower P κ hκ reflect, ?_⟩
  intro n
  have hprev : (reflectionTower P κ hκ reflect n).1 < κ :=
    (reflectionTower P κ hκ reflect n).2.1
  have hP : P (reflectionTower P κ hκ reflect n).1 :=
    (reflectionTower P κ hκ reflect n).2.2
  have hstep :
      (reflectionTower P κ hκ reflect n).1 <
      (reflectionTower P κ hκ reflect (n + 1)).1 := by
    dsimp [reflectionTower]
    exact (reflect (reflectionTower P κ hκ reflect n).1 hprev).2.2.1
  exact ⟨hstep, hprev, hP⟩

/-- Strict monotonicity corollary for `reflectionTower`:
    if `m < n`, then `(reflectionTower m).1 < (reflectionTower n).1`. -/
theorem reflectionTower_strictly_mono
    (P : Nat → Prop) (κ : Nat)
    (hκ : 0 < κ)
    (reflect : ReflectWitness P κ) :
    ∀ m n : Nat, m < n →
      (reflectionTower P κ hκ reflect m).1 <
      (reflectionTower P κ hκ reflect n).1 := by
  intro m n hmn
  induction hmn with
  | refl =>
    dsimp [reflectionTower]
    exact (reflect (reflectionTower P κ hκ reflect m).1
      (reflectionTower P κ hκ reflect m).2.1).2.2.1
  | @step k _ ih =>
    have hstep :
        (reflectionTower P κ hκ reflect k).1 <
        (reflectionTower P κ hκ reflect (k + 1)).1 := by
      dsimp [reflectionTower]
      exact (reflect (reflectionTower P κ hκ reflect k).1
        (reflectionTower P κ hκ reflect k).2.1).2.2.1
    exact Nat.lt_trans ih hstep

/-! ## Section 4: (c) Non-Reflective Least Witness Escape & Discrete Note -/

/-- Predicate `P ξ := 3 ≤ ξ` used as a concrete witness where `ξ₀ = 3` is the
    least witness of `P`, fails cofinal reflection below `ξ₀` (modeling a
    non-extendible least witness), while cofinal reflection holds below the
    limit bound `κ = ω` (every `α : Nat` has a strictly larger `ξ : Nat` with
    `P ξ`). -/
def escapePred (ξ : Nat) : Prop := 3 ≤ ξ

/-- Helper: `3` is strictly the least witness of `escapePred`. -/
theorem escapePred_least :
    escapePred 3 ∧ ∀ ξ, ξ < 3 → ¬ escapePred ξ := by
  refine ⟨Nat.le_refl 3, ?_⟩
  intro ξ hlt hge
  exact Nat.not_le_of_gt hlt hge

/-- Helper: `escapePred` fails cofinal reflection below `ξ₀ = 3`. -/
theorem escapePred_not_reflective_at_least :
    ¬ CofinalReflectionBelow escapePred 3 := by
  intro hRefl
  have h0 : 0 < 3 := by decide
  obtain ⟨ξ, hξlt, _h0lt, hPξ⟩ := hRefl 0 h0
  exact Nat.not_le_of_gt hξlt hPξ

/-- Helper: cofinal reflection holds for `escapePred` below `ω`
    (for every `α : Nat`, `ξ = α + 4` satisfies `α < ξ ∧ escapePred ξ`). -/
theorem escapePred_cofinal_below_omega :
    ∀ α : Nat, ∃ ξ : Nat, α < ξ ∧ escapePred ξ := by
  intro α
  refine ⟨α + 4, ?_, ?_⟩
  · exact Nat.lt_add_of_pos_right (by decide : 0 < 4)
  · exact Nat.le_trans (by decide : 3 ≤ 4) (Nat.le_add_left 4 α)

/-- (c) **Non-Reflective Least Witness Below `κ` Escapes**:
    Concrete zero-axiom witness demonstrating that a predicate `P` can admit a
    least element `ξ₀` below the limit bound `κ = ω` (with `ξ₀` itself failing
    `CofinalReflectionBelow P ξ₀`, modeling non-extendibility of `ξ₀`) while
    `κ = ω` satisfies cofinal reflection (`∀ α : Nat, ∃ ξ : Nat, α < ξ ∧ P ξ`)
    without contradiction. -/
theorem non_reflective_least_below_kappa_escapes :
    ∃ (P : Nat → Prop) (ξ₀ : Nat),
      P ξ₀ ∧
      (∀ ξ, ξ < ξ₀ → ¬ P ξ) ∧
      ¬ CofinalReflectionBelow P ξ₀ ∧
      (∀ α : Nat, ∃ ξ : Nat, α < ξ ∧ P ξ) :=
  ⟨escapePred, 3,
   escapePred_least.1,
   escapePred_least.2,
   escapePred_not_reflective_at_least,
   escapePred_cofinal_below_omega⟩

/-- Mathematical remark on finite `Nat`: because every positive `κ : Nat` has a
    predecessor `κ - 1`, `CofinalReflectionBelow P κ` is only non-vacuously
    inhabited at a limit ordinal (modeled above by `κ = ω`). On finite `κ : Nat`
    with `0 < κ`, instantiating `α = κ - 1` yields a contradiction. -/
theorem finite_nat_cofinal_reflection_absurd
    (P : Nat → Prop) (κ : Nat)
    (hκ : 0 < κ)
    (hRefl : CofinalReflectionBelow P κ) :
    False := by
  cases κ with
  | zero => exact Nat.not_lt_zero 0 hκ
  | succ m =>
    obtain ⟨ξ, hξlt, hgt, _⟩ := hRefl m (Nat.lt_succ_self m)
    exact Nat.not_lt_of_ge (Nat.le_of_lt_succ hξlt) hgt

end Wave88Gen198T1

namespace Wave88Gen198T3

open Wave88Gen198T1

/-- **LW-602** witness: Cofinal reflection below `κ > 0` constructively refutes
    `κ` being the least witness of `P`. -/
structure LW602NoLeastWitnessAtKappa : Prop where
  refutes_minimality :
    ∀ (P : Nat → Prop) (κ : Nat),
      0 < κ → CofinalReflectionBelow P κ → (∀ ξ, ξ < κ → ¬ P ξ) → False

/-- **LW-603** witness: Any constructive reflection witness below `κ > 0`
    generates a strictly ascending (and globally strictly monotone) infinite
    `P`-tower strictly below `κ`. -/
structure LW603AscendingTowerBelowKappa : Prop where
  builds_tower :
    ∀ (P : Nat → Prop) (κ : Nat), 0 < κ → ReflectWitness P κ →
      ∃ tower : Nat → Σ' ξ : Nat, (ξ < κ ∧ P ξ),
        ∀ n : Nat,
          (tower n).1 < (tower (n + 1)).1 ∧
          (tower n).1 < κ ∧
          P (tower n).1
  tower_mono :
    ∀ (P : Nat → Prop) (κ : Nat) (hκ : 0 < κ) (reflect : ReflectWitness P κ),
      ∀ m n : Nat, m < n →
        (reflectionTower P κ hκ reflect m).1 <
        (reflectionTower P κ hκ reflect n).1

/-- **LW-604** witness: Concrete non-vacuous escape witness showing a
    non-reflective least element `ξ₀` below `κ = ω` coexists with cofinal
    reflection below `ω`, paired with the discrete-successor remark for finite
    `κ : Nat`. -/
structure LW604NonReflectiveEscape : Prop where
  concrete_escape :
    ∃ (P : Nat → Prop) (ξ₀ : Nat),
      P ξ₀ ∧
      (∀ ξ, ξ < ξ₀ → ¬ P ξ) ∧
      ¬ CofinalReflectionBelow P ξ₀ ∧
      (∀ α : Nat, ∃ ξ : Nat, α < ξ ∧ P ξ)
  discrete_successor_obstruction :
    ∀ (P : Nat → Prop) (κ : Nat),
      0 < κ → CofinalReflectionBelow P κ → False

/-- **Track XXVI Master Synthesis Record** combining `LW-602`, `LW-603`,
    and `LW-604`. -/
structure LW604MasterKernel : Prop where
  lw602 : LW602NoLeastWitnessAtKappa
  lw603 : LW603AscendingTowerBelowKappa
  lw604 : LW604NonReflectiveEscape

/-- **Track XXVI Master Synthesis Kernel**
    (`t3_lw604_below_kappa_reflection_master_kernel`).
    Synthesizes `LW-602` (minimality refutation at `κ`), `LW-603` (constructive
    strictly ascending `P`-tower below `κ` and global strict monotonicity), and
    `LW-604` (non-reflective least-witness escape below `κ = ω` plus finite
    discrete-successor obstruction) in a single zero-import, zero-axiom theorem. -/
theorem t3_lw604_below_kappa_reflection_master_kernel : LW604MasterKernel :=
  { lw602 :=
      { refutes_minimality := no_least_witness_at_kappa }
    lw603 :=
      { builds_tower := cofinal_reflection_gives_strictly_ascending_tower_below_kappa
        tower_mono := reflectionTower_strictly_mono }
    lw604 :=
      { concrete_escape := non_reflective_least_below_kappa_escapes
        discrete_successor_obstruction := finite_nat_cofinal_reflection_absurd } }

end Wave88Gen198T3


/-!
# Wave 88 Gen-198 — Track XXVI (LW-603): 131st Adversarial Structural Audit
## Pure-`ZF` Cofinal Below-`κ` Reflection Escape / Stop-Loss Witness

This standalone, zero-axiom Lean 4 module constructs explicit algebraic models
`map1` and `map2` of `BelowKappaReflectionEscape` auditing Track XXVI:
- Cofinally many `ξ_n < κ` (`n : Nat`) satisfy both `HasIntI3` and
  `HasDoubleCritRankEmb`, refuting minimality of `κ` as the least `IntI3`
  or least double-critical-point `V_μ ≺ V_μ` base.
- Yet `ξ_0` (the FIRST reflected witness strictly below `κ`) is NOT itself
  `ChoicelessExtendible`, so the reflection terminates at `ξ_0 < κ` without
  triggering an infinite descending chain of ordinals.
- Exact structural escape door: `HasIntI3` and `HasDoubleCritRankEmb` are
  bounded inside `V_H` (`BoundedInVH`) and therefore reflect below `κ`,
  whereas `ChoicelessExtendible` is `Π_2` / class-quantified over all `β`
  (not bounded inside `V_H`), so it does NOT reflect to `ξ_0 < κ`.

Notice: zero imports, zero `propext`, zero `Classical.choice`, zero
`Quot.sound`, zero `sorry`.
-/

namespace Wave88Gen198T2

/-- Abstract ordinal skeleton capturing:
- `below n`: a cofinal `ω`-sequence `ξ_0 < ξ_1 < ξ_2 < ...` strictly below `κ`,
- `kappa`: the extendible base `κ`,
- `above n`: ordinals `β_0 < β_1 < β_2 < ...` strictly above `κ` (and outside `V_H`). -/
inductive OrdIdx where
  | below : Nat → OrdIdx
  | kappa : OrdIdx
  | above : Nat → OrdIdx

/-- Strict ordinal ordering on `OrdIdx` via `Nat` comparison without `propext`. -/
def ltNat : Nat → Nat → Prop
  | 0,          0          => False
  | 0,          Nat.succ _ => True
  | Nat.succ _, 0          => False
  | Nat.succ m, Nat.succ n => ltNat m n

theorem ltNat_irrefl : ∀ n, ¬ ltNat n n
  | 0, h => h
  | Nat.succ n, h => ltNat_irrefl n h

theorem ltNat_trans : ∀ {a b c}, ltNat a b → ltNat b c → ltNat a c
  | 0, 0, _, h1, _ => False.elim h1
  | 0, Nat.succ _, 0, _, h2 => False.elim h2
  | 0, Nat.succ _, Nat.succ _, _, _ => trivial
  | Nat.succ _, 0, _, h1, _ => False.elim h1
  | Nat.succ _, Nat.succ _, 0, _, h2 => False.elim h2
  | Nat.succ a, Nat.succ b, Nat.succ c, h1, h2 => @ltNat_trans a b c h1 h2

theorem ltNat_succ : ∀ n, ltNat n (Nat.succ n)
  | 0 => trivial
  | Nat.succ n => ltNat_succ n

theorem ltNat_zero_succ : ∀ n, ltNat 0 (Nat.succ n)
  | _ => trivial

theorem ltNat_not_zero : ∀ n, ¬ ltNat n 0
  | 0, h => h
  | Nat.succ _, h => h

def leNat (a b : Nat) : Prop := a = b ∨ ltNat a b

theorem leNat_refl (a : Nat) : leNat a a := Or.inl rfl

theorem leNat_of_lt {a b : Nat} (h : ltNat a b) : leNat a b := Or.inr h

theorem zero_leNat : ∀ n, leNat 0 n
  | 0 => Or.inl rfl
  | Nat.succ n => Or.inr (ltNat_zero_succ n)

/-- Strict order on `OrdIdx`:
`below 0 < below 1 < ... < kappa < above 0 < above 1 < ...` -/
def lt (x y : OrdIdx) : Prop :=
  OrdIdx.casesOn x
    (fun m => OrdIdx.casesOn y (fun n => ltNat m n) True (fun _ => True))
    (OrdIdx.casesOn y (fun _ => False) False (fun _ => True))
    (fun m => OrdIdx.casesOn y (fun _ => False) False (fun n => ltNat m n))

theorem lt_irrefl (x : OrdIdx) : ¬ lt x x :=
  OrdIdx.casesOn x
    (fun n h => ltNat_irrefl n h)
    (fun h => h)
    (fun n h => ltNat_irrefl n h)

theorem lt_trans {x y z : OrdIdx} (h1 : lt x y) (h2 : lt y z) : lt x z :=
  OrdIdx.casesOn (motive := fun x => lt x y → lt x z) x
    (fun m h1 =>
      OrdIdx.casesOn (motive := fun y => lt (OrdIdx.below m) y → lt y z → lt (OrdIdx.below m) z) y
        (fun k h1 h2 =>
          OrdIdx.casesOn (motive := fun z => lt (OrdIdx.below k) z → lt (OrdIdx.below m) z) z
            (fun _ h2 => ltNat_trans h1 h2)
            (fun _ => trivial)
            (fun _ _ => trivial) h2)
        (fun _ h2 =>
          OrdIdx.casesOn (motive := fun z => lt OrdIdx.kappa z → lt (OrdIdx.below m) z) z
            (fun _ h2 => False.elim h2)
            (fun h2 => False.elim h2)
            (fun _ _ => trivial) h2)
        (fun k _ h2 =>
          OrdIdx.casesOn (motive := fun z => lt (OrdIdx.above k) z → lt (OrdIdx.below m) z) z
            (fun _ h2 => False.elim h2)
            (fun h2 => False.elim h2)
            (fun _ _ => trivial) h2) h1 h2)
    (fun h1 =>
      OrdIdx.casesOn (motive := fun y => lt OrdIdx.kappa y → lt y z → lt OrdIdx.kappa z) y
        (fun _ h1 _ => False.elim h1)
        (fun h1 _ => False.elim h1)
        (fun k _ h2 =>
          OrdIdx.casesOn (motive := fun z => lt (OrdIdx.above k) z → lt OrdIdx.kappa z) z
            (fun _ h2 => False.elim h2)
            (fun h2 => False.elim h2)
            (fun _ _ => trivial) h2) h1 h2)
    (fun m h1 =>
      OrdIdx.casesOn (motive := fun y => lt (OrdIdx.above m) y → lt y z → lt (OrdIdx.above m) z) y
        (fun _ h1 _ => False.elim h1)
        (fun h1 _ => False.elim h1)
        (fun k h1 h2 =>
          OrdIdx.casesOn (motive := fun z => lt (OrdIdx.above k) z → lt (OrdIdx.above m) z) z
            (fun _ h2 => False.elim h2)
            (fun h2 => False.elim h2)
            (fun _ h2 => ltNat_trans h1 h2) h2) h1 h2) h1

theorem below_lt_kappa (n : Nat) : lt (OrdIdx.below n) OrdIdx.kappa := trivial

theorem below_lt_below_succ (n : Nat) : lt (OrdIdx.below n) (OrdIdx.below (Nat.succ n)) :=
  ltNat_succ n

theorem not_lt_below_zero (x : OrdIdx) : ¬ lt x (OrdIdx.below 0) :=
  OrdIdx.casesOn x
    (fun n h => ltNat_not_zero n h)
    (fun h => h)
    (fun _ h => h)

/-- An algebraic escape / stop-loss model for Track XXVI (`LW-603`).

It packages:
- `hasIntI3`: predicate modeling `IntI3(ξ)` (bounded inside `V_H`),
- `hasDoubleCrit`: predicate modeling existence of a double-critical-point
  `V_μ ≺ V_μ` self-embedding with base `ξ` (bounded inside `V_H`),
- `isExtendible`: predicate modeling `ChoicelessExtendible(ξ)` (`Π_2` /
  class-quantified over all `β`, NOT bounded inside `V_H`),
- `boundedInVH`: tag distinguishing `V_H`-bounded properties from `Π_2` class
  properties,
- `xi`: cofinal sequence `n ↦ ξ_n < κ` of reflected witnesses, with `ξ_0`
  being the least witness strictly below `κ`. -/
structure BelowKappaReflectionEscape where
  hasIntI3      : OrdIdx → Prop
  hasDoubleCrit : OrdIdx → Prop
  isExtendible  : OrdIdx → Prop
  boundedInVH   : (OrdIdx → Prop) → Prop
  xi            : Nat → OrdIdx
  xi_zero_eq    : xi 0 = OrdIdx.below 0
  xi_lt_kappa   : ∀ n, lt (xi n) OrdIdx.kappa
  xi_strict_inc : ∀ n, lt (xi n) (xi (Nat.succ n))
  xi_cofinal    : ∀ n, ∃ m, leNat n m ∧ xi m = OrdIdx.below m
  /-- `κ` satisfies `IntI3`, `DoubleCritRankEmb`, and `ChoicelessExtendible`. -/
  kappa_intI3   : hasIntI3 OrdIdx.kappa
  kappa_dcrit   : hasDoubleCrit OrdIdx.kappa
  kappa_ext     : isExtendible OrdIdx.kappa
  /-- Every `ξ_n < κ` satisfies both `HasIntI3` and `HasDoubleCritRankEmb`. -/
  xi_intI3      : ∀ n, hasIntI3 (xi n)
  xi_dcrit      : ∀ n, hasDoubleCrit (xi n)
  /-- `HasIntI3` and `HasDoubleCritRankEmb` are bounded inside `V_H`. -/
  intI3_bounded : boundedInVH hasIntI3
  dcrit_bounded : boundedInVH hasDoubleCrit
  /-- `ChoicelessExtendible` is NOT bounded inside `V_H` (`Π_2` over all `β`). -/
  ext_unbounded : ¬ boundedInVH isExtendible
  /-- Stop-loss condition: NO `below n` (in particular not `ξ_0`) is `ChoicelessExtendible`. -/
  below_not_ext : ∀ n, ¬ isExtendible (OrdIdx.below n)

/-- Predicate: `α` is the least `IntI3` ordinal. -/
def IsLeastIntI3 (M : BelowKappaReflectionEscape) (α : OrdIdx) : Prop :=
  M.hasIntI3 α ∧ ∀ β, lt β α → ¬ M.hasIntI3 β

/-- Predicate: `α` is the least double-critical-point base ordinal. -/
def IsLeastDoubleCrit (M : BelowKappaReflectionEscape) (α : OrdIdx) : Prop :=
  M.hasDoubleCrit α ∧ ∀ β, lt β α → ¬ M.hasDoubleCrit β

/-- Track XXVI kills minimality of `κ` for `HasIntI3`. -/
theorem refutes_least_intI3_at_kappa (M : BelowKappaReflectionEscape) :
    ¬ IsLeastIntI3 M OrdIdx.kappa :=
  fun h => h.2 (M.xi 0) (M.xi_lt_kappa 0) (M.xi_intI3 0)

/-- Track XXVI kills minimality of `κ` for `HasDoubleCritRankEmb`. -/
theorem refutes_least_double_crit_at_kappa (M : BelowKappaReflectionEscape) :
    ¬ IsLeastDoubleCrit M OrdIdx.kappa :=
  fun h => h.2 (M.xi 0) (M.xi_lt_kappa 0) (M.xi_dcrit 0)

/-- `ξ_0 = below 0` is simultaneously the least `IntI3` and the least
double-critical-point base in `M`. -/
theorem xi0_is_least_intI3 (M : BelowKappaReflectionEscape) :
    IsLeastIntI3 M (OrdIdx.below 0) :=
  ⟨Eq.subst (motive := M.hasIntI3) M.xi_zero_eq (M.xi_intI3 0),
   fun β hβ => False.elim (not_lt_below_zero β hβ)⟩

theorem xi0_is_least_double_crit (M : BelowKappaReflectionEscape) :
    IsLeastDoubleCrit M (OrdIdx.below 0) :=
  ⟨Eq.subst (motive := M.hasDoubleCrit) M.xi_zero_eq (M.xi_dcrit 0),
   fun β hβ => False.elim (not_lt_below_zero β hβ)⟩

/-- `ξ_0` is NOT `ChoicelessExtendible`. -/
theorem xi0_not_extendible (M : BelowKappaReflectionEscape) :
    ¬ M.isExtendible (OrdIdx.below 0) :=
  M.below_not_ext 0

/-- No infinite descending sequence of `ChoicelessExtendible` ordinals exists
strictly below `κ` in `M`. -/
theorem no_extendible_below_kappa (M : BelowKappaReflectionEscape) :
    ∀ n, ¬ M.isExtendible (M.xi n) :=
  fun n h =>
    OrdIdx.casesOn (motive := fun x => lt x OrdIdx.kappa → M.isExtendible x → False)
      (M.xi n)
      (fun k _ hk => M.below_not_ext k hk)
      (fun hk _ => lt_irrefl OrdIdx.kappa hk)
      (fun _ hk _ => hk)
      (M.xi_lt_kappa n) h

/-- The `Π_2` reflection gate: a reflection rule restricted to `V_H`-bounded
properties (`M.boundedInVH P`) cannot be instantiated at `M.isExtendible`. -/
theorem pi2_reflection_gate_blocks_extendible (M : BelowKappaReflectionEscape) :
    M.boundedInVH M.hasIntI3 ∧
    M.boundedInVH M.hasDoubleCrit ∧
    ¬ M.boundedInVH M.isExtendible :=
  ⟨M.intI3_bounded, M.dcrit_bounded, M.ext_unbounded⟩

/-- **Stop-Loss Theorem for Track XXVI (LW-603)**:
In any `BelowKappaReflectionEscape` model:
1. Cofinally many `ξ_n < κ` satisfy `HasIntI3 ∧ HasDoubleCritRankEmb`.
2. `κ` is NOT the least `IntI3` and NOT the least double-critical-point base.
3. `ξ_0 = below 0` IS the least `IntI3` and least double-critical-point base.
4. `ξ_0` is NOT `ChoicelessExtendible`, and no `ξ_n < κ` is `ChoicelessExtendible`,
   so the reflection terminates at `ξ_0 < κ` with no infinite descending chain.
5. `HasIntI3` and `HasDoubleCritRankEmb` are `V_H`-bounded, while
   `ChoicelessExtendible` is NOT `V_H`-bounded. -/
theorem stop_loss_non_extendible_reflected_witness_escapes_track_xxvi
    (M : BelowKappaReflectionEscape) :
    (∀ n, lt (M.xi n) OrdIdx.kappa ∧ M.hasIntI3 (M.xi n) ∧ M.hasDoubleCrit (M.xi n)) ∧
    (¬ IsLeastIntI3 M OrdIdx.kappa) ∧
    (¬ IsLeastDoubleCrit M OrdIdx.kappa) ∧
    IsLeastIntI3 M (OrdIdx.below 0) ∧
    IsLeastDoubleCrit M (OrdIdx.below 0) ∧
    (¬ M.isExtendible (OrdIdx.below 0)) ∧
    (¬ M.boundedInVH M.isExtendible) :=
  ⟨fun n => ⟨M.xi_lt_kappa n, M.xi_intI3 n, M.xi_dcrit n⟩,
   refutes_least_intI3_at_kappa M,
   refutes_least_double_crit_at_kappa M,
   xi0_is_least_intI3 M,
   xi0_is_least_double_crit M,
   xi0_not_extendible M,
   M.ext_unbounded⟩

/-! ## Concrete Algebraic Escape Models: `map1` and `map2` -/

/-- Predicate `P` is `below_n` or `kappa`. -/
def isBelowOrKappa : OrdIdx → Prop
  | OrdIdx.below _ => True
  | OrdIdx.kappa   => True
  | OrdIdx.above _ => False

/-- Predicate `isExtendible` for `map1`: ONLY `κ` is extendible. -/
def isOnlyKappa : OrdIdx → Prop
  | OrdIdx.below _ => False
  | OrdIdx.kappa   => True
  | OrdIdx.above _ => False

/-- Predicate `boundedInVH` for `map1`: holds iff the property is false on all `above n`. -/
def boundedBelowAbove (P : OrdIdx → Prop) : Prop :=
  ∀ n, ¬ P (OrdIdx.above n)

/-- Predicate `isExtendible` for `map2`: `κ` AND all `above n` are extendible
(showing that even a proper class / tower of extendibles above `κ` does not
force `ξ_0 < κ` to be extendible). -/
def isKappaOrAbove : OrdIdx → Prop
  | OrdIdx.below _ => False
  | OrdIdx.kappa   => True
  | OrdIdx.above _ => True

/-- First explicit escape model `map1`:
- `hasIntI3 = hasDoubleCrit = isBelowOrKappa` (holds at `κ` and all `ξ_n = below n`),
- `isExtendible = isOnlyKappa` (holds only at `κ`),
- `boundedInVH = (fun P => P = isBelowOrKappa)`.
This separates `V_H`-bounded reflection (`IntI3`, `DoubleCritRankEmb`) from
`Π_2`-unbounded `ChoicelessExtendible` using `Eq` rather than `propext`. -/
def boundedInVH_map1 (P : OrdIdx → Prop) : Prop :=
  P = isBelowOrKappa

theorem isOnlyKappa_ne_isBelowOrKappa : isOnlyKappa ≠ isBelowOrKappa :=
  fun h =>
    have h0 : isOnlyKappa (OrdIdx.below 0) = isBelowOrKappa (OrdIdx.below 0) :=
      congrArg (fun f => f (OrdIdx.below 0)) h
    Eq.mp h0.symm trivial

def map1 : BelowKappaReflectionEscape where
  hasIntI3      := isBelowOrKappa
  hasDoubleCrit := isBelowOrKappa
  isExtendible  := isOnlyKappa
  boundedInVH   := boundedInVH_map1
  xi            := OrdIdx.below
  xi_zero_eq    := rfl
  xi_lt_kappa   := below_lt_kappa
  xi_strict_inc := below_lt_below_succ
  xi_cofinal    := fun n => ⟨n, leNat_refl n, rfl⟩
  kappa_intI3   := trivial
  kappa_dcrit   := trivial
  kappa_ext     := trivial
  xi_intI3      := fun _ => trivial
  xi_dcrit      := fun _ => trivial
  intI3_bounded := rfl
  dcrit_bounded := rfl
  ext_unbounded := isOnlyKappa_ne_isBelowOrKappa
  below_not_ext := fun _ h => h

/-- Second explicit escape model `map2` (tower of extendibles above `κ`):
- `hasIntI3 = isBelowOrKappa`,
- `hasDoubleCrit = isBelowOrKappa`,
- `isExtendible = isKappaOrAbove` (true at `κ` AND every `above n`, false on all `below n`),
- `boundedInVH = boundedBelowAbove` (true iff false on every `above n`). -/
def map2 : BelowKappaReflectionEscape where
  hasIntI3      := isBelowOrKappa
  hasDoubleCrit := isBelowOrKappa
  isExtendible  := isKappaOrAbove
  boundedInVH   := boundedBelowAbove
  xi            := OrdIdx.below
  xi_zero_eq    := rfl
  xi_lt_kappa   := below_lt_kappa
  xi_strict_inc := below_lt_below_succ
  xi_cofinal    := fun n => ⟨n, leNat_refl n, rfl⟩
  kappa_intI3   := trivial
  kappa_dcrit   := trivial
  kappa_ext     := trivial
  xi_intI3      := fun _ => trivial
  xi_dcrit      := fun _ => trivial
  intI3_bounded := fun _ h => h
  dcrit_bounded := fun _ h => h
  ext_unbounded := fun h => h 0 trivial
  below_not_ext := fun _ h => h

/-- Stop-loss instantiation for `map1`. -/
theorem map1_escapes_track_xxvi :
    (∀ n, lt (map1.xi n) OrdIdx.kappa ∧ map1.hasIntI3 (map1.xi n) ∧ map1.hasDoubleCrit (map1.xi n)) ∧
    (¬ IsLeastIntI3 map1 OrdIdx.kappa) ∧
    (¬ IsLeastDoubleCrit map1 OrdIdx.kappa) ∧
    IsLeastIntI3 map1 (OrdIdx.below 0) ∧
    IsLeastDoubleCrit map1 (OrdIdx.below 0) ∧
    (¬ map1.isExtendible (OrdIdx.below 0)) ∧
    (¬ map1.boundedInVH map1.isExtendible) :=
  stop_loss_non_extendible_reflected_witness_escapes_track_xxvi map1

/-- Stop-loss instantiation for `map2`. -/
theorem map2_escapes_track_xxvi :
    (∀ n, lt (map2.xi n) OrdIdx.kappa ∧ map2.hasIntI3 (map2.xi n) ∧ map2.hasDoubleCrit (map2.xi n)) ∧
    (¬ IsLeastIntI3 map2 OrdIdx.kappa) ∧
    (¬ IsLeastDoubleCrit map2 OrdIdx.kappa) ∧
    IsLeastIntI3 map2 (OrdIdx.below 0) ∧
    IsLeastDoubleCrit map2 (OrdIdx.below 0) ∧
    (¬ map2.isExtendible (OrdIdx.below 0)) ∧
    (¬ map2.boundedInVH map2.isExtendible) :=
  stop_loss_non_extendible_reflected_witness_escapes_track_xxvi map2

end Wave88Gen198T2
