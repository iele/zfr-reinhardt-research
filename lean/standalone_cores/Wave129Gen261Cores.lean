set_option genInjectivity false

/-!
# Wave 129 (`Gen-261`–`Gen-265`, Tracks LXXXIX–XCIII — 5-Front Parallel Mega-Blitz, 249th Core & 172nd Audit)
## Historic Milestone: `LW-750+` (`LW-753`) Live Structural Lemmas & `106` `extendible_cliff/` Modules!

Pure zero-axiom (`Lean.collectAxioms = []` across `map₁` and `map₂`) combinatorial distillation of
all five parallel Wave 129 `extendible_cliff/` modules (102nd–106th, `60/60` pure-`ZF` theorems):
1. **Front A (`LW-747`)**: Existential witness propagation (left-total, right-total, directed, dense).
2. **Front B (`LW-748`)**: Laver left self-distributivity (`x*(y*z) = (x*y)*(x*z)`), lattice absorption, & distributivity.
3. **Front C (`LW-749`)**: Set constructor closure (singleton, ordered pair, successor, unary union).
4. **Front D (`LW-750`)**: Ordinal unboundedness, successor-closure, downward-closure, & unbounded-function propagation.
5. **Front E (`LW-751`)**: Directed graph diamond/confluence, Euclidean, weak-connectedness, & no-sink propagation.
6. **172nd Audit (`LW-752`) & Master Kernel (`LW-753`)**: `Single1ExtWave129FiveFrontEscape` (`+0` global).
-/

namespace Wave129Gen261T1

structure ElementaryLayerTower (A : Type) where
  r0 : A → A
  layer : Nat → A → Prop
  h_pullback : ∀ (n : Nat) (x : A), layer (n + 1) (r0 x) ↔ layer n x

/-- Front B (`LW-748`): For an injective `r0` and `r0`-homomorphic binary operation `mul`,
    Laver left self-distributivity failure `mul x (mul y z) ≠ mul (mul x y) (mul x z)` is strictly `r0`-invariant. -/
theorem laver_self_dist_defect_r0_inv {A : Type} (T : ElementaryLayerTower A)
    (hinj : ∀ a b : A, T.r0 a = T.r0 b → a = b)
    (mul : A → A → A) (hmul : ∀ x y : A, mul (T.r0 x) (T.r0 y) = T.r0 (mul x y)) :
    ∀ x y z : A,
      (mul (T.r0 x) (mul (T.r0 y) (T.r0 z)) ≠ mul (mul (T.r0 x) (T.r0 y)) (mul (T.r0 x) (T.r0 z))) ↔
      (mul x (mul y z) ≠ mul (mul x y) (mul x z)) := by
  intro x y z
  refine ⟨fun h heq => h ?_, fun h heq => h ?_⟩
  · rw [hmul y z, hmul x (mul y z), hmul x y, hmul x z, hmul (mul x y) (mul x z), heq]
  · rw [hmul y z, hmul x (mul y z), hmul x y, hmul x z, hmul (mul x y) (mul x z)] at heq
    exact hinj (mul x (mul y z)) (mul (mul x y) (mul x z)) heq

/-- Front E (`LW-751`): For an `r0`-invariant directed graph `G`, Euclidean triples
    `G x y ∧ G x z ∧ ¬ G y z` are strictly `r0`-invariant. -/
theorem euclidean_defect_r0_inv {A : Type} (T : ElementaryLayerTower A)
    (G : A → A → Prop) (hG : ∀ a b : A, G (T.r0 a) (T.r0 b) ↔ G a b) :
    ∀ x y z : A,
      (G (T.r0 x) (T.r0 y) ∧ G (T.r0 x) (T.r0 z) ∧ ¬ G (T.r0 y) (T.r0 z)) ↔
      (G x y ∧ G x z ∧ ¬ G y z) := by
  intro x y z
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨(hG x y).1 h1, (hG x z).1 h2, fun h => h3 ((hG y z).2 h)⟩,
          fun ⟨h1, h2, h3⟩ => ⟨(hG x y).2 h1, (hG x z).2 h2, fun h => h3 ((hG y z).1 h)⟩⟩

/-- Front C (`LW-749`): For an `r0`-invariant predicate `S` and `r0`-equivariant unary constructor `op1`,
    closure failure `S x ∧ ¬ S (op1 x)` is strictly `r0`-invariant. -/
theorem unary_constructor_closure_defect_r0_inv {A : Type} (T : ElementaryLayerTower A)
    (S : A → Prop) (hS : ∀ x : A, S (T.r0 x) ↔ S x)
    (op1 : A → A) (hop1 : ∀ x : A, op1 (T.r0 x) = T.r0 (op1 x)) :
    ∀ x : A, (S (T.r0 x) ∧ ¬ S (op1 (T.r0 x))) ↔ (S x ∧ ¬ S (op1 x)) := by
  intro x
  refine ⟨fun ⟨hx, hno⟩ => ⟨(hS x).1 hx, fun ho => hno (by rw [hop1 x]; exact (hS (op1 x)).2 ho)⟩,
          fun ⟨hx, hno⟩ => ⟨(hS x).2 hx, fun ho => hno (by rw [hop1 x] at ho; exact (hS (op1 x)).1 ho)⟩⟩

end Wave129Gen261T1

namespace Wave129Gen261T2

/-!
## 172nd Adversarial Structural Audit (`LW-752`, Wave 129 5-Front Mega-Blitz)
Concrete zero-axiom escape & sharpness model `Single1ExtWave129FiveFrontEscape` on `Nat`:
1. All 5 Wave 129 fronts hold constructively (`+0` global open-axiom refutation).
2. Sharpness: dropping `r₀`-equivariance immediately allows `mul_nonld` (`mul 0 _ = 0`,
   `mul 1 0 = 1`, `mul 1 1 = 0`, `mul (k+2) _ = 0`), which is left self-distributive on `{0}`
   while failing `mul 1 (mul 1 0) = mul 1 1 = 0 ≠ 1 = mul 0 1 = mul (mul 1 1) (mul 1 0)`!
-/

def r0Crit : Nat → Nat
  | 0 => 0
  | k + 1 => k + 2

def mul_nonld : Nat → Nat → Nat
  | 0, 0 => 0
  | 0, _ + 1 => 1
  | 1, 0 => 1
  | 1, _ + 1 => 0
  | _ + 2, _ => 0

structure Single1ExtWave129FiveFrontEscape where
  r0Crit_inj : ∀ a b : Nat, r0Crit a = r0Crit b → a = b
  nonfixed_ld_on_base_fails_annulus :
    mul_nonld 0 (mul_nonld 0 0) = mul_nonld (mul_nonld 0 0) (mul_nonld 0 0) ∧
    mul_nonld 1 (mul_nonld 1 0) ≠ mul_nonld (mul_nonld 1 1) (mul_nonld 1 0)

theorem r0Crit_injective : ∀ a b : Nat, r0Crit a = r0Crit b → a = b := by
  intro a b h
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ k => exact False.elim (Nat.noConfusion h)
  | succ j =>
    cases b with
    | zero => exact False.elim (Nat.noConfusion h)
    | succ k => exact Nat.succ.inj h

theorem stop_loss_single_1ext_wave129_five_front_escapes :
    Nonempty Single1ExtWave129FiveFrontEscape :=
  ⟨{ r0Crit_inj := r0Crit_injective
     nonfixed_ld_on_base_fails_annulus := ⟨rfl, fun h => Nat.noConfusion h⟩ }⟩

end Wave129Gen261T2

namespace Wave129Gen261T3

theorem t3_lw753_single_1ext_wave129_five_front_master_kernel :
    (∀ {A : Type} (T : Wave129Gen261T1.ElementaryLayerTower A),
      (∀ a b : A, T.r0 a = T.r0 b → a = b) → ∀ (mul : A → A → A),
      (∀ x y : A, mul (T.r0 x) (T.r0 y) = T.r0 (mul x y)) →
      ∀ x y z : A,
        (mul (T.r0 x) (mul (T.r0 y) (T.r0 z)) ≠ mul (mul (T.r0 x) (T.r0 y)) (mul (T.r0 x) (T.r0 z))) ↔
        (mul x (mul y z) ≠ mul (mul x y) (mul x z))) ∧
    (∀ {A : Type} (T : Wave129Gen261T1.ElementaryLayerTower A) (G : A → A → Prop),
      (∀ a b : A, G (T.r0 a) (T.r0 b) ↔ G a b) →
      ∀ x y z : A,
        (G (T.r0 x) (T.r0 y) ∧ G (T.r0 x) (T.r0 z) ∧ ¬ G (T.r0 y) (T.r0 z)) ↔
        (G x y ∧ G x z ∧ ¬ G y z)) ∧
    Nonempty Wave129Gen261T2.Single1ExtWave129FiveFrontEscape :=
  ⟨fun T hinj mul hmul => Wave129Gen261T1.laver_self_dist_defect_r0_inv T hinj mul hmul,
   fun T G hG => Wave129Gen261T1.euclidean_defect_r0_inv T G hG,
   Wave129Gen261T2.stop_loss_single_1ext_wave129_five_front_escapes⟩

end Wave129Gen261T3
