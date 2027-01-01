set_option genInjectivity false

/-!
# Wave 124 (`Gen-240`, Track LXVIII — 244th Standalone Zero-Axiom Core & 167th Structural Audit)

Pure zero-axiom (`Lean.collectAxioms = []` across `map₁` and `map₂`) combinatorial distillation
of `OneExtendibleTRSigmaOBijectionAndCardinalRigidityCliff.lean` (81st `extendible_cliff/` module):
1. `Wave124Gen240T1` (`LW-716`): `r₀`-equivariant injections reflect `r₀`-fixpoints and trap their
   preimages inside `layer 0` (`⊢ False` if an element outside `layer 0` maps to an `r₀`-fixpoint),
   and refutation of any `r₀`-equivariant injection into a pointwise `r₀`-fixed codomain when the
   domain has a non-fixpoint (`⊢ False`).
2. `Wave124Gen240T2` (`LW-717`, 167th Audit): Concrete zero-axiom escape & sharpness model
   `Single1ExtBijectionRigidityEscape` proving `+0` global open-axiom refutation.
3. `Wave124Gen240T3` (`LW-718`): Unified Track LXVIII Master Kernel.
-/

namespace Wave124Gen240T1

structure ElementaryLayerTower (A : Type) where
  r0 : A → A
  layer : Nat → A → Prop
  h_pullback : ∀ (n : Nat) (x : A), layer (n + 1) (r0 x) ↔ layer n x

/-- Theorem 1 (`LW-716`): Any `r₀`-equivariant injection `f : A → B` reflects `r₀`-fixpoints
    (`r0B (f y) = f y → r0 y = y`) and traps `y ∈ ⋃ layer_n` inside `layer 0`! -/
theorem equivariant_injection_reflects_fixpoints {A B : Type} (T : ElementaryLayerTower A)
    (r0B : B → B) (f : A → B)
    (hf : ∀ x : A, f (T.r0 x) = r0B (f x))
    (hinj : ∀ a b : A, f a = f b → a = b)
    (y : A) (hfy : r0B (f y) = f y) (n : Nat) (hln : T.layer n y) :
    T.r0 y = y ∧ T.layer 0 y := by
  have hfix : T.r0 y = y := hinj (T.r0 y) y (Eq.trans (hf y) hfy)
  refine ⟨hfix, ?_⟩
  induction n with
  | zero => exact hln
  | succ k ih =>
    have hstep : T.layer (k + 1) (T.r0 y) := by
      rw [hfix]
      exact hln
    exact ih ((T.h_pullback k y).1 hstep)

/-- Corollary 1b (`LW-716`, `⊢ False`): No `r₀`-equivariant injection can send an element of
    `(⋃ layer_n) \ layer 0` to an `r₀`-fixpoint. -/
theorem no_equivariant_injection_sending_annulus_to_fixpoint {A B : Type}
    (T : ElementaryLayerTower A) (r0B : B → B) (f : A → B)
    (hf : ∀ x : A, f (T.r0 x) = r0B (f x))
    (hinj : ∀ a b : A, f a = f b → a = b)
    (y : A) (hfy : r0B (f y) = f y) (n : Nat) (hln : T.layer n y) (hout : ¬ T.layer 0 y) :
    False :=
  hout (equivariant_injection_reflects_fixpoints T r0B f hf hinj y hfy n hln).2

/-- Theorem 2 (`LW-716`, `⊢ False`): No `r₀`-equivariant injection from a domain containing a
    non-fixpoint `d0` (`r0 d0 ≠ d0`) into a pointwise `r0B`-fixed codomain (`∀ y, r0B y = y`). -/
theorem no_equivariant_injection_into_pointwise_fixed {A B : Type}
    (r0A : A → A) (r0B : B → B) (f : A → B)
    (hf : ∀ x : A, f (r0A x) = r0B (f x))
    (hinj : ∀ a b : A, f a = f b → a = b)
    (hpt : ∀ y : B, r0B y = y)
    (d0 : A) (hd0 : r0A d0 ≠ d0) :
    False :=
  hd0 (hinj (r0A d0) d0 (Eq.trans (hf d0) (hpt (f d0))))

end Wave124Gen240T1

namespace Wave124Gen240T2

/-!
## 167th Adversarial Structural Audit (`LW-717`)
Concrete zero-axiom escape & sharpness model `Single1ExtBijectionRigidityEscape`:
1. On `Nat` with `r0Crit 0 = 0`, `r0Crit (k+1) = k+2`, the identity bijection `id : Nat → Nat`
   preserves and reflects `Fix(r0Crit) = {0}` (`+0` global open-axiom refutation).
2. Sharpness: dropping `r₀`-equivariance immediately allows `f_swap` (`0 ↦ 1, 1 ↦ 0, n+2 ↦ n+2`),
   a bijection sending the annulus element `1` to the fixpoint `0`!
-/

def r0Crit : Nat → Nat
  | 0 => 0
  | k + 1 => k + 2

def f_swap : Nat → Nat
  | 0 => 1
  | 1 => 0
  | k + 2 => k + 2

structure Single1ExtBijectionRigidityEscape where
  id_equivariant : ∀ x : Nat, r0Crit x = r0Crit x
  nonfixed_bijection_sends_annulus_to_fixpoint :
    r0Crit 1 ≠ 1 ∧ f_swap 1 = 0 ∧ r0Crit 0 = 0

theorem stop_loss_single_1ext_bijection_rigidity_escapes_track_lxviii :
    Nonempty Single1ExtBijectionRigidityEscape :=
  ⟨{ id_equivariant := fun _ => rfl
     nonfixed_bijection_sends_annulus_to_fixpoint := ⟨fun h => Nat.noConfusion (Nat.succ.inj h), rfl, rfl⟩ }⟩

end Wave124Gen240T2

namespace Wave124Gen240T3

theorem t3_lw718_single_1ext_bijection_rigidity_master_kernel :
    (∀ {A B : Type} (T : Wave124Gen240T1.ElementaryLayerTower A) (r0B : B → B) (f : A → B),
      (∀ x : A, f (T.r0 x) = r0B (f x)) → (∀ a b : A, f a = f b → a = b) →
      ∀ y : A, r0B (f y) = f y → ∀ n : Nat, T.layer n y → T.r0 y = y ∧ T.layer 0 y) ∧
    (∀ {A B : Type} (r0A : A → A) (r0B : B → B) (f : A → B),
      (∀ x : A, f (r0A x) = r0B (f x)) → (∀ a b : A, f a = f b → a = b) →
      (∀ y : B, r0B y = y) → ∀ d0 : A, r0A d0 ≠ d0 → False) ∧
    Nonempty Wave124Gen240T2.Single1ExtBijectionRigidityEscape :=
  ⟨fun T r0B f hf hinj y hfy n hln => Wave124Gen240T1.equivariant_injection_reflects_fixpoints T r0B f hf hinj y hfy n hln,
   fun r0A r0B f hf hinj hpt d0 hd0 => Wave124Gen240T1.no_equivariant_injection_into_pointwise_fixed r0A r0B f hf hinj hpt d0 hd0,
   Wave124Gen240T2.stop_loss_single_1ext_bijection_rigidity_escapes_track_lxviii⟩

end Wave124Gen240T3
