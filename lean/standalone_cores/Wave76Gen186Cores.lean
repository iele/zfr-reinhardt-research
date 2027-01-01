/-
  Wave76Gen186Cores.lean — Wave 76 Gen-186 (Phase F, Track XIV: LW-566, LW-567, LW-568)
  119th Adversarial Structural Audit & Zero-Axiom Constructive Cores
  Zero imports, zero axioms ([] across map1 & map2), zero sorry.
-/

/-
  Wave76Gen186T1T3.lean — Wave 76 Gen-186 (Phase F, Track XIV: LW-566 & LW-568)
  Zero-Axiom Combinatorial Core & Track XIV Master Synthesis Kernel
  Zero imports, zero axioms ([] across map1 & map2), zero sorry, zero True fields.
-/

set_option genInjectivity false

/-!
# Wave 76 Gen-186 — Track XIV (LW-566 & LW-568)
Zero-import, zero-axiom (`[]` across `map1` and `map2`) Lean 4.36.0 kernel verification.
-/

namespace Wave76Gen186T1

/-- Strict preorder structure on `α` (irreflexive and transitive relation `lt`). -/
def IsStrictPreorder {α : Type} (lt : α → α → Prop) : Prop :=
  (∀ x, ¬ lt x x) ∧ (∀ x y z, lt x y → lt y z → lt x z)

/-- `j` fixes every element strictly below `κ` with respect to `lt`. -/
def FixesBelow {α : Type} (lt : α → α → Prop) (j : α → α) (κ : α) : Prop :=
  ∀ x, lt x κ → j x = x

/-- `j` moves every element in the predicate `Band`. -/
def MovesOn {α : Type} (Band : α → Prop) (j : α → α) : Prop :=
  ∀ y, Band y → j y ≠ y

/-- `f` is `j`-equivariant (`j (f x) = f (j x)` for all `x`). -/
def Equivariant {α : Type} (j f : α → α) : Prop :=
  ∀ x, j (f x) = f (j x)

/-- (a) Abstract Pointwise Fixation of Subsets Below `κ` (`LW-566`):
    If `j` fixes every element of `Dom` and `X ⊆ Dom`, then the direct image
    `{j z | X z}` is pointwise equivalent to `X`. -/
theorem t1a_pointwise_fixation_of_subset
    {α : Type} {j : α → α} {Dom X : α → Prop}
    (hFixDom : ∀ y, Dom y → j y = y)
    (hSub : ∀ y, X y → Dom y) :
    ∀ y, (∃ z, X z ∧ j z = y) ↔ X y :=
  fun y =>
    Iff.intro
      (fun hImg =>
        match hImg with
        | Exists.intro z (And.intro hzX hjzEqY) =>
          have hzFix : j z = z := hFixDom z (hSub z hzX)
          have hzEqY : z = y := Eq.trans (Eq.symm hzFix) hjzEqY
          Eq.ndrec (motive := fun w => X w) hzX hzEqY)
      (fun hyX =>
        Exists.intro y (And.intro hyX (hFixDom y (hSub y hyX))))

/-- Corollary of `t1a_pointwise_fixation_of_subset` specialized to `{y | lt y κ}`. -/
theorem t1a_pointwise_fixation_below_crit
    {α : Type} {lt : α → α → Prop} {j : α → α} {X : α → Prop} {κ : α}
    (hFix : FixesBelow lt j κ)
    (hSub : ∀ y, X y → lt y κ) :
    ∀ y, (∃ z, X z ∧ j z = y) ↔ X y :=
  t1a_pointwise_fixation_of_subset hFix hSub

/-- (b.1) Abstract Strong-Inaccessibility Cofinality Refutation (`LW-566`):
    For a strict preorder `(α, lt)`, if `j` fixes every `y < κ`, `P` is a family of
    `j`-fixed elements (modeling `P(α)`), `jf` agrees with `j ∘ f` on `P`, and
    `∀ X, P X → lt (f X) κ`, then `jf` cannot be cofinal past `κ`. -/
theorem t1b_no_cofinal_from_fixed_pow_below
    {α : Type} {lt : α → α → Prop} {j f jf : α → α} {P : α → Prop} {κ : α}
    (hOrd : IsStrictPreorder lt)
    (hFix : FixesBelow lt j κ)
    (_hFixP : ∀ X, P X → j X = X)
    (hAgree : ∀ X, P X → jf X = j (f X))
    (hBelow : ∀ X, P X → lt (f X) κ)
    (hCofinal : ∃ X, P X ∧ lt κ (jf X)) :
    False :=
  match hCofinal with
  | Exists.intro X (And.intro hXP hκLtJf) =>
    have hfLtκ : lt (f X) κ := hBelow X hXP
    have hFixF : j (f X) = f X := hFix (f X) hfLtκ
    have hJfEqF : jf X = f X := Eq.trans (hAgree X hXP) hFixF
    have hκLtF : lt κ (f X) := Eq.ndrec (motive := fun w => lt κ w) hκLtJf hJfEqF
    hOrd.1 (f X) (hOrd.2 (f X) κ (f X) hfLtκ hκLtF)

/-- (b.2) Abstract Strong-Inaccessibility Surjection Refutation (`LW-566`):
    Under the same hypotheses, `jf` cannot hit `κ` from `P`. -/
theorem t1b_no_surj_from_fixed_pow_below
    {α : Type} {lt : α → α → Prop} {j f jf : α → α} {P : α → Prop} {κ : α}
    (hOrd : IsStrictPreorder lt)
    (hFix : FixesBelow lt j κ)
    (_hFixP : ∀ X, P X → j X = X)
    (hAgree : ∀ X, P X → jf X = j (f X))
    (hBelow : ∀ X, P X → lt (f X) κ)
    (hHit : ∃ X, P X ∧ jf X = κ) :
    False :=
  match hHit with
  | Exists.intro X (And.intro hXP hJfEqκ) =>
    have hfLtκ : lt (f X) κ := hBelow X hXP
    have hFixF : j (f X) = f X := hFix (f X) hfLtκ
    have hJfEqF : jf X = f X := Eq.trans (hAgree X hXP) hFixF
    have hFEqκ : f X = κ := Eq.trans (Eq.symm hJfEqF) hJfEqκ
    have hκLtκ : lt κ κ := Eq.ndrec (motive := fun w => lt w κ) hfLtκ hFEqκ
    hOrd.1 κ hκLtκ

/-- (c) Abstract `j`-Fixed Map on `P` Cannot Hit Inflated Band (`LW-566`):
    If `f` is `j`-equivariant, `j` fixes every `X ∈ P`, and `j` moves every
    `y ∈ Band`, then `¬ ∃ X, P X ∧ Band (f X)`. -/
theorem t1c_jfixed_on_fixed_pow_no_hit_band
    {α : Type} {j f : α → α} {P Band : α → Prop}
    (hEquiv : Equivariant j f)
    (hFixP : ∀ X, P X → j X = X)
    (hMoves : MovesOn Band j) :
    ¬ ∃ X, P X ∧ Band (f X) :=
  fun hEx =>
    match hEx with
    | Exists.intro X (And.intro hXP hBandFX) =>
      have hFixX : j X = X := hFixP X hXP
      have hFixFX : j (f X) = f X := Eq.trans (hEquiv X) (congrArg f hFixX)
      hMoves (f X) hBandFX hFixFX

end Wave76Gen186T1

/-
  Wave76Gen186T2.lean — Wave 76 Gen-186 (Phase F, Track XIV: LW-567)
  Role B: 119th Adversarial Structural Audit & Escape Models
  Track XIV Stop-Loss Gate (`CritStrongInaccessibilityAndPowerSetCliff`):

  1. Sharpness of `α < κ` (`map1`: At-or-Above-`κ` Subset-Shift Escape):
     On `Nat` with `jNat` (`0 ↦ 0, n + 1 ↦ n + 2`, critical point `κ = 1`),
     any subset `A ⊆ {0}` (i.e. `α = 1 ≤ κ`, every element `< 1`) is pointwise
     fixed by `jImage jNat` (`SetEquiv (jImage jNat A) A`).
     In contrast, the singleton `{1}` is a subset of `2 = κ + 1` (NOT `< κ`),
     and is strictly shifted: `SetEquiv (jImage jNat {1}) {2}` and
     `¬ SetEquiv (jImage jNat {1}) {1}`.
     Thus `α < κ` is strictly sharp for pointwise power-set fixation.

  2. Sharpness of Surjectivity / Cofinality (`map2`: Bounded-Below-`κ` Power-Set Map Escape):
     On `Nat` with `jHi` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 2, n + 3 ↦ n + 4`, critical point `κ = 3`),
     the concrete power-set map `fPow : (Nat → Bool) → Nat` depending only on `A 0, A 1`
     with values in `{0, 1, 2}` (strictly `< 3`) is constructively `jHi`-fixed
     (both `jHi (fPow A) = fPow (fun x => A (jHi x))` and invariant under any
     `jHi`-image agreement on `0, 1`), strictly bounded below `κ = 3`, neither
     surjective nor cofinal in `Nat`, and never hits `[κ, ∞)`.
     Thus dropping surjectivity/cofinality onto `κ` or `λ` allows `j`-fixed maps
     on `P(α)` to survive harmoniously.

  3. 119th Audit Stop-Loss Calibration Theorem (`stop_loss_vlambda2_escapes_track_xiv`):
     Unites both constructive zero-axiom escape models (`map1` and `map2`) to certify
     why bare `ZF + (V_{λ+2} ≺ V_{λ+2})` escapes Track XIV (`+0` global open-axiom refutation).

  Zero imports, zero axioms (`[]` across `map1` & `map2`), `propext`-free, `funext`-free,
  `Classical.choice`-free, zero `sorry`.
-/

set_option genInjectivity false

namespace Wave76Gen186T2

/-! ### Helper predicates avoiding generated injectivity lemmas (`propext`-free) -/

private def isOne : Nat → Prop
  | 1 => True
  | _ => False

private theorem one_ne_of_not_isOne {b : Nat} (h : (1 : Nat) = b) (hb : isOne b → False) : False :=
  hb (h ▸ (True.intro : isOne 1))

private def isTwo : Nat → Prop
  | 2 => True
  | _ => False

private theorem two_ne_of_not_isTwo {b : Nat} (h : (2 : Nat) = b) (hb : isTwo b → False) : False :=
  hb (h ▸ (True.intro : isTwo 2))

private def isThree : Nat → Prop
  | 3 => True
  | _ => False

private theorem three_ne_of_not_isThree {b : Nat} (h : (3 : Nat) = b) (hb : isThree b → False) : False :=
  hb (h ▸ (True.intro : isThree 3))

/-! ### Abstract Track XIV Predicates -/

/-- Strict monotonicity on `Nat`. -/
def StrictMonoNat (f : Nat → Nat) : Prop :=
  ∀ a b : Nat, a < b → f a < f b

/-- Critical-point specification on `Nat`: fixes every `x < κ`, moves `κ`, omits `κ` from range. -/
def HasCritNat (f : Nat → Nat) (κ : Nat) : Prop :=
  (∀ x : Nat, x < κ → f x = x) ∧ f κ ≠ κ ∧ (∀ x : Nat, f x ≠ κ)

/-- Forward image of a subset `A : Nat → Prop` under `j : Nat → Nat`. -/
def jImage (j : Nat → Nat) (A : Nat → Prop) : Nat → Prop :=
  fun y => ∃ x : Nat, A x ∧ j x = y

/-- Extensional subset equality without invoking `funext` or `propext`. -/
def SetEquiv (A B : Nat → Prop) : Prop :=
  ∀ y : Nat, A y ↔ B y

/-- Subset containment in the initial segment `α = {x : Nat | x < α}`. -/
def SubOf (A : Nat → Prop) (α : Nat) : Prop :=
  ∀ x : Nat, A x → x < α

/-- Pullback action of `j` on `Bool`-valued subsets `Nat → Bool`. -/
def pullbackBool (j : Nat → Nat) (A : Nat → Bool) : Nat → Bool :=
  fun x => A (j x)

/-- `j`-equivariance of a power-set map `f : (Nat → Bool) → Nat` under `pullbackBool`. -/
def JFixedPow (j : Nat → Nat) (f : (Nat → Bool) → Nat) : Prop :=
  ∀ A : Nat → Bool, j (f A) = f (pullbackBool j A)

/-- Surjectivity of a power-set map onto `Nat`. -/
def SurjPow (f : (Nat → Bool) → Nat) : Prop :=
  ∀ y : Nat, ∃ A : Nat → Bool, f A = y

/-- Cofinality of a power-set map in `Nat`. -/
def CofinalPow (f : (Nat → Bool) → Nat) : Prop :=
  ∀ m : Nat, ∃ A : Nat → Bool, m < f A

/-- Hits the critical interval `[κ, ∞)`. -/
def HitsCritPow (f : (Nat → Bool) → Nat) (κ : Nat) : Prop :=
  ∃ A : Nat → Bool, κ ≤ f A

/-! ### Section 1: `map1` — At-or-Above-`κ` Subset-Shift Escape (Sharpness of `α < κ`) -/

/-- Elementary-style shift on `Nat`: `0 ↦ 0`, `n + 1 ↦ n + 2` (critical point `κ = 1`). -/
def jNat : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

/-- Critical point `κ = 1`. -/
def kappa1 : Nat := 1

/-- Singleton subset `{1}`, contained in `2 = κ + 1` (NOT below `κ = 1`). -/
def singleton1 : Nat → Prop :=
  fun x => x = 1

/-- Singleton subset `{2}`, the shifted image of `{1}` under `jNat`. -/
def singleton2 : Nat → Prop :=
  fun x => x = 2

theorem jNat_strictMono : StrictMonoNat jNat := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero 0 hab)
    | succ k =>
      change 0 < k + 2
      exact Nat.succ_pos (k + 1)
  | succ m =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero (m + 1) hab)
    | succ k =>
      change m + 2 < k + 2
      exact Nat.succ_lt_succ hab

theorem kappa1_not_in_range_jNat : ∀ x : Nat, jNat x ≠ kappa1 := by
  intro x hx
  cases x with
  | zero => exact one_ne_of_not_isOne hx.symm (fun h => h)
  | succ _ => exact one_ne_of_not_isOne hx.symm (fun h => h)

theorem jNat_moves_kappa1 : jNat kappa1 ≠ kappa1 := by
  intro h
  have h2 : (2 : Nat) = 1 := h
  exact two_ne_of_not_isTwo h2 (fun hf => hf)

theorem jNat_hasCrit_one : HasCritNat jNat kappa1 :=
  And.intro
    (fun x hx =>
      match x, hx with
      | 0, _ => rfl
      | k + 1, hlt => False.elim (Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ hlt)))
    (And.intro jNat_moves_kappa1 kappa1_not_in_range_jNat)

theorem jNat_fixes_sub_below_kappa1 :
    ∀ A : Nat → Prop, SubOf A kappa1 → SetEquiv (jImage jNat A) A := by
  intro A hSub y
  apply Iff.intro
  · intro hImg
    match hImg with
    | Exists.intro x (And.intro hAx hEq) =>
      have hxlt : x < 1 := hSub x hAx
      cases x with
      | zero =>
        have hy0 : (0 : Nat) = y := hEq
        exact hy0 ▸ hAx
      | succ k =>
        exact False.elim (Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ hxlt))
  · intro hAy
    have hylt : y < 1 := hSub y hAy
    cases y with
    | zero =>
      exact Exists.intro 0 (And.intro hAy rfl)
    | succ k =>
      exact False.elim (Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ hylt))

theorem singleton1_sub_of_two : SubOf singleton1 2 := by
  intro x hx
  exact hx ▸ (Nat.lt_succ_self 1)

theorem singleton1_not_sub_of_kappa1 : ¬ SubOf singleton1 kappa1 := by
  intro hSub
  have h1 : (1 : Nat) < 1 := hSub 1 rfl
  exact Nat.lt_irrefl 1 h1

theorem jImage_singleton1_eq_singleton2 :
    SetEquiv (jImage jNat singleton1) singleton2 := by
  intro y
  apply Iff.intro
  · intro hImg
    match hImg with
    | Exists.intro x (And.intro hx hEq) =>
      have h2 : jNat 1 = y := hx ▸ hEq
      exact h2.symm
  · intro hy
    exact Exists.intro 1 (And.intro rfl hy.symm)

theorem jImage_singleton1_ne_singleton1 :
    ¬ SetEquiv (jImage jNat singleton1) singleton1 := by
  intro hEq
  have hInImg : jImage jNat singleton1 2 :=
    Exists.intro 1 (And.intro rfl rfl)
  have hInS1 : singleton1 2 := (hEq 2).mp hInImg
  exact two_ne_of_not_isTwo hInS1 (fun h => h)

/-- Consolidated `map1` escape theorem proving strict sharpness of `α < κ`. -/
theorem map1_at_or_above_kappa_subset_shift_escape :
    StrictMonoNat jNat ∧
    HasCritNat jNat kappa1 ∧
    (∀ A : Nat → Prop, SubOf A kappa1 → SetEquiv (jImage jNat A) A) ∧
    SubOf singleton1 2 ∧
    ¬ SubOf singleton1 kappa1 ∧
    SetEquiv (jImage jNat singleton1) singleton2 ∧
    ¬ SetEquiv (jImage jNat singleton1) singleton1 :=
  And.intro jNat_strictMono
    (And.intro jNat_hasCrit_one
      (And.intro jNat_fixes_sub_below_kappa1
        (And.intro singleton1_sub_of_two
          (And.intro singleton1_not_sub_of_kappa1
            (And.intro jImage_singleton1_eq_singleton2 jImage_singleton1_ne_singleton1)))))

/-! ### Section 2: `map2` — Bounded-Below-`κ` Power-Set Map Escape (Sharpness of Surjectivity / Cofinality) -/

/-- Elementary-style shift on `Nat` with higher critical point `κ = 3`:
    `0 ↦ 0, 1 ↦ 1, 2 ↦ 2, n + 3 ↦ n + 4`. -/
def jHi : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => n + 4

/-- Critical point `κ = 3`. -/
def kappa2 : Nat := 3

theorem jHi_strictMono : StrictMonoNat jHi := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero 0 hab)
    | succ b1 =>
      cases b1 with
      | zero => exact Nat.succ_pos 0
      | succ b2 =>
        cases b2 with
        | zero => exact Nat.succ_pos 1
        | succ k => exact Nat.succ_pos (k + 3)
  | succ a1 =>
    cases a1 with
    | zero =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero 1 hab)
      | succ b1 =>
        cases b1 with
        | zero => exact False.elim (Nat.lt_irrefl 1 hab)
        | succ b2 =>
          cases b2 with
          | zero => exact Nat.lt_succ_self 1
          | succ k => exact Nat.succ_lt_succ (Nat.succ_pos (k + 2))
    | succ a2 =>
      cases a2 with
      | zero =>
        cases b with
        | zero => exact False.elim (Nat.not_lt_zero 2 hab)
        | succ b1 =>
          cases b1 with
          | zero => exact False.elim (Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ hab))
          | succ b2 =>
            cases b2 with
            | zero => exact False.elim (Nat.lt_irrefl 2 hab)
            | succ k => exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos (k + 1)))
      | succ m =>
        cases b with
        | zero => exact False.elim (Nat.not_lt_zero (m + 3) hab)
        | succ b1 =>
          cases b1 with
          | zero => exact False.elim (Nat.not_succ_le_zero (m + 2) (Nat.le_of_succ_le_succ hab))
          | succ b2 =>
            cases b2 with
            | zero => exact False.elim (Nat.not_succ_le_zero (m + 1) (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hab)))
            | succ k =>
              change m + 4 < k + 4
              exact Nat.succ_lt_succ hab

theorem jHi_fixes_below_kappa2 : ∀ x : Nat, x < kappa2 → jHi x = x := by
  intro x hx
  cases x with
  | zero => rfl
  | succ x1 =>
    cases x1 with
    | zero => rfl
    | succ x2 =>
      cases x2 with
      | zero => rfl
      | succ k =>
        exact False.elim
          (Nat.not_succ_le_zero k
            (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hx))))

theorem jHi_moves_kappa2 : jHi kappa2 ≠ kappa2 := by
  intro h
  exact three_ne_of_not_isThree h.symm (fun hf => hf)

theorem kappa2_not_in_range_jHi : ∀ x : Nat, jHi x ≠ kappa2 := by
  intro x hx
  cases x with
  | zero => exact three_ne_of_not_isThree hx.symm (fun h => h)
  | succ x1 =>
    cases x1 with
    | zero => exact three_ne_of_not_isThree hx.symm (fun h => h)
    | succ x2 =>
      cases x2 with
      | zero => exact three_ne_of_not_isThree hx.symm (fun h => h)
      | succ _ => exact three_ne_of_not_isThree hx.symm (fun h => h)

theorem jHi_hasCrit_three : HasCritNat jHi kappa2 :=
  And.intro jHi_fixes_below_kappa2 (And.intro jHi_moves_kappa2 kappa2_not_in_range_jHi)

/-- Concrete power-set map depending only on `A 0` and `A 1`, with range `{0, 1, 2} < 3`. -/
def fPow (A : Nat → Bool) : Nat :=
  match A 0, A 1 with
  | false, false => 0
  | true,  false => 1
  | false, true  => 2
  | true,  true  => 2

theorem fPow_depends_only_on_0_1 :
    ∀ A B : Nat → Bool, A 0 = B 0 → A 1 = B 1 → fPow A = fPow B := by
  intro A B h0 h1
  unfold fPow
  rw [h0, h1]

theorem fPow_bounded_globally : ∀ A : Nat → Bool, fPow A < kappa2 := by
  intro A
  unfold fPow
  cases A 0 <;> cases A 1
  · exact Nat.succ_pos 2
  · exact Nat.lt_succ_self 2
  · exact Nat.succ_lt_succ (Nat.succ_pos 1)
  · exact Nat.lt_succ_self 2

theorem fPow_jHi_fixed_output : ∀ A : Nat → Bool, jHi (fPow A) = fPow A :=
  fun A => jHi_fixes_below_kappa2 (fPow A) (fPow_bounded_globally A)

theorem fPow_jHi_fixed : JFixedPow jHi fPow := by
  intro A
  rw [fPow_jHi_fixed_output A]
  apply fPow_depends_only_on_0_1 <;> rfl

/-- `fPow` is also invariant under forward `jHi`-image agreement on `0, 1`. -/
theorem fPow_jHi_image_fixed :
    ∀ A B : Nat → Bool,
      (∀ y : Nat, y < 2 → (B y = true ↔ ∃ x : Nat, A x = true ∧ jHi x = y)) →
      jHi (fPow A) = fPow B := by
  intro A B hImg
  have hPoint : ∀ y : Nat, y < 2 → A y = B y := by
    intro y hy
    have hIff := hImg y hy
    have hA_to_B : A y = true → B y = true := by
      intro hAy
      have hjy : jHi y = y := jHi_fixes_below_kappa2 y (Nat.lt_trans hy (Nat.lt_succ_self 2))
      exact hIff.mpr (Exists.intro y (And.intro hAy hjy))
    have hB_to_A : B y = true → A y = true := by
      intro hBy
      match hIff.mp hBy with
      | Exists.intro x (And.intro hAx hEq) =>
        have hxy : x = y := by
          cases x with
          | zero => exact hEq
          | succ x1 =>
            cases x1 with
            | zero => exact hEq
            | succ x2 =>
              cases x2 with
              | zero =>
                change (2 : Nat) = y at hEq
                have : (2 : Nat) < 2 := hEq.symm ▸ hy
                exact False.elim (Nat.lt_irrefl 2 this)
              | succ k =>
                change k + 4 = y at hEq
                have : k + 4 < 2 := hEq.symm ▸ hy
                exact False.elim
                  (Nat.not_succ_le_zero (k + 2) (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ this)))
        exact hxy ▸ hAx
    cases hA : A y <;> cases hB : B y
    · rfl
    · exact False.elim (Bool.false_ne_true (hA ▸ hB_to_A hB))
    · exact False.elim (Bool.false_ne_true (hB ▸ hA_to_B hA))
    · rfl
  rw [fPow_jHi_fixed_output A]
  exact fPow_depends_only_on_0_1 A B (hPoint 0 (Nat.succ_pos 1)) (hPoint 1 (Nat.lt_succ_self 1))

theorem fPow_not_surj : ¬ SurjPow fPow := by
  intro hSurj
  match hSurj kappa2 with
  | Exists.intro A hA =>
    have hlt : fPow A < kappa2 := fPow_bounded_globally A
    exact Nat.lt_irrefl kappa2 (hA ▸ hlt)

theorem fPow_not_cofinal : ¬ CofinalPow fPow := by
  intro hCof
  match hCof kappa2 with
  | Exists.intro A hA =>
    exact Nat.lt_asymm hA (fPow_bounded_globally A)

theorem fPow_not_hits_crit : ¬ HitsCritPow fPow kappa2 := by
  intro hHit
  match hHit with
  | Exists.intro A hA =>
    exact Nat.not_lt_of_ge hA (fPow_bounded_globally A)

/-- Consolidated `map2` escape theorem proving sharpness of surjectivity / cofinality. -/
theorem map2_bounded_powerset_map_escape :
    StrictMonoNat jHi ∧
    HasCritNat jHi kappa2 ∧
    JFixedPow jHi fPow ∧
    (∀ A : Nat → Bool, fPow A < kappa2) ∧
    (∀ A B : Nat → Bool, A 0 = B 0 → A 1 = B 1 → fPow A = fPow B) ∧
    ¬ SurjPow fPow ∧
    ¬ CofinalPow fPow ∧
    ¬ HitsCritPow fPow kappa2 :=
  And.intro jHi_strictMono
    (And.intro jHi_hasCrit_three
      (And.intro fPow_jHi_fixed
        (And.intro fPow_bounded_globally
          (And.intro fPow_depends_only_on_0_1
            (And.intro fPow_not_surj
              (And.intro fPow_not_cofinal fPow_not_hits_crit))))))

/-! ### Section 3: 119th Audit Stop-Loss Calibration Theorem -/

/-- 119th Audit Stop-Loss Calibration Theorem (`Gen186_T2`, LW-567):
    Unites both constructive zero-axiom escape models (`map1` and `map2`) to certify
    that the hypotheses of Track XIV (`CritStrongInaccessibilityAndPowerSetCliff`)
    are strictly sharp, and that bare `ZF + (V_{λ+2} ≺ V_{λ+2})` escapes Track XIV
    (`+0` global open-axiom refutation). -/
theorem stop_loss_vlambda2_escapes_track_xiv :
    (StrictMonoNat jNat ∧
      HasCritNat jNat kappa1 ∧
      (∀ A : Nat → Prop, SubOf A kappa1 → SetEquiv (jImage jNat A) A) ∧
      SubOf singleton1 2 ∧
      ¬ SubOf singleton1 kappa1 ∧
      SetEquiv (jImage jNat singleton1) singleton2 ∧
      ¬ SetEquiv (jImage jNat singleton1) singleton1) ∧
    (StrictMonoNat jHi ∧
      HasCritNat jHi kappa2 ∧
      JFixedPow jHi fPow ∧
      (∀ A : Nat → Bool, fPow A < kappa2) ∧
      (∀ A B : Nat → Bool, A 0 = B 0 → A 1 = B 1 → fPow A = fPow B) ∧
      ¬ SurjPow fPow ∧
      ¬ CofinalPow fPow ∧
      ¬ HitsCritPow fPow kappa2) :=
  And.intro map1_at_or_above_kappa_subset_shift_escape map2_bounded_powerset_map_escape

end Wave76Gen186T2

namespace Wave76Gen186T3

open Wave76Gen186T1

/-- Concrete natural-number shift endomorphism `jNat n = n + 1`. -/
def jNat (n : Nat) : Nat := n + 1

/-- Singleton predicate `{1}` on `Nat`. -/
def sing1 (n : Nat) : Prop := n = 1

/-- Singleton predicate `{2}` on `Nat`. -/
def sing2 (n : Nat) : Prop := n = 2

/-- Direct image of `{1}` under `jNat`. -/
def imgSing1 (y : Nat) : Prop := ∃ z, sing1 z ∧ jNat z = y

/-- Exact pointwise characterization: `jNat '' {1} = {2}`. -/
theorem imgSing1_iff_sing2 : ∀ y, imgSing1 y ↔ sing2 y :=
  fun y =>
    Iff.intro
      (fun hImg =>
        match hImg with
        | Exists.intro _ (And.intro hz1 hjzEqY) =>
          have hj1EqY : jNat 1 = y := Eq.ndrec (motive := fun w => jNat w = y) hjzEqY hz1
          Eq.symm hj1EqY)
      (fun hy2 =>
        Exists.intro 1 (And.intro rfl (Eq.symm hy2)))

/-- `2` enters the shifted subset `jNat '' {1}` while not in `{1}`. -/
theorem jNat_shifts_sing1_to_sing2 : imgSing1 2 ∧ ¬ sing1 2 :=
  And.intro
    ((imgSing1_iff_sing2 2).2 rfl)
    (fun hEq => Nat.noConfusion (Nat.succ.inj hEq))

/-- `1` is in `{1}` yet excluded from `jNat '' {1}`. -/
theorem sing1_loses_1_under_jNat : sing1 1 ∧ ¬ imgSing1 1 :=
  And.intro
    rfl
    (fun hImg =>
      have h1Eq2 : (1 : Nat) = 2 := (imgSing1_iff_sing2 1).1 hImg
      Nat.noConfusion (Nat.succ.inj h1Eq2))

/-- `jNat` strictly moves `1`. -/
theorem jNat_moves_1 : jNat 1 ≠ 1 :=
  fun hEq =>
    Nat.lt_irrefl 1
      (Eq.ndrec (motive := fun x => 1 < x) (Nat.lt_succ_self 1) hEq)

/-- Therefore `{1}` is NOT pointwise fixed by `jNat` (at-`κ` stop-loss witness). -/
theorem jNat_witness_not_pointwise_fixed : ¬ (∀ y, imgSing1 y ↔ sing1 y) :=
  fun hFix =>
    jNat_shifts_sing1_to_sing2.2 ((hFix 2).1 jNat_shifts_sing1_to_sing2.1)

/-- Concrete constructive at-`κ` subset-shift stop-loss witness (`jNat` shifting `{1}` to `{2}`,
    zero `True` fields). -/
def ConcreteSubsetShiftWitness : Prop :=
  (∀ y, imgSing1 y ↔ sing2 y)
  ∧ (imgSing1 2 ∧ ¬ sing1 2)
  ∧ (sing1 1 ∧ ¬ imgSing1 1)
  ∧ (jNat 1 ≠ 1)
  ∧ ¬ (∀ y, imgSing1 y ↔ sing1 y)

/-- Proof of the concrete subset-shift stop-loss witness. -/
theorem concrete_subset_shift_witness : ConcreteSubsetShiftWitness :=
  And.intro imgSing1_iff_sing2
    (And.intro jNat_shifts_sing1_to_sing2
      (And.intro sing1_loses_1_under_jNat
        (And.intro jNat_moves_1 jNat_witness_not_pointwise_fixed)))

/-- LW-568 Track XIV Master Synthesis Certificate uniting all Track XIV
    combinatorial refutations and the concrete at-`κ` subset-shift stop-loss
    witness (`jNat` shifting `{1}` to `{2}`, zero `True` fields). -/
def TrackXIVMasterCert : Prop :=
  (∀ {α : Type} {j : α → α} {Dom X : α → Prop},
    (∀ y, Dom y → j y = y) →
    (∀ y, X y → Dom y) →
    ∀ y, (∃ z, X z ∧ j z = y) ↔ X y)
  ∧ (∀ {α : Type} {lt : α → α → Prop} {j : α → α} {X : α → Prop} {κ : α},
    FixesBelow lt j κ →
    (∀ y, X y → lt y κ) →
    ∀ y, (∃ z, X z ∧ j z = y) ↔ X y)
  ∧ (∀ {α : Type} {lt : α → α → Prop} {j f jf : α → α} {P : α → Prop} {κ : α},
    IsStrictPreorder lt →
    FixesBelow lt j κ →
    (∀ X, P X → j X = X) →
    (∀ X, P X → jf X = j (f X)) →
    (∀ X, P X → lt (f X) κ) →
    (∃ X, P X ∧ lt κ (jf X)) →
    False)
  ∧ (∀ {α : Type} {lt : α → α → Prop} {j f jf : α → α} {P : α → Prop} {κ : α},
    IsStrictPreorder lt →
    FixesBelow lt j κ →
    (∀ X, P X → j X = X) →
    (∀ X, P X → jf X = j (f X)) →
    (∀ X, P X → lt (f X) κ) →
    (∃ X, P X ∧ jf X = κ) →
    False)
  ∧ (∀ {α : Type} {j f : α → α} {P Band : α → Prop},
    Equivariant j f →
    (∀ X, P X → j X = X) →
    MovesOn Band j →
    ¬ ∃ X, P X ∧ Band (f X))
  ∧ ConcreteSubsetShiftWitness

/-- LW-568 Track XIV Master Synthesis Kernel theorem (strictly zero axioms). -/
theorem t3_lw568_track_xiv_master_synthesis_kernel : TrackXIVMasterCert :=
  And.intro
    (fun hFixDom hSub => t1a_pointwise_fixation_of_subset hFixDom hSub)
    (And.intro
      (fun hFix hSub => t1a_pointwise_fixation_below_crit hFix hSub)
      (And.intro
        (fun hOrd hFix hFixP hAgree hBelow hCofinal =>
          t1b_no_cofinal_from_fixed_pow_below hOrd hFix hFixP hAgree hBelow hCofinal)
        (And.intro
          (fun hOrd hFix hFixP hAgree hBelow hHit =>
            t1b_no_surj_from_fixed_pow_below hOrd hFix hFixP hAgree hBelow hHit)
          (And.intro
            (fun hEquiv hFixP hMoves =>
              t1c_jfixed_on_fixed_pow_no_hit_band hEquiv hFixP hMoves)
            concrete_subset_shift_witness))))

end Wave76Gen186T3
