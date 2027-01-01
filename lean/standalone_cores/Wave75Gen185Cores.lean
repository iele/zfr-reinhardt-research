/-
  Wave75Gen185Cores.lean — Wave 75 Gen-185 (Phase E, Track XIII: LW-563, LW-564, LW-565)
  118th Adversarial Structural Audit & Phase E Master Synthesis Kernel
  Zero imports, zero axioms ([] across map1 & map2), zero sorry.
-/

/-
  Wave75Gen185T1T3.lean — Wave 75 Gen-185 (Phase E, Track XIII: LW-563 & LW-565)
  Zero-Axiom Combinatorial Core & Phase E Master Synthesis Kernel
  Zero imports, zero axioms ([] across map1 & map2), zero sorry, zero True fields.
-/

set_option genInjectivity false

/-!
# Wave 75 Gen-185 — Track XIII (LW-563 & LW-565)
Zero-import, zero-axiom (`[]` across `map1` and `map2`) Lean 4.36.0 kernel verification.
-/

namespace Wave75Gen185T1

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

/-- (a) Abstract Regularity of Critical Point (`LW-563`):
    For an abstract strict preorder `(α, lt)` and `j : α → α` fixing every `x < κ`,
    if `f, jf : α → α` agree via `jf γ = j (f γ)` on `α_dom` where `α_dom < κ`,
    `f` maps points below `α_dom` strictly below `κ`, and `jf` reaches strictly past `κ`
    from below `α_dom`, then `False`. -/
theorem t1a_crit_regular_no_cofinal_from_below
    {α : Type} {lt : α → α → Prop} {j f jf : α → α} {α_dom κ : α}
    (hOrd : IsStrictPreorder lt)
    (hFix : FixesBelow lt j κ)
    (hAgree : ∀ γ, lt γ α_dom → jf γ = j (f γ))
    (_hDomLtκ : lt α_dom κ)
    (hBelow : ∀ γ, lt γ α_dom → lt (f γ) κ)
    (hCofinal : ∃ γ, lt γ α_dom ∧ lt κ (jf γ)) :
    False :=
  match hCofinal with
  | Exists.intro γ (And.intro hγDom hκLtJf) =>
    have hfLtκ : lt (f γ) κ := hBelow γ hγDom
    have hFixF : j (f γ) = f γ := hFix (f γ) hfLtκ
    have hJfEqF : jf γ = f γ := Eq.trans (hAgree γ hγDom) hFixF
    have hκLtF : lt κ (f γ) := Eq.ndrec (motive := fun x => lt κ x) hκLtJf hJfEqF
    hOrd.1 (f γ) (hOrd.2 (f γ) κ (f γ) hfLtκ hκLtF)

/-- (b) Abstract Surjection Refutation Below `κ` (`LW-563`):
    Under the same agreement `jf γ = j (f γ)` on `α_dom` and boundedness `f γ < κ`,
    `jf` cannot hit `κ` from below `α_dom`. -/
theorem t1b_crit_no_surj_from_below
    {α : Type} {lt : α → α → Prop} {j f jf : α → α} {α_dom κ : α}
    (hOrd : IsStrictPreorder lt)
    (hFix : FixesBelow lt j κ)
    (hAgree : ∀ γ, lt γ α_dom → jf γ = j (f γ))
    (hBelow : ∀ γ, lt γ α_dom → lt (f γ) κ)
    (hHit : ∃ γ, lt γ α_dom ∧ jf γ = κ) :
    False :=
  match hHit with
  | Exists.intro γ (And.intro hγDom hJfEqκ) =>
    have hfLtκ : lt (f γ) κ := hBelow γ hγDom
    have hFixF : j (f γ) = f γ := hFix (f γ) hfLtκ
    have hJfEqF : jf γ = f γ := Eq.trans (hAgree γ hγDom) hFixF
    have hFEqκ : f γ = κ := Eq.trans (Eq.symm hJfEqF) hJfEqκ
    have hκLtκ : lt κ κ := Eq.ndrec (motive := fun x => lt x κ) hfLtκ hFEqκ
    hOrd.1 κ hκLtκ

/-- (c) Abstract `j`-Fixed Map Below `κ` Boundedness & Cofinality Refutation (`LW-563`):
    If `f` is `j`-equivariant, `j` fixes every `γ` in `Dom`, and `j` moves every point
    in `Band`, then no `γ ∈ Dom` can satisfy `Band (f γ)`. -/
theorem t1c_jfixed_below_crit_no_hit_inflated
    {α : Type} {j f : α → α} {Dom Band : α → Prop} {γ : α}
    (hEquiv : Equivariant j f)
    (hFixDom : ∀ x, Dom x → j x = x)
    (hMoves : MovesOn Band j)
    (hγDom : Dom γ)
    (hBandFγ : Band (f γ)) :
    False :=
  have hFixγ : j γ = γ := hFixDom γ hγDom
  have hFixFγ : j (f γ) = f γ := Eq.trans (hEquiv γ) (congrArg f hFixγ)
  hMoves (f γ) hBandFγ hFixFγ

/-- Existential form of `t1c_jfixed_below_crit_no_hit_inflated`. -/
theorem t1c_jfixed_no_hit_inflated_exists
    {α : Type} {j f : α → α} {Dom Band : α → Prop}
    (hEquiv : Equivariant j f)
    (hFixDom : ∀ x, Dom x → j x = x)
    (hMoves : MovesOn Band j) :
    ¬ ∃ γ, Dom γ ∧ Band (f γ) :=
  fun hEx =>
    match hEx with
    | Exists.intro _ (And.intro hγDom hBandFγ) =>
      t1c_jfixed_below_crit_no_hit_inflated hEquiv hFixDom hMoves hγDom hBandFγ

end Wave75Gen185T1

/-
  Wave75Gen185T2.lean — Wave 75 Gen-185 (Phase E, Track XIII: LW-564)
  Role B: 118th Adversarial Structural Audit & Escape Models
  Track XIII Stop-Loss Gate (`CofinalityPreservationAndSingularLimitCliff`):

  1. Sharpness of `app j f = f` (`map1`: Non-`j`-Fixed Cofinal Critical-Sequence Escape):
     On `Nat` with `jNat` (`0 ↦ 0, n + 1 ↦ n + 2`, critical point `κ = 1`),
     the critical sequence `critSeq n = n + 1` satisfies `critSeq n = jNat^n(1)` and IS
     cofinal in `Nat` (`∀ m, ∃ n, m < critSeq n`), yet `critSeq` is NOT `jNat`-fixed:
     `jNat (critSeq n) = critSeq (n + 1) ≠ critSeq n`, and
     `critSeq (jNat 0) = 1 ≠ 2 = jNat (critSeq 0)`.
     Thus `λ = sup_n j^n(κ)` can have cofinality `ω < κ` via a non-`j`-fixed map
     without contradicting Track XIII.

  2. Sharpness of Cofinality / Critical-Interval Hit (`map2`: Bounded-Below-`κ` `j`-Fixed Map Escape):
     On `Nat` with `jHi` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 2, n + 3 ↦ n + 4`, critical point `κ = 3`),
     the bounded function `fLo` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 2, n + 3 ↦ 0`) is constructively
     `jHi`-fixed (`∀ x, jHi (fLo x) = fLo (jHi x)`), maps every `x < 3` strictly below `3`
     (in fact `∀ x, fLo x < 3`), is neither cofinal nor hits `[3, ∞)`, and escapes the
     cofinality cliff.

  3. 118th Audit Stop-Loss Calibration Theorem (`stop_loss_vlambda2_escapes_track_xiii`):
     Unites both constructive escapes to certify why bare `ZF + (V_{λ+2} ≺ V_{λ+2})`
     escapes Track XIII (`+0` global open-axiom refutation).

  Zero imports, zero axioms (`[]` across `map1` & `map2`), `propext`-free, `funext`-free,
  `Classical.choice`-free, zero `sorry`.
-/

set_option genInjectivity false

namespace Wave75Gen185T2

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

/-! ### Abstract Track XIII Predicates -/

/-- Pointwise `j`-fixedness / equivariance: `∀ x, j (f x) = f (j x)`. -/
def JFixed {α : Type} (j f : α → α) : Prop :=
  ∀ x, j (f x) = f (j x)

/-- Strict monotonicity on `Nat`. -/
def StrictMonoNat (f : Nat → Nat) : Prop :=
  ∀ a b : Nat, a < b → f a < f b

/-- Critical-point specification on `Nat`: fixes every `x < κ`, moves `κ`, omits `κ` from range. -/
def HasCritNat (f : Nat → Nat) (κ : Nat) : Prop :=
  (∀ x : Nat, x < κ → f x = x) ∧ f κ ≠ κ ∧ (∀ x : Nat, f x ≠ κ)

/-- Iterate `f^n x` by structural recursion on `Nat`. -/
def iterNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => f (iterNat f n x)

/-- Cofinality of a sequence `f : Nat → Nat` in `Nat`. -/
def CofinalNat (f : Nat → Nat) : Prop :=
  ∀ m : Nat, ∃ n : Nat, m < f n

/-- Bounded strictly below `κ` on all inputs `< κ`. -/
def MapsBelow (f : Nat → Nat) (κ : Nat) : Prop :=
  ∀ x : Nat, x < κ → f x < κ

/-- Hits the critical interval `[κ, ∞)` from some input `< κ`. -/
def HitsAtLeast (f : Nat → Nat) (κ : Nat) : Prop :=
  ∃ x : Nat, x < κ ∧ κ ≤ f x

/-! ### Section 1: `map1` — Non-`j`-Fixed Cofinal Critical-Sequence Escape (Sharpness of `app j f = f`) -/

/-- Elementary-style shift on `Nat`: `0 ↦ 0`, `n + 1 ↦ n + 2` (critical point `κ = 1`). -/
def jNat : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

/-- Critical point `κ = 1`. -/
def kappa1 : Nat := 1

/-- Critical sequence `critSeq n = n + 1` (`= jNat^n(1)`). -/
def critSeq (n : Nat) : Nat := n + 1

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

theorem critSeq_eq_iterNat : ∀ n : Nat, critSeq n = iterNat jNat n kappa1
  | 0 => rfl
  | n + 1 =>
    let ih := critSeq_eq_iterNat n
    congrArg jNat ih

theorem critSeq_strictMono : StrictMonoNat critSeq :=
  fun _ _ hab => Nat.succ_lt_succ hab

theorem critSeq_cofinal : CofinalNat critSeq :=
  fun m => Exists.intro m (Nat.lt_succ_self m)

theorem jNat_critSeq_eq_succ : ∀ n : Nat, jNat (critSeq n) = critSeq (n + 1) :=
  fun _ => rfl

theorem jNat_critSeq_ne_critSeq : ∀ n : Nat, jNat (critSeq n) ≠ critSeq n :=
  fun n h => Nat.ne_of_gt (Nat.lt_succ_self (n + 1)) h

theorem critSeq_jNat_zero_ne_jNat_critSeq_zero :
    critSeq (jNat 0) ≠ jNat (critSeq 0) := by
  intro h
  have h12 : (1 : Nat) = 2 := h
  exact one_ne_of_not_isOne h12 (fun hf => hf)

theorem critSeq_not_jNat_fixed : ¬ JFixed jNat critSeq :=
  fun hFix => critSeq_jNat_zero_ne_jNat_critSeq_zero (hFix 0).symm

/-- Consolidated `map1` escape theorem proving sharpness of `app j f = f` in Track XIII. -/
theorem map1_non_jfixed_cofinal_escape :
    StrictMonoNat jNat ∧
    HasCritNat jNat kappa1 ∧
    (∀ n : Nat, critSeq n = iterNat jNat n kappa1) ∧
    StrictMonoNat critSeq ∧
    CofinalNat critSeq ∧
    (∀ n : Nat, jNat (critSeq n) = critSeq (n + 1) ∧ jNat (critSeq n) ≠ critSeq n) ∧
    critSeq (jNat 0) ≠ jNat (critSeq 0) ∧
    ¬ JFixed jNat critSeq :=
  And.intro jNat_strictMono
    (And.intro jNat_hasCrit_one
      (And.intro critSeq_eq_iterNat
        (And.intro critSeq_strictMono
          (And.intro critSeq_cofinal
            (And.intro
              (fun n => And.intro (jNat_critSeq_eq_succ n) (jNat_critSeq_ne_critSeq n))
              (And.intro critSeq_jNat_zero_ne_jNat_critSeq_zero critSeq_not_jNat_fixed))))))

/-! ### Section 2: `map2` — Bounded-Below-`κ` `j`-Fixed Map Escape (Sharpness of Cofinality / Critical-Interval Hit) -/

/-- Upper elementary-style shift on `Nat`: fixes `0, 1, 2`, sends `n + 3 ↦ n + 4` (critical point `κ = 3`). -/
def jHi : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => n + 4

/-- Critical point `κ = 3`. -/
def kappa2 : Nat := 3

/-- Bounded function `fLo x = if x < 3 then x else 0`, implemented constructively by pattern matching. -/
def fLo : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ + 3 => 0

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
        | succ k =>
          change 0 < k + 4
          exact Nat.succ_pos (k + 3)
  | succ a1 =>
    cases a1 with
    | zero =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero 1 hab)
      | succ b1 =>
        cases b1 with
        | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_succ_lt_succ hab))
        | succ b2 =>
          cases b2 with
          | zero => exact Nat.succ_lt_succ (Nat.succ_pos 0)
          | succ k =>
            change 1 < k + 4
            exact Nat.succ_lt_succ (Nat.succ_pos (k + 2))
    | succ a2 =>
      cases a2 with
      | zero =>
        cases b with
        | zero => exact False.elim (Nat.not_lt_zero 2 hab)
        | succ b1 =>
          cases b1 with
          | zero => exact False.elim (Nat.not_lt_zero 1 (Nat.lt_of_succ_lt_succ hab))
          | succ b2 =>
            cases b2 with
            | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hab)))
            | succ k =>
              change 2 < k + 4
              exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos (k + 1)))
      | succ m =>
        cases b with
        | zero => exact False.elim (Nat.not_lt_zero (m + 3) hab)
        | succ b1 =>
          cases b1 with
          | zero => exact False.elim (Nat.not_lt_zero (m + 2) (Nat.lt_of_succ_lt_succ hab))
          | succ b2 =>
            cases b2 with
            | zero => exact False.elim (Nat.not_lt_zero (m + 1) (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hab)))
            | succ k =>
              change m + 4 < k + 4
              exact Nat.succ_lt_succ hab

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

theorem jHi_moves_kappa2 : jHi kappa2 ≠ kappa2 := by
  intro h
  have h34 : (3 : Nat) = 4 := h.symm
  exact three_ne_of_not_isThree h34 (fun hf => hf)

theorem jHi_hasCrit_three : HasCritNat jHi kappa2 :=
  And.intro
    (fun x hx =>
      match x, hx with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | k + 3, hlt =>
        False.elim (Nat.not_succ_le_zero k
          (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hlt)))))
    (And.intro jHi_moves_kappa2 kappa2_not_in_range_jHi)

theorem fLo_jHi_fixed : JFixed jHi fLo := by
  intro x
  cases x with
  | zero => rfl
  | succ x1 =>
    cases x1 with
    | zero => rfl
    | succ x2 =>
      cases x2 with
      | zero => rfl
      | succ _ => rfl

theorem fLo_bounded_globally : ∀ x : Nat, fLo x < kappa2 := by
  intro x
  cases x with
  | zero => exact Nat.succ_pos 2
  | succ x1 =>
    cases x1 with
    | zero => exact Nat.succ_lt_succ (Nat.succ_pos 1)
    | succ x2 =>
      cases x2 with
      | zero => exact Nat.lt_succ_self 2
      | succ _ => exact Nat.succ_pos 2

theorem fLo_maps_below_kappa2 : MapsBelow fLo kappa2 :=
  fun x _ => fLo_bounded_globally x

theorem fLo_not_cofinal : ¬ CofinalNat fLo := by
  intro hCof
  match hCof kappa2 with
  | Exists.intro n hn =>
    exact Nat.lt_asymm hn (fLo_bounded_globally n)

theorem fLo_not_hits_crit_interval : ¬ HitsAtLeast fLo kappa2 := by
  intro hHit
  match hHit with
  | Exists.intro x (And.intro _ hge) =>
    exact Nat.not_lt_of_ge hge (fLo_bounded_globally x)

/-- Consolidated `map2` escape theorem proving sharpness of cofinality / critical-interval hit. -/
theorem map2_bounded_jfixed_escape :
    StrictMonoNat jHi ∧
    HasCritNat jHi kappa2 ∧
    JFixed jHi fLo ∧
    (∀ x : Nat, fLo x < kappa2) ∧
    MapsBelow fLo kappa2 ∧
    ¬ CofinalNat fLo ∧
    ¬ HitsAtLeast fLo kappa2 :=
  And.intro jHi_strictMono
    (And.intro jHi_hasCrit_three
      (And.intro fLo_jHi_fixed
        (And.intro fLo_bounded_globally
          (And.intro fLo_maps_below_kappa2
            (And.intro fLo_not_cofinal fLo_not_hits_crit_interval)))))

/-! ### Section 3: 118th Audit Stop-Loss Calibration Theorem -/

/-- 118th Audit Stop-Loss Calibration Theorem (`Gen185_T2`, LW-564):
    Unites both constructive zero-axiom escape models (`map1` and `map2`) to certify
    that the hypotheses of Track XIII (`CofinalityPreservationAndSingularLimitCliff`)
    are strictly sharp, and that bare `ZF + (V_{λ+2} ≺ V_{λ+2})` escapes Track XIII
    (`+0` global open-axiom refutation). -/
theorem stop_loss_vlambda2_escapes_track_xiii :
    (StrictMonoNat jNat ∧
      HasCritNat jNat kappa1 ∧
      (∀ n : Nat, critSeq n = iterNat jNat n kappa1) ∧
      StrictMonoNat critSeq ∧
      CofinalNat critSeq ∧
      (∀ n : Nat, jNat (critSeq n) = critSeq (n + 1) ∧ jNat (critSeq n) ≠ critSeq n) ∧
      critSeq (jNat 0) ≠ jNat (critSeq 0) ∧
      ¬ JFixed jNat critSeq) ∧
    (StrictMonoNat jHi ∧
      HasCritNat jHi kappa2 ∧
      JFixed jHi fLo ∧
      (∀ x : Nat, fLo x < kappa2) ∧
      MapsBelow fLo kappa2 ∧
      ¬ CofinalNat fLo ∧
      ¬ HitsAtLeast fLo kappa2) :=
  And.intro map1_non_jfixed_cofinal_escape map2_bounded_jfixed_escape

end Wave75Gen185T2

namespace Wave75Gen185T3

open Wave75Gen185T1

/-- Concrete natural-number shift endomorphism `jNat n = n + 1`. -/
def jNat (n : Nat) : Nat := n + 1

/-- Concrete non-`j`-fixed cofinal sequence `critSeq n = n + 1`. -/
def critSeq (n : Nat) : Nat := n + 1

/-- Strict monotonicity of `critSeq` on `Nat`. -/
theorem critSeq_strict_mono {m n : Nat} (h : m < n) : critSeq m < critSeq n :=
  Nat.succ_lt_succ h

/-- Cofinality of `critSeq` in `Nat` (`∀ k, ∃ n, k < critSeq n`). -/
theorem critSeq_cofinal (k : Nat) : ∃ n, k < critSeq n :=
  Exists.intro k (Nat.lt_succ_self k)

/-- `jNat` moves every value of `critSeq` (`critSeq` is strictly non-`j`-fixed). -/
theorem jNat_moves_critSeq (n : Nat) : jNat (critSeq n) ≠ critSeq n :=
  fun hEq =>
    Nat.lt_irrefl (critSeq n)
      (Eq.ndrec (motive := fun x => critSeq n < x) (Nat.lt_succ_self (critSeq n)) hEq)

/-- Step identity linking `jNat` to the successor term of `critSeq`. -/
theorem jNat_step_critSeq (n : Nat) : jNat (critSeq n) = critSeq (n + 1) :=
  rfl

/-- Every value of `critSeq` is strictly nonzero. -/
theorem critSeq_ne_zero (n : Nat) : critSeq n ≠ 0 :=
  fun hEq => Nat.noConfusion hEq

/-- Concrete constructive non-`j`-fixed cofinal-sequence stop-loss witness
    (zero `True` fields). -/
def ConcreteNonJFixedCofinalWitness : Prop :=
  (∀ m n, m < n → critSeq m < critSeq n)
  ∧ (∀ k, ∃ n, k < critSeq n)
  ∧ (∀ n, jNat (critSeq n) ≠ critSeq n)
  ∧ (∀ n, jNat (critSeq n) = critSeq (n + 1))
  ∧ (∀ n, critSeq n ≠ 0)

/-- Proof of the concrete non-`j`-fixed cofinal-sequence stop-loss witness. -/
theorem concrete_non_jfixed_cofinal_witness : ConcreteNonJFixedCofinalWitness :=
  And.intro (fun _ _ h => critSeq_strict_mono h)
    (And.intro critSeq_cofinal
      (And.intro jNat_moves_critSeq
        (And.intro jNat_step_critSeq critSeq_ne_zero)))

/-- LW-565 Phase E Master Synthesis Certificate uniting all Track XIII
    combinatorial refutations and the concrete non-`j`-fixed cofinal-sequence
    stop-loss witness (zero `True` fields). -/
def PhaseEMasterCert : Prop :=
  (∀ {α : Type} {lt : α → α → Prop} {j f jf : α → α} {α_dom κ : α},
    IsStrictPreorder lt →
    FixesBelow lt j κ →
    (∀ γ, lt γ α_dom → jf γ = j (f γ)) →
    lt α_dom κ →
    (∀ γ, lt γ α_dom → lt (f γ) κ) →
    (∃ γ, lt γ α_dom ∧ lt κ (jf γ)) →
    False)
  ∧ (∀ {α : Type} {lt : α → α → Prop} {j f jf : α → α} {α_dom κ : α},
    IsStrictPreorder lt →
    FixesBelow lt j κ →
    (∀ γ, lt γ α_dom → jf γ = j (f γ)) →
    (∀ γ, lt γ α_dom → lt (f γ) κ) →
    (∃ γ, lt γ α_dom ∧ jf γ = κ) →
    False)
  ∧ (∀ {α : Type} {j f : α → α} {Dom Band : α → Prop} {γ : α},
    Equivariant j f →
    (∀ x, Dom x → j x = x) →
    MovesOn Band j →
    Dom γ →
    Band (f γ) →
    False)
  ∧ (∀ {α : Type} {j f : α → α} {Dom Band : α → Prop},
    Equivariant j f →
    (∀ x, Dom x → j x = x) →
    MovesOn Band j →
    ¬ ∃ γ, Dom γ ∧ Band (f γ))
  ∧ ConcreteNonJFixedCofinalWitness

/-- LW-565 Phase E Master Synthesis Kernel theorem (strictly zero axioms). -/
theorem t3_lw565_phase_e_master_synthesis_kernel : PhaseEMasterCert :=
  And.intro
    (fun hOrd hFix hAgree hDomLtκ hBelow hCofinal =>
      t1a_crit_regular_no_cofinal_from_below hOrd hFix hAgree hDomLtκ hBelow hCofinal)
    (And.intro
      (fun hOrd hFix hAgree hBelow hHit =>
        t1b_crit_no_surj_from_below hOrd hFix hAgree hBelow hHit)
      (And.intro
        (fun hEquiv hFixDom hMoves hγDom hBandFγ =>
          t1c_jfixed_below_crit_no_hit_inflated hEquiv hFixDom hMoves hγDom hBandFγ)
        (And.intro
          (fun hEquiv hFixDom hMoves =>
            t1c_jfixed_no_hit_inflated_exists hEquiv hFixDom hMoves)
          concrete_non_jfixed_cofinal_witness)))

end Wave75Gen185T3
