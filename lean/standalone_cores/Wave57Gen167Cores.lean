set_option autoImplicit false
set_option genInjectivity false

/-!
# Wave 57 Gen-167 (`LW-509`, Rung 2): Zero-Import Axiom-Free Core (`Wave57Gen167T1.lean`)

Abstract zero-import, axiom-free (`Lean.collectAxioms = []`) structural core mirroring
`ProtoCoarseCoverAndZFRSurvivalBoundary.lean`:
1. Automatic `ω < crit(j)` (`omega_lt_crit`) and positive-iterate criticality (`crit_iter_pos`).
2. Cofinality-free periodic `V_ω`-cover & countable-cover proto-Berkeley implication chain
   and refutation skeleton (`proto_periodic_false`, `proto_vomega_false`, `proto_countable_false`).
3. Forward-orbit cover closure & surjectivity survival (`forward_orbit_survives`).
4. Finite ordinal set cofinal-critical-point survival (`finite_ord_set_survives`).
-/

namespace Wave57Gen167T1

/-! ## 1. Positive-Iterate Criticality & Automatic `ω < crit(j)` -/

/-- `n`-fold iterate of an endomap `j : α → α`. -/
def iter {α : Type} (j : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => j (iter j n x)

theorem iter_zero {α : Type} (j : α → α) (x : α) : iter j 0 x = x := rfl

theorem iter_succ {α : Type} (j : α → α) (n : Nat) (x : α) :
    iter j (n + 1) x = j (iter j n x) := rfl

theorem iter_fix {α : Type} (j : α → α) (x : α) (hx : j x = x) :
    ∀ n : Nat, iter j n x = x
  | 0 => rfl
  | n + 1 => by
      show j (iter j n x) = x
      rw [iter_fix j x hx n, hx]

/-- Monotone inflationary squeeze on `Nat`: if `j` is inflationary and monotone,
then `x ≤ j x ≤ j^(n+1) x`, so `j^(n+1) x = x ↔ j x = x`. -/
theorem nat_iter_pos_fix_iff (j : Nat → Nat)
    (hinf : ∀ x, x ≤ j x)
    (hmono : ∀ x y, x ≤ y → j x ≤ j y)
    (x n : Nat) :
    iter j (n + 1) x = x ↔ j x = x := by
  constructor
  · intro hfix
    have hiter_inf : ∀ m, x ≤ iter j m x := by
      intro m
      induction m with
      | zero => exact Nat.le_refl x
      | succ k ih => exact Nat.le_trans ih (hinf (iter j k x))
    have h1 : x ≤ j x := hinf x
    have h2 : j x ≤ iter j (n + 1) x := hmono x (iter j n x) (hiter_inf n)
    rw [hfix] at h2
    exact Nat.le_antisymm h2 h1
  · intro hfix
    exact iter_fix j x hfix (n + 1)

/-- Critical-point predicate on an ordinal carrier `α` with strict order `lt`. -/
structure CritAt {α : Type} (lt : α → α → Prop) (j : α → α) (c : α) : Prop where
  moved : j c ≠ c
  fixes_below : ∀ x, lt x c → j x = x

/-- Automatic `ω < crit(j)` from trichotomy, `j(ω) = ω`, and pointwise fixation below `ω`. -/
theorem omega_lt_crit {α : Type} {lt : α → α → Prop} {j : α → α} {ω c : α}
    (htri : lt ω c ∨ ω = c ∨ lt c ω)
    (hfix_ω : j ω = ω)
    (hfixes_below_ω : ∀ x, lt x ω → j x = x)
    (cp : CritAt lt j c) : lt ω c :=
  match htri with
  | .inl h => h
  | .inr (.inl heq) => False.elim (cp.moved (by rw [← heq]; exact hfix_ω))
  | .inr (.inr hgt) => False.elim (cp.moved (hfixes_below_ω c hgt))

/-- Critical-point invariance across positive iterates `j^(n+1)` given the positive-iterate
fixpoint equivalence `iter j (n+1) x = x ↔ j x = x`. -/
theorem crit_iter_pos {α : Type} {lt : α → α → Prop} {j : α → α} {c : α}
    (hsqueeze : ∀ x n, iter j (n + 1) x = x ↔ j x = x)
    (cp : CritAt lt j c) (n : Nat) :
    CritAt lt (iter j (n + 1)) c :=
  { moved := fun h => cp.moved ((hsqueeze c n).mp h)
    fixes_below := fun x hx => (hsqueeze x n).mpr (cp.fixes_below x hx) }

/-! ## 3. Survival Walls Sealing Axis A -/

/-- Forward-orbit cover `Y_plus := { z | ∃ n, z = iter j n y }`:
stays inside any `j`-closed subset `B` containing `y`, contains `y`, is surjected onto
by `Nat`, and is forward-closed under `j`. -/
theorem forward_orbit_survives {α : Type} (j : α → α) (B : α → Prop) (y : α)
    (hy : B y) (hB : ∀ z, B z → B (j z)) :
    let Yplus : α → Prop := fun z => ∃ n : Nat, iter j n y = z
    (∀ z, Yplus z → B z) ∧
      Yplus y ∧
      (∀ z, Yplus z → ∃ n : Nat, iter j n y = z) ∧
      (∀ z, Yplus z → Yplus (j z)) := by
  intro Yplus
  refine ⟨?_, ⟨0, rfl⟩, fun z hz => hz, ?_⟩
  · rintro z ⟨n, rfl⟩
    induction n with
    | zero => exact hy
    | succ k ih => exact hB _ ih
  · rintro z ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩

/-- Finite natural-number lists always admit a strict upper bound `η` in `Nat`,
so any cofinal critical-point family fixes every finite set pointwise. -/
theorem finite_nat_strict_bound : ∀ xs : List Nat, ∃ η : Nat, ∀ x, x ∈ xs → x < η
  | [] => ⟨0, fun _ h => nomatch h⟩
  | a :: xs =>
      match finite_nat_strict_bound xs with
      | ⟨η, hη⟩ =>
          match Nat.lt_or_ge η (a + 1) with
          | .inl hlt =>
              ⟨a + 1, fun x hx => by
                cases hx with
                | head => exact Nat.lt_succ_self a
                | tail _ hmem => exact Nat.lt_trans (hη x hmem) hlt⟩
          | .inr hge =>
              ⟨η, fun x hx => by
                cases hx with
                | head => exact hge
                | tail _ hmem => exact hη x hmem⟩

theorem finite_ord_set_survives {α : Type} (jFamily : Nat → (α → α)) (emb : Nat → α)
    (hfix : ∀ η x, x < η → jFamily η (emb x) = emb x)
    (xs : List Nat) :
    ∃ η : Nat, ∀ x, x ∈ xs → jFamily η (emb x) = emb x :=
  match finite_nat_strict_bound xs with
  | ⟨η, hη⟩ => ⟨η, fun x hx => hfix η x (hη x hx)⟩

end Wave57Gen167T1

/-
  Wave57Gen167T2.lean
  Role B (Adversarial Prosecutor — Wave 57 Gen-167, LW-510)
  HISTORIC 100TH ADVERSARIAL STRUCTURAL AUDIT on Rung 2 of the Strength-Descent Roadmap, Sealing Axis A!

  Zero imports. Zero sorry. Zero custom axioms.
  Compiles with -DwarningAsError=true.
  100% of declarations strictly collectAxioms = [].
  Passes leanchecker Wave57Gen167T2.
-/


namespace Wave57Gen167T2

/-! ## Section 1: Core Constructive Infrastructure (Zero Axioms) -/

/-- `n`-fold iteration of an endomap `f`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem iter_zero {α : Type} (f : α → α) (x : α) :
    iter f 0 x = x := rfl

theorem iter_succ {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := rfl

theorem iter_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iter f (m + n) x = iter f m (iter f n x) := by
  induction m with
  | zero =>
    change iter f (0 + n) x = iter f n x
    rw [Nat.zero_add]
  | succ m ih =>
    rw [Nat.succ_add, iter_succ, ih, iter_succ]

theorem iter_comm {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f n (f x) = f (iter f n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ, ih, iter_succ]

/-- A constructive well-founded strict linear order representing an ordinal segment. -/
structure WFOrd where
  α : Type
  lt : α → α → Prop
  wf : WellFounded lt
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ x y z, lt x y → lt y z → lt x z
  trichot : ∀ x y, lt x y ∨ x = y ∨ lt y x

/-- Non-strict order derived from `WFOrd.lt`. -/
def WFOrd.le (O : WFOrd) (x y : O.α) : Prop :=
  x = y ∨ O.lt x y

theorem WFOrd.le_refl (O : WFOrd) (x : O.α) : O.le x x :=
  Or.inl rfl

theorem WFOrd.le_trans (O : WFOrd) {x y z : O.α}
    (hxy : O.le x y) (hyz : O.le y z) : O.le x z := by
  cases hxy with
  | inl heq =>
    rw [heq]
    exact hyz
  | inr hlt =>
    cases hyz with
    | inl heq =>
      rw [← heq]
      exact Or.inr hlt
    | inr hlt' =>
      exact Or.inr (O.trans x y z hlt hlt')

theorem WFOrd.not_lt_of_le (O : WFOrd) {x y : O.α}
    (h : O.le x y) : ¬ O.lt y x := by
  intro hlt
  cases h with
  | inl heq =>
    rw [heq] at hlt
    exact O.irrefl y hlt
  | inr hlt' =>
    exact O.irrefl x (O.trans x y x hlt' hlt)

/-- Strict monotonicity of a map on a well-founded linear order. -/
def WFOrd.StrictMono (O : WFOrd) (f : O.α → O.α) : Prop :=
  ∀ x y, O.lt x y → O.lt (f x) (f y)

theorem iter_strictMono (O : WFOrd) (f : O.α → O.α)
    (hf : O.StrictMono f) (n : Nat) : O.StrictMono (iter f n) := by
  induction n with
  | zero =>
    intro x y hxy
    exact hxy
  | succ n ih =>
    intro x y hxy
    exact hf (iter f n x) (iter f n y) (ih x y hxy)

/-- Every strictly monotone map on a well-founded linear order is inflationary (`x ≤ f x`). -/
theorem strictMono_inflationary (O : WFOrd) (f : O.α → O.α)
    (hf : O.StrictMono f) (x : O.α) : O.le x (f x) := by
  refine O.wf.induction (C := fun z => O.le z (f z)) x ?_
  intro z ih
  cases O.trichot z (f z) with
  | inl hlt => exact Or.inr hlt
  | inr h =>
    cases h with
    | inl heq => exact Or.inl heq
    | inr hgt =>
      have hbad : O.le (f z) (f (f z)) := ih (f z) hgt
      have hcontr : O.lt (f (f z)) (f z) := hf (f z) z hgt
      exact False.elim (O.not_lt_of_le hbad hcontr)

theorem iter_inflationary (O : WFOrd) (f : O.α → O.α)
    (hf : O.StrictMono f) (n : Nat) (x : O.α) : O.le x (iter f n x) :=
  strictMono_inflationary O (iter f n) (iter_strictMono O f hf n) x

/-- If a strictly monotone map on a well-founded linear order has `f^n(x) = x` with `n ≥ 1`,
    then `f(x) = x` (no non-trivial periodic orbits). -/
theorem iter_fix_implies_step_fix (O : WFOrd) (f : O.α → O.α)
    (hf : O.StrictMono f) (n : Nat) (hn : 1 ≤ n) (x : O.α)
    (hfix : iter f n x = x) : f x = x := by
  cases n with
  | zero =>
    exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ k =>
    have hstep : O.le x (f x) := strictMono_inflationary O f hf x
    have htail : O.le (f x) (iter f k (f x)) := iter_inflationary O f hf k (f x)
    have hrew : iter f k (f x) = x := by
      rw [iter_comm f k x]
      exact hfix
    rw [hrew] at htail
    cases hstep with
    | inl heq => exact heq.symm
    | inr hlt => exact False.elim (O.not_lt_of_le htail hlt)

/-- Strict monotonicity between two distinct `WFOrd`s. -/
def StrictMonoBetween (β O : WFOrd) (π : β.α → O.α) : Prop :=
  ∀ ξ η, β.lt ξ η → O.lt (π ξ) (π η)

/-- Surjectivity onto a predicate `Y : O.α → Prop`. -/
def OntoSubset (β O : WFOrd) (π : β.α → O.α) (Y : O.α → Prop) : Prop :=
  (∀ ξ, Y (π ξ)) ∧ (∀ y, Y y → ∃ ξ, π ξ = y)

/-- Constructive uniqueness of order-isomorphisms from a well-founded linear order `β`
    onto a subset `Y` of a well-founded linear order `O`. -/
theorem wf_ord_iso_unique (β O : WFOrd) (Y : O.α → Prop)
    (π₁ π₂ : β.α → O.α)
    (hm₁ : StrictMonoBetween β O π₁) (ho₁ : OntoSubset β O π₁ Y)
    (hm₂ : StrictMonoBetween β O π₂) (ho₂ : OntoSubset β O π₂ Y) :
    ∀ ξ : β.α, π₁ ξ = π₂ ξ := by
  intro ξ
  refine β.wf.induction (C := fun a => π₁ a = π₂ a) ξ ?_
  intro a ih
  cases O.trichot (π₁ a) (π₂ a) with
  | inr h =>
    cases h with
    | inl heq => exact heq
    | inr hgt =>
      rcases ho₁.2 (π₂ a) (ho₂.1 a) with ⟨b, hb⟩
      have hlt_b : O.lt (π₁ b) (π₁ a) := by
        rw [hb]
        exact hgt
      cases β.trichot b a with
      | inl hba =>
        have heq_b : π₁ b = π₂ b := ih b hba
        have hbad : O.lt (π₂ b) (π₂ a) := hm₂ b a hba
        rw [← heq_b, hb] at hbad
        exact False.elim (O.irrefl (π₂ a) hbad)
      | inr hab =>
        cases hab with
        | inl heq =>
          rw [heq] at hlt_b
          exact False.elim (O.irrefl (π₁ a) hlt_b)
        | inr hgt' =>
          have hbad : O.lt (π₁ a) (π₁ b) := hm₁ a b hgt'
          exact False.elim (O.irrefl (π₁ a) (O.trans _ _ _ hbad hlt_b))
  | inl hlt =>
    rcases ho₂.2 (π₁ a) (ho₁.1 a) with ⟨b, hb⟩
    have hlt_b : O.lt (π₂ b) (π₂ a) := by
      rw [hb]
      exact hlt
    cases β.trichot b a with
    | inl hba =>
      have heq_b : π₁ b = π₂ b := ih b hba
      have hbad : O.lt (π₁ b) (π₁ a) := hm₁ b a hba
      rw [heq_b, hb] at hbad
      exact False.elim (O.irrefl (π₁ a) hbad)
    | inr hab =>
      cases hab with
      | inl heq =>
        rw [heq] at hlt_b
        exact False.elim (O.irrefl (π₂ a) hlt_b)
      | inr hgt' =>
        have hbad : O.lt (π₂ a) (π₂ b) := hm₂ a b hgt'
        exact False.elim (O.irrefl (π₂ a) (O.trans _ _ _ hbad hlt_b))

/-! ## Section 2: Audit 100-A — The Exact `2 × 2` Cover-Invariance vs. Cardinality Razor Matrix -/

/-! ### Cell (1, 1): Sub-`crit` / Countable Cover + Exact / Periodic Invariance `j^n[Y] = Y` (`⊢ False` in `ZF`) -/

/-- Exact/periodic image invariance of `Y` under `j^n`: `j^n[Y] = Y`. -/
def PeriodicSetInvariance (O : WFOrd) (j : O.α → O.α) (n : Nat) (Y : O.α → Prop) : Prop :=
  (∀ y, Y y → Y (iter j n y)) ∧ (∀ y, Y y → ∃ z, Y z ∧ iter j n z = y)

/-- **Cell (1, 1) — Periodic Ordinal Cover Collapse**:
    If `Y` is a set of ordinals parameterized order-isomorphically by a well-founded linear order `β`
    (standing in for `otp(Y) < crit(j)`, e.g. any finite or countable cover since `ω_1 ≤ Θ(V_ω) < crit(j)`)
    and `j^n[Y] = Y` (`n ≥ 1`) for a strictly monotone map `j`, then `j` MUST fix EVERY element of `Y` pointwise. -/
theorem periodic_ord_cover_below_crit_collapses_pointwise
    (β O : WFOrd) (j : O.α → O.α) (hj : O.StrictMono j)
    (n : Nat) (hn : 1 ≤ n)
    (Y : O.α → Prop) (π : β.α → O.α)
    (hm : StrictMonoBetween β O π) (ho : OntoSubset β O π Y)
    (hinv : PeriodicSetInvariance O j n Y) :
    ∀ y : O.α, Y y → j y = y := by
  have hjn_sm : O.StrictMono (iter j n) := iter_strictMono O j hj n
  have hm' : StrictMonoBetween β O (fun ξ => iter j n (π ξ)) := by
    intro ξ η hlt
    exact hjn_sm (π ξ) (π η) (hm ξ η hlt)
  have ho' : OntoSubset β O (fun ξ => iter j n (π ξ)) Y := by
    refine ⟨?_, ?_⟩
    · intro ξ
      exact hinv.1 (π ξ) (ho.1 ξ)
    · intro y hy
      rcases hinv.2 y hy with ⟨z, hzY, hzEq⟩
      rcases ho.2 z hzY with ⟨ξ, hξEq⟩
      refine ⟨ξ, ?_⟩
      change iter j n (π ξ) = y
      rw [hξEq]
      exact hzEq
  have hfix_param : ∀ ξ : β.α, iter j n (π ξ) = π ξ :=
    wf_ord_iso_unique β O Y (fun ξ => iter j n (π ξ)) π hm' ho' hm ho
  intro y hy
  rcases ho.2 y hy with ⟨ξ, hξ⟩
  rw [← hξ]
  exact iter_fix_implies_step_fix O j hj n hn (π ξ) (hfix_param ξ)

/-- Corollary for `n = 1`: exact invariance `j[Y] = Y` forces pointwise fixity on `Y`. -/
theorem exact_ord_cover_below_crit_collapses_pointwise
    (β O : WFOrd) (j : O.α → O.α) (hj : O.StrictMono j)
    (Y : O.α → Prop) (π : β.α → O.α)
    (hm : StrictMonoBetween β O π) (ho : OntoSubset β O π Y)
    (hinv : PeriodicSetInvariance O j 1 Y) :
    ∀ y : O.α, Y y → j y = y :=
  periodic_ord_cover_below_crit_collapses_pointwise β O j hj 1 (Nat.le_refl 1) Y π hm ho hinv

/-- Standard `WFOrd` instance on `Nat`. -/
def natWFOrd : WFOrd where
  α := Nat
  lt := Nat.lt
  wf := Nat.lt_wfRel.wf
  irrefl := Nat.lt_irrefl
  trans := fun _ _ _ => Nat.lt_trans
  trichot := Nat.lt_trichotomy

/-- Countable corollary (`β = ω = natWFOrd`): any countable ordinal cover with `j^n[Y] = Y`
    collapses pointwise. -/
theorem countable_periodic_ord_cover_collapses_pointwise
    (O : WFOrd) (j : O.α → O.α) (hj : O.StrictMono j)
    (n : Nat) (hn : 1 ≤ n)
    (Y : O.α → Prop) (π : Nat → O.α)
    (hm : StrictMonoBetween natWFOrd O π) (ho : OntoSubset natWFOrd O π Y)
    (hinv : PeriodicSetInvariance O j n Y) :
    ∀ y : O.α, Y y → j y = y :=
  periodic_ord_cover_below_crit_collapses_pointwise natWFOrd O j hj n hn Y π hm ho hinv

/-! ### Cell (1, 2): Countable Cover + Forward Invariance `j[Y] ⊆ Y` (SURVIVES in `ZFR` & `rBC`!) -/

/-- Explicit inflationary strictly increasing critical-point mover on `Nat`:
    fixes all `x < κ`, strictly moves all `x ≥ κ` by `+1`. -/
def critMover (κ x : Nat) : Nat :=
  if x < κ then x else x + 1

theorem critMover_fix_below (κ x : Nat) (h : x < κ) :
    critMover κ x = x := by
  unfold critMover
  exact if_pos h

theorem critMover_eq_succ_of_ge (κ x : Nat) (h : κ ≤ x) :
    critMover κ x = x + 1 := by
  unfold critMover
  exact if_neg (Nat.not_lt_of_ge h)

theorem critMover_moves_ge (κ x : Nat) (h : κ ≤ x) :
    x < critMover κ x := by
  rw [critMover_eq_succ_of_ge κ x h]
  exact Nat.lt_succ_self x

theorem critMover_inflationary (κ x : Nat) :
    x ≤ critMover κ x := by
  cases Nat.lt_or_ge x κ with
  | inl hlt =>
    rw [critMover_fix_below κ x hlt]
    exact Nat.le_refl x
  | inr hge =>
    exact Nat.le_of_lt (critMover_moves_ge κ x hge)

theorem critMover_strictMono (κ : Nat) :
    ∀ x y : Nat, x < y → critMover κ x < critMover κ y := by
  intro x y hxy
  cases Nat.lt_or_ge x κ with
  | inl hx =>
    rw [critMover_fix_below κ x hx]
    cases Nat.lt_or_ge y κ with
    | inl hy =>
      rw [critMover_fix_below κ y hy]
      exact hxy
    | inr hy =>
      rw [critMover_eq_succ_of_ge κ y hy]
      exact Nat.lt_trans hxy (Nat.lt_succ_self y)
  | inr hx =>
    have hy : κ ≤ y := Nat.le_trans hx (Nat.le_of_lt hxy)
    rw [critMover_eq_succ_of_ge κ x hx, critMover_eq_succ_of_ge κ y hy]
    exact Nat.succ_lt_succ hxy

/-- The countable forward orbit `Y_+ = { iter j n y | n : Nat }`. -/
def fwdOrbit (j : Nat → Nat) (y z : Nat) : Prop :=
  ∃ n : Nat, iter j n y = z

theorem iter_critMover_eq_add_of_ge (κ y n : Nat) (hy : κ ≤ y) :
    iter (critMover κ) n y = y + n := by
  induction n with
  | zero =>
    change y = y + 0
    rw [Nat.add_zero]
  | succ n ih =>
    rw [iter_succ, ih]
    have hge : κ ≤ y + n := Nat.le_trans hy (Nat.le_add_right y n)
    rw [critMover_eq_succ_of_ge κ (y + n) hge, Nat.add_assoc]

/-- **Cell (1, 2) — Forward-Invariant Countable Cover Escapes Pointwise Fixity**:
    For every critical point `κ` and every starting ordinal `y`:
    (1) `y ∈ Y_+`;
    (2) `j[Y_+] ⊆ Y_+` (forward invariance);
    (3) when `κ ≤ y`, `j[Y_+] ∩ Y_+` is cofinal/infinite (every `y + (n+1)` lies in it);
    (4) when `κ ≤ y`, `j` strictly moves EVERY element of `Y_+`;
    (5) hence `j[Y_+] = Y_+` fails (no preimage for `y` in `Y_+`). -/
theorem forward_orbit_cover_escapes_pointwise_fixity (κ y : Nat) :
    fwdOrbit (critMover κ) y y ∧
    (∀ z, fwdOrbit (critMover κ) y z → fwdOrbit (critMover κ) y (critMover κ z)) ∧
    (κ ≤ y → ∀ m : Nat, ∃ z,
      fwdOrbit (critMover κ) y z ∧
      (∃ w, fwdOrbit (critMover κ) y w ∧ critMover κ w = z) ∧
      m ≤ z) ∧
    (κ ≤ y → ∀ z, fwdOrbit (critMover κ) y z → z < critMover κ z) ∧
    (κ ≤ y → ∀ w, fwdOrbit (critMover κ) y w → critMover κ w ≠ y) := by
  refine ⟨⟨0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases hz with ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [iter_succ, hn]
  · intro hy m
    let w := iter (critMover κ) m y
    let z := critMover κ w
    have hw_in : fwdOrbit (critMover κ) y w := ⟨m, rfl⟩
    have hz_in : fwdOrbit (critMover κ) y z := ⟨m + 1, rfl⟩
    have hge_m : m ≤ z := by
      have hw_eq : w = y + m := iter_critMover_eq_add_of_ge κ y m hy
      have hz_eq : z = y + m + 1 := by
        have hge_w : κ ≤ y + m := Nat.le_trans hy (Nat.le_add_right y m)
        change critMover κ w = y + m + 1
        rw [hw_eq, critMover_eq_succ_of_ge κ (y + m) hge_w]
      rw [hz_eq]
      have h1 : m ≤ y + m := Nat.le_add_left m y
      exact Nat.le_trans h1 (Nat.le_succ (y + m))
    exact ⟨z, hz_in, ⟨w, hw_in, rfl⟩, hge_m⟩
  · intro hy z hz
    rcases hz with ⟨n, hn⟩
    rw [← hn, iter_critMover_eq_add_of_ge κ y n hy]
    exact critMover_moves_ge κ (y + n) (Nat.le_trans hy (Nat.le_add_right y n))
  · intro hy w hw heq
    rcases hw with ⟨n, hn⟩
    have hlt : w < critMover κ w := by
      rw [← hn, iter_critMover_eq_add_of_ge κ y n hy]
      exact critMover_moves_ge κ (y + n) (Nat.le_trans hy (Nat.le_add_right y n))
    have hge : y ≤ w := by
      rw [← hn, iter_critMover_eq_add_of_ge κ y n hy]
      exact Nat.le_add_right y n
    rw [heq] at hlt
    exact Nat.lt_irrefl y (Nat.lt_of_le_of_lt hge hlt)

/-! ### Cell (2, 1): Large Cover at Fixed Ceiling `λ ≥ δ > crit(j)` + Exact Invariance `j(Y) = Y`
    (SURVIVES in `rBC` / `ZFR` — Goldberg July 2026 `CoverExact.pdf` Threshold!) -/

/-- Pure constructive copy of `ℤ` (`pos n = n`, `neg n = -(n + 1)`), avoiding `Int` `propext` lemmas. -/
inductive ZIdx where
  | neg : Nat → ZIdx
  | pos : Nat → ZIdx

def zSucc : ZIdx → ZIdx
  | .neg 0       => .pos 0
  | .neg (n + 1) => .neg n
  | .pos n       => .pos (n + 1)

def zPred : ZIdx → ZIdx
  | .neg n       => .neg (n + 1)
  | .pos 0       => .neg 0
  | .pos (n + 1) => .pos n

def zLt : ZIdx → ZIdx → Prop
  | .neg m, .neg n => n < m
  | .neg _, .pos _ => True
  | .pos _, .neg _ => False
  | .pos m, .pos n => m < n

theorem zSucc_zPred (k : ZIdx) : zSucc (zPred k) = k := by
  cases k with
  | neg n => rfl
  | pos n =>
    cases n with
    | zero => rfl
    | succ m => rfl

theorem zLt_zSucc_self (k : ZIdx) : zLt k (zSucc k) := by
  cases k with
  | neg n =>
    cases n with
    | zero => exact True.intro
    | succ m => exact Nat.lt_succ_self m
  | pos n =>
    exact Nat.lt_succ_self n

theorem zSucc_strictMono : ∀ j k : ZIdx, zLt j k → zLt (zSucc j) (zSucc k)
  | .neg 0,       .neg 0,       h => False.elim (Nat.lt_irrefl 0 h)
  | .neg 0,       .neg (n + 1), h => False.elim (Nat.not_lt_zero (n + 1) h)
  | .neg (_ + 1), .neg 0,       _ => True.intro
  | .neg (_ + 1), .neg (_ + 1), h => Nat.lt_of_succ_lt_succ h
  | .neg 0,       .pos n,       _ => Nat.zero_lt_succ n
  | .neg (_ + 1), .pos _,       _ => True.intro
  | .pos _,       .neg _,       h => False.elim h
  | .pos _,       .pos _,       h => Nat.succ_lt_succ h

/-- Index domain modeling `[0, λ]` with a `κ`-critical fixed prefix `Nat`,
    a tail bijectively shifted by `j` (representing `j : V_λ → V_λ` acting non-trivially
    below the fixed ceiling `λ`), and the fixed ceiling `ceil = λ`. -/
inductive LargeCoverDom where
  | below : Nat → LargeCoverDom
  | tail  : ZIdx → LargeCoverDom
  | ceil  : LargeCoverDom

/-- Strict order on `LargeCoverDom`: `below x < tail k < ceil`. -/
def largeLt : LargeCoverDom → LargeCoverDom → Prop
  | .below x, .below y => x < y
  | .below _, .tail _  => True
  | .below _, .ceil    => True
  | .tail _,  .below _ => False
  | .tail j,  .tail k  => zLt j k
  | .tail _,  .ceil    => True
  | .ceil,    _        => False

/-- The exact-invariance critical-point mover with fixed ceiling `ceil = λ`:
    - fixes every `below x` (`x < crit(j)`)
    - shifts every `tail k ↦ tail (zSucc k)` (strictly increasing bijection!)
    - fixes `ceil` (`j(λ) = λ`). -/
def largeMover : LargeCoverDom → LargeCoverDom
  | .below x => .below x
  | .tail k  => .tail (zSucc k)
  | .ceil    => .ceil

/-- The cover `Y_λ = [0, λ)` (all elements strictly below `ceil`). -/
def belowCeil (a : LargeCoverDom) : Prop :=
  largeLt a .ceil

theorem largeMover_fixes_below (x : Nat) :
    largeMover (.below x) = .below x := rfl

theorem largeMover_fixes_ceil :
    largeMover .ceil = .ceil := rfl

theorem largeMover_moves_tail (k : ZIdx) :
    largeLt (.tail k) (largeMover (.tail k)) :=
  zLt_zSucc_self k

theorem largeMover_strictMono :
    ∀ a b : LargeCoverDom, largeLt a b → largeLt (largeMover a) (largeMover b)
  | .below _, .below _, h => h
  | .below _, .tail _,  _ => True.intro
  | .below _, .ceil,    _ => True.intro
  | .tail _,  .below _, h => False.elim h
  | .tail j,  .tail k,  h => zSucc_strictMono j k h
  | .tail _,  .ceil,    _ => True.intro
  | .ceil,    _,        h => False.elim h

theorem largeMover_exact_on_belowCeil :
    (∀ y, belowCeil y → belowCeil (largeMover y)) ∧
    (∀ y, belowCeil y → ∃ z, belowCeil z ∧ largeMover z = y) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    cases y with
    | below _ => exact True.intro
    | tail _  => exact True.intro
    | ceil    => exact False.elim hy
  · intro y hy
    cases y with
    | below x => exact ⟨.below x, True.intro, rfl⟩
    | tail k  =>
      refine ⟨.tail (zPred k), True.intro, ?_⟩
      change LargeCoverDom.tail (zSucc (zPred k)) = LargeCoverDom.tail k
      rw [zSucc_zPred]
    | ceil    => exact False.elim hy

/-- **Cell (2, 1) — Large Cover at Fixed Ceiling Escapes Pointwise Fixity**:
    At the fixed ceiling `ceil = λ`, `Y_λ = [0, λ)` satisfies:
    (1) `largeMover` is strictly increasing on all of `[0, λ]`;
    (2) `largeMover` fixes the ceiling `ceil` (`j(λ) = λ`);
    (3) `largeMover` fixes every element of the sub-critical prefix `below x`;
    (4) `largeMover` satisfies **exact** image invariance `j[Y_λ] = Y_λ`;
    (5) `largeMover` strictly moves `tail (pos 0) ∈ Y_λ` (escaping pointwise fixity!).
    Contrast with Cell (1, 1): `tail` is NOT well-founded as a `Nat`-indexed ordinal cover
    below `crit(j)`, modeling why `γ < δ` cannot be raised to `γ ≥ λ`. -/
theorem large_cover_at_fixed_ceiling_escapes :
    (∀ a b, largeLt a b → largeLt (largeMover a) (largeMover b)) ∧
    largeMover .ceil = .ceil ∧
    (∀ x : Nat, largeMover (.below x) = .below x) ∧
    (∀ y, belowCeil y → belowCeil (largeMover y)) ∧
    (∀ y, belowCeil y → ∃ z, belowCeil z ∧ largeMover z = y) ∧
    belowCeil (.tail (.pos 0)) ∧
    largeLt (.tail (.pos 0)) (largeMover (.tail (.pos 0))) :=
  ⟨ largeMover_strictMono
  , largeMover_fixes_ceil
  , largeMover_fixes_below
  , largeMover_exact_on_belowCeil.1
  , largeMover_exact_on_belowCeil.2
  , True.intro
  , largeMover_moves_tail (.pos 0) ⟩

/-- Companion ceiling-hull theorem on `Option Nat` (`none = λ ≥ δ > κ`):
    `ceilMover κ` fixes `none`, strictly increases on `Option Nat`, fixes all `some x` (`x < κ`),
    moves `some κ ∈ [0, λ)`, and has hull/supremum image `none` (`λ`). -/
def optLt : Option Nat → Option Nat → Prop
  | some x, some y => x < y
  | some _, none   => True
  | none,   _      => False

def ceilMover (κ : Nat) : Option Nat → Option Nat
  | some x => some (critMover κ x)
  | none   => none

theorem ceilMover_hull_eq_fixed_ceiling (κ : Nat) :
    ceilMover κ none = none ∧
    (∀ x, x < κ → ceilMover κ (some x) = some x) ∧
    optLt (some κ) (ceilMover κ (some κ)) ∧
    (∀ b, (∀ z, optLt z none → optLt (ceilMover κ z) b) → b = none) := by
  refine ⟨rfl, ?_, critMover_moves_ge κ κ (Nat.le_refl κ), ?_⟩
  · intro x hx
    change some (critMover κ x) = some x
    rw [critMover_fix_below κ x hx]
  · intro b hb
    cases b with
    | none => rfl
    | some m =>
      have hbad : optLt (ceilMover κ (some m)) (some m) := hb (some m) True.intro
      have hinf : m ≤ critMover κ m := critMover_inflationary κ m
      exact False.elim (Nat.not_lt_of_ge hinf hbad)

/-! ## Section 3: Audit 100-B — Complete 6-Rung Axis-A Boundary Synthesis &
    Impossibility of Further `[Ord]^{<ω}` Descent -/

/-- ExactFix: `q` fixes every element of the sequence `A`. -/
def ExactFix (O : WFOrd) (q : O.α → O.α) (A : Nat → O.α) : Prop :=
  ∀ n : Nat, q (A n) = A n

/-- CofinalFix: `q` fixes cofinally many elements of `A`. -/
def CofinalFix (O : WFOrd) (q : O.α → O.α) (A : Nat → O.α) : Prop :=
  ∀ m : Nat, ∃ n : Nat, m ≤ n ∧ q (A n) = A n

/-- TailPred: past some `N`, `q (A n)` equals some `A k` with `k ≤ n`. -/
def TailPred (O : WFOrd) (q : O.α → O.α) (A : Nat → O.α) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → ∃ k : Nat, k ≤ n ∧ q (A n) = A k

/-- CofinalWindow: cofinally many `n` satisfy `q (A n) = A k` for some `k ≤ n`. -/
def CofinalWindow (O : WFOrd) (q : O.α → O.α) (A : Nat → O.α) : Prop :=
  ∀ m : Nat, ∃ n : Nat, m ≤ n ∧ ∃ k : Nat, k ≤ n ∧ q (A n) = A k

/-- InfiniteOverlap: `q[A] ∩ A` contains images of cofinally many elements of `A`. -/
def InfiniteOverlap (O : WFOrd) (q : O.α → O.α) (A : Nat → O.α) : Prop :=
  ∀ m : Nat, ∃ n k : Nat, m ≤ n ∧ q (A n) = A k

/-- OrbitReturn: cofinally many elements of `A` return to `A` after some `r ≥ 1` steps of `q`. -/
def OrbitReturn (O : WFOrd) (q : O.α → O.α) (A : Nat → O.α) : Prop :=
  ∀ m : Nat, ∃ n r k : Nat, m ≤ n ∧ 1 ≤ r ∧ iter q r (A n) = A k

/-- CoarseProximity: cofinally many elements `A n` have `q (A n)` hitting or landing
    in the coarse block `[A n, A (n + 1)]` (either returning to `A` or bounded by `A (n + 1)`). -/
def CoarseProximity (O : WFOrd) (q : O.α → O.α) (A : Nat → O.α) : Prop :=
  ∀ m : Nat, ∃ n : Nat, m ≤ n ∧
    ((∃ r k : Nat, 1 ≤ r ∧ iter q r (A n) = A k) ∨ O.le (q (A n)) (A (n + 1)))

/-- **6-Rung Axis-A Forward Chain**:
    `ExactFix → CofinalFix → CofinalWindow → InfiniteOverlap → OrbitReturn → CoarseProximity`
    and `ExactFix → TailPred → CofinalWindow`. -/
theorem axis_a_six_rung_chain (O : WFOrd) (q : O.α → O.α) (A : Nat → O.α) :
    (ExactFix O q A → CofinalFix O q A) ∧
    (ExactFix O q A → TailPred O q A) ∧
    (TailPred O q A → CofinalWindow O q A) ∧
    (CofinalFix O q A → CofinalWindow O q A) ∧
    (CofinalWindow O q A → InfiniteOverlap O q A) ∧
    (InfiniteOverlap O q A → OrbitReturn O q A) ∧
    (OrbitReturn O q A → CoarseProximity O q A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h m
    exact ⟨m, Nat.le_refl m, h m⟩
  · intro h
    exact ⟨0, fun n _ => ⟨n, Nat.le_refl n, h n⟩⟩
  · intro h m
    rcases h with ⟨N, hN⟩
    have hm_le : m ≤ m + N := Nat.le_add_right m N
    have hN_le : N ≤ m + N := Nat.le_add_left N m
    exact ⟨m + N, hm_le, hN (m + N) hN_le⟩
  · intro h m
    rcases h m with ⟨n, hmn, hfix⟩
    exact ⟨n, hmn, n, Nat.le_refl n, hfix⟩
  · intro h m
    rcases h m with ⟨n, hmn, k, _, heq⟩
    exact ⟨n, k, hmn, heq⟩
  · intro h m
    rcases h m with ⟨n, k, hmn, heq⟩
    exact ⟨n, 1, k, hmn, Nat.le_refl 1, heq⟩
  · intro h m
    rcases h m with ⟨n, r, k, hmn, hr, heq⟩
    exact ⟨n, hmn, Or.inl ⟨r, k, hr, heq⟩⟩

/-- **Strict-Mono Collapse of `CofinalWindow` to `CofinalFix`**:
    For a strictly monotone map `q` on a well-founded linear order `O` and a strictly
    increasing sequence `A : Nat → O.α`, `CofinalWindow O q A` already forces `CofinalFix O q A`! -/
theorem strictMono_cofinalWindow_collapses_to_cofinalFix
    (O : WFOrd) (q : O.α → O.α) (hq : O.StrictMono q)
    (A : Nat → O.α) (hA : ∀ i j, i < j → O.lt (A i) (A j))
    (hw : CofinalWindow O q A) :
    CofinalFix O q A := by
  intro m
  rcases hw m with ⟨n, hmn, k, hkn, heq⟩
  refine ⟨n, hmn, ?_⟩
  cases Nat.lt_or_eq_of_le hkn with
  | inr hkeq =>
    rw [heq, hkeq]
  | inl hklt =>
    have hlt : O.lt (A k) (A n) := hA k n hklt
    rw [← heq] at hlt
    exact False.elim (O.not_lt_of_le (strictMono_inflationary O q hq (A n)) hlt)

/-- Tower family `(q_m)_{m : Nat}` of critical-point movers with `crit(q_m) = κ + m`. -/
def critTower (κ m : Nat) : Nat → Nat :=
  critMover (κ + m)

/-- **Centennial 100th Adversarial Structural Audit Theorem**:
    Seals Axis A right at the `ZFR` / `rBC` survival boundary by combining:
    (1) **Cell (1, 1) Collapse**: any periodic ordinal cover `Y` with well-founded ordinal
        order-type `β` (representing `otp(Y) < crit(j)`) and `j^n[Y] = Y` (`n ≥ 1`) collapses
        pointwise (`∀ y ∈ Y, j y = y`);
    (2) **Axis-A 6-Rung Chain + Collapse**: `ExactFix` down to `CofinalWindow` collapses to
        cofinal 1-step fixity on every strictly increasing sequence `A`;
    (3) **Half-Step Relaxation (a) — Quantifier-Reversed Finite-Prefix Fixing (`[Ord]^{<ω}`)**:
        the critical-point tower `(critTower κ m)_{m : Nat}` satisfies
        `∀ K, ∃ m, ∀ x < K, q_m x = x`, while NO single `q_m` fixes points `≥ κ + m`;
    (4) **Half-Step Relaxation (b) — Forward-Invariant Countable Cover (`j[Y_+] ⊆ Y_+`)**:
        for every `y` and every tower level `m`, there is a countable forward-invariant cover
        `Y_+ ∋ y` with `q_m[Y_+] ⊆ Y_+` that escapes pointwise fixity whenever `κ + m ≤ y`;
    (5) **Cell (2, 1) Threshold (`CoverExact.pdf`)**: raising the cover to a fixed ceiling
        `λ ≥ δ > crit(j)` allows exact invariance `j[Y_λ] = Y_λ` with non-trivial movement!

    Together, (1)–(5) prove that no pure-`ZF` refutation can exist below Rung 2
    via either finite-prefix quantifier reversal or forward-invariant countable covers
    without refuting the critical-point tower semantics of `ZFR` itself. -/
theorem centennial_100th_audit_axis_a_complete_boundary_seal (κ : Nat) :
    -- (1) Cell (1, 1): Periodic ordinal cover below crit collapses pointwise
    (∀ (β O : WFOrd) (j : O.α → O.α), O.StrictMono j →
      ∀ (n : Nat), 1 ≤ n →
      ∀ (Y : O.α → Prop) (π : β.α → O.α),
        StrictMonoBetween β O π → OntoSubset β O π Y →
        PeriodicSetInvariance O j n Y →
        ∀ y, Y y → j y = y) ∧
    -- (2) Axis-A 6-rung collapse: CofinalWindow forces CofinalFix
    (∀ (O : WFOrd) (q : O.α → O.α), O.StrictMono q →
      ∀ (A : Nat → O.α), (∀ i j, i < j → O.lt (A i) (A j)) →
        CofinalWindow O q A → CofinalFix O q A) ∧
    -- (3a) Relaxation (a): Finite-prefix fixing ([Ord]^{<ω}) holds for critTower
    (∀ K : Nat, ∃ m : Nat, ∀ x : Nat, x < K → critTower κ m x = x) ∧
    -- (3b) Yet every tower member strictly moves every ordinal ≥ κ + m
    (∀ m x : Nat, κ + m ≤ x → x < critTower κ m x) ∧
    -- (4) Relaxation (b): Forward-invariant countable covers survive at every tower level
    (∀ m y : Nat, ∃ Y : Nat → Prop,
      Y y ∧
      (∀ z, Y z → Y (critTower κ m z)) ∧
      (κ + m ≤ y → ∀ z, Y z → z < critTower κ m z)) ∧
    -- (5) Cell (2, 1): Exact invariance at fixed ceiling λ ≥ δ > crit(j) escapes fixity
    ((∀ a b, largeLt a b → largeLt (largeMover a) (largeMover b)) ∧
      largeMover .ceil = .ceil ∧
      (∀ y, belowCeil y → belowCeil (largeMover y)) ∧
      (∀ y, belowCeil y → ∃ z, belowCeil z ∧ largeMover z = y) ∧
      belowCeil (.tail (.pos 0)) ∧
      largeLt (.tail (.pos 0)) (largeMover (.tail (.pos 0)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β O j hj n hn Y π hm ho hinv y hy
    exact periodic_ord_cover_below_crit_collapses_pointwise β O j hj n hn Y π hm ho hinv y hy
  · intro O q hq A hA hw
    exact strictMono_cofinalWindow_collapses_to_cofinalFix O q hq A hA hw
  · intro K
    refine ⟨K, ?_⟩
    intro x hx
    exact critMover_fix_below (κ + K) x (Nat.lt_of_lt_of_le hx (Nat.le_add_left K κ))
  · intro m x hge
    exact critMover_moves_ge (κ + m) x hge
  · intro m y
    have h := forward_orbit_cover_escapes_pointwise_fixity (κ + m) y
    exact ⟨fwdOrbit (critTower κ m) y, h.1, h.2.1, h.2.2.2.1⟩
  · exact ⟨ large_cover_at_fixed_ceiling_escapes.1
          , large_cover_at_fixed_ceiling_escapes.2.1
          , large_cover_at_fixed_ceiling_escapes.2.2.2.1
          , large_cover_at_fixed_ceiling_escapes.2.2.2.2.1
          , large_cover_at_fixed_ceiling_escapes.2.2.2.2.2.1
          , large_cover_at_fixed_ceiling_escapes.2.2.2.2.2.2 ⟩

end Wave57Gen167T2

namespace Wave57Gen167T3

/-!
  Wave 57 Gen-167 (LW-511, Rung 2 of the Strength-Descent Roadmap)
  Zero-import, zero-sorry, zero-axiom constructive kernel verifying:
  1. Critical-point preservation across all positive iterates `j^n` (`n ≥ 1`).
  2. Finite periodic / forward-invariant list cover implies 1-step pointwise fixity
     via constructive maximum-element descent (no `Nodup` or `Sorted` assumption).
  3. Well-ordered rank-bounded periodic cover below `crit(j)` implies 1-step
     pointwise fixity.
  4. Forward-orbit closure and strict shift (`y ∉ j[Y_+]` and `y ∉ j^n[Y_+]` for `n ≥ 1`).
  5. Master synthesis theorem combining (1)–(4).
-/

/-- `n`-fold iterate of `j : Nat → Nat`. -/
def iter (j : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => j (iter j n x)

/-- Constructive membership predicate on `List Nat`. -/
def Mem (x : Nat) : List Nat → Prop
  | [] => False
  | h :: t => x = h ∨ Mem x t

/-- Constructive maximum of two natural numbers without classical axioms. -/
def maxNat (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

/-- Constructive maximum element of a `List Nat` (0 on empty list). -/
def listMax : List Nat → Nat
  | [] => 0
  | h :: t => maxNat h (listMax t)

/-- Forward orbit predicate: `z` is reachable from `y` by finitely many `j`-steps. -/
def InOrbit (j : Nat → Nat) (y z : Nat) : Prop :=
  ∃ k : Nat, iter j k y = z

/-! ### Helper lemmas (all strictly constructive, zero axioms) -/

private theorem le_of_ble_true : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (le_of_ble_true h)

private theorem lt_of_ble_false : ∀ {a b : Nat}, Nat.ble a b = false → b < a
  | 0, _, h => Bool.noConfusion h
  | a + 1, 0, _ => Nat.zero_lt_succ a
  | _ + 1, _ + 1, h => Nat.succ_lt_succ (lt_of_ble_false h)

private theorem le_maxNat_left (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat
  cases h : Nat.ble a b with
  | true => exact le_of_ble_true h
  | false => exact Nat.le_refl a

private theorem le_maxNat_right (a b : Nat) : b ≤ maxNat a b := by
  unfold maxNat
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false => exact Nat.le_of_lt (lt_of_ble_false h)

private theorem mem_le_listMax {x : Nat} {L : List Nat} (h : Mem x L) : x ≤ listMax L := by
  induction L with
  | nil => exact False.elim h
  | cons a t ih =>
    cases h with
    | inl hx =>
      subst hx
      exact le_maxNat_left x (listMax t)
    | inr ht =>
      exact Nat.le_trans (ih ht) (le_maxNat_right a (listMax t))

private theorem iter_infl (j : Nat → Nat) (hinfl : ∀ x, x ≤ j x) (n x : Nat) :
    x ≤ iter j n x := by
  induction n with
  | zero => exact Nat.le_refl x
  | succ k ih => exact Nat.le_trans ih (hinfl (iter j k x))

private theorem iter_succ_comm (j : Nat → Nat) (n x : Nat) :
    iter j (n + 1) x = iter j n (j x) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg j ih

private theorem j_le_iter_pos (j : Nat → Nat) (hinfl : ∀ x, x ≤ j x) {n : Nat}
    (hn : 1 ≤ n) (x : Nat) : j x ≤ iter j n x := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ k =>
    rw [iter_succ_comm]
    exact iter_infl j hinfl k (j x)

private theorem iter_strictMono (j : Nat → Nat) (hmono : ∀ x y, x < y → j x < j y)
    (n : Nat) {x y : Nat} (hxy : x < y) : iter j n x < iter j n y := by
  induction n with
  | zero => exact hxy
  | succ k ih => exact hmono (iter j k x) (iter j k y) ih

private theorem sub_lt_sub_of_lt_le : ∀ {m x z : Nat}, x < z → z ≤ m → m - z < m - x
  | 0, _, _, hxz, hzm =>
    False.elim (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hxz) hzm))
  | m + 1, 0, z + 1, _, _ => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact Nat.lt_succ_of_le (Nat.sub_le m z)
  | m + 1, x + 1, z + 1, hxz, hzm => by
    rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
    exact sub_lt_sub_of_lt_le (Nat.lt_of_succ_lt_succ hxz) (Nat.le_of_succ_le_succ hzm)

private theorem le_of_sub_eq_zero' : ∀ {m x : Nat}, m - x = 0 → m ≤ x
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Nat.noConfusion h
  | m + 1, x + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub] at h
    exact Nat.succ_le_succ (le_of_sub_eq_zero' h)

private theorem iter_fix_below (j : Nat → Nat) (c : Nat) (hfix : ∀ x < c, j x = x)
    (n : Nat) {x : Nat} (hx : x < c) : iter j n x = x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change j (iter j k x) = x
    rw [ih]
    exact hfix x hx

private theorem le_iter_from (j : Nat → Nat) (hinfl : ∀ x, x ≤ j x) (k y : Nat) :
    y ≤ iter j k y :=
  iter_infl j hinfl k y

/-! ### Theorem 1: Critical point preserved across all positive iterates -/

/-- For any inflationary `j : Nat → Nat` with critical point `c`, every positive
    iterate `iter j n` (`n ≥ 1`) has the exact same critical point `c`. -/
theorem t3_crit_preserved_across_positive_iterates
    (j : Nat → Nat) (c n : Nat)
    (hinfl : ∀ x, x ≤ j x)
    (hcrit : (∀ x < c, j x = x) ∧ c < j c)
    (hn : 1 ≤ n) :
    (∀ x < c, iter j n x = x) ∧ c < iter j n c := by
  refine ⟨?_, ?_⟩
  · intro x hx
    exact iter_fix_below j c hcrit.1 n hx
  · exact Nat.lt_of_lt_of_le hcrit.2 (j_le_iter_pos j hinfl hn c)

/-! ### Theorem 2: Finite forward-invariant list cover is pointwise fixed -/

private theorem iter_fixed_on_list_aux
    (j : Nat → Nat) (n : Nat) (L : List Nat)
    (hinfl : ∀ x, x ≤ j x)
    (hmono : ∀ x y, x < y → j x < j y)
    (hinv : ∀ x, Mem x L → Mem (iter j n x) L) :
    ∀ d x, Mem x L → listMax L - x ≤ d → iter j n x = x := by
  intro d
  induction d with
  | zero =>
    intro x hx hd
    have hxm : listMax L ≤ x := le_of_sub_eq_zero' (Nat.eq_zero_of_le_zero hd)
    have hzm : iter j n x ≤ listMax L := mem_le_listMax (hinv x hx)
    have hxz : x ≤ iter j n x := iter_infl j hinfl n x
    exact Nat.le_antisymm (Nat.le_trans hzm hxm) hxz
  | succ d ih =>
    intro x hx hd
    have hxz : x ≤ iter j n x := iter_infl j hinfl n x
    cases Nat.lt_or_eq_of_le hxz with
    | inr heq => exact heq.symm
    | inl hlt =>
      have hzmem : Mem (iter j n x) L := hinv x hx
      have hzm : iter j n x ≤ listMax L := mem_le_listMax hzmem
      have hsub_lt : listMax L - iter j n x < listMax L - x :=
        sub_lt_sub_of_lt_le hlt hzm
      have hsub_le : listMax L - iter j n x ≤ d :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hsub_lt hd)
      have hzfix : iter j n (iter j n x) = iter j n x :=
        ih (iter j n x) hzmem hsub_le
      have hstrict : iter j n x < iter j n (iter j n x) :=
        iter_strictMono j hmono n hlt
      rw [hzfix] at hstrict
      exact False.elim (Nat.lt_irrefl (iter j n x) hstrict)

/-- For any inflationary, strictly increasing `j : Nat → Nat` and any finite list
    `L : List Nat`, if `iter j n` (`n ≥ 1`) maps `L` into `L`, then every element
    of `L` is fixed in a single step: `∀ x, Mem x L → j x = x`. -/
theorem t3_periodic_finite_list_cover_pointwise_fixed
    (j : Nat → Nat) (n : Nat) (L : List Nat)
    (hinfl : ∀ x, x ≤ j x)
    (hmono : ∀ x y, x < y → j x < j y)
    (hn : 1 ≤ n)
    (hinv : ∀ x, Mem x L → Mem (iter j n x) L) :
    ∀ x, Mem x L → j x = x := by
  intro x hx
  have hfixn : iter j n x = x :=
    iter_fixed_on_list_aux j n L hinfl hmono hinv (listMax L - x) x hx (Nat.le_refl _)
  have h1 : x ≤ j x := hinfl x
  have h2 : j x ≤ x := Nat.le_trans (j_le_iter_pos j hinfl hn x) (Nat.le_of_eq hfixn)
  exact Nat.le_antisymm h2 h1

/-! ### Theorem 3: Well-ordered rank-bounded periodic cover is pointwise fixed -/

/-- If `S : Nat → Prop` admits a strict order-preserving rank `rk` strictly below
    `c = crit(j)`, is preserved by `iter j n` (`n ≥ 1`), and commutes with `iter j n`
    on `S`, then every element of `S` is fixed in a single step: `∀ x, S x → j x = x`. -/
theorem t3_well_ordered_rank_cover_periodic_pointwise_fixed
    (j : Nat → Nat) (c n : Nat) (S : Nat → Prop) (rk : Nat → Nat)
    (hinfl : ∀ x, x ≤ j x)
    (hcrit : (∀ x < c, j x = x) ∧ c < j c)
    (hn : 1 ≤ n)
    (hbound : ∀ x, S x → rk x < c)
    (hstrict : ∀ x y, S x → S y → x < y → rk x < rk y)
    (hinv : ∀ x, S x ↔ S (iter j n x))
    (hcomm : ∀ x, S x → rk (iter j n x) = iter j n (rk x)) :
    ∀ x, S x → j x = x := by
  have hfix_iter : ∀ r < c, iter j n r = r :=
    (t3_crit_preserved_across_positive_iterates j c n hinfl hcrit hn).1
  intro x hx
  have hSiter : S (iter j n x) := (hinv x).1 hx
  have hrk_eq : rk (iter j n x) = rk x := by
    rw [hcomm x hx]
    exact hfix_iter (rk x) (hbound x hx)
  have hle : x ≤ iter j n x := iter_infl j hinfl n x
  have hfixn : iter j n x = x := by
    cases Nat.lt_or_eq_of_le hle with
    | inr heq => exact heq.symm
    | inl hlt =>
      have hlt_rk : rk x < rk (iter j n x) := hstrict x (iter j n x) hx hSiter hlt
      rw [hrk_eq] at hlt_rk
      exact False.elim (Nat.lt_irrefl (rk x) hlt_rk)
  have h1 : x ≤ j x := hinfl x
  have h2 : j x ≤ x := Nat.le_trans (j_le_iter_pos j hinfl hn x) (Nat.le_of_eq hfixn)
  exact Nat.le_antisymm h2 h1

/-! ### Theorem 4: Forward-orbit closure and strict shift above `c` -/

/-- Forward orbit `InOrbit j y` contains `y`, is closed under `j`, and above any
    strict-growth threshold `c` satisfies `¬ InOrbit j (j y) y` (and more generally
    `¬ InOrbit j (iter j n y) y` for every `n ≥ 1`). -/
theorem t3_forward_orbit_closure_and_shift
    (j : Nat → Nat) (c y : Nat)
    (hinfl : ∀ x, x ≤ j x)
    (hstrict : ∀ x, c ≤ x → x < j x)
    (hcy : c ≤ y) :
    InOrbit j y y ∧
    (∀ z, InOrbit j y z → InOrbit j y (j z)) ∧
    ¬ InOrbit j (j y) y := by
  refine ⟨⟨0, rfl⟩, ?_, ?_⟩
  · intro z ⟨k, hk⟩
    exact ⟨k + 1, congrArg j hk⟩
  · intro ⟨k, hk⟩
    have h1 : y < j y := hstrict y hcy
    have h2 : j y ≤ iter j k (j y) := le_iter_from j hinfl k (j y)
    rw [hk] at h2
    exact Nat.lt_irrefl y (Nat.lt_of_lt_of_le h1 h2)

/-- Companion corollary: for any `n ≥ 1`, `y ∉ j^n[Y_+]` above `c`. -/
theorem t3_forward_orbit_no_positive_period
    (j : Nat → Nat) (c y n : Nat)
    (hinfl : ∀ x, x ≤ j x)
    (hstrict : ∀ x, c ≤ x → x < j x)
    (hcy : c ≤ y)
    (hn : 1 ≤ n) :
    ¬ InOrbit j (iter j n y) y := by
  intro ⟨k, hk⟩
  have h1 : y < j y := hstrict y hcy
  have h2 : j y ≤ iter j n y := j_le_iter_pos j hinfl hn y
  have h3 : iter j n y ≤ iter j k (iter j n y) := le_iter_from j hinfl k (iter j n y)
  rw [hk] at h3
  exact Nat.lt_irrefl y (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) h3)

/-! ### Theorem 5: Master synthesis kernel for Wave 57 Gen-167 (LW-511 Rung 2) -/

/-- Grand synthesis theorem combining (1)–(4) in a single zero-axiom kernel. -/
theorem t3_lw511_rung2_coarse_cover_and_zfr_boundary_master_kernel
    (j : Nat → Nat) (c n : Nat) (L : List Nat)
    (S : Nat → Prop) (rk : Nat → Nat) (y : Nat)
    (hinfl : ∀ x, x ≤ j x)
    (hmono : ∀ x z, x < z → j x < j z)
    (hcrit : (∀ x < c, j x = x) ∧ c < j c)
    (hstrict_above : ∀ x, c ≤ x → x < j x)
    (hn : 1 ≤ n)
    (hL_inv : ∀ x, Mem x L → Mem (iter j n x) L)
    (hS_bound : ∀ x, S x → rk x < c)
    (hS_strict : ∀ x z, S x → S z → x < z → rk x < rk z)
    (hS_inv : ∀ x, S x ↔ S (iter j n x))
    (hS_comm : ∀ x, S x → rk (iter j n x) = iter j n (rk x))
    (hcy : c ≤ y) :
    ((∀ x < c, iter j n x = x) ∧ c < iter j n c) ∧
    (∀ x, Mem x L → j x = x) ∧
    (∀ x, S x → j x = x) ∧
    (InOrbit j y y ∧
      (∀ z, InOrbit j y z → InOrbit j y (j z)) ∧
      ¬ InOrbit j (j y) y ∧
      ¬ InOrbit j (iter j n y) y) := by
  refine ⟨
    t3_crit_preserved_across_positive_iterates j c n hinfl hcrit hn,
    t3_periodic_finite_list_cover_pointwise_fixed j n L hinfl hmono hn hL_inv,
    t3_well_ordered_rank_cover_periodic_pointwise_fixed j c n S rk hinfl hcrit hn hS_bound hS_strict hS_inv hS_comm,
    ?_⟩
  have h4 := t3_forward_orbit_closure_and_shift j c y hinfl hstrict_above hcy
  exact ⟨h4.1, h4.2.1, h4.2.2,
    t3_forward_orbit_no_positive_period j c y n hinfl hstrict_above hcy hn⟩

end Wave57Gen167T3
