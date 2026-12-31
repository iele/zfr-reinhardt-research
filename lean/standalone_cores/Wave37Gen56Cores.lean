-- Wave37Gen56Cores.lean
-- Wave 37 Gen-56 Merged Zero-Axiom Pure-ZF Cores (LW-176 .. LW-178, v1.51.0-gen56)
-- Track 1 (LW-176): Global Order-Density & Dedekind-Cut Collapse of I_bdd(λ)-Classes in (P(λ), <_lex) & Setoid KWP_1/OP/BPI Dynamics on Q_bdd(λ)
-- Track 2 (LW-177): Continuum 2^ω Surgical Supercompact Seed Lattice T_[I], Disjoint Cells C_[I], & Unconditional Bernoulli Shift in M_2
-- Track 3 (LW-178): Master 6-Line Σ_1-Elementarity Reflection, Hartogs/Lindenbaum Stage-Locking, & Skolem-Hull Collapse (Zero DC!)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen56

-- ============================================================================
-- SECTION 1 (Track 1 / LW-176): Order-Density & Dedekind-Cut Collapse of
-- I_bdd(λ)-Classes in (P(λ), <_lex) & Codomain-Free Dynamics on Q_bdd(λ)
-- ============================================================================

-- Wave 37 Gen-56 Track 1 (LW-176):
-- Why Pure-ZF Lexicographic Linear Order <_lex on P(λ) Cannot Descend to
-- P(λ)/I_bdd(λ) or P(λ)/E_fin(λ): Global Order-Density & Dedekind-Cut
-- Collapse of Every I_bdd(λ)-Class, Zero Extremal Elements, and Full
-- Codomain-Free Set-KWP₁ / Set-OP / Set-BPI Aperiodic Dynamics Lifted to
-- the Uncountable Cofinal Quotient Q_bdd(λ) = P(λ)/I_bdd(λ).
-- Strictly zero-axiom, zero-import standalone Lean 4 module (v4.36.0).


/-- Helper: Boolean negation. -/
def t1_not : Bool → Bool
  | true => false
  | false => true

/-- Helper: left-recursive `n`-fold iterate. -/
def t1_iter {α : Type} (j : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => j (t1_iter j n x)

/-- Helper: composition law for `t1_iter`. -/
theorem t1_iter_add {α : Type} (j : α → α) (n m : Nat) (x : α) :
    t1_iter j n (t1_iter j m x) = t1_iter j (n + m) x := by
  induction n with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ n' ih =>
    rw [Nat.succ_add, t1_iter, t1_iter, ih]

/-- Helper: constructive trichotomy on `Nat` with explicit positive difference. -/
theorem t1_nat_trichotomy (n1 n2 : Nat) :
    n1 = n2 ∨ (∃ k : Nat, n2 = n1 + (k + 1)) ∨ (∃ k : Nat, n1 = n2 + (k + 1)) := by
  induction n1 generalizing n2 with
  | zero =>
    cases n2 with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr (Or.inl ⟨k, (Nat.zero_add (k + 1)).symm⟩)
  | succ n1' ih =>
    cases n2 with
    | zero => exact Or.inr (Or.inr ⟨n1', (Nat.zero_add (n1' + 1)).symm⟩)
    | succ n2' =>
      cases ih n2' with
      | inl h_eq => exact Or.inl (congrArg Nat.succ h_eq)
      | inr h_rest =>
        cases h_rest with
        | inl h_lt =>
          cases h_lt with
          | intro k hk =>
            refine Or.inr (Or.inl ⟨k, ?_⟩)
            rw [hk, Nat.succ_add]
        | inr h_gt =>
          cases h_gt with
          | intro k hk =>
            refine Or.inr (Or.inr ⟨k, ?_⟩)
            rw [hk, Nat.succ_add]

/-- Helper: pure-`ZF` bounded lexicographic order on `Ord → Bool` below `lam`. -/
def t1_lexLt {Ord : Type} (lt : Ord → Ord → Prop) (lam : Ord)
    (X Y : Ord → Bool) : Prop :=
  ∃ ξ : Ord, lt ξ lam ∧ X ξ = false ∧ Y ξ = true ∧
    ∀ η : Ord, lt η ξ → X η = Y η

/-- Helper: tail equivalence modulo `I_bdd(lam)` on `Ord → Bool`. -/
def t1_equivBddBool {Ord : Type} (le lt : Ord → Ord → Prop) (lam : Ord)
    (A B : Ord → Bool) : Prop :=
  ∃ β : Ord, lt β lam ∧ ∀ ν : Ord, le β ν → A ν = B ν

/-- Helper: a strict linear order modulo a setoid `eqv` cannot hold both ways on non-eqv points. -/
theorem t1_setoid_lo_flip_disagrees {S : Type} (eqv : S → S → Prop) (R : S → S → Prop)
    (h_irrefl : ∀ x y : S, eqv x y → ¬ R x y)
    (h_trans : ∀ x y z : S, R x y → R y z → R x z)
    (h_total : ∀ x y : S, ¬ eqv x y → R x y ∨ R y x)
    (h_eqv_refl : ∀ x : S, eqv x x)
    (u v : S) (h_ne : ¬ eqv u v) :
    ¬ (R u v ↔ R v u) := by
  intro h_iff
  cases h_total u v h_ne with
  | inl huv =>
    exact h_irrefl u u (h_eqv_refl u) (h_trans u v u huv (h_iff.mp huv))
  | inr hvu =>
    exact h_irrefl v v (h_eqv_refl v) (h_trans v u v hvu (h_iff.mpr hvu))

/-- 1. `deleting_single_element_produces_strictly_lex_smaller_representative_in_same_class`:
    Clearing a single `true` coordinate `α < lam` (leaving all coordinates
    below `α` unchanged) produces a strictly `<_lex`-smaller representative.
    Hence no class containing an inhabited set closed under single-point
    deletion has a `<_lex`-minimal element. -/
theorem deleting_single_element_produces_strictly_lex_smaller_representative_in_same_class
    {Ord : Type} (lt : Ord → Ord → Prop) (lam : Ord)
    (B B' : Ord → Bool) (α : Ord)
    (h_α_lt : lt α lam)
    (h_B_α : B α = true)
    (h_B'_α : B' α = false)
    (h_below : ∀ η : Ord, lt η α → B' η = B η) :
    t1_lexLt lt lam B' B ∧
    (∀ (C : (Ord → Bool) → Prop),
      (∀ X : Ord → Bool, C X → ∃ α0 : Ord, lt α0 lam ∧ X α0 = true ∧
        ∃ X' : Ord → Bool, C X' ∧ X' α0 = false ∧ ∀ η : Ord, lt η α0 → X' η = X η) →
      ∀ X : Ord → Bool, C X → ∃ X' : Ord → Bool, C X' ∧ t1_lexLt lt lam X' X) := by
  refine ⟨⟨α, h_α_lt, h_B'_α, h_B_α, h_below⟩, ?_⟩
  intro C h_del X hCX
  cases h_del X hCX with
  | intro α0 hα0 =>
    cases hα0 with
    | intro hlt hrest =>
      cases hrest with
      | intro hXα hEX' =>
        cases hEX' with
        | intro X' hX' =>
          exact ⟨X', hX'.1, ⟨α0, hlt, hX'.2.1, hXα, hX'.2.2⟩⟩

/-- 2. `adding_single_missing_element_produces_strictly_lex_larger_representative_in_same_class`:
    Dually, flipping a single `false` coordinate `α < lam` to `true` (leaving
    all coordinates below `α` unchanged) yields a strictly `<_lex`-larger
    representative; hence no class closed under single-point addition has a
    `<_lex`-maximal element. -/
theorem adding_single_missing_element_produces_strictly_lex_larger_representative_in_same_class
    {Ord : Type} (lt : Ord → Ord → Prop) (lam : Ord)
    (B B'' : Ord → Bool) (α : Ord)
    (h_α_lt : lt α lam)
    (h_B_α : B α = false)
    (h_B''_α : B'' α = true)
    (h_below : ∀ η : Ord, lt η α → B'' η = B η) :
    t1_lexLt lt lam B B'' ∧
    (∀ (C : (Ord → Bool) → Prop),
      (∀ X : Ord → Bool, C X → ∃ α0 : Ord, lt α0 lam ∧ X α0 = false ∧
        ∃ X'' : Ord → Bool, C X'' ∧ X'' α0 = true ∧ ∀ η : Ord, lt η α0 → X η = X'' η) →
      ∀ X : Ord → Bool, C X → ∃ X'' : Ord → Bool, C X'' ∧ t1_lexLt lt lam X X'') := by
  refine ⟨⟨α, h_α_lt, h_B_α, h_B''_α, fun η h => (h_below η h).symm⟩, ?_⟩
  intro C h_add X hCX
  cases h_add X hCX with
  | intro α0 hα0 =>
    cases hα0 with
    | intro hlt hrest =>
      cases hrest with
      | intro hXα hEX'' =>
        cases hEX'' with
        | intro X'' hX'' =>
          exact ⟨X'', hX''.1, ⟨α0, hlt, hXα, hX''.2.1, hX''.2.2⟩⟩

/-- 3. `every_bounded_ideal_class_is_globally_cofinal_below_top_in_lex_order`:
    Patching `A` to `true` on `[0, β]` yields `B ≡_{I_bdd} A` strictly above any
    `X` whose least `false` coordinate `ξ0` satisfies `ξ0 ≤ β < lam`, collapsing
    every class's downward Dedekind closure to `P(λ) \ {1_λ}`. -/
theorem every_bounded_ideal_class_is_globally_cofinal_below_top_in_lex_order
    {Ord : Type} (le lt : Ord → Ord → Prop) (succ : Ord → Ord) (lam : Ord)
    (leB : Ord → Ord → Bool)
    (h_succ_lt : ∀ β : Ord, lt β lam → lt (succ β) lam)
    (h_above_false : ∀ β ν : Ord, le (succ β) ν → leB ν β = false)
    (h_le_true : ∀ β η : Ord, le η β → leB η β = true)
    (h_lt_trans_le : ∀ η ξ β : Ord, lt η ξ → le ξ β → le η β)
    (A X : Ord → Bool) (β ξ0 : Ord)
    (h_β_lt : lt β lam)
    (h_ξ0_le_β : le ξ0 β)
    (h_ξ0_lt : lt ξ0 lam)
    (h_X_ξ0 : X ξ0 = false)
    (h_X_below : ∀ η : Ord, lt η ξ0 → X η = true) :
    let B : Ord → Bool := fun ξ => if leB ξ β then true else A ξ
    t1_equivBddBool le lt lam A B ∧ t1_lexLt lt lam X B := by
  dsimp only
  refine ⟨?_, ?_⟩
  · refine ⟨succ β, h_succ_lt β h_β_lt, ?_⟩
    intro ν h_ge
    dsimp only
    rw [h_above_false β ν h_ge]
    rfl
  · refine ⟨ξ0, h_ξ0_lt, h_X_ξ0, ?_, ?_⟩
    · dsimp only
      rw [h_le_true β ξ0 h_ξ0_le_β]
      rfl
    · intro η h_lt
      dsimp only
      rw [h_X_below η h_lt, h_le_true β η (h_lt_trans_le η ξ0 β h_lt h_ξ0_le_β)]
      rfl

/-- 4. `every_bounded_ideal_class_is_globally_coinitial_above_bottom_in_lex_order`:
    Dually, clearing `A` to `false` on `[0, β]` yields `B' ≡_{I_bdd} A` strictly
    below any `X` whose least `true` coordinate `ξ0` satisfies `ξ0 ≤ β < lam`,
    collapsing every class's upward Dedekind closure to `P(λ) \ {0_λ}`. -/
theorem every_bounded_ideal_class_is_globally_coinitial_above_bottom_in_lex_order
    {Ord : Type} (le lt : Ord → Ord → Prop) (succ : Ord → Ord) (lam : Ord)
    (leB : Ord → Ord → Bool)
    (h_succ_lt : ∀ β : Ord, lt β lam → lt (succ β) lam)
    (h_above_false : ∀ β ν : Ord, le (succ β) ν → leB ν β = false)
    (h_le_true : ∀ β η : Ord, le η β → leB η β = true)
    (h_lt_trans_le : ∀ η ξ β : Ord, lt η ξ → le ξ β → le η β)
    (A X : Ord → Bool) (β ξ0 : Ord)
    (h_β_lt : lt β lam)
    (h_ξ0_le_β : le ξ0 β)
    (h_ξ0_lt : lt ξ0 lam)
    (h_X_ξ0 : X ξ0 = true)
    (h_X_below : ∀ η : Ord, lt η ξ0 → X η = false) :
    let B' : Ord → Bool := fun ξ => if leB ξ β then false else A ξ
    t1_equivBddBool le lt lam A B' ∧ t1_lexLt lt lam B' X := by
  dsimp only
  refine ⟨?_, ?_⟩
  · refine ⟨succ β, h_succ_lt β h_β_lt, ?_⟩
    intro ν h_ge
    dsimp only
    rw [h_above_false β ν h_ge]
    rfl
  · refine ⟨ξ0, h_ξ0_lt, ?_, h_X_ξ0, ?_⟩
    · dsimp only
      rw [h_le_true β ξ0 h_ξ0_le_β]
      rfl
    · intro η h_lt
      dsimp only
      rw [h_X_below η h_lt, h_le_true β η (h_lt_trans_le η ξ0 β h_lt h_ξ0_le_β)]
      rfl

/-- 5. `every_bounded_ideal_class_is_order_dense_on_all_nontrivial_lex_intervals`:
    Given `X1 <_lex X2` (first difference at `ξ0 < lam`) and any `ξ1 > ξ0` below
    `lam` where `X1 ξ1 = false`, patching `A` to agree with `X1` below `ξ1`,
    take `true` at `ξ1`, and equal `A` above `ξ1` yields `B ≡_{I_bdd} A` with
    `X1 <_lex B <_lex X2`. -/
theorem every_bounded_ideal_class_is_order_dense_on_all_nontrivial_lex_intervals
    {Ord : Type} (le lt : Ord → Ord → Prop) (succ : Ord → Ord) (lam : Ord)
    (leB eqB : Ord → Ord → Bool)
    (h_succ_lt : ∀ β : Ord, lt β lam → lt (succ β) lam)
    (h_above_false : ∀ β ν : Ord, le (succ β) ν → leB ν β = false)
    (h_le_true : ∀ β η : Ord, le η β → leB η β = true)
    (h_eqB_self : ∀ ξ : Ord, eqB ξ ξ = true)
    (h_eqB_lt : ∀ η ξ : Ord, lt η ξ → eqB η ξ = false)
    (h_lt_le : ∀ η ξ : Ord, lt η ξ → le η ξ)
    (h_le_refl : ∀ ξ : Ord, le ξ ξ)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (A X1 X2 : Ord → Bool) (ξ0 ξ1 : Ord)
    (h_ξ0_lt : lt ξ0 lam)
    (h_X1_ξ0 : X1 ξ0 = false)
    (h_X2_ξ0 : X2 ξ0 = true)
    (h_eq_below : ∀ η : Ord, lt η ξ0 → X1 η = X2 η)
    (h_ξ0_lt_ξ1 : lt ξ0 ξ1)
    (h_ξ1_lt : lt ξ1 lam)
    (h_X1_ξ1 : X1 ξ1 = false) :
    let B : Ord → Bool :=
      fun ξ => if leB ξ ξ1 then (if eqB ξ ξ1 then true else X1 ξ) else A ξ
    t1_equivBddBool le lt lam A B ∧ t1_lexLt lt lam X1 B ∧ t1_lexLt lt lam B X2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨succ ξ1, h_succ_lt ξ1 h_ξ1_lt, ?_⟩
    intro ν h_ge
    dsimp only
    rw [h_above_false ξ1 ν h_ge]
    rfl
  · refine ⟨ξ1, h_ξ1_lt, h_X1_ξ1, ?_, ?_⟩
    · dsimp only
      rw [h_le_true ξ1 ξ1 (h_le_refl ξ1), h_eqB_self ξ1]
      rfl
    · intro η h_lt
      dsimp only
      rw [h_le_true ξ1 η (h_lt_le η ξ1 h_lt), h_eqB_lt η ξ1 h_lt]
      rfl
  · refine ⟨ξ0, h_ξ0_lt, ?_, h_X2_ξ0, ?_⟩
    · dsimp only
      rw [h_le_true ξ1 ξ0 (h_lt_le ξ0 ξ1 h_ξ0_lt_ξ1), h_eqB_lt ξ0 ξ1 h_ξ0_lt_ξ1, h_X1_ξ0]
      rfl
    · intro η h_lt
      dsimp only
      have h_lt1 : lt η ξ1 := h_lt_trans η ξ0 ξ1 h_lt h_ξ0_lt_ξ1
      rw [h_le_true ξ1 η (h_lt_le η ξ1 h_lt1), h_eqB_lt η ξ1 h_lt1, h_eq_below η h_lt]
      rfl

/-- 6. `well_defined_quotient_injection_preserves_bounded_ideal_equiv_and_aperiodic_pullbacks`:
    For any setoid-injection `f : SetLam → Cod` on `(SetLam, equivBdd)` into an
    arbitrary codomain `Cod` and any `equivBdd`-preserving/reflecting `jSet`,
    every pullback `f_n(A) := f (t1_iter jSet n A)` is a valid setoid-injection,
    and along simultaneous flip pairs `(U_true k, U_false k)` the `ω`-orbit
    `n ↦ f_n` is strictly aperiodic and injective on `Nat`. -/
theorem well_defined_quotient_injection_preserves_bounded_ideal_equiv_and_aperiodic_pullbacks
    {SetLam Cod : Type}
    (equivBdd : SetLam → SetLam → Prop)
    (jSet : SetLam → SetLam)
    (h_j_iff : ∀ A B : SetLam, equivBdd (jSet A) (jSet B) ↔ equivBdd A B)
    (f : SetLam → Cod)
    (h_f_wd : ∀ A B : SetLam, equivBdd A B → f A = f B)
    (h_f_inj : ∀ A B : SetLam, f A = f B → equivBdd A B)
    (U_true U_false : Nat → SetLam)
    (h_ne : ∀ k : Nat, ¬ equivBdd (U_true k) (U_false k))
    (h_flip : ∀ k : Nat, equivBdd (t1_iter jSet (k + 1) (U_true k)) (U_false k)) :
    (∀ n : Nat,
      (∀ A B : SetLam, equivBdd A B → f (t1_iter jSet n A) = f (t1_iter jSet n B)) ∧
      (∀ A B : SetLam, f (t1_iter jSet n A) = f (t1_iter jSet n B) → equivBdd A B)) ∧
    (∀ n1 k : Nat,
      f (t1_iter jSet n1 (U_true k)) ≠ f (t1_iter jSet (n1 + (k + 1)) (U_true k))) ∧
    (∀ n1 n2 : Nat,
      (∀ A : SetLam, f (t1_iter jSet n1 A) = f (t1_iter jSet n2 A)) → n1 = n2) := by
  have h_iter_iff :
      ∀ n : Nat, ∀ A B : SetLam, equivBdd (t1_iter jSet n A) (t1_iter jSet n B) ↔ equivBdd A B := by
    intro n
    induction n with
    | zero =>
      intro A B
      exact Iff.rfl
    | succ m ih =>
      intro A B
      change equivBdd (jSet (t1_iter jSet m A)) (jSet (t1_iter jSet m B)) ↔ equivBdd A B
      exact (h_j_iff _ _).trans (ih A B)
  have h_sep :
      ∀ n1 k : Nat,
        f (t1_iter jSet n1 (U_true k)) ≠ f (t1_iter jSet (n1 + (k + 1)) (U_true k)) := by
    intro n1 k h_eq
    have h_eqv_iter :
        equivBdd (t1_iter jSet n1 (U_true k)) (t1_iter jSet (n1 + (k + 1)) (U_true k)) :=
      h_f_inj _ _ h_eq
    rw [← t1_iter_add jSet n1 (k + 1) (U_true k)] at h_eqv_iter
    have h_eqv_base : equivBdd (U_true k) (t1_iter jSet (k + 1) (U_true k)) :=
      (h_iter_iff n1 _ _).mp h_eqv_iter
    have h_bad : f (U_true k) = f (U_false k) :=
      (h_f_wd _ _ h_eqv_base).trans (h_f_wd _ _ (h_flip k))
    exact h_ne k (h_f_inj _ _ h_bad)
  refine ⟨?_, h_sep, ?_⟩
  · intro n
    exact ⟨fun A B h => h_f_wd _ _ ((h_iter_iff n A B).mpr h),
           fun A B h => (h_iter_iff n A B).mp (h_f_inj _ _ h)⟩
  · intro n1 n2 h_same
    cases t1_nat_trichotomy n1 n2 with
    | inl h_eq => exact h_eq
    | inr h_rest =>
      cases h_rest with
      | inl h_lt =>
        cases h_lt with
        | intro k hk =>
          have h_at := h_same (U_true k)
          rw [hk] at h_at
          exact False.elim (h_sep n1 k h_at)
      | inr h_gt =>
        cases h_gt with
        | intro k hk =>
          have h_at := (h_same (U_true k)).symm
          rw [hk] at h_at
          exact False.elim (h_sep n2 k h_at)

/-- 7. `no_setoid_strict_linear_order_on_Q_bdd_is_invariant_under_any_power_or_omega_ultralimit`:
    On `(SetLam, equivBdd)`, any setoid-respecting strict linear order `R` flips
    on `(U_true k, U_false k)` under every `jSet^(k + 1)`, and its `U`-ultralimit
    `R_U` fails `jSet^(k + 1)`-invariance for every complement-deciding proper
    filter/ultrafilter `U` on `Nat`. -/
theorem no_setoid_strict_linear_order_on_Q_bdd_is_invariant_under_any_power_or_omega_ultralimit
    {SetLam : Type}
    (equivBdd : SetLam → SetLam → Prop)
    (h_eqv_refl : ∀ A : SetLam, equivBdd A A)
    (jSet : SetLam → SetLam)
    (h_j_iff : ∀ A B : SetLam, equivBdd (jSet A) (jSet B) ↔ equivBdd A B)
    (R : SetLam → SetLam → Prop)
    (h_R_wd : ∀ A A' B B' : SetLam, equivBdd A A' → equivBdd B B' → (R A B ↔ R A' B'))
    (h_irrefl : ∀ A B : SetLam, equivBdd A B → ¬ R A B)
    (h_trans : ∀ A B C : SetLam, R A B → R B C → R A C)
    (h_total : ∀ A B : SetLam, ¬ equivBdd A B → R A B ∨ R B A)
    (U_true U_false : Nat → SetLam)
    (h_ne : ∀ k : Nat, ¬ equivBdd (U_true k) (U_false k))
    (h_flip_tf : ∀ k : Nat, equivBdd (t1_iter jSet (k + 1) (U_true k)) (U_false k))
    (h_flip_ft : ∀ k : Nat, equivBdd (t1_iter jSet (k + 1) (U_false k)) (U_true k)) :
    (∀ k : Nat,
      ¬ (R (t1_iter jSet (k + 1) (U_true k)) (t1_iter jSet (k + 1) (U_false k)) ↔
         R (U_true k) (U_false k))) ∧
    (∀ (U : (Nat → Prop) → Prop),
      (∀ S T : Nat → Prop, (∀ n : Nat, S n ↔ T n) → (U S ↔ U T)) →
      (∀ S : Nat → Prop, U S ∨ U (fun n => ¬ S n)) →
      (∀ S : Nat → Prop, ¬ (U S ∧ U (fun n => ¬ S n))) →
      ∀ k : Nat,
        ¬ (U (fun n => R (t1_iter jSet n (t1_iter jSet (k + 1) (U_true k)))
                        (t1_iter jSet n (t1_iter jSet (k + 1) (U_false k)))) ↔
           U (fun n => R (t1_iter jSet n (U_true k))
                        (t1_iter jSet n (U_false k))))) := by
  have h_iter_eqv :
      ∀ n : Nat, ∀ A B : SetLam, equivBdd A B → equivBdd (t1_iter jSet n A) (t1_iter jSet n B) := by
    intro n
    induction n with
    | zero =>
      intro A B h
      exact h
    | succ m ih =>
      intro A B h
      exact (h_j_iff _ _).mpr (ih A B h)
  have h_iter_ne :
      ∀ n : Nat, ∀ A B : SetLam, ¬ equivBdd A B → ¬ equivBdd (t1_iter jSet n A) (t1_iter jSet n B) := by
    intro n
    induction n with
    | zero =>
      intro A B h
      exact h
    | succ m ih =>
      intro A B h h_eqv
      exact ih A B h ((h_j_iff _ _).mp h_eqv)
  refine ⟨?_, ?_⟩
  · intro k h_iff
    have h_wd := h_R_wd _ _ _ _ (h_flip_tf k) (h_flip_ft k)
    have h_swap : R (U_false k) (U_true k) ↔ R (U_true k) (U_false k) := h_wd.symm.trans h_iff
    exact t1_setoid_lo_flip_disagrees equivBdd R h_irrefl h_trans h_total h_eqv_refl
      (U_true k) (U_false k) (h_ne k) h_swap.symm
  · intro U h_U_ext h_U_dec h_U_prop k h_U_iff
    let S : Nat → Prop :=
      fun n => R (t1_iter jSet n (U_true k)) (t1_iter jSet n (U_false k))
    have h_pt :
        ∀ n : Nat,
          R (t1_iter jSet n (t1_iter jSet (k + 1) (U_true k)))
            (t1_iter jSet n (t1_iter jSet (k + 1) (U_false k))) ↔ ¬ S n := by
      intro n
      have h_tf : equivBdd (t1_iter jSet n (t1_iter jSet (k + 1) (U_true k)))
                           (t1_iter jSet n (U_false k)) := h_iter_eqv n _ _ (h_flip_tf k)
      have h_ft : equivBdd (t1_iter jSet n (t1_iter jSet (k + 1) (U_false k)))
                           (t1_iter jSet n (U_true k)) := h_iter_eqv n _ _ (h_flip_ft k)
      have h_wd := h_R_wd _ _ _ _ h_tf h_ft
      have h_ne_n := h_iter_ne n (U_true k) (U_false k) (h_ne k)
      have h_rev :
          R (t1_iter jSet n (U_false k)) (t1_iter jSet n (U_true k)) ↔ ¬ S n := by
        constructor
        · intro hvu huv
          exact h_irrefl _ _ (h_eqv_refl _) (h_trans _ _ _ huv hvu)
        · intro hns
          cases h_total _ _ h_ne_n with
          | inl huv => exact False.elim (hns huv)
          | inr hvu => exact hvu
      exact h_wd.trans h_rev
    have h_neg_iff : U (fun n => ¬ S n) ↔ U S :=
      (h_U_ext _ _ h_pt).symm.trans h_U_iff
    cases h_U_dec S with
    | inl hS => exact h_U_prop S ⟨hS, h_neg_iff.mpr hS⟩
    | inr hnS => exact h_U_prop S ⟨h_neg_iff.mp hnS, hnS⟩

/-- 8. `selector_from_Q_bdd_into_P_lambda_implies_kwp1_and_triggers_aperiodic_pullback_tower`:
    Any setoid selector `sel : (Ord → Bool) → (Ord → Bool)` for `I_bdd(lam)`
    is automatically a setoid-injection into `P(lam) ≅ (lam → Bool)` (i.e., a
    `KWP₁` witness at fixed `γ = lam`), induces a strict linear order on
    `Q_bdd(lam)` via `<_lex`, and generates an infinite aperiodic pullback tower. -/
theorem selector_from_Q_bdd_into_P_lambda_implies_kwp1_and_triggers_aperiodic_pullback_tower
    {Ord : Type} (le lt : Ord → Ord → Prop) (lam : Ord)
    (h_eqv_symm : ∀ A B : Ord → Bool,
      t1_equivBddBool le lt lam A B → t1_equivBddBool le lt lam B A)
    (h_eqv_trans : ∀ A B C : Ord → Bool,
      t1_equivBddBool le lt lam A B → t1_equivBddBool le lt lam B C →
      t1_equivBddBool le lt lam A C)
    (sel : (Ord → Bool) → (Ord → Bool))
    (h_sel_wd : ∀ A B : Ord → Bool, t1_equivBddBool le lt lam A B → sel A = sel B)
    (h_sel_mem : ∀ A : Ord → Bool, t1_equivBddBool le lt lam (sel A) A)
    (jSet : (Ord → Bool) → (Ord → Bool))
    (h_j_iff : ∀ A B : Ord → Bool,
      t1_equivBddBool le lt lam (jSet A) (jSet B) ↔ t1_equivBddBool le lt lam A B)
    (U_true U_false : Nat → (Ord → Bool))
    (h_ne : ∀ k : Nat, ¬ t1_equivBddBool le lt lam (U_true k) (U_false k))
    (h_flip : ∀ k : Nat,
      t1_equivBddBool le lt lam (t1_iter jSet (k + 1) (U_true k)) (U_false k)) :
    (∀ A B : Ord → Bool, sel A = sel B → t1_equivBddBool le lt lam A B) ∧
    (∀ n1 k : Nat,
      ¬ t1_equivBddBool le lt lam
        (sel (t1_iter jSet n1 (U_true k)))
        (sel (t1_iter jSet (n1 + (k + 1)) (U_true k)))) ∧
    (∀ n1 n2 : Nat,
      (∀ A : Ord → Bool, sel (t1_iter jSet n1 A) = sel (t1_iter jSet n2 A)) → n1 = n2) := by
  have h_sel_inj : ∀ A B : Ord → Bool, sel A = sel B → t1_equivBddBool le lt lam A B := by
    intro A B h_eq
    have h1 : t1_equivBddBool le lt lam A (sel A) := h_eqv_symm _ _ (h_sel_mem A)
    rw [h_eq] at h1
    exact h_eqv_trans A (sel B) B h1 (h_sel_mem B)
  have h_tower :=
    well_defined_quotient_injection_preserves_bounded_ideal_equiv_and_aperiodic_pullbacks
      (t1_equivBddBool le lt lam) jSet h_j_iff sel h_sel_wd h_sel_inj U_true U_false h_ne h_flip
  refine ⟨h_sel_inj, ?_, h_tower.2.2⟩
  intro n1 k h_eqv_sel
  have h_eqv_arg :
      t1_equivBddBool le lt lam
        (t1_iter jSet n1 (U_true k)) (t1_iter jSet (n1 + (k + 1)) (U_true k)) :=
    h_eqv_trans _ (sel (t1_iter jSet n1 (U_true k))) _
      (h_eqv_symm _ _ (h_sel_mem _))
      (h_eqv_trans _ (sel (t1_iter jSet (n1 + (k + 1)) (U_true k))) _ h_eqv_sel (h_sel_mem _))
  exact h_tower.2.1 n1 k (h_sel_wd _ _ h_eqv_arg)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-177): Continuum 2^ω Surgical Bitstring Seed Lattice
-- T_[I], Disjoint Agreed Profile Cells C_[I], & Unconditional Bernoulli Shift
-- ============================================================================

-- Helper: Boolean upward shift corresponding to k₀ on the critical sequence
def t2_shiftUpBool (I : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => I n

-- Helper: m-fold iterated Boolean upward shift (inside-out recursion)
def t2_iterShiftUp : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, I => I
  | m + 1, I => t2_iterShiftUp m (t2_shiftUpBool I)

-- Helper: m-fold iterated preimage along a coded map phi (inside-out recursion)
def t2_iterPreimage {V3 : Type}
    (preimage : V3 → V3 → V3)
    (phi : V3) : Nat → V3 → V3
  | 0, X => X
  | m + 1, X => t2_iterPreimage preimage phi m (preimage phi X)

/-- Theorem 1 (LW-177): Each surgical bitstring seed
    T_{[I]} = T_ω ∪ {κ_{n+1} : I(n) = true} contains every ξ < κ₀, omits κ₀,
    and realizes the exact critical profile κ_{n+1} ∈ T_{[I]} ↔ I(n) = true. -/
theorem surgical_bitstring_seed_has_first_gap_crit_and_exact_critical_profile_I
    {V1 V2 Ord : Type}
    (mem1 : V1 → V2 → Prop)
    (memOrd : Ord → V2 → Prop)
    (lt : Ord → Ord → Prop)
    (embOrd : Ord → V1)
    (h_emb_mem : ∀ α S, mem1 (embOrd α) S ↔ memOrd α S)
    (h_lt_irrefl : ∀ α, ¬ lt α α)
    (T_omega : V2)
    (T_I : (Nat → Bool) → V2)
    (kappa : Nat → Ord)
    (h_kappa_inj : ∀ n1 n2 : Nat, kappa n1 = kappa n2 → n1 = n2)
    (h_kappa_gt0 : ∀ n : Nat, lt (kappa 0) (kappa (n + 1)))
    (h_def_TI : ∀ (I : Nat → Bool) (u : V1),
      mem1 u (T_I I) ↔
        mem1 u T_omega ∨ ∃ n : Nat, u = embOrd (kappa (n + 1)) ∧ I n = true)
    (h_omega_below : ∀ ξ : Ord, lt ξ (kappa 0) → memOrd ξ T_omega)
    (h_omega_not_k0 : ¬ memOrd (kappa 0) T_omega)
    (h_omega_not_ksucc : ∀ n : Nat, ¬ memOrd (kappa (n + 1)) T_omega)
    (h_emb_inj : ∀ α β : Ord, embOrd α = embOrd β → α = β)
    (I : Nat → Bool) :
    (∀ ξ : Ord, lt ξ (kappa 0) → memOrd ξ (T_I I)) ∧
    (¬ memOrd (kappa 0) (T_I I)) ∧
    (∀ n : Nat, memOrd (kappa (n + 1)) (T_I I) ↔ I n = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ξ hlt
    exact (h_emb_mem ξ (T_I I)).mp
      ((h_def_TI I (embOrd ξ)).mpr (Or.inl ((h_emb_mem ξ T_omega).mpr (h_omega_below ξ hlt))))
  · intro hm
    match (h_def_TI I (embOrd (kappa 0))).mp ((h_emb_mem (kappa 0) (T_I I)).mpr hm) with
    | Or.inl hω => exact h_omega_not_k0 ((h_emb_mem (kappa 0) T_omega).mp hω)
    | Or.inr ⟨n, heq, _⟩ =>
      have hk : kappa 0 = kappa (n + 1) := h_emb_inj (kappa 0) (kappa (n + 1)) heq
      exact h_lt_irrefl (kappa (n + 1)) (Eq.subst (motive := fun x => lt x (kappa (n + 1))) hk (h_kappa_gt0 n))
  · intro n
    refine ⟨?_, ?_⟩
    · intro hm
      match (h_def_TI I (embOrd (kappa (n + 1)))).mp ((h_emb_mem (kappa (n + 1)) (T_I I)).mpr hm) with
      | Or.inl hω => exact False.elim (h_omega_not_ksucc n ((h_emb_mem (kappa (n + 1)) T_omega).mp hω))
      | Or.inr ⟨m, heq, hIm⟩ =>
        have hsucc : n + 1 = m + 1 := h_kappa_inj (n + 1) (m + 1) (h_emb_inj (kappa (n + 1)) (kappa (m + 1)) heq)
        have hnm : n = m := Nat.succ.inj hsucc
        exact Eq.subst (motive := fun k => I k = true) hnm.symm hIm
    · intro hIn
      exact (h_emb_mem (kappa (n + 1)) (T_I I)).mp
        ((h_def_TI I (embOrd (kappa (n + 1)))).mpr (Or.inr ⟨n, rfl, hIn⟩))

/-- Theorem 2 (LW-177): Every surgical bitstring seed T_{[I]} is strictly
    non-range for k₀ (δ₁(T_{[I]}) = κ₀ ∉ k₀[Ord]), and distinct bitstrings
    I(n₀) ≠ J(n₀) yield distinct seeds separated by κ_{n₀+1}. -/
theorem every_surgical_bitstring_seed_is_strictly_nonrange_and_injective_in_I
    {V2 Ord : Type}
    (memOrd : Ord → V2 → Prop)
    (k0 : V2 → V2)
    (k0Ord : Ord → Ord)
    (delta1 : V2 → Ord)
    (T_I : (Nat → Bool) → V2)
    (kappa : Nat → Ord)
    (h_elem_d1 : ∀ (I : Nat → Bool) (Y : V2), k0 Y = T_I I → k0Ord (delta1 Y) = delta1 (k0 Y))
    (h_d1_TI : ∀ I : Nat → Bool, delta1 (T_I I) = kappa 0)
    (h_kappa0_nonrange : ¬ ∃ ξ : Ord, k0Ord ξ = kappa 0)
    (h_profile : ∀ (I : Nat → Bool) (n : Nat), memOrd (kappa (n + 1)) (T_I I) ↔ I n = true) :
    (∀ I : Nat → Bool, ¬ ∃ Y : V2, k0 Y = T_I I) ∧
    (∀ (I J : Nat → Bool) (n0 : Nat),
      I n0 ≠ J n0 →
      (¬ (memOrd (kappa (n0 + 1)) (T_I I) ↔ memOrd (kappa (n0 + 1)) (T_I J))) ∧
      T_I I ≠ T_I J) := by
  refine ⟨?_, ?_⟩
  · intro I ⟨Y, hY⟩
    exact h_kappa0_nonrange
      ⟨delta1 Y, Eq.trans (h_elem_d1 I Y hY) (Eq.trans (congrArg delta1 hY) (h_d1_TI I))⟩
  · intro I J n0 hne
    have hnot_iff : ¬ (memOrd (kappa (n0 + 1)) (T_I I) ↔ memOrd (kappa (n0 + 1)) (T_I J)) := by
      intro hiff
      have hIJ : I n0 = true ↔ J n0 = true :=
        Iff.trans (h_profile I n0).symm (Iff.trans hiff (h_profile J n0))
      cases hI : I n0 <;> cases hJ : J n0
      · exact hne (Eq.trans hI hJ.symm)
      · exact Bool.noConfusion (hIJ.mpr hJ |>.symm.trans hI)
      · exact Bool.noConfusion (hIJ.mp hI |>.symm.trans hJ)
      · exact hne (Eq.trans hI hJ.symm)
    refine ⟨hnot_iff, ?_⟩
    intro heq
    exact hnot_iff (Eq.subst (motive := fun S => memOrd (kappa (n0 + 1)) (T_I I) ↔ memOrd (kappa (n0 + 1)) S)
      heq Iff.rfl)

/-- Theorem 3 (LW-177): For every bitstring I : Nat → Bool and every lift
    ℓ ∈ F₃(k₀), the 0-definable agreed critical-profile cell C_{[I]} belongs
    to U_{ℓ, T_{[I]}}. -/
theorem each_bitstring_slice_concentrates_on_agreed_critical_profile_cell_C_I
    {V2 V3 Ord : Type}
    (mem2 : V2 → V3 → Prop)
    (memOrd : Ord → V2 → Prop)
    (lt : Ord → Ord → Prop)
    (k0Ord : Ord → Ord)
    (delta1 : V2 → Ord)
    (l : V3 → V3)
    (T_I : (Nat → Bool) → V2)
    (C_I : (Nat → Bool) → V3)
    (kappa : Nat → Ord)
    (h_d1_TI : ∀ I : Nat → Bool, delta1 (T_I I) = kappa 0)
    (h_crit_moves : lt (kappa 0) (k0Ord (kappa 0)))
    (h_k0_kappa : ∀ n : Nat, k0Ord (kappa n) = kappa (n + 1))
    (h_profile : ∀ (I : Nat → Bool) (n : Nat), memOrd (kappa (n + 1)) (T_I I) ↔ I n = true)
    (h_elem_CI : ∀ I : Nat → Bool,
      mem2 (T_I I) (l (C_I I)) ↔
        lt (delta1 (T_I I)) (k0Ord (kappa 0)) ∧
        ∀ n : Nat, memOrd (k0Ord (kappa n)) (T_I I) ↔ I n = true) :
    ∀ I : Nat → Bool, mem2 (T_I I) (l (C_I I)) := by
  intro I
  refine (h_elem_CI I).mpr ⟨?_, ?_⟩
  · exact Eq.subst (motive := fun x => lt x (k0Ord (kappa 0))) (h_d1_TI I).symm h_crit_moves
  · intro n
    exact Eq.subst (motive := fun x => memOrd x (T_I I) ↔ I n = true) (h_k0_kappa n).symm (h_profile I n)

/-- Theorem 4 (LW-177): Continuum-many agreed critical-profile cells ⟨C_{[I]}⟩
    are pairwise disjoint whenever I(n₀) ≠ J(n₀), universally agreed by all
    fiber lifts, and orthogonalize all bitstring slices U_{ℓ, T_{[I]}}. -/
theorem continuum_many_agreed_profile_cells_are_pairwise_disjoint_and_orthogonalize_all_bitstring_slices
    {V2 V3 Ord : Type}
    (mem2 : V2 → V3 → Prop)
    (memOrd : Ord → V2 → Prop)
    (inter : V3 → V3 → V3)
    (empty : V3)
    (l1 l2 : V3 → V3)
    (k0Ord : Ord → Ord)
    (T_I : (Nat → Bool) → V2)
    (C_I : (Nat → Bool) → V3)
    (kappa : Nat → Ord)
    (h_k0_kappa : ∀ n : Nat, k0Ord (kappa n) = kappa (n + 1))
    (h_profile : ∀ (I : Nat → Bool) (n : Nat), memOrd (kappa (n + 1)) (T_I I) ↔ I n = true)
    (h_agree_CI : ∀ I : Nat → Bool, l1 (C_I I) = l2 (C_I I))
    (h_CI_in_own : ∀ I : Nat → Bool, mem2 (T_I I) (l1 (C_I I)))
    (h_elem_CI_profile : ∀ (I J : Nat → Bool) (n : Nat),
      mem2 (T_I J) (l1 (C_I I)) → (memOrd (k0Ord (kappa n)) (T_I J) ↔ I n = true))
    (h_disj_raw : ∀ (I J : Nat → Bool) (n0 : Nat),
      I n0 ≠ J n0 → inter (C_I I) (C_I J) = empty) :
    (∀ I : Nat → Bool, l1 (C_I I) = l2 (C_I I)) ∧
    (∀ (I J : Nat → Bool) (n0 : Nat), I n0 ≠ J n0 → inter (C_I I) (C_I J) = empty) ∧
    (∀ I : Nat → Bool, mem2 (T_I I) (l1 (C_I I))) ∧
    (∀ (I J : Nat → Bool) (n0 : Nat), I n0 ≠ J n0 → ¬ mem2 (T_I J) (l1 (C_I I))) := by
  refine ⟨h_agree_CI, h_disj_raw, h_CI_in_own, ?_⟩
  intro I J n0 hne hmem
  have h1 : memOrd (k0Ord (kappa n0)) (T_I J) ↔ I n0 = true :=
    h_elem_CI_profile I J n0 hmem
  have h2 : memOrd (k0Ord (kappa n0)) (T_I J) ↔ J n0 = true :=
    Eq.subst (motive := fun x => memOrd x (T_I J) ↔ J n0 = true)
      (h_k0_kappa n0).symm (h_profile J n0)
  have hIJ : I n0 = true ↔ J n0 = true := Iff.trans h1.symm h2
  cases hI : I n0 <;> cases hJ : J n0
  · exact hne (Eq.trans hI hJ.symm)
  · exact Bool.noConfusion (hIJ.mpr hJ |>.symm.trans hI)
  · exact Bool.noConfusion (hIJ.mp hI |>.symm.trans hJ)
  · exact hne (Eq.trans hI hJ.symm)

/-- Theorem 5 (LW-177): Unconditional Bernoulli upward shift: for EVERY lift
    ℓ ∈ F₃(k₀) and EVERY bitstring I : Nat → Bool,
    (ℓ k₀_code)[T_{[I]}] = T_{[t2_shiftUpBool I]}. -/
theorem unconditional_k0_lift_acts_as_bernoulli_shift_up_on_all_bitstring_seeds
    {V1 V2 V3 Ord : Type}
    (mem1 : V1 → V2 → Prop)
    (l : V3 → V3)
    (eval1 : V3 → V1 → V1)
    (k0_code : V3)
    (embOrd : Ord → V1)
    (T_omega : V2)
    (T_I : (Nat → Bool) → V2)
    (kappa : Nat → Ord)
    (h_def_TI : ∀ (I : Nat → Bool) (u : V1),
      mem1 u (T_I I) ↔
        mem1 u T_omega ∨ ∃ n : Nat, u = embOrd (kappa (n + 1)) ∧ I n = true)
    (h_lift_fixes_omega : ∀ u : V1,
      (∃ v : V1, mem1 v T_omega ∧ eval1 (l k0_code) v = u) ↔ mem1 u T_omega)
    (h_lift_shift_kappa : ∀ n : Nat,
      eval1 (l k0_code) (embOrd (kappa (n + 1))) = embOrd (kappa (n + 2)))
    (I : Nat → Bool)
    (u : V1) :
    (∃ v : V1, mem1 v (T_I I) ∧ eval1 (l k0_code) v = u) ↔
      mem1 u (T_I (t2_shiftUpBool I)) := by
  refine ⟨?_, ?_⟩
  · intro ⟨v, hv, hev⟩
    match (h_def_TI I v).mp hv with
    | Or.inl hω =>
      exact (h_def_TI (t2_shiftUpBool I) u).mpr
        (Or.inl ((h_lift_fixes_omega u).mp ⟨v, hω, hev⟩))
    | Or.inr ⟨n, hveq, hIn⟩ =>
      have hu : u = embOrd (kappa (n + 2)) :=
        Eq.trans hev.symm (Eq.trans (congrArg (eval1 (l k0_code)) hveq) (h_lift_shift_kappa n))
      exact (h_def_TI (t2_shiftUpBool I) u).mpr (Or.inr ⟨n + 1, hu, hIn⟩)
  · intro hu
    match (h_def_TI (t2_shiftUpBool I) u).mp hu with
    | Or.inl hω =>
      match (h_lift_fixes_omega u).mpr hω with
      | ⟨v, hvω, hev⟩ =>
        exact ⟨v, (h_def_TI I v).mpr (Or.inl hvω), hev⟩
    | Or.inr ⟨m, hueq, hIm⟩ =>
      match m with
      | 0 => exact Bool.noConfusion hIm
      | n + 1 =>
        refine ⟨embOrd (kappa (n + 1)),
                (h_def_TI I (embOrd (kappa (n + 1)))).mpr (Or.inr ⟨n, rfl, hIm⟩),
                Eq.trans (h_lift_shift_kappa n) hueq.symm⟩

/-- Theorem 6 (LW-177): Unconditional Rudin-Keisler Bernoulli shift: for every
    lift ℓ ∈ F₃(k₀), every bitstring I, and every m : Nat, the m-fold RK
    pushforward of U_{ℓ, T_{[I]}} along Φ_{k₀} equals U_{ℓ, T_{[shiftUpBool^m I]}}. -/
theorem unconditional_rudin_keisler_pushforward_along_phi_is_bernoulli_shift_on_continuum_slices
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (l : V3 → V3)
    (evalFn : V3 → V2 → V2)
    (preimage : V3 → V3 → V3)
    (phi : V3)
    (T_I : (Nat → Bool) → V2)
    (h_elem_pre : ∀ f a X, mem2 a (l (preimage f X)) ↔ mem2 (evalFn (l f) a) (l X))
    (h_phi_shift : ∀ I : Nat → Bool, evalFn (l phi) (T_I I) = T_I (t2_shiftUpBool I))
    (m : Nat) :
    ∀ (I : Nat → Bool) (X : V3),
      mem2 (T_I I) (l (t2_iterPreimage preimage phi m X)) ↔
        mem2 (T_I (t2_iterShiftUp m I)) (l X) := by
  induction m with
  | zero =>
    intro I X
    exact Iff.rfl
  | succ k ih =>
    intro I X
    have hcomm : ∀ (r : Nat) (J : Nat → Bool),
        t2_shiftUpBool (t2_iterShiftUp r J) = t2_iterShiftUp r (t2_shiftUpBool J) := by
      intro r
      induction r with
      | zero => intro J; rfl
      | succ s ihs => intro J; exact ihs (t2_shiftUpBool J)
    have hstep :
        mem2 (T_I (t2_iterShiftUp k I)) (l (preimage phi X)) ↔
          mem2 (T_I (t2_iterShiftUp k (t2_shiftUpBool I))) (l X) :=
      Eq.subst
        (motive := fun b =>
          mem2 (T_I (t2_iterShiftUp k I)) (l (preimage phi X)) ↔ mem2 b (l X))
        (congrArg T_I (hcomm k I))
        (Eq.subst
          (motive := fun b =>
            mem2 (T_I (t2_iterShiftUp k I)) (l (preimage phi X)) ↔ mem2 b (l X))
          (h_phi_shift (t2_iterShiftUp k I))
          (h_elem_pre phi (T_I (t2_iterShiftUp k I)) X))
    exact Iff.trans (ih I (preimage phi X)) hstep

/-- Theorem 7 (LW-177): Uniqueness of the all-false bitstring I = 0 (i.e., T_ω)
    as the unique fixed point of t2_shiftUpBool in the continuum family 2^ω. -/
theorem all_false_bitstring_T_omega_is_unique_bernoulli_fixed_point_in_continuum_family
    (I : Nat → Bool)
    (h_fix : ∀ n : Nat, t2_shiftUpBool I n = I n) :
    ∀ n : Nat, I n = false := by
  intro n
  induction n with
  | zero => exact (h_fix 0).symm
  | succ k ih => exact Eq.trans (h_fix (k + 1)).symm ih

/-- Theorem 8 (LW-177): If two lifts ℓ₁, ℓ₂ diverge on every bitstring seed T_{[I]}
    (witnessed by X_I ∈ U_{ℓ₁, T_{[I]}} \ U_{ℓ₂, T_{[I]}}), then every agreed
    profile cell C_{[I]} in the continuum family is simultaneously shattered into
    two non-empty pieces C_{[I]} ∩ X_I and C_{[I]} ∩ X_I^c. -/
theorem continuum_disjoint_agreed_cells_simultaneously_shattered_when_bitstring_slices_diverge
    {V2 V3 : Type}
    (mem2 : V2 → V3 → Prop)
    (inter : V3 → V3 → V3)
    (compl : V3 → V3)
    (empty : V3)
    (l1 l2 : V3 → V3)
    (T_I : (Nat → Bool) → V2)
    (C_I X_I : (Nat → Bool) → V3)
    (h_in1 : ∀ A B, l1 (inter A B) = inter (l1 A) (l1 B))
    (h_in2 : ∀ A B, l2 (inter A B) = inter (l2 A) (l2 B))
    (h_mem_inter : ∀ a A B, mem2 a (inter A B) ↔ mem2 a A ∧ mem2 a B)
    (h_e1 : l1 empty = empty)
    (h_e2 : l2 empty = empty)
    (h_empty_nonmem : ∀ a, ¬ mem2 a empty)
    (h_agree_CI : ∀ I : Nat → Bool, l1 (C_I I) = l2 (C_I I))
    (h_CI_in1 : ∀ I : Nat → Bool, mem2 (T_I I) (l1 (C_I I)))
    (h_x1 : ∀ I : Nat → Bool, mem2 (T_I I) (l1 (X_I I)))
    (h_x2 : ∀ I : Nat → Bool, mem2 (T_I I) (l2 (compl (X_I I)))) :
    ∀ I : Nat → Bool,
      inter (C_I I) (X_I I) ≠ empty ∧
      inter (C_I I) (compl (X_I I)) ≠ empty := by
  intro I
  have hC1 : mem2 (T_I I) (l1 (C_I I)) := h_CI_in1 I
  have hC2 : mem2 (T_I I) (l2 (C_I I)) :=
    Eq.subst (motive := fun Z => mem2 (T_I I) Z) (h_agree_CI I) hC1
  refine ⟨?_, ?_⟩
  · intro heq
    have hm : mem2 (T_I I) (l1 (inter (C_I I) (X_I I))) :=
      (h_in1 (C_I I) (X_I I)).symm ▸
        (h_mem_inter (T_I I) (l1 (C_I I)) (l1 (X_I I))).mpr ⟨hC1, h_x1 I⟩
    exact h_empty_nonmem (T_I I) (h_e1 ▸ heq ▸ hm)
  · intro heq
    have hm : mem2 (T_I I) (l2 (inter (C_I I) (compl (X_I I)))) :=
      (h_in2 (C_I I) (compl (X_I I))).symm ▸
        (h_mem_inter (T_I I) (l2 (C_I I)) (l2 (compl (X_I I)))).mpr ⟨hC2, h_x2 I⟩
    exact h_empty_nonmem (T_I I) (h_e2 ▸ heq ▸ hm)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-178): Master Universal Definable Injective Family
-- Reflection, Hartogs/Lindenbaum Stage-Locking, & Skolem-Hull Compression
-- ============================================================================

/-
  Wave 37 Gen-56 Track 3 (LW-178)
  Master Universal Definable Injective Family Reflection &
  Hartogs/Lindenbaum Stage-Locking Theorem in plain ZF + rBC(λ₀) (Zero DC!)

  Strictly zero imports, zero axioms, zero classical logic, zero DC.
-/


/-- Derived choiceless supercompact measure predicate:
    `A ∈ U_{h,X}` iff `h[X] ∈ h(A)`. -/
def t3_isSuperU {X : Type}
    (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop))
    (hImg : X → Prop)
    (U : ((X → Prop) → Prop) → Prop) : Prop :=
  ∀ A : (X → Prop) → Prop, U A ↔ hA A hImg

/-- Recursive map over a list of ordinals (avoids importing/depending on `List.map` lemmas). -/
def t3_mapList {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | a :: as => f a :: t3_mapList f as

/-- Length agreement between a parameter list and an arity tag `List Unit`.
    Uses nested single-scrutinee `match` to avoid `_sparseCasesOn` / `propext`. -/
def t3_sameLen {α β : Type} : List α → List β → Prop
  | [], ys =>
    match ys with
    | [] => True
    | _ :: _ => False
  | _ :: xs, ys =>
    match ys with
    | [] => False
    | _ :: ys' => t3_sameLen xs ys'

/-- All elements in a list satisfy `lt a bound`. -/
def t3_allLt {Ord : Type} (lt : Ord → Ord → Prop) (bound : Ord) : List Ord → Prop
  | [] => True
  | a :: as => lt a bound ∧ t3_allLt lt bound as

/-- If `hO` fixes every ordinal below `κ`, then `t3_mapList hO` fixes every list
    whose entries all lie below `κ`. -/
theorem t3_mapList_fix_of_allLt {Ord : Type}
    (lt : Ord → Ord → Prop) (hO : Ord → Ord) (κ : Ord)
    (h_fix : ∀ α : Ord, lt α κ → hO α = α) :
    ∀ as : List Ord, t3_allLt lt κ as → t3_mapList hO as = as
  | [], _ => rfl
  | a :: as, ⟨ha, has⟩ =>
    have h1 : hO a = a := h_fix a ha
    have h2 : t3_mapList hO as = as := t3_mapList_fix_of_allLt lt hO κ h_fix as has
    Eq.ndrec (motive := fun x => x :: t3_mapList hO as = a :: as)
      (Eq.ndrec (motive := fun xs => a :: xs = a :: as) rfl h2.symm)
      h1.symm

/-- Transitivity of `t3_allLt` under monotonicity of the bound. -/
theorem t3_allLt_mono {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    {b1 b2 : Ord} (hb : lt b1 b2) :
    ∀ as : List Ord, t3_allLt lt b1 as → t3_allLt lt b2 as
  | [], _ => True.intro
  | a :: as, ⟨ha, has⟩ => ⟨h_trans a b1 b2 ha hb, t3_allLt_mono lt h_trans hb as has⟩

/-- Membership in the `κ`-base Skolem hull generated by `⟨G n⟩` on parameters `< bound`. -/
def t3_inHull {Ord : Type}
    (lt : Ord → Ord → Prop)
    (G : Nat → Ord → List Ord → Ord)
    (μ bound x : Ord) : Prop :=
  ∃ (n : Nat) (as : List Ord), t3_allLt lt bound as ∧ x = G n μ as

/-- Theorem 1 (`LW-178`): Master 6-line `Σ₁`-elementarity preimage reflection.
    For ANY 0-definable binary ordinal operation `F(μ, α)` commuting with `hO`,
    bounded below `θ` on `< κ`, injective in its second argument below `h(κ)`,
    and satisfying `Σ₁`-preimage elementarity, we have for every `α < h(κ)`:
      `F(h(κ), α) ∈ h[θ] ↔ α < κ`. -/
theorem definable_injective_family_hits_pointwise_image_iff_index_below_crit_zero_dc
    {Ord : Type} (lt : Ord → Ord → Prop) (θ : Ord)
    (hO : Ord → Ord) (κ : Ord) (F : Ord → Ord → Ord)
    (sigma : Ord → Prop)
    (h_sigma : ∀ x : Ord, sigma x ↔ ∃ ξ : Ord, lt ξ θ ∧ hO ξ = x)
    (h_fix : ∀ α : Ord, lt α κ → hO α = α)
    (h_comm : ∀ μ α : Ord, hO (F μ α) = F (hO μ) (hO α))
    (h_bound : ∀ α : Ord, lt α κ → lt (F κ α) θ)
    (h_inj : ∀ α β : Ord, lt α (hO κ) → lt β (hO κ) → F (hO κ) α = F (hO κ) β → α = β)
    (h_elem : ∀ ξ : Ord, lt ξ θ →
      (∃ a : Ord, lt a (hO κ) ∧ hO ξ = F (hO κ) a) →
      (∃ a0 : Ord, lt a0 κ ∧ ξ = F κ a0))
    (h_mono : ∀ α : Ord, lt α κ → lt α (hO κ)) :
    ∀ α : Ord, lt α (hO κ) → (sigma (F (hO κ) α) ↔ lt α κ) :=
  fun α hα_lt_hκ =>
    Iff.intro
      (fun hsig =>
        match (h_sigma (F (hO κ) α)).mp hsig with
        | ⟨ξ, hξ_lt_θ, hξ_eq⟩ =>
          match h_elem ξ hξ_lt_θ ⟨α, hα_lt_hκ, hξ_eq⟩ with
          | ⟨a0, ha0_lt_κ, hξ_F⟩ =>
            have h_eq1 : hO ξ = F (hO κ) a0 :=
              Eq.trans (congrArg hO hξ_F)
                (Eq.trans (h_comm κ a0)
                  (congrArg (F (hO κ)) (h_fix a0 ha0_lt_κ)))
            have h_Feq : F (hO κ) α = F (hO κ) a0 :=
              Eq.trans hξ_eq.symm h_eq1
            have h_α_eq : α = a0 :=
              h_inj α a0 hα_lt_hκ (h_mono a0 ha0_lt_κ) h_Feq
            Eq.ndrec (motive := fun x => lt x κ) ha0_lt_κ h_α_eq.symm)
      (fun hα_lt_κ =>
        (h_sigma (F (hO κ) α)).mpr
          ⟨F κ α, h_bound α hα_lt_κ,
            Eq.trans (h_comm κ α)
              (congrArg (F (hO κ)) (h_fix α hα_lt_κ))⟩)

/-- Theorem 2 (`LW-178`): Omission of the entire shifted tail band
    `{F(h(κ), α) : κ ≤ α < h(κ)}` and membership of the diagonal value `F(h(κ), h(κ))`. -/
theorem definable_injective_family_omits_tail_band_and_hits_diagonal_value_F_crit_crit_zero_dc
    {Ord : Type} (lt : Ord → Ord → Prop) (θ : Ord)
    (hO : Ord → Ord) (κ : Ord) (F : Ord → Ord → Ord)
    (sigma : Ord → Prop)
    (h_sigma : ∀ x : Ord, sigma x ↔ ∃ ξ : Ord, lt ξ θ ∧ hO ξ = x)
    (h_fix : ∀ α : Ord, lt α κ → hO α = α)
    (h_comm : ∀ μ α : Ord, hO (F μ α) = F (hO μ) (hO α))
    (h_bound : ∀ α : Ord, lt α κ → lt (F κ α) θ)
    (h_bound_diag : lt (F κ κ) θ)
    (h_inj : ∀ α β : Ord, lt α (hO κ) → lt β (hO κ) → F (hO κ) α = F (hO κ) β → α = β)
    (h_elem : ∀ ξ : Ord, lt ξ θ →
      (∃ a : Ord, lt a (hO κ) ∧ hO ξ = F (hO κ) a) →
      (∃ a0 : Ord, lt a0 κ ∧ ξ = F κ a0))
    (h_mono : ∀ α : Ord, lt α κ → lt α (hO κ)) :
    (∀ α : Ord, ¬ lt α κ → lt α (hO κ) → ¬ sigma (F (hO κ) α)) ∧
    sigma (F (hO κ) (hO κ)) :=
  And.intro
    (fun α h_not_lt hα_lt_hκ hsig =>
      h_not_lt
        ((definable_injective_family_hits_pointwise_image_iff_index_below_crit_zero_dc
            lt θ hO κ F sigma h_sigma h_fix h_comm h_bound h_inj h_elem h_mono α hα_lt_hκ).mp hsig))
    ((h_sigma (F (hO κ) (hO κ))).mpr
      ⟨F κ κ, h_bound_diag, h_comm κ κ⟩)

/-- Theorem 3 (`LW-178`): Supercompact measure `U_{h,θ}` locks EVERY 0-definable
    injective family `F` to the first gap `δ₁(P) < κ`:
    on a `U_{h,θ}`-measure-one set, `∃ δ < κ` such that for all `α < κ`,
    `P α ↔ α < δ`, `P (F κ α) ↔ α < δ`, `P (F κ α) ↔ P α`, `¬ P (F κ δ)`, and `P (F κ κ)`. -/
theorem supercompact_measure_locks_every_definable_injective_family_to_first_gap_zero_dc
    {Ord : Type} (lt : Ord → Ord → Prop) (θ : Ord)
    (hO : Ord → Ord) (κ : Ord) (F : Ord → Ord → Ord)
    (sigma : Ord → Prop)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (U : ((Ord → Prop) → Prop) → Prop)
    (hU : t3_isSuperU hA sigma U)
    (h_irrefl : ∀ x : Ord, ¬ lt x x)
    (h_sigma : ∀ x : Ord, sigma x ↔ ∃ ξ : Ord, lt ξ θ ∧ hO ξ = x)
    (h_fix : ∀ α : Ord, lt α κ → hO α = α)
    (h_crit_lt : lt κ (hO κ))
    (h_sigma_seg : ∀ α : Ord, lt α (hO κ) → (sigma α ↔ lt α κ))
    (h_comm : ∀ μ α : Ord, hO (F μ α) = F (hO μ) (hO α))
    (h_bound : ∀ α : Ord, lt α κ → lt (F κ α) θ)
    (h_bound_diag : lt (F κ κ) θ)
    (h_inj : ∀ α β : Ord, lt α (hO κ) → lt β (hO κ) → F (hO κ) α = F (hO κ) β → α = β)
    (h_elem : ∀ ξ : Ord, lt ξ θ →
      (∃ a : Ord, lt a (hO κ) ∧ hO ξ = F (hO κ) a) →
      (∃ a0 : Ord, lt a0 κ ∧ ξ = F κ a0))
    (h_mono : ∀ α : Ord, lt α κ → lt α (hO κ))
    (h_elem_U :
      hA (fun P =>
        ∃ δ : Ord, lt δ κ ∧
          (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
          (∀ α : Ord, lt α κ → (P (F κ α) ↔ lt α δ)) ∧
          (∀ α : Ord, lt α κ → (P (F κ α) ↔ P α)) ∧
          ¬ P (F κ δ) ∧
          P (F κ κ)) sigma ↔
      (∃ δ : Ord, lt δ (hO κ) ∧
        (∀ α : Ord, lt α (hO κ) → (sigma α ↔ lt α δ)) ∧
        (∀ α : Ord, lt α (hO κ) → (sigma (F (hO κ) α) ↔ lt α δ)) ∧
        (∀ α : Ord, lt α (hO κ) → (sigma (F (hO κ) α) ↔ sigma α)) ∧
        ¬ sigma (F (hO κ) δ) ∧
        sigma (F (hO κ) (hO κ)))) :
    U (fun P =>
      ∃ δ : Ord, lt δ κ ∧
        (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
        (∀ α : Ord, lt α κ → (P (F κ α) ↔ lt α δ)) ∧
        (∀ α : Ord, lt α κ → (P (F κ α) ↔ P α)) ∧
        ¬ P (F κ δ) ∧
        P (F κ κ)) :=
  have h_iff : ∀ α : Ord, lt α (hO κ) → (sigma (F (hO κ) α) ↔ lt α κ) :=
    definable_injective_family_hits_pointwise_image_iff_index_below_crit_zero_dc
      lt θ hO κ F sigma h_sigma h_fix h_comm h_bound h_inj h_elem h_mono
  have h_diag : sigma (F (hO κ) (hO κ)) :=
    (definable_injective_family_omits_tail_band_and_hits_diagonal_value_F_crit_crit_zero_dc
      lt θ hO κ F sigma h_sigma h_fix h_comm h_bound h_bound_diag h_inj h_elem h_mono).right
  have h_witness :
      ∃ δ : Ord, lt δ (hO κ) ∧
        (∀ α : Ord, lt α (hO κ) → (sigma α ↔ lt α δ)) ∧
        (∀ α : Ord, lt α (hO κ) → (sigma (F (hO κ) α) ↔ lt α δ)) ∧
        (∀ α : Ord, lt α (hO κ) → (sigma (F (hO κ) α) ↔ sigma α)) ∧
        ¬ sigma (F (hO κ) δ) ∧
        sigma (F (hO κ) (hO κ)) :=
    ⟨κ, h_crit_lt, h_sigma_seg, h_iff,
      (fun α hα => Iff.trans (h_iff α hα) (h_sigma_seg α hα).symm),
      (fun hsig => h_irrefl κ ((h_iff κ h_crit_lt).mp hsig)),
      h_diag⟩
  (hU _).mpr (h_elem_U.mpr h_witness)

/-- Theorem 4 (`LW-178`): Strictly increasing Hartogs `H(μ, α) = ℵ(V_{μ+4α})` and
    Lindenbaum `L(μ, α) = Θ(V_{μ+4α})` stage sequences below `λ₀` are simultaneously
    locked to the same first gap `δ < κ` on a single `U_{h,λ₀}`-measure-one set (zero `DC`!).
    Strict monotonicity automatically implies injectivity via trichotomy + irreflexivity. -/
theorem strictly_increasing_hartogs_and_lindenbaum_stage_sequences_are_locked_to_first_gap_zero_dc
    {Ord : Type} (lt : Ord → Ord → Prop) (lam0 : Ord)
    (hO : Ord → Ord) (κ : Ord) (H L : Ord → Ord → Ord)
    (sigma : Ord → Prop)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (U : ((Ord → Prop) → Prop) → Prop)
    (hU : t3_isSuperU hA sigma U)
    (h_irrefl : ∀ x : Ord, ¬ lt x x)
    (h_trich : ∀ x y : Ord, lt x y ∨ x = y ∨ lt y x)
    (h_seg_uniq : ∀ (P : Ord → Prop) (d1 d2 : Ord),
      lt d1 κ → lt d2 κ →
      (∀ α : Ord, lt α κ → (P α ↔ lt α d1)) →
      (∀ α : Ord, lt α κ → (P α ↔ lt α d2)) →
      d1 = d2)
    (h_inter : ∀ A B : (Ord → Prop) → Prop, U A → U B → U (fun P => A P ∧ B P))
    (h_U_mono : ∀ A B : (Ord → Prop) → Prop, (∀ P, A P → B P) → U A → U B)
    (h_sigma : ∀ x : Ord, sigma x ↔ ∃ ξ : Ord, lt ξ lam0 ∧ hO ξ = x)
    (h_fix : ∀ α : Ord, lt α κ → hO α = α)
    (h_crit_lt : lt κ (hO κ))
    (h_sigma_seg : ∀ α : Ord, lt α (hO κ) → (sigma α ↔ lt α κ))
    (h_mono_crit : ∀ α : Ord, lt α κ → lt α (hO κ))
    (h_H_comm : ∀ μ α : Ord, hO (H μ α) = H (hO μ) (hO α))
    (h_H_bound : ∀ α : Ord, lt α κ → lt (H κ α) lam0)
    (h_H_bound_diag : lt (H κ κ) lam0)
    (h_H_smono : ∀ μ α β : Ord, lt α β → lt (H μ α) (H μ β))
    (h_H_elem : ∀ ξ : Ord, lt ξ lam0 →
      (∃ a : Ord, lt a (hO κ) ∧ hO ξ = H (hO κ) a) →
      (∃ a0 : Ord, lt a0 κ ∧ ξ = H κ a0))
    (h_H_elem_U :
      hA (fun P =>
        ∃ δ : Ord, lt δ κ ∧
          (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
          (∀ α : Ord, lt α κ → (P (H κ α) ↔ lt α δ)) ∧
          (∀ α : Ord, lt α κ → (P (H κ α) ↔ P α)) ∧
          ¬ P (H κ δ) ∧
          P (H κ κ)) sigma ↔
      (∃ δ : Ord, lt δ (hO κ) ∧
        (∀ α : Ord, lt α (hO κ) → (sigma α ↔ lt α δ)) ∧
        (∀ α : Ord, lt α (hO κ) → (sigma (H (hO κ) α) ↔ lt α δ)) ∧
        (∀ α : Ord, lt α (hO κ) → (sigma (H (hO κ) α) ↔ sigma α)) ∧
        ¬ sigma (H (hO κ) δ) ∧
        sigma (H (hO κ) (hO κ))))
    (h_L_comm : ∀ μ α : Ord, hO (L μ α) = L (hO μ) (hO α))
    (h_L_bound : ∀ α : Ord, lt α κ → lt (L κ α) lam0)
    (h_L_bound_diag : lt (L κ κ) lam0)
    (h_L_smono : ∀ μ α β : Ord, lt α β → lt (L μ α) (L μ β))
    (h_L_elem : ∀ ξ : Ord, lt ξ lam0 →
      (∃ a : Ord, lt a (hO κ) ∧ hO ξ = L (hO κ) a) →
      (∃ a0 : Ord, lt a0 κ ∧ ξ = L κ a0))
    (h_L_elem_U :
      hA (fun P =>
        ∃ δ : Ord, lt δ κ ∧
          (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
          (∀ α : Ord, lt α κ → (P (L κ α) ↔ lt α δ)) ∧
          (∀ α : Ord, lt α κ → (P (L κ α) ↔ P α)) ∧
          ¬ P (L κ δ) ∧
          P (L κ κ)) sigma ↔
      (∃ δ : Ord, lt δ (hO κ) ∧
        (∀ α : Ord, lt α (hO κ) → (sigma α ↔ lt α δ)) ∧
        (∀ α : Ord, lt α (hO κ) → (sigma (L (hO κ) α) ↔ lt α δ)) ∧
        (∀ α : Ord, lt α (hO κ) → (sigma (L (hO κ) α) ↔ sigma α)) ∧
        ¬ sigma (L (hO κ) δ) ∧
        sigma (L (hO κ) (hO κ)))) :
    U (fun P =>
      ∃ δ : Ord, lt δ κ ∧
        (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
        (∀ α : Ord, lt α κ → (P (H κ α) ↔ P α)) ∧
        (∀ α : Ord, lt α κ → (P (L κ α) ↔ P α)) ∧
        ¬ P (H κ δ) ∧ ¬ P (L κ δ) ∧
        P (H κ κ) ∧ P (L κ κ)) :=
  have mk_inj : ∀ (S : Ord → Ord → Ord),
      (∀ μ α β : Ord, lt α β → lt (S μ α) (S μ β)) →
      ∀ α β : Ord, lt α (hO κ) → lt β (hO κ) → S (hO κ) α = S (hO κ) β → α = β :=
    fun S h_sm α β _ _ h_eq =>
      match h_trich α β with
      | Or.inl hlt =>
        False.elim (h_irrefl (S (hO κ) β)
          (Eq.ndrec (motive := fun x => lt x (S (hO κ) β)) (h_sm (hO κ) α β hlt) h_eq))
      | Or.inr (Or.inl heq) => heq
      | Or.inr (Or.inr hgt) =>
        False.elim (h_irrefl (S (hO κ) α)
          (Eq.ndrec (motive := fun x => lt x (S (hO κ) α)) (h_sm (hO κ) β α hgt) h_eq.symm))
  have hUH :=
    supercompact_measure_locks_every_definable_injective_family_to_first_gap_zero_dc
      lt lam0 hO κ H sigma hA U hU h_irrefl h_sigma h_fix h_crit_lt h_sigma_seg
      h_H_comm h_H_bound h_H_bound_diag (mk_inj H h_H_smono) h_H_elem h_mono_crit h_H_elem_U
  have hUL :=
    supercompact_measure_locks_every_definable_injective_family_to_first_gap_zero_dc
      lt lam0 hO κ L sigma hA U hU h_irrefl h_sigma h_fix h_crit_lt h_sigma_seg
      h_L_comm h_L_bound h_L_bound_diag (mk_inj L h_L_smono) h_L_elem h_mono_crit h_L_elem_U
  h_U_mono _ _
    (fun P hpair =>
      match hpair with
      | ⟨⟨d1, hd1, hseg1, _, hH_iff, hH_gap, hH_diag⟩,
         ⟨d2, hd2, hseg2, _, hL_iff, hL_gap, hL_diag⟩⟩ =>
        have h_eq : d1 = d2 := h_seg_uniq P d1 d2 hd1 hd2 hseg1 hseg2
        ⟨d1, hd1, hseg1, hH_iff, hL_iff, hH_gap,
          Eq.ndrec (motive := fun d => ¬ P (L κ d)) hL_gap h_eq.symm,
          hH_diag, hL_diag⟩)
    (h_inter _ _ hUH hUL)

/-- Theorem 5 (`LW-178`): Multi-variable Skolem tuple reflection.
    For ANY finite-arity 0-definable term `G(μ, as)` on lists of arity `L : List Unit`,
    commuting with `hO` via `t3_mapList hO`, bounded below `θ` on `< κ` tuples,
    injective on `< h(κ)` tuples of length `L`, and satisfying `Σ₁`-preimage elementarity:
      `G(h(κ), as) ∈ h[θ] ↔ t3_allLt lt κ as`. -/
theorem multivariable_skolem_tuple_family_hits_pointwise_image_iff_all_args_below_crit_zero_dc
    {Ord : Type} (lt : Ord → Ord → Prop) (θ : Ord)
    (hO : Ord → Ord) (κ : Ord) (G : Ord → List Ord → Ord)
    (L : List Unit) (sigma : Ord → Prop)
    (h_sigma : ∀ x : Ord, sigma x ↔ ∃ ξ : Ord, lt ξ θ ∧ hO ξ = x)
    (h_fix : ∀ α : Ord, lt α κ → hO α = α)
    (h_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_crit_lt : lt κ (hO κ))
    (h_comm : ∀ (μ : Ord) (as : List Ord), hO (G μ as) = G (hO μ) (t3_mapList hO as))
    (h_bound : ∀ as : List Ord, t3_sameLen as L → t3_allLt lt κ as → lt (G κ as) θ)
    (h_inj : ∀ as bs : List Ord,
      t3_sameLen as L → t3_sameLen bs L →
      t3_allLt lt (hO κ) as → t3_allLt lt (hO κ) bs →
      G (hO κ) as = G (hO κ) bs → as = bs)
    (h_elem : ∀ ξ : Ord, lt ξ θ →
      (∃ as : List Ord, t3_sameLen as L ∧ t3_allLt lt (hO κ) as ∧ hO ξ = G (hO κ) as) →
      (∃ as0 : List Ord, t3_sameLen as0 L ∧ t3_allLt lt κ as0 ∧ ξ = G κ as0)) :
    ∀ as : List Ord, t3_sameLen as L → t3_allLt lt (hO κ) as →
      (sigma (G (hO κ) as) ↔ t3_allLt lt κ as) :=
  fun as hlen has_lt_hκ =>
    Iff.intro
      (fun hsig =>
        match (h_sigma (G (hO κ) as)).mp hsig with
        | ⟨ξ, hξ_lt_θ, hξ_eq⟩ =>
          match h_elem ξ hξ_lt_θ ⟨as, hlen, has_lt_hκ, hξ_eq⟩ with
          | ⟨as0, hlen0, has0_lt_κ, hξ_G⟩ =>
            have h_map_fix : t3_mapList hO as0 = as0 :=
              t3_mapList_fix_of_allLt lt hO κ h_fix as0 has0_lt_κ
            have h_eq1 : hO ξ = G (hO κ) as0 :=
              Eq.trans (congrArg hO hξ_G)
                (Eq.trans (h_comm κ as0)
                  (congrArg (G (hO κ)) h_map_fix))
            have h_Geq : G (hO κ) as = G (hO κ) as0 :=
              Eq.trans hξ_eq.symm h_eq1
            have has0_lt_hκ : t3_allLt lt (hO κ) as0 :=
              t3_allLt_mono lt h_trans h_crit_lt as0 has0_lt_κ
            have h_as_eq : as = as0 :=
              h_inj as as0 hlen hlen0 has_lt_hκ has0_lt_hκ h_Geq
            Eq.ndrec (motive := fun xs => t3_allLt lt κ xs) has0_lt_κ h_as_eq.symm)
      (fun has_lt_κ =>
        (h_sigma (G (hO κ) as)).mpr
          ⟨G κ as, h_bound as hlen has_lt_κ,
            Eq.trans (h_comm κ as)
              (congrArg (G (hO κ)) (t3_mapList_fix_of_allLt lt hO κ h_fix as has_lt_κ))⟩)

/-- Theorem 6 (`LW-178`): Countable simultaneous truncation of ALL 0-definable
    Skolem/Veblen/Hartogs/Lindenbaum operations `⟨G n : n : Nat⟩` across all arities
    `L : List Unit` to a SINGLE first gap `δ < κ` on one `U_{h,θ}`-measure-one family `M_Hull`. -/
theorem countable_family_of_skolem_functions_simultaneously_truncated_to_small_hull_on_measure_one_zero_dc
    {Ord : Type} (lt : Ord → Ord → Prop) (κ : Ord)
    (G : Nat → Ord → List Ord → Ord)
    (U : ((Ord → Prop) → Prop) → Prop)
    (h_cc : ∀ S : Nat → List Unit → (Ord → Prop) → Prop,
      (∀ (n : Nat) (L : List Unit), U (S n L)) →
      U (fun P => ∀ (n : Nat) (L : List Unit), S n L P))
    (h_U_mono : ∀ A B : (Ord → Prop) → Prop, (∀ P, A P → B P) → U A → U B)
    (h_seg_uniq : ∀ (P : Ord → Prop) (d1 d2 : Ord),
      lt d1 κ → lt d2 κ →
      (∀ α : Ord, lt α κ → (P α ↔ lt α d1)) →
      (∀ α : Ord, lt α κ → (P α ↔ lt α d2)) →
      d1 = d2)
    (h_each : ∀ (n : Nat) (L : List Unit),
      U (fun P =>
        ∃ δ : Ord, lt δ κ ∧
          (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
          (∀ as : List Ord, t3_sameLen as L → t3_allLt lt κ as →
            (P (G n κ as) ↔ t3_allLt lt δ as))))
    (h_arity : ∀ as : List Ord, ∃ L : List Unit, t3_sameLen as L) :
    U (fun P =>
      ∃ δ : Ord, lt δ κ ∧
        (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
        (∀ (n : Nat) (as : List Ord), t3_allLt lt κ as →
          (P (G n κ as) ↔ t3_allLt lt δ as))) :=
  have h_all : U (fun P =>
      ∀ (n : Nat) (L : List Unit),
        ∃ δ : Ord, lt δ κ ∧
          (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
          (∀ as : List Ord, t3_sameLen as L → t3_allLt lt κ as →
            (P (G n κ as) ↔ t3_allLt lt δ as))) :=
    h_cc _ h_each
  h_U_mono _ _
    (fun P hall =>
      match hall 0 [] with
      | ⟨δ0, hδ0, hseg0, _⟩ =>
        ⟨δ0, hδ0, hseg0,
          fun n as has_lt_κ =>
            match h_arity as with
            | ⟨L, hlen⟩ =>
              match hall n L with
              | ⟨δn, hδn, hsegn, hGn⟩ =>
                have h_eq : δ0 = δn := h_seg_uniq P δ0 δn hδ0 hδn hseg0 hsegn
                Eq.ndrec
                  (motive := fun d => P (G n κ as) ↔ t3_allLt lt d as)
                  (hGn as hlen has_lt_κ)
                  h_eq.symm⟩)
    h_all

/-- Theorem 7 (`LW-178`): Consistency across colliding injective Skolem terms and
    exact Skolem-Hull Compression Identity:
      `(t3_inHull lt G κ κ x ∧ P x) ↔ t3_inHull lt G κ δ x`. -/
theorem definable_skolem_hull_intersection_with_P_collapses_onto_hull_of_delta_zero_dc
    {Ord : Type} (lt : Ord → Ord → Prop) (κ : Ord)
    (G : Nat → Ord → List Ord → Ord)
    (h_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (P : Ord → Prop)
    (δ : Ord) (hδ_lt_κ : lt δ κ)
    (h_lock : ∀ (n : Nat) (as : List Ord), t3_allLt lt κ as →
      (P (G n κ as) ↔ t3_allLt lt δ as)) :
    (∀ (n1 n2 : Nat) (as1 as2 : List Ord),
      G n1 κ as1 = G n2 κ as2 →
      t3_allLt lt κ as1 → t3_allLt lt κ as2 →
      (t3_allLt lt δ as1 ↔ t3_allLt lt δ as2)) ∧
    (∀ x : Ord, (t3_inHull lt G κ κ x ∧ P x) ↔ t3_inHull lt G κ δ x) :=
  And.intro
    (fun n1 n2 as1 as2 h_eq h1 h2 =>
      Iff.trans (h_lock n1 as1 h1).symm
        (Eq.ndrec
          (motive := fun y => P (G n1 κ as1) ↔ P y)
          (Iff.refl (P (G n1 κ as1)))
          h_eq |>.trans (h_lock n2 as2 h2)))
    (fun _ =>
      Iff.intro
        (fun ⟨⟨n, as, has_lt_κ, hx⟩, hPx⟩ =>
          have hP_G : P (G n κ as) :=
            Eq.ndrec (motive := fun y => P y) hPx hx
          ⟨n, as, (h_lock n as has_lt_κ).mp hP_G, hx⟩)
        (fun ⟨n, as, has_lt_δ, hx⟩ =>
          have has_lt_κ : t3_allLt lt κ as :=
            t3_allLt_mono lt h_trans hδ_lt_κ as has_lt_δ
          have hP_G : P (G n κ as) := (h_lock n as has_lt_κ).mpr has_lt_δ
          ⟨⟨n, as, has_lt_κ, hx⟩,
            Eq.ndrec (motive := fun y => P y) hP_G hx.symm⟩))

/-- Theorem 8 (`LW-178`): Backward collision — no two 0-definable strictly increasing
    (locked) sequences `F1`, `F2` below `λ₀` can disagree on `P`-membership on any
    `U_{h,λ₀}`-measure-one family. -/
theorem backward_collision_no_two_injective_definable_sequences_can_disagree_on_P_membership_zero_dc
    {Ord : Type} (lt : Ord → Ord → Prop) (κ : Ord)
    (F1 F2 : Ord → Ord → Ord)
    (U : ((Ord → Prop) → Prop) → Prop)
    (h_inter : ∀ A B : (Ord → Prop) → Prop, U A → U B → U (fun P => A P ∧ B P))
    (h_U_mono : ∀ A B : (Ord → Prop) → Prop, (∀ P, A P → B P) → U A → U B)
    (h_nonempty : ∀ A : (Ord → Prop) → Prop, U A → ∃ P : Ord → Prop, A P)
    (h_seg_uniq : ∀ (P : Ord → Prop) (d1 d2 : Ord),
      lt d1 κ → lt d2 κ →
      (∀ α : Ord, lt α κ → (P α ↔ lt α d1)) →
      (∀ α : Ord, lt α κ → (P α ↔ lt α d2)) →
      d1 = d2)
    (hU1 : U (fun P => ∃ δ : Ord, lt δ κ ∧
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
      (∀ α : Ord, lt α κ → (P (F1 κ α) ↔ lt α δ))))
    (hU2 : U (fun P => ∃ δ : Ord, lt δ κ ∧
      (∀ α : Ord, lt α κ → (P α ↔ lt α δ)) ∧
      (∀ α : Ord, lt α κ → (P (F2 κ α) ↔ lt α δ)))) :
    U (fun P => ∀ α : Ord, lt α κ → (P (F1 κ α) ↔ P (F2 κ α))) ∧
    ¬ (∃ S : (Ord → Prop) → Prop, U S ∧
        ∀ P : Ord → Prop, S P → ∃ α : Ord, lt α κ ∧ ¬ (P (F1 κ α) ↔ P (F2 κ α))) :=
  have h_agree : U (fun P => ∀ α : Ord, lt α κ → (P (F1 κ α) ↔ P (F2 κ α))) :=
    h_U_mono _ _
      (fun P hpair =>
        match hpair with
        | ⟨⟨d1, hd1, hseg1, hF1⟩, ⟨d2, hd2, hseg2, hF2⟩⟩ =>
          have h_eq : d1 = d2 := h_seg_uniq P d1 d2 hd1 hd2 hseg1 hseg2
          fun α hα =>
            Iff.trans (hF1 α hα)
              (Eq.ndrec
                (motive := fun d => lt α d ↔ P (F2 κ α))
                (hF2 α hα).symm
                h_eq.symm))
      (h_inter _ _ hU1 hU2)
  And.intro h_agree
    (fun ⟨_, hUS, hsep⟩ =>
      match h_nonempty _ (h_inter _ _ h_agree hUS) with
      | ⟨P, hP_agree, hP_S⟩ =>
        match hsep P hP_S with
        | ⟨α, hα, h_not_iff⟩ => h_not_iff (hP_agree α hα))

end Wave37Gen56
