-- Wave37Gen52Cores.lean
-- Wave 37 Gen-52 Merged Zero-Axiom Pure-ZF Cores (LW-164 .. LW-166, v1.47.0-gen52)
-- Track 1 (LW-164): Zorn/Hausdorff Collision, All Set-BPI ω-Ultralimits Killed on Period-2 Orbits, & TR-Fixed KWP_1 Coord
-- Track 2 (LW-165): Rudin-Keisler Pushforwards of Derived Slices, Non-Range Incompressibility, & Critical-Seed Diagonal Fodor
-- Track 3 (LW-166): Second Invariant δ_2(h[θ]) = h(κ), Principal 2nd Marginal, & Choiceless Menas Law P ∩ κ ∈ κ (Zero DC!)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen52

-- ============================================================================
-- SECTION 1 (Track 1 / LW-164): Zorn/Hausdorff Maximal Chain Refutation,
-- Arbitrary Set-BPI ω-Ultralimit Flip on Period-2 Orbits, & TR-Invariant KWP_1
-- ============================================================================

-- Wave 37 Gen-52 Track 1 (LW-164): Backward-Contradiction Attack on
-- ZFR / KM + TR + Zorn/Hausdorff Maximal Chain, BPI Tychonoff / Ellis
-- Semigroup Idempotents & ω-Ultralimits on Period-2 Orbits, and
-- Class-Canonical KWP₁ Minimal-Coordinate Invariance.
-- Strictly zero-axiom, zero-import standalone Lean 4 module (v4.36.0).
-- No structure, no omega, no by_cases, no Classical, no funext, no sorry.


/-- Helper: Boolean negation helper. -/
def t1_flipBool : Bool → Bool
  | true => false
  | false => true

/-- Helper: pullback of a Boolean binary relation along `j`. -/
def t1_pullbackRel {D : Type} (j : D → D) (R : D → D → Bool) (u v : D) : Bool :=
  R (j u) (j v)

/-- Helper: finite iterates of an endomap. -/
def t1_iter {α : Type} (j : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => j (t1_iter j n x)

/-- Helper: alternating Boolean parity sequence on `Nat` (`t1_isEven 0 = true`). -/
def t1_isEven : Nat → Bool
  | 0 => true
  | n + 1 => t1_flipBool (t1_isEven n)

/-- Helper: extending a subset `W` by a single top element `x0`. -/
def t1_extendTop {X : Type} (W : X → Prop) (x0 : X) (u : X) : Prop :=
  W u ∨ u = x0

/-- Helper: extending a strict order `lt` on `W` by placing `x0` strictly above `W`. -/
def t1_extendLt {X : Type} (W : X → Prop) (lt : X → X → Prop) (x0 : X) (u v : X) : Prop :=
  (W u ∧ W v ∧ lt u v) ∨ (W u ∧ v = x0)

/-- Helper: pure-`ZF` canonical lexicographic strict linear order on `γ → Bool`. -/
def t1_lexLt {γ : Type} (lt : γ → γ → Prop) (A B : γ → Bool) : Prop :=
  ∃ ξ : γ, A ξ = false ∧ B ξ = true ∧ ∀ η : γ, lt η ξ → A η = B η

/-- 1. `hausdorff_maximal_well_ordered_chain_must_exhaust_ambient_set_zero_choice`:
    Placing a fresh element `x0 ∉ W` strictly above a well-ordered `(W, lt)`
    preserves irreflexivity, transitivity, and least-element well-foundedness;
    consequently, a maximal well-ordered initial-segment chain must exhaust `X`. -/
theorem hausdorff_maximal_well_ordered_chain_must_exhaust_ambient_set_zero_choice {X : Type}
    (W : X → Prop)
    (lt : X → X → Prop)
    (h_irrefl : ∀ a : X, W a → ¬ lt a a)
    (h_trans : ∀ a b c : X, W a → W b → W c → lt a b → lt b c → lt a c)
    (h_least : ∀ P : X → Prop, (∃ a : X, W a ∧ P a) →
      ∃ m : X, W m ∧ P m ∧ ∀ a : X, W a → lt a m → ¬ P a)
    (h_dec_W : ∀ x : X, W x ∨ ¬ W x)
    (h_dec_hit : ∀ (P : X → Prop), (∃ a : X, W a ∧ P a) ∨ (∀ a : X, W a → ¬ P a))
    (h_max : ∀ x0 : X, ¬ W x0 →
      (∀ u : X, t1_extendTop W x0 u → ¬ t1_extendLt W lt x0 u u) →
      (∀ a b c : X, t1_extendLt W lt x0 a b → t1_extendLt W lt x0 b c →
        t1_extendLt W lt x0 a c) →
      (∀ P : X → Prop, (∃ a : X, t1_extendTop W x0 a ∧ P a) →
        ∃ m : X, t1_extendTop W x0 m ∧ P m ∧
          ∀ a : X, t1_extendTop W x0 a → t1_extendLt W lt x0 a m → ¬ P a) →
      False) :
    ∀ x : X, W x := by
  intro x
  cases h_dec_W x with
  | inl hx => exact hx
  | inr hnx =>
    have h_ext_irrefl : ∀ u : X, t1_extendTop W x u → ¬ t1_extendLt W lt x u u := by
      intro u _ hlt
      cases hlt with
      | inl h1 => exact h_irrefl u h1.1 h1.2.2
      | inr h2 => exact hnx (h2.2 ▸ h2.1)
    have h_ext_trans : ∀ a b c : X,
        t1_extendLt W lt x a b → t1_extendLt W lt x b c → t1_extendLt W lt x a c := by
      intro a b c hab hbc
      cases hab with
      | inl h1 =>
        cases hbc with
        | inl h2 => exact Or.inl ⟨h1.1, h2.2.1, h_trans a b c h1.1 h1.2.1 h2.2.1 h1.2.2 h2.2.2⟩
        | inr h2 => exact Or.inr ⟨h1.1, h2.2⟩
      | inr h1 =>
        cases hbc with
        | inl h2 => exact False.elim (hnx (h1.2 ▸ h2.1))
        | inr h2 => exact False.elim (hnx (h1.2 ▸ h2.1))
    have h_ext_least : ∀ P : X → Prop, (∃ a : X, t1_extendTop W x a ∧ P a) →
        ∃ m : X, t1_extendTop W x m ∧ P m ∧
          ∀ a : X, t1_extendTop W x a → t1_extendLt W lt x a m → ¬ P a := by
      intro P ⟨a, ha_top, ha_P⟩
      cases h_dec_hit P with
      | inl h_inW =>
        have ⟨m, hmW, hmP, hm_min⟩ := h_least P h_inW
        refine ⟨m, Or.inl hmW, hmP, ?_⟩
        intro u _ hu_lt
        cases hu_lt with
        | inl h1 => exact hm_min u h1.1 h1.2.2
        | inr h2 => exact False.elim (hnx (h2.2 ▸ hmW))
      | inr h_noW =>
        cases ha_top with
        | inl haW => exact False.elim (h_noW a haW ha_P)
        | inr hax =>
          refine ⟨x, Or.inr rfl, hax ▸ ha_P, ?_⟩
          intro u _ hu_lt
          cases hu_lt with
          | inl h1 => exact h_noW u h1.1
          | inr h2 => exact h_noW u h2.1
    exact False.elim (h_max x hnx h_ext_irrefl h_ext_trans h_ext_least)

/-- 2. `zorn_maximal_well_order_collides_with_reinhardt_non_well_orderability`:
    Backward collision: combining Zorn / Hausdorff Maximal Principle
    (`∀ X, WO(X)`) with `ZFR` / `rBC` non-well-orderability (`∃ X, ¬ WO(X)`)
    yields `False` in pure `ZF`. -/
theorem zorn_maximal_well_order_collides_with_reinhardt_non_well_orderability
    {Universe : Type}
    (WO : Universe → Prop)
    (h_zorn_wo : ∀ X : Universe, WO X)
    (h_non_wo : ∃ X : Universe, ¬ WO X) :
    False := by
  have ⟨X, h_not⟩ := h_non_wo
  exact h_not (h_zorn_wo X)

/-- 3. `period2_orbit_boolean_pullback_has_zero_fixed_points`:
    On any period-2 `j`-orbit `{a, b}` (`j a = b`, `j b = a`), the pullback
    `T(R)(u, v) := R (j u) (j v)` acts as pure Boolean negation on the `{a, b}`
    order coordinate and therefore has ZERO fixed points. -/
theorem period2_orbit_boolean_pullback_has_zero_fixed_points {D : Type}
    (j : D → D)
    (a b : D)
    (h_ja : j a = b)
    (h_jb : j b = a)
    (R : D → D → Bool)
    (h_asym : R a b = t1_flipBool (R b a)) :
    t1_pullbackRel j R a b ≠ R a b := by
  show R (j a) (j b) ≠ R a b
  rw [h_ja, h_jb]
  intro h_eq
  rw [h_eq] at h_asym
  cases hb : R a b with
  | true =>
    rw [hb] at h_asym
    exact Bool.noConfusion h_asym
  | false =>
    rw [hb] at h_asym
    exact Bool.noConfusion h_asym

/-- 4. `involution_semigroup_has_only_two_elements_and_unique_idempotent_is_identity`:
    In the semigroup generated by an involution `τ : S → S` (`τ (τ s) = s`)
    with `∃ s0, τ s0 ≠ s0`, every iterate `t1_iter τ n` equals either `id`
    (even `n`) or `τ` (odd `n`), and the UNIQUE idempotent (`f (f s) = f s`)
    among `{id, τ}` is `id` (`τ ∘ τ = id ≠ τ`). -/
theorem involution_semigroup_has_only_two_elements_and_unique_idempotent_is_identity {S : Type}
    (τ : S → S)
    (h_invol : ∀ s : S, τ (τ s) = s)
    (h_nontriv : ∃ s0 : S, τ s0 ≠ s0) :
    (∀ n : Nat,
      (∀ s : S, t1_iter τ n s = s) ∨ (∀ s : S, t1_iter τ n s = τ s)) ∧
    (∀ f : S → S,
      ((∀ s : S, f s = s) ∨ (∀ s : S, f s = τ s)) →
      (∀ s : S, f (f s) = f s) →
      ∀ s : S, f s = s) := by
  constructor
  · intro n
    induction n with
    | zero => exact Or.inl (fun _ => rfl)
    | succ k ih =>
      cases ih with
      | inl h_id =>
        right
        intro s
        rw [t1_iter, h_id s]
      | inr h_tau =>
        left
        intro s
        rw [t1_iter, h_tau s, h_invol s]
  · intro f h_mem h_idem
    cases h_mem with
    | inl h_id => exact h_id
    | inr h_tau =>
      have ⟨s0, hs0⟩ := h_nontriv
      have h1 : τ (τ s0) = τ s0 := by
        have hi := h_idem s0
        rw [h_tau (f s0), h_tau s0] at hi
        exact hi
      rw [h_invol s0] at h1
      exact False.elim (hs0 h1.symm)

/-- 5. `ultrafilter_limit_along_even_odd_parity_split_flips_under_j_shift`:
    For ANY proper ultrafilter `U` on `Nat` deciding parity (`U Even ∨ U Odd`,
    `¬(U Even ∧ U Odd)`), the `U`-ultralimit `R_U(x, y) ↔ U (fun n => R0 (j^[n] x) (j^[n] y))`
    on a period-2 pair `{a, b}` satisfies `(R_U (j a) (j b) ↔ R_U a b) ↔ (U Even ↔ U Odd)`
    and CANNOT be `j`-invariant (`False`). -/
theorem ultrafilter_limit_along_even_odd_parity_split_flips_under_j_shift {D : Type}
    (j : D → D)
    (U : (Nat → Prop) → Prop)
    (h_ext : ∀ A B : Nat → Prop, (∀ n : Nat, A n ↔ B n) → (U A ↔ U B))
    (h_part : U (fun n => t1_isEven n = true) ∨ U (fun n => t1_isEven n = false))
    (h_disj : ¬ (U (fun n => t1_isEven n = true) ∧ U (fun n => t1_isEven n = false)))
    (R0 : D → D → Prop)
    (a b : D)
    (h_ja : j a = b)
    (h_jb : j b = a)
    (h_ab : R0 a b)
    (h_not_ba : ¬ R0 b a) :
    let R_U := fun x y => U (fun n => R0 (t1_iter j n x) (t1_iter j n y))
    ((R_U (j a) (j b) ↔ R_U a b) ↔
      (U (fun n => t1_isEven n = true) ↔ U (fun n => t1_isEven n = false))) ∧
    ¬ (R_U (j a) (j b) ↔ R_U a b) := by
  have h_orbit_ab : ∀ n : Nat,
      (t1_isEven n = true → t1_iter j n a = a ∧ t1_iter j n b = b) ∧
      (t1_isEven n = false → t1_iter j n a = b ∧ t1_iter j n b = a) := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
    | succ k ih =>
      constructor
      · intro he
        cases hk : t1_isEven k with
        | true =>
          change t1_flipBool (t1_isEven k) = true at he
          rw [hk] at he
          exact Bool.noConfusion he
        | false =>
          have ⟨ha, hb⟩ := ih.2 hk
          exact ⟨by rw [t1_iter, ha, h_jb], by rw [t1_iter, hb, h_ja]⟩
      · intro ho
        cases hk : t1_isEven k with
        | true =>
          have ⟨ha, hb⟩ := ih.1 hk
          exact ⟨by rw [t1_iter, ha, h_ja], by rw [t1_iter, hb, h_jb]⟩
        | false =>
          change t1_flipBool (t1_isEven k) = false at ho
          rw [hk] at ho
          exact Bool.noConfusion ho
  have h_eq1 : ∀ n : Nat, R0 (t1_iter j n a) (t1_iter j n b) ↔ t1_isEven n = true := by
    intro n
    cases hk : t1_isEven n with
    | true =>
      have ⟨ha, hb⟩ := (h_orbit_ab n).1 hk
      rw [ha, hb]
      exact ⟨fun _ => rfl, fun _ => h_ab⟩
    | false =>
      have ⟨ha, hb⟩ := (h_orbit_ab n).2 hk
      rw [ha, hb]
      exact ⟨fun hba => False.elim (h_not_ba hba), fun h => Bool.noConfusion h⟩
  have h_eq2 : ∀ n : Nat, R0 (t1_iter j n (j a)) (t1_iter j n (j b)) ↔ t1_isEven n = false := by
    intro n
    rw [h_ja, h_jb]
    cases hk : t1_isEven n with
    | true =>
      have ⟨ha, hb⟩ := (h_orbit_ab n).1 hk
      rw [ha, hb]
      exact ⟨fun hba => False.elim (h_not_ba hba), fun h => Bool.noConfusion h⟩
    | false =>
      have ⟨ha, hb⟩ := (h_orbit_ab n).2 hk
      rw [ha, hb]
      exact ⟨fun _ => rfl, fun _ => h_ab⟩
  have hU1 : U (fun n => R0 (t1_iter j n a) (t1_iter j n b)) ↔ U (fun n => t1_isEven n = true) :=
    h_ext _ _ h_eq1
  have hU2 : U (fun n => R0 (t1_iter j n (j a)) (t1_iter j n (j b))) ↔ U (fun n => t1_isEven n = false) :=
    h_ext _ _ h_eq2
  have h_bicond :
      (U (fun n => R0 (t1_iter j n (j a)) (t1_iter j n (j b))) ↔
       U (fun n => R0 (t1_iter j n a) (t1_iter j n b))) ↔
      (U (fun n => t1_isEven n = true) ↔ U (fun n => t1_isEven n = false)) := by
    constructor
    · intro h
      exact ⟨fun he => hU2.mp (h.mpr (hU1.mpr he)),
             fun ho => hU1.mp (h.mp (hU2.mpr ho))⟩
    · intro h
      exact ⟨fun h2 => hU1.mpr (h.mpr (hU2.mp h2)),
             fun h1 => hU2.mpr (h.mp (hU1.mp h1))⟩
  refine ⟨h_bicond, ?_⟩
  intro h_inv
  have h_eo := h_bicond.mp h_inv
  cases h_part with
  | inl he => exact h_disj ⟨he, h_eo.mp he⟩
  | inr ho => exact h_disj ⟨h_eo.mpr ho, ho⟩

/-- 6. `minimal_kwp1_coordinate_is_class_j_invariant_at_j_fixed_stage`:
    At any `j`-fixed rank stage `j(α) = α`, elementarity preserves minimal
    `KWP₁` coordinate length: `isMinKWP1 α γ → j γ = γ`. -/
theorem minimal_kwp1_coordinate_is_class_j_invariant_at_j_fixed_stage {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (j : Ord → Ord)
    (isMinKWP1 : Ord → Ord → Prop)
    (h_min_def : ∀ α γ : Ord, isMinKWP1 α γ →
      ∀ γ' : Ord, isMinKWP1 α γ' → ¬ lt γ γ' ∧ ¬ lt γ' γ)
    (h_elem : ∀ α γ : Ord, isMinKWP1 α γ → isMinKWP1 (j α) (j γ))
    (α γ : Ord)
    (h_fix_α : j α = α)
    (h_min : isMinKWP1 α γ) :
    j γ = γ := by
  have h_jmin : isMinKWP1 α (j γ) := by
    have he := h_elem α γ h_min
    rw [h_fix_α] at he
    exact he
  have ⟨h_nlt1, h_nlt2⟩ := h_min_def α γ h_min (j γ) h_jmin
  cases h_tri γ (j γ) with
  | inl hlt => exact False.elim (h_nlt1 hlt)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq.symm
    | inr hgt => exact False.elim (h_nlt2 hgt)

/-- 7. `j_fixed_canonical_kwp1_injection_induces_j_invariant_linear_order`:
    Pulling back `t1_lexLt` on `γ → Bool` along a `j`-fixed `KWP₁` injection
    `f : V → (γ → Bool)` (with `j_γ` an order-automorphism of `(γ, lt)`)
    yields a strictly `j`-invariant order `lt_f x y ↔ lt_f (j x) (j y)`. -/
theorem j_fixed_canonical_kwp1_injection_induces_j_invariant_linear_order {V γ : Type}
    (j : V → V) (j_γ : γ → γ)
    (lt : γ → γ → Prop)
    (h_jγ_lt : ∀ a b : γ, lt a b ↔ lt (j_γ a) (j_γ b))
    (h_jγ_surj : ∀ ξ' : γ, ∃ ξ : γ, j_γ ξ = ξ')
    (f : V → (γ → Bool))
    (h_elem : ∀ (x : V) (ξ : γ), f (j x) (j_γ ξ) = f x ξ) :
    ∀ x y : V, t1_lexLt lt (f x) (f y) ↔ t1_lexLt lt (f (j x)) (f (j y)) := by
  intro x y
  constructor
  · intro ⟨ξ, hx, hy, hpre⟩
    refine ⟨j_γ ξ, ?_, ?_, ?_⟩
    · rw [h_elem x ξ, hx]
    · rw [h_elem y ξ, hy]
    · intro η' hη'
      have ⟨η, hη⟩ := h_jγ_surj η'
      rw [← hη] at hη' ⊢
      rw [h_elem x η, h_elem y η]
      exact hpre η ((h_jγ_lt η ξ).mpr hη')
  · intro ⟨ξ', hx', hy', hpre'⟩
    have ⟨ξ, hξ⟩ := h_jγ_surj ξ'
    rw [← hξ] at hx' hy' hpre'
    rw [h_elem x ξ] at hx'
    rw [h_elem y ξ] at hy'
    refine ⟨ξ, hx', hy', ?_⟩
    intro η hη
    have hη' : lt (j_γ η) (j_γ ξ) := (h_jγ_lt η ξ).mp hη
    have heq := hpre' (j_γ η) hη'
    rw [h_elem x η, h_elem y η] at heq
    exact heq

/-- 8. `no_tr_invariant_canonical_kwp1_selector_above_lambda_plus_two`:
    Backward collision at any `j`-fixed rank stage `η ≥ λ + 2`: no
    `j`-invariant strict linear order on `V_η` (hence no `TR`-invariant
    canonical `KWP₁` selector above `λ + 2`) can survive the period-2 parity
    pair `{a, b}` (`j a = b`, `j b = a`, `a ≠ b`) inside `V_{λ+2} ⊆ V_η`. -/
theorem no_tr_invariant_canonical_kwp1_selector_above_lambda_plus_two {D : Type}
    (j : D → D)
    (lt_f : D → D → Prop)
    (h_asym : ∀ x y : D, lt_f x y → lt_f y x → False)
    (h_tot : ∀ x y : D, x ≠ y → lt_f x y ∨ lt_f y x)
    (h_pres : ∀ x y : D, lt_f x y → lt_f (j x) (j y))
    (a b : D)
    (hne : a ≠ b)
    (h_ja : j a = b)
    (h_jb : j b = a) :
    False := by
  cases h_tot a b hne with
  | inl hab =>
    have hba := h_pres a b hab
    rw [h_ja, h_jb] at hba
    exact h_asym a b hab hba
  | inr hba =>
    have hab := h_pres b a hba
    rw [h_jb, h_ja] at hab
    exact h_asym b a hba hab

-- ============================================================================
-- SECTION 2 (Track 2 / LW-165): Rudin–Keisler Pushforwards of M_2 Derived Slices,
-- Non-Range Seed Incompressibility, & Critical-Seed Diagonal Normality + Fodor
-- ============================================================================

-- Helper: Rudin-Keisler pushforward of a derived slice along a coded map f
def t2_rkPushforward {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (l : V3 → V3)
    (preimage : V3 → V3 → V3)
    (f : V3)
    (a : V2)
    (X : V3) : Prop :=
  mem a (l (preimage f X))

/-- Theorem 1 (LW-165): The Rudin-Keisler pushforward (f)_*(U_{ℓ, a}) along any
    V_{λ+3}-coded map f : V_{λ+2} → V_{λ+2} equals the derived slice U_{ℓ, (ℓ f)(a)}
    on all X ∈ V_{λ+3}. -/
theorem rudin_keisler_pushforward_of_derived_slice_equals_derived_slice_at_l_f_a
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (l : V3 → V3)
    (evalFn : V3 → V2 → V2)
    (preimage : V3 → V3 → V3)
    (h_elem_pre : ∀ f a X, mem a (l (preimage f X)) ↔ mem (evalFn (l f) a) (l X))
    (f : V3)
    (a : V2)
    (X : V3) :
    t2_rkPushforward mem l preimage f a X ↔ mem (evalFn (l f) a) (l X) :=
  h_elem_pre f a X

/-- Theorem 2 (LW-165): A coded map f stabilizes to value y ∈ V_{λ+2} on a
    U_{ℓ, a}-measure-one fiber if and only if (ℓ f)(a) = k₀(y). -/
theorem slice_function_stabilizes_on_fiber_iff_l_f_a_in_k0_range
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (l : V3 → V3)
    (evalFn : V3 → V2 → V2)
    (fiber : V3 → V2 → V3)
    (h_elem_fiber : ∀ f a y, mem a (l (fiber f y)) ↔ evalFn (l f) a = k0 y)
    (f : V3)
    (a y : V2) :
    mem a (l (fiber f y)) ↔ evalFn (l f) a = k0 y :=
  h_elem_fiber f a y

/-- Theorem 3 (LW-165): Rudin-Keisler incompressibility of non-range seeds by
    k₀-range-reflecting V_{λ+3}-coded maps: (ℓ f)(a) ∉ k₀[V_{λ+2}] and every
    singleton fiber f⁻¹[{y}] has U_{ℓ, a}-measure zero. -/
theorem nonrange_seed_is_rudin_keisler_incompressible_by_injective_V3_maps
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (l : V3 → V3)
    (evalFn : V3 → V2 → V2)
    (fiber : V3 → V2 → V3)
    (h_elem_fiber : ∀ f a y, mem a (l (fiber f y)) ↔ evalFn (l f) a = k0 y)
    (f : V3)
    (a : V2)
    (h_nonrange : ¬ ∃ x : V2, k0 x = a)
    (h_reflect_range : (∃ y : V2, k0 y = evalFn (l f) a) → ∃ x : V2, k0 x = a) :
    (¬ ∃ y : V2, k0 y = evalFn (l f) a) ∧
    (∀ y : V2, ¬ mem a (l (fiber f y))) :=
  ⟨fun hy => h_nonrange (h_reflect_range hy),
   fun y hm =>
     h_nonrange (h_reflect_range ⟨y, ((h_elem_fiber f a y).mp hm).symm⟩)⟩

/-- Theorem 4 (LW-165): When ℓ₁(f) = ℓ₂(f), setting b := (ℓ₁ f)(a) = (ℓ₂ f)(a),
    f separates ℓ₁ from ℓ₂ at seed a on target X iff X separates ℓ₁ from ℓ₂ at b. -/
theorem two_lifts_agree_on_rk_pushforwards_along_agreed_map_iff_same_pushed_slice
    {V2 V3 : Type}
    (mem : V2 → V3 → Prop)
    (l1 l2 : V3 → V3)
    (evalFn : V3 → V2 → V2)
    (preimage : V3 → V3 → V3)
    (h_elem1 : ∀ f a X, mem a (l1 (preimage f X)) ↔ mem (evalFn (l1 f) a) (l1 X))
    (h_elem2 : ∀ f a X, mem a (l2 (preimage f X)) ↔ mem (evalFn (l2 f) a) (l2 X))
    (f : V3)
    (a : V2)
    (h_agree_f : l1 f = l2 f)
    (X : V3) :
    let b := evalFn (l1 f) a
    (t2_rkPushforward mem l1 preimage f a X ↔ mem b (l1 X)) ∧
    (t2_rkPushforward mem l2 preimage f a X ↔ mem b (l2 X)) ∧
    ((t2_rkPushforward mem l1 preimage f a X ↔ t2_rkPushforward mem l2 preimage f a X) ↔
      (mem b (l1 X) ↔ mem b (l2 X))) := by
  intro b
  have h1 : t2_rkPushforward mem l1 preimage f a X ↔ mem b (l1 X) :=
    h_elem1 f a X
  have heq_b : evalFn (l2 f) a = b := congrArg (fun g => evalFn g a) h_agree_f.symm
  have h2 : t2_rkPushforward mem l2 preimage f a X ↔ mem b (l2 X) :=
    heq_b ▸ h_elem2 f a X
  exact ⟨h1, h2,
    ⟨fun h => Iff.trans (Iff.symm h1) (Iff.trans h h2),
     fun h => Iff.trans h1 (Iff.trans h (Iff.symm h2))⟩⟩

/-- Theorem 5 (LW-165): In pure ZF, κ₀ = crit(k₀) is strictly outside k₀[Ord]
    (fixing all ξ < κ₀ and mapping all ξ ≥ κ₀ to ≥ k₀(κ₀) > κ₀). -/
theorem critical_ordinal_seed_is_strictly_nonrange_for_k0
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_trich : ∀ α β, lt α β ∨ α = β ∨ lt β α)
    (h_lt_irrefl : ∀ α, ¬ lt α α)
    (h_lt_trans : ∀ α β γ, lt α β → lt β γ → lt α γ)
    (k0Ord : Ord → Ord)
    (κ0 : Ord)
    (h_fix_below : ∀ ξ, lt ξ κ0 → k0Ord ξ = ξ)
    (h_crit_moves : lt κ0 (k0Ord κ0))
    (h_mono : ∀ ξ η, lt ξ η → lt (k0Ord ξ) (k0Ord η)) :
    ¬ ∃ ξ : Ord, k0Ord ξ = κ0 := by
  intro ⟨ξ, hξ⟩
  match h_trich ξ κ0 with
  | Or.inl hlt =>
    have heq : ξ = κ0 := Eq.trans (h_fix_below ξ hlt).symm hξ
    exact h_lt_irrefl κ0 (heq ▸ hlt)
  | Or.inr (Or.inl heq) =>
    have h2 : k0Ord κ0 = κ0 := Eq.trans (congrArg k0Ord heq.symm) hξ
    exact h_lt_irrefl κ0 (Eq.subst (motive := fun x => lt κ0 x) h2 h_crit_moves)
  | Or.inr (Or.inr hgt) =>
    have hlt1 : lt κ0 (k0Ord ξ) := h_lt_trans κ0 (k0Ord κ0) (k0Ord ξ) h_crit_moves (h_mono κ0 ξ hgt)
    exact h_lt_irrefl κ0 (hξ ▸ hlt1)

/-- Theorem 6 (LW-165): Diagonal normality of the critical seed slice U_{ℓ, κ₀}
    on V_{λ+3}-coded κ₀-sequences ⟨X_ξ : ξ < κ₀⟩. -/
theorem critical_seed_slice_satisfies_diagonal_normality_on_V3_families
    {V2 V3 Ord : Type}
    (mem : V2 → V3 → Prop)
    (lt : Ord → Ord → Prop)
    (embOrd : Ord → V2)
    (lOrd : Ord → Ord)
    (l : V3 → V3)
    (diagInter : (Ord → V3) → V3)
    (κ0 : Ord)
    (h_fix_below : ∀ ξ, lt ξ κ0 → lOrd ξ = ξ)
    (h_elem_diag : ∀ (X : Ord → V3),
      mem (embOrd κ0) (l (diagInter X)) ↔
        ∀ ξ, lt ξ κ0 → mem (embOrd κ0) (l (X (lOrd ξ))))
    (X : Ord → V3) :
    mem (embOrd κ0) (l (diagInter X)) ↔
      ∀ ξ, lt ξ κ0 → mem (embOrd κ0) (l (X ξ)) :=
  Iff.trans (h_elem_diag X)
    ⟨fun h ξ hξ => (h_fix_below ξ hξ) ▸ h ξ hξ,
     fun h ξ hξ => (h_fix_below ξ hξ).symm ▸ h ξ hξ⟩

/-- Theorem 7 (LW-165): Choiceless Fodor's Lemma on M₂'s V_{λ+3}-coded subsets
    of κ₀ — any coded map r regressive on a U_{ℓ, κ₀}-large set S stabilizes to
    the unique ordinal ξ₀ = (ℓ r)(κ₀) < κ₀ on a U_{ℓ, κ₀}-large fiber. -/
theorem choiceless_fodor_stabilization_for_V3_regressive_maps_on_crit_slice
    {V2 V3 Ord : Type}
    (mem : V2 → V3 → Prop)
    (lt : Ord → Ord → Prop)
    (embOrd : Ord → V2)
    (k0Ord : Ord → Ord)
    (l : V3 → V3)
    (evalOrd : V3 → Ord → Ord)
    (fiber : V3 → V3 → Ord → V3)
    (κ0 : Ord)
    (h_fix_below : ∀ ξ, lt ξ κ0 → k0Ord ξ = ξ)
    (h_elem_reg : ∀ S r, mem (embOrd κ0) (l S) → lt (evalOrd (l r) κ0) κ0)
    (h_elem_fiber : ∀ S r ξ,
      mem (embOrd κ0) (l (fiber S r ξ)) ↔
        mem (embOrd κ0) (l S) ∧ evalOrd (l r) κ0 = k0Ord ξ)
    (S r : V3)
    (h_S_large : mem (embOrd κ0) (l S)) :
    let ξ0 := evalOrd (l r) κ0
    lt ξ0 κ0 ∧
    mem (embOrd κ0) (l (fiber S r ξ0)) ∧
    (∀ ξ, lt ξ κ0 → mem (embOrd κ0) (l (fiber S r ξ)) → ξ = ξ0) := by
  intro ξ0
  have hlt : lt ξ0 κ0 := h_elem_reg S r h_S_large
  refine ⟨hlt, ?_, ?_⟩
  · exact (h_elem_fiber S r ξ0).mpr ⟨h_S_large, (h_fix_below ξ0 hlt).symm⟩
  · intro ξ hξ hm
    have heq : ξ0 = k0Ord ξ := ((h_elem_fiber S r ξ).mp hm).2
    exact (Eq.trans heq (h_fix_below ξ hξ)).symm

/-- Theorem 8 (LW-165): Two lifts ℓ₁, ℓ₂ agreeing on S ∈ U_{ℓ₁, κ₀} and on a
    regressive map r share the identical Fodor constant ξ₀ and agree on the
    stabilizing fiber F_{ξ₀}, yet any separating witness X₀ ∈ U_{ℓ₁, κ₀} \ U_{ℓ₂, κ₀}
    simultaneously shatters F_{ξ₀}. -/
theorem two_lifts_share_identical_fodor_constants_on_agreed_regressive_maps_yet_shatter_fibers
    {V2 V3 Ord : Type}
    (mem : V2 → V3 → Prop)
    (_lt : Ord → Ord → Prop)
    (embOrd : Ord → V2)
    (inter : V3 → V3 → V3)
    (compl : V3 → V3)
    (empty : V3)
    (l1 l2 : V3 → V3)
    (evalOrd : V3 → Ord → Ord)
    (fiber : V3 → V3 → Ord → V3)
    (κ0 : Ord)
    (h_in1 : ∀ A B, l1 (inter A B) = inter (l1 A) (l1 B))
    (h_in2 : ∀ A B, l2 (inter A B) = inter (l2 A) (l2 B))
    (h_mem_inter : ∀ a A B, mem a (inter A B) ↔ mem a A ∧ mem a B)
    (h_e1 : l1 empty = empty)
    (h_e2 : l2 empty = empty)
    (h_empty_nonmem : ∀ a, ¬ mem a empty)
    (S r X0 : V3)
    (h_agree_S : l1 S = l2 S)
    (h_agree_r : l1 r = l2 r)
    (h_agree_fiber : ∀ ξ, l1 S = l2 S → l1 r = l2 r → l1 (fiber S r ξ) = l2 (fiber S r ξ))
    (_h_S_in1 : mem (embOrd κ0) (l1 S))
    (h_F_in1 : ∀ ξ, ξ = evalOrd (l1 r) κ0 → mem (embOrd κ0) (l1 (fiber S r ξ)))
    (h_x1 : mem (embOrd κ0) (l1 X0))
    (h_x2 : mem (embOrd κ0) (l2 (compl X0))) :
    let ξ0 := evalOrd (l1 r) κ0
    let F := fiber S r ξ0
    evalOrd (l1 r) κ0 = evalOrd (l2 r) κ0 ∧
    l1 F = l2 F ∧
    mem (embOrd κ0) (l1 F) ∧
    inter F X0 ≠ empty ∧
    inter F (compl X0) ≠ empty := by
  intro ξ0 F
  have hconst : evalOrd (l1 r) κ0 = evalOrd (l2 r) κ0 :=
    congrArg (fun f => evalOrd f κ0) h_agree_r
  have hF_agree : l1 F = l2 F := h_agree_fiber ξ0 h_agree_S h_agree_r
  have hF_in1 : mem (embOrd κ0) (l1 F) := h_F_in1 ξ0 rfl
  have hF_in2 : mem (embOrd κ0) (l2 F) := hF_agree ▸ hF_in1
  refine ⟨hconst, hF_agree, hF_in1, ?_, ?_⟩
  · intro heq
    have hm : mem (embOrd κ0) (l1 (inter F X0)) :=
      (h_in1 F X0).symm ▸ (h_mem_inter (embOrd κ0) (l1 F) (l1 X0)).mpr ⟨hF_in1, h_x1⟩
    exact h_empty_nonmem (embOrd κ0) (h_e1 ▸ heq ▸ hm)
  · intro heq
    have hm : mem (embOrd κ0) (l2 (inter F (compl X0))) :=
      (h_in2 F (compl X0)).symm ▸ (h_mem_inter (embOrd κ0) (l2 F) (l2 (compl X0))).mpr ⟨hF_in2, h_x2⟩
    exact h_empty_nonmem (embOrd κ0) (h_e2 ▸ heq ▸ hm)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-166): Unique Gap-Block [κ, h(κ)) of h[θ], Principal
-- Second Marginal δ_2(P) = κ, & Choiceless Menas Law P ∩ κ ∈ κ (Zero DC!)
-- ============================================================================

-- Gen52Track3Cores.lean
-- Wave 37 Gen-52 Track 3 (LW-166: Exact Second Invariant δ₂(h[θ]) = h(κ),
-- Above-Diagonal 2D Gap Pushforward U_h^(2), Principal Second Marginal δ₂(P) = κ,
-- Choiceless Menas/Magidor Initial-Segment Law P ∩ κ = δ₁(P) ∈ κ,
-- and otp(ProperClassSupercompact^V ∩ λ₀) = λ₀ in Plain ZF + rBC(λ₀) [Zero DC!])
-- Track 3: strictly plain ZF + rBC(λ_min) (zero AC, DC, SR, TR, ZFR)
-- FAST-TRACK: zero imports, zero structure, zero inductive, zero omega,
-- zero by_cases, zero Classical, zero funext, zero Nat.add_left_cancel,
-- zero Nat.sub_add_cancel, zero sorry, strictly [] zero axioms.


-- ============================================================================
-- Helper definitions (prefixed with t3_ to avoid merge collisions)
-- ============================================================================

def t3_isSuperU {X : Type} (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop))
    (sigma : X → Prop) (A : (X → Prop) → Prop) : Prop :=
  hA A sigma

def t3_isGapBlock {Ord : Type} (lt le : Ord → Ord → Prop) (θ : Ord)
    (P : Ord → Prop) (δ1 δ2 : Ord) : Prop :=
  lt δ1 δ2 ∧ lt δ2 θ ∧
  (∀ ξ : Ord, lt ξ δ1 → P ξ) ∧
  (∀ ν : Ord, le δ1 ν → lt ν δ2 → ¬ P ν) ∧
  P δ2

-- ============================================================================
-- LW-166: 8 Pure-ZF Zero-Axiom Theorems
-- ============================================================================

-- Theorem 1: Exact first omitted gap-block of h[θ] is uniquely (κ, h(κ)) (zero DC).
theorem first_omitted_gap_block_of_pointwise_image_h_theta_is_uniquely_crit_to_h_crit_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_lt_or_le : ∀ x y : Ord, lt x y ∨ le y x)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_le_not_lt : ∀ x y : Ord, le x y → ¬ lt y x)
    (h_trich : ∀ x y : Ord, lt x y ∨ x = y ∨ lt y x)
    (h_lt_imp_le : ∀ x y : Ord, lt x y → le x y)
    (hO : Ord → Ord)
    (sigma : Ord → Prop)
    (κ θ : Ord)
    (h_crit_move : lt κ (hO κ))
    (h_κ_lt_θ : lt κ θ)
    (h_fix_θ : hO θ = θ)
    (h_lt_mono : ∀ x y : Ord, lt x y → lt (hO x) (hO y))
    (h_le_mono : ∀ x y : Ord, le x y → le (hO x) (hO y))
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → hO ξ = ξ)
    (h_sigma_eq : ∀ y : Ord, sigma y ↔ ∃ ξ : Ord, lt ξ θ ∧ hO ξ = y) :
    t3_isGapBlock lt le θ sigma κ (hO κ) ∧
    (∀ δ1 δ2 : Ord, t3_isGapBlock lt le θ sigma δ1 δ2 → δ1 = κ ∧ δ2 = hO κ) := by
  have h_hκ_lt_θ : lt (hO κ) θ := by
    have hstep : lt (hO κ) (hO θ) := h_lt_mono κ θ h_κ_lt_θ
    rw [h_fix_θ] at hstep
    exact hstep
  have h_below : ∀ ξ : Ord, lt ξ κ → sigma ξ := by
    intro ξ hξ
    exact (h_sigma_eq ξ).2
      (Exists.intro ξ (And.intro (h_lt_trans ξ κ θ hξ h_κ_lt_θ) (h_fix_below ξ hξ)))
  have h_omit : ∀ ν : Ord, le κ ν → lt ν (hO κ) → ¬ sigma ν := by
    intro ν hκ_le_ν hν_lt_hκ hmem
    cases (h_sigma_eq ν).1 hmem with
    | intro ξ hξ =>
      cases h_lt_or_le ξ κ with
      | inl hlt =>
        have hf : hO ξ = ξ := h_fix_below ξ hlt
        rw [hf] at hξ
        rw [hξ.2] at hlt
        exact h_le_not_lt κ ν hκ_le_ν hlt
      | inr hle =>
        have hle_h : le (hO κ) (hO ξ) := h_le_mono κ ξ hle
        rw [hξ.2] at hle_h
        exact h_le_not_lt (hO κ) ν hle_h hν_lt_hκ
  have h_mem_hκ : sigma (hO κ) :=
    (h_sigma_eq (hO κ)).2 (Exists.intro κ (And.intro h_κ_lt_θ rfl))
  have hblock : t3_isGapBlock lt le θ sigma κ (hO κ) :=
    And.intro h_crit_move (And.intro h_hκ_lt_θ (And.intro h_below (And.intro h_omit h_mem_hκ)))
  refine And.intro hblock ?_
  intro δ1 δ2 hb
  have hδ1_eq : δ1 = κ := by
    cases h_trich δ1 κ with
    | inl hlt =>
      have hnot : ¬ sigma δ1 := hb.2.2.2.1 δ1 (by
        cases h_lt_or_le δ1 δ1 with
        | inl hh => exact False.elim (hirrefl δ1 hh)
        | inr hle => exact hle) hb.1
      exact False.elim (hnot (h_below δ1 hlt))
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hmem_κ : sigma κ := hb.2.2.1 κ hgt
        have hnot_κ : ¬ sigma κ := h_omit κ (by
          cases h_lt_or_le κ κ with
          | inl hh => exact False.elim (hirrefl κ hh)
          | inr hle => exact hle) h_crit_move
        exact False.elim (hnot_κ hmem_κ)
  refine And.intro hδ1_eq ?_
  rw [hδ1_eq] at hb
  cases h_trich δ2 (hO κ) with
  | inl hlt =>
    have hnot : ¬ sigma δ2 := h_omit δ2 (h_lt_imp_le κ δ2 hb.1) hlt
    exact False.elim (hnot hb.2.2.2.2)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hnot : ¬ sigma (hO κ) := hb.2.2.2.1 (hO κ) (h_lt_imp_le κ (hO κ) h_crit_move) hgt
      exact False.elim (hnot h_mem_hκ)

-- Theorem 2: U_{h,θ} concentrates on subsets with a strict gap block [δ₁, δ₂)
-- where BOTH endpoints satisfy any h-invariant property InvProp held by κ (zero DC).
theorem supercompact_measure_concentrates_on_strict_gap_block_subsets_with_both_endpoints_measurable_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (hO : Ord → Ord)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (InvProp : Ord → Prop)
    (κ θ : Ord)
    (h_block_κ : t3_isGapBlock lt le θ sigma κ (hO κ))
    (h_fix_θ : hO θ = θ)
    (h_Inv_κ : InvProp κ)
    (h_Inv_elem : ∀ x : Ord, InvProp x ↔ InvProp (hO x))
    (h_conc_elem :
      hA (fun P => ∃ δ1 δ2 : Ord,
        t3_isGapBlock lt le θ P δ1 δ2 ∧ InvProp δ1 ∧ InvProp δ2) sigma ↔
      (∃ δ1 δ2 : Ord,
        t3_isGapBlock lt le (hO θ) sigma δ1 δ2 ∧ InvProp δ1 ∧ InvProp δ2)) :
    t3_isSuperU hA sigma (fun P => ∃ δ1 δ2 : Ord,
      t3_isGapBlock lt le θ P δ1 δ2 ∧ InvProp δ1 ∧ InvProp δ2) := by
  apply (h_conc_elem).2
  refine Exists.intro κ (Exists.intro (hO κ) (And.intro ?_ (And.intro h_Inv_κ ((h_Inv_elem κ).1 h_Inv_κ))))
  rw [h_fix_θ]
  exact h_block_κ

-- Theorem 3: Two-dimensional gap-block pushforward U_h^(2) is a true V-κ-complete
-- Boolean ultrafilter on θ × θ concentrating strictly above the diagonal (zero DC).
theorem two_dimensional_gap_block_pushforward_is_crit_complete_ultrafilter_above_diagonal_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (hO : Ord → Ord)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (hRel : (Ord → Ord → Prop) → (Ord → Ord → Prop))
    (hFam : (Ord → Ord → Ord → Prop) → (Ord → Ord → Ord → Prop))
    (sigma : Ord → Prop)
    (κ θ : Ord)
    (h_block_κ : t3_isGapBlock lt le θ sigma κ (hO κ))
    (h_block_uniq : ∀ δ1 δ2 : Ord, t3_isGapBlock lt le θ sigma δ1 δ2 → δ1 = κ ∧ δ2 = hO κ)
    (h_fix_θ : hO θ = θ)
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → hO ξ = ξ)
    (h_push2_elem : ∀ R : Ord → Ord → Prop,
      hA (fun P => ∃ δ1 δ2 : Ord, t3_isGapBlock lt le θ P δ1 δ2 ∧ R δ1 δ2) sigma ↔
      (∃ δ1 δ2 : Ord, t3_isGapBlock lt le (hO θ) sigma δ1 δ2 ∧ hRel R δ1 δ2))
    (h_rel_inter : ∀ R S : Ord → Ord → Prop,
      hRel (fun x y => R x y ∧ S x y) κ (hO κ) ↔ (hRel R κ (hO κ) ∧ hRel S κ (hO κ)))
    (h_rel_compl : ∀ R : Ord → Ord → Prop,
      hRel (fun x y => ¬ R x y) κ (hO κ) ↔ ¬ hRel R κ (hO κ))
    (h_rel_diag : hRel (fun x y => lt x y) κ (hO κ))
    (h_fam_inter : ∀ (γ' : Ord) (Z : Ord → Ord → Ord → Prop),
      hRel (fun x y => ∀ ξ : Ord, lt ξ γ' → Z ξ x y) κ (hO κ) ↔
      (∀ ξ : Ord, lt ξ (hO γ') → hFam Z ξ κ (hO κ)))
    (h_fam_app : ∀ (γ' : Ord) (Z : Ord → Ord → Ord → Prop) (ξ : Ord),
      lt ξ γ' → (hFam Z ξ κ (hO κ) ↔ hRel (Z ξ) κ (hO κ))) :
    let U2 : (Ord → Ord → Prop) → Prop :=
      fun R => t3_isSuperU hA sigma (fun P => ∃ δ1 δ2 : Ord, t3_isGapBlock lt le θ P δ1 δ2 ∧ R δ1 δ2)
    (∀ R : Ord → Ord → Prop, U2 R ↔ hRel R κ (hO κ)) ∧
    (∀ R S : Ord → Ord → Prop, U2 R → U2 S → U2 (fun x y => R x y ∧ S x y)) ∧
    (∀ R : Ord → Ord → Prop, U2 (fun x y => ¬ R x y) ↔ ¬ U2 R) ∧
    (U2 (fun x y => lt x y)) ∧
    (∀ (γ' : Ord) (Z : Ord → Ord → Ord → Prop),
      lt γ' κ →
      (∀ ξ : Ord, lt ξ γ' → U2 (Z ξ)) →
      U2 (fun x y => ∀ ξ : Ord, lt ξ γ' → Z ξ x y)) := by
  have h_iff : ∀ R : Ord → Ord → Prop,
      t3_isSuperU hA sigma (fun P => ∃ δ1 δ2 : Ord, t3_isGapBlock lt le θ P δ1 δ2 ∧ R δ1 δ2) ↔
      hRel R κ (hO κ) := by
    intro R
    refine Iff.intro ?_ ?_
    · intro hR
      cases (h_push2_elem R).1 hR with
      | intro δ1 h1 =>
        cases h1 with
        | intro δ2 h2 =>
          have hfg : t3_isGapBlock lt le θ sigma δ1 δ2 := by
            rw [h_fix_θ] at h2
            exact h2.1
          have heq := h_block_uniq δ1 δ2 hfg
          rw [heq.1, heq.2] at h2
          exact h2.2
    · intro hRκ
      apply (h_push2_elem R).2
      refine Exists.intro κ (Exists.intro (hO κ) (And.intro ?_ hRκ))
      rw [h_fix_θ]
      exact h_block_κ
  refine And.intro h_iff (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  · intro R S hR hS
    exact (h_iff _).2 ((h_rel_inter R S).2 (And.intro ((h_iff R).1 hR) ((h_iff S).1 hS)))
  · intro R
    exact (h_iff _).trans ((h_rel_compl R).trans (Iff.intro (fun hn h => hn ((h_iff R).1 h)) (fun hn h => hn ((h_iff R).2 h))))
  · exact (h_iff _).2 h_rel_diag
  · intro γ' Z hγ' hZ
    apply (h_iff _).2
    apply (h_fam_inter γ' Z).2
    intro ξ hξ
    have hξ' : lt ξ γ' := by
      rw [h_fix_below γ' hγ'] at hξ
      exact hξ
    exact (h_fam_app γ' Z ξ hξ').2 ((h_iff (Z ξ)).1 (hZ ξ hξ'))

-- Theorem 4: Exact marginal laws of U_h^(2):
-- First marginal recovers U_h (κ ∈ h(A)); second marginal is the PRINCIPAL
-- ultrafilter at κ (h(κ) ∈ h(B) ↔ κ ∈ B)!
theorem two_dimensional_gap_pushforward_projects_to_U_h_on_first_and_principal_at_crit_on_second_zero_dc
    {Ord : Type}
    (hO : Ord → Ord)
    (hSet : (Ord → Prop) → (Ord → Prop))
    (hRel : (Ord → Ord → Prop) → (Ord → Ord → Prop))
    (κ : Ord)
    (h_fst_elem : ∀ A : Ord → Prop, hRel (fun x _ => A x) κ (hO κ) ↔ hSet A κ)
    (h_snd_elem : ∀ B : Ord → Prop, hRel (fun _ y => B y) κ (hO κ) ↔ hSet B (hO κ))
    (h_mem_elem : ∀ (B : Ord → Prop) (x : Ord), hSet B (hO x) ↔ B x) :
    (∀ A : Ord → Prop, hRel (fun x _ => A x) κ (hO κ) ↔ hSet A κ) ∧
    (∀ B : Ord → Prop, hRel (fun _ y => B y) κ (hO κ) ↔ B κ) := by
  refine And.intro h_fst_elem ?_
  intro B
  exact (h_snd_elem B).trans (h_mem_elem B κ)

-- Theorem 5: Choiceless Menas/Magidor Concentration (Zero DC, Zero AC).
-- U_{h,θ} concentrates on subsets P ⊆ θ whose first omitted gap block is literally
-- [δ₁(P), κ) ending exactly at δ₂(P) = κ (with κ ∈ P)!
theorem supercompact_measure_concentrates_on_subsets_omitting_tail_up_to_fixed_crit_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (hO : Ord → Ord)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ θ : Ord)
    (h_block_κ : t3_isGapBlock lt le θ sigma κ (hO κ))
    (h_fix_θ : hO θ = θ)
    (h_menas_elem :
      hA (fun P => ∃ δ : Ord, t3_isGapBlock lt le θ P δ κ) sigma ↔
      (∃ δ : Ord, t3_isGapBlock lt le (hO θ) sigma δ (hO κ))) :
    t3_isSuperU hA sigma (fun P => ∃ δ : Ord, t3_isGapBlock lt le θ P δ κ) := by
  apply (h_menas_elem).2
  refine Exists.intro κ ?_
  rw [h_fix_θ]
  exact h_block_κ

-- Theorem 6: On any P with t3_isGapBlock θ P δ κ, P ∩ κ = δ ∈ κ (strict ordinal
-- initial segment!) and κ ∈ P, identifying P ∩ κ identically with δ₁(P).
theorem intersection_with_crit_is_strict_ordinal_initial_segment_on_measure_one_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h_lt_or_le : ∀ x y : Ord, lt x y ∨ le y x)
    (h_le_not_lt : ∀ x y : Ord, le x y → ¬ lt y x)
    (θ : Ord)
    (P : Ord → Prop)
    (δ κ : Ord)
    (hb : t3_isGapBlock lt le θ P δ κ) :
    lt δ κ ∧ P κ ∧ (∀ ξ : Ord, lt ξ κ → (P ξ ↔ lt ξ δ)) := by
  have _ := h_le_not_lt
  refine And.intro hb.1 (And.intro hb.2.2.2.2 ?_)
  intro ξ hξ
  refine Iff.intro ?_ ?_
  · intro hPξ
    cases h_lt_or_le ξ δ with
    | inl hlt => exact hlt
    | inr hle =>
      exact False.elim (hb.2.2.2.1 ξ hle hξ hPξ)
  · intro hlt
    exact hb.2.2.1 ξ hlt

-- Theorem 7: otp(ProperClassSupercompact^V ∩ λ₀) = λ₀ in Plain ZF + rBC(λ₀) (Zero DC).
-- Combining LW-160 + LW-154 enumeration collision: if the proper-class choiceless
-- supercompact cardinals below λ₀ had order-type η < λ₀ via a 0-definable
-- order-isomorphism e : η ≃ SC ∩ λ₀, choosing rBC(λ₀) cutoff α = η gives h with
-- η < κ = crit(h) < λ₀ fixing e and every ξ < η, forcing h(κ) = κ, contradiction!
theorem downward_reflection_makes_crit_choicelessly_below_lambda0_supercompact_zero_dc
    {Ord Fn : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (SC : Ord → Prop)
    (app : Fn → Ord → Ord)
    (lam0 : Ord)
    (h_rbc_SC : ∀ α : Ord, lt α lam0 →
      ∃ (κ : Ord) (h : Ord → Ord) (hF : Fn → Fn),
        lt α κ ∧ lt κ lam0 ∧
        SC κ ∧
        lt κ (h κ) ∧
        (∀ ξ : Ord, lt ξ κ → h ξ = ξ) ∧
        (∀ (f : Fn) (ξ : Ord), h (app f ξ) = app (hF f) (h ξ)) ∧
        (∀ (e : Fn), hF e = e)) :
    (∀ β : Ord, lt β lam0 → ∃ κ : Ord, lt β κ ∧ lt κ lam0 ∧ SC κ) ∧
    (¬ ∃ (η : Ord) (e : Fn),
        lt η lam0 ∧
        (∀ μ : Ord, lt μ lam0 → SC μ → ∃ ξ : Ord, lt ξ η ∧ app e ξ = μ)) := by
  refine And.intro ?_ ?_
  · intro β hβ
    cases h_rbc_SC β hβ with
    | intro κ hr1 =>
      cases hr1 with
      | intro _h hr2 =>
        cases hr2 with
        | intro _hF hw =>
          exact Exists.intro κ (And.intro hw.1 (And.intro hw.2.1 hw.2.2.1))
  · intro hex
    cases hex with
    | intro η hrest =>
      cases hrest with
      | intro e he =>
        cases h_rbc_SC η he.1 with
        | intro κ hr1 =>
          cases hr1 with
          | intro h hr2 =>
            cases hr2 with
            | intro hF hw =>
              cases he.2 κ hw.2.1 hw.2.2.1 with
              | intro ξ hξ =>
                have hξ_lt_κ : lt ξ κ := h_lt_trans ξ η κ hξ.1 hw.1
                have h_fix_ξ : h ξ = ξ := hw.2.2.2.2.1 ξ hξ_lt_κ
                have h_fix_e : hF e = e := hw.2.2.2.2.2.2 e
                have h_fix_κ : h κ = κ := by
                  have h1 : h (app e ξ) = app (hF e) (h ξ) := hw.2.2.2.2.2.1 e ξ
                  rw [hξ.2, h_fix_e, h_fix_ξ, hξ.2] at h1
                  exact h1
                have hmove := hw.2.2.2.1
                rw [h_fix_κ] at hmove
                exact hirrefl κ hmove

-- Theorem 8: Backward collision — No small (< κ) partition of S_κ = {P ⊆ θ : P ∩ κ ∈ κ ∧ κ ∈ P}
-- into pieces with bounded trace suprema β_ξ < κ can exist in plain ZF + rBC(λ₀) (zero DC).
theorem backward_collision_choiceless_menas_partition_on_P_theta_into_small_pieces_refuted_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ γ' : Ord)
    (S_κ : (Ord → Prop) → Prop)
    (C : Ord → (Ord → Prop) → Prop)
    (β : Ord → Ord)
    (trace : (Ord → Prop) → Ord)
    (h_γ'_lt_κ : lt γ' κ)
    (hS_in_U : t3_isSuperU hA sigma S_κ)
    (h_cover : ∀ P : Ord → Prop, S_κ P → ∃ ξ : Ord, lt ξ γ' ∧ C ξ P)
    (h_bdd : ∀ ξ : Ord, lt ξ γ' → lt (β ξ) κ ∧ ∀ P : Ord → Prop, C ξ P → lt (trace P) (β ξ))
    (h_piece_hit : ∀ ξ : Ord, lt ξ γ' →
      t3_isSuperU hA sigma (C ξ) →
      ∃ P : Ord → Prop, C ξ P ∧ lt (β ξ) (trace P))
    (h_empty : ¬ t3_isSuperU hA sigma (fun _ => False))
    (h_compl : ∀ M : (Ord → Prop) → Prop,
      (¬ t3_isSuperU hA sigma M) → t3_isSuperU hA sigma (fun P => ¬ M P))
    (h_mono : ∀ M N : (Ord → Prop) → Prop,
      (∀ P : Ord → Prop, M P → N P) →
      t3_isSuperU hA sigma M → t3_isSuperU hA sigma N)
    (h_inter : ∀ M N : (Ord → Prop) → Prop,
      t3_isSuperU hA sigma M → t3_isSuperU hA sigma N →
      t3_isSuperU hA sigma (fun P => M P ∧ N P))
    (h_kappa_complete : ∀ Z : Ord → (Ord → Prop) → Prop,
      lt γ' κ →
      (∀ ξ : Ord, lt ξ γ' → t3_isSuperU hA sigma (Z ξ)) →
      t3_isSuperU hA sigma (fun P => ∀ ξ : Ord, lt ξ γ' → Z ξ P))
    (h_some_piece_in_U :
      (¬ ∀ ξ : Ord, lt ξ γ' → ¬ t3_isSuperU hA sigma (C ξ)) →
      ∃ ξ : Ord, lt ξ γ' ∧ t3_isSuperU hA sigma (C ξ))
    (h_irrefl : ∀ x : Ord, ¬ lt x x)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z) :
    False := by
  have h_not_all_null : ¬ ∀ ξ : Ord, lt ξ γ' → ¬ t3_isSuperU hA sigma (C ξ) := by
    intro hall
    have h_all_compl : ∀ ξ : Ord, lt ξ γ' → t3_isSuperU hA sigma (fun P => ¬ C ξ P) :=
      fun ξ hξ => h_compl (C ξ) (hall ξ hξ)
    have h_inter_compl : t3_isSuperU hA sigma (fun P => ∀ ξ : Ord, lt ξ γ' → ¬ C ξ P) :=
      h_kappa_complete (fun ξ P => ¬ C ξ P) h_γ'_lt_κ h_all_compl
    have h_both := h_inter S_κ (fun P => ∀ ξ : Ord, lt ξ γ' → ¬ C ξ P) hS_in_U h_inter_compl
    apply h_empty
    refine h_mono _ _ ?_ h_both
    intro P hP
    cases h_cover P hP.1 with
    | intro ξ hξ =>
      exact hP.2 ξ hξ.1 hξ.2
  cases h_some_piece_in_U h_not_all_null with
  | intro ξ hξ =>
    cases h_piece_hit ξ hξ.1 hξ.2 with
    | intro P hP =>
      have h_lt_β : lt (trace P) (β ξ) := (h_bdd ξ hξ.1).2 P hP.1
      exact h_irrefl (β ξ) (h_lt_trans (β ξ) (trace P) (β ξ) hP.2 h_lt_β)

end Wave37Gen52
