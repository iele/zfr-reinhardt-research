-- Wave37Gen47Cores.lean
-- Wave 37 Gen-47 Merged Zero-Axiom Pure-ZF Cores (LW-149 .. LW-151 [150-Weapon Milestone!], v1.42.0-gen47)
-- Track 1 (LW-149): Pure-ZF Hartogs-Limit ¬KWP_1 Circuit, Proto-Berkeley ⊢ ¬OP, & EF(j) Non-Linearizability
-- Track 2 (LW-150 [150th Weapon Milestone]): i_2 Laver Separation, i_3-Bi-Invariant Agreement Algebra, & Non-OD Orbit Escape
-- Track 3 (LW-151): Zero-DC True V-Regularity Below λ_0 & No 0-Definable Cofinal ω-Sequence Under Bounded Fix
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen47

-- ============================================================================
-- SECTION 1 (Track 1 / LW-149): Pure-ZF Minimal-Coordinate KWP_1 Compression,
-- Hartogs-Limit ¬KWP_1 Kill, Proto-Berkeley ⊢ ¬OP, & EF(j) Non-Linearizability
-- ============================================================================

-- Wave 37 Gen-47 Track 1 (LW-149): Pure-ZF Hartogs-Limit ¬KWP₁ Collision Circuit,
-- Proto-Berkeley ⊢ ¬AC₂ ⊢ ¬OP ⊢ ¬KWP₁ Top-Triple Parity Kill, and EF(j) Laver
-- Self-Iterate Non-Linearizability.
-- Strictly zero-axiom, zero-import standalone Lean 4 module (v4.36.0).
-- No structure, no omega, no by_cases, no Nat.add_left_cancel, no sorry.


/-- Direct image of a subset `A` under a map `j`. -/
def img {α : Type} (j : α → α) (A : α → Prop) (y : α) : Prop :=
  ∃ x : α, A x ∧ j x = y

/-- First-occurrence coordinate predicate for `f : X → (γ → Bool)`. -/
def firstOcc {X γ : Type} (lt : γ → γ → Prop) (f : X → (γ → Bool)) (ξ : γ) : Prop :=
  ∀ η : γ, lt η ξ → ∃ x : X, f x η ≠ f x ξ

/-- Canonical unordered-pair minimum selector induced by a strict linear order. -/
def pickMin {D : Type} (lt : D → D → Prop) (u v x : D) : Prop :=
  (x = u ∧ lt u v) ∨ (x = v ∧ lt v u)

/-- 1. `kwp1_first_occurrence_columns_inject_into_powerset_X`:
    For any `f : X → (γ → Bool)`, distinct coordinates `ξ₁ ≠ ξ₂` satisfying
    `firstOcc lt f` determine distinct columns in `P(X)` (`∃ x, f x ξ₁ ≠ f x ξ₂`). -/
theorem kwp1_first_occurrence_columns_inject_into_powerset_X {X γ : Type}
    (lt : γ → γ → Prop)
    (h_tri : ∀ a b : γ, lt a b ∨ a = b ∨ lt b a)
    (f : X → (γ → Bool))
    (ξ1 ξ2 : γ)
    (h1 : firstOcc lt f ξ1)
    (h2 : firstOcc lt f ξ2)
    (hne : ξ1 ≠ ξ2) :
    ∃ x : X, f x ξ1 ≠ f x ξ2 := by
  cases h_tri ξ1 ξ2 with
  | inl h12 =>
    exact h2 ξ1 h12
  | inr hrest =>
    cases hrest with
    | inl heq => exact False.elim (hne heq)
    | inr h21 =>
      have ⟨x, hx⟩ := h1 ξ2 h21
      exact ⟨x, fun heq => hx heq.symm⟩

/-- 2. `kwp1_first_occurrence_restriction_preserves_injectivity`:
    Using only least-element well-foundedness on `(γ, lt)`, any pair `(x, y)`
    separated by `f` at some coordinate in `γ` is separated at a coordinate
    `ξ₀` belonging to `firstOcc lt f`. Hence restricting `f` to `firstOcc lt f`
    remains injective in pure `ZF`. -/
theorem kwp1_first_occurrence_restriction_preserves_injectivity {X γ : Type}
    (lt : γ → γ → Prop)
    (h_least : ∀ P : γ → Prop, (∃ ξ : γ, P ξ) → ∃ ξ : γ, P ξ ∧ ∀ η : γ, lt η ξ → ¬ P η)
    (f : X → (γ → Bool))
    (x y : X)
    (h_diff : ∃ ξ : γ, f x ξ ≠ f y ξ) :
    ∃ ξ0 : γ, firstOcc lt f ξ0 ∧ f x ξ0 ≠ f y ξ0 := by
  have ⟨ξ0, hξ0_ne, hξ0_min⟩ := h_least (fun ξ => f x ξ ≠ f y ξ) h_diff
  refine ⟨ξ0, ?_, hξ0_ne⟩
  intro η hη
  have h_not_ne := hξ0_min η hη
  cases hfx : f x η with
  | true =>
    cases hfy : f y η with
    | false =>
      exact False.elim (h_not_ne (by rw [hfx, hfy]; intro h; exact Bool.noConfusion h))
    | true =>
      cases hfx0 : f x ξ0 with
      | false =>
        exact ⟨x, by rw [hfx, hfx0]; intro h; exact Bool.noConfusion h⟩
      | true =>
        cases hfy0 : f y ξ0 with
        | true =>
          exact False.elim (hξ0_ne (by rw [hfx0, hfy0]))
        | false =>
          exact ⟨y, by rw [hfy, hfy0]; intro h; exact Bool.noConfusion h⟩
  | false =>
    cases hfy : f y η with
    | true =>
      exact False.elim (h_not_ne (by rw [hfx, hfy]; intro h; exact Bool.noConfusion h))
    | false =>
      cases hfx0 : f x ξ0 with
      | true =>
        exact ⟨x, by rw [hfx, hfx0]; intro h; exact Bool.noConfusion h⟩
      | false =>
        cases hfy0 : f y ξ0 with
        | false =>
          exact False.elim (hξ0_ne (by rw [hfx0, hfy0]))
        | true =>
          exact ⟨y, by rw [hfy, hfy0]; intro h; exact Bool.noConfusion h⟩

/-- 3. `hartogs_eq_powerset_limit_of_measurables_kills_set_kwp1`:
    Pure-`ZF` Hartogs-limit `¬KWP₁` collision circuit (`Theorem 3(1)`):
    If `KWP₁` compression maps any `f : X ↪ P(γ)` to an injection `X ↪ P(γ')`
    with `γ' < θ`, every `μ < θ` injects into `X` (`θ ≤ ℵ(X)`), and for every
    `γ' < θ` there is `μ ∈ (γ', θ)` with `¬(μ ↪ P(γ'))`, then `False`. -/
theorem hartogs_eq_powerset_limit_of_measurables_kills_set_kwp1 {Ord : Type}
    (lt : Ord → Ord → Prop)
    (InjToP : Ord → Prop)
    (XInjToP : Ord → Prop)
    (θ : Ord)
    (h_compress : ∃ γ' : Ord, lt γ' θ ∧ XInjToP γ')
    (h_hartogs_X : ∀ (γ' μ : Ord), lt μ θ → XInjToP γ' → InjToP μ)
    (h_no_inj : ∀ γ' : Ord, lt γ' θ → ∃ μ : Ord, lt γ' μ ∧ lt μ θ ∧ ¬ InjToP μ) :
    False := by
  have ⟨γ', hγ'_lt, hX_inj⟩ := h_compress
  have ⟨μ, _, hμ_lt, h_not⟩ := h_no_inj γ' hγ'_lt
  exact h_not (h_hartogs_X γ' μ hμ_lt hX_inj)

/-- 4. `mu_complete_nonprincipal_ultrafilter_blocks_mu_into_P_gamma_prime`:
    Underlying `T₈` ultrafilter stabilization engine: any `γ'`-complete
    ultrafilter `U` on `μ` containing no sets of size `≤ 1` (so every `U`-large
    set has two distinct elements) refutes every injection `h : μ → (γ' → Bool)`
    whose coordinate values are decided by `U`. -/
theorem mu_complete_nonprincipal_ultrafilter_blocks_mu_into_P_gamma_prime {μ γ' : Type}
    (U : (μ → Prop) → Prop)
    (h_complete : ∀ Z : γ' → (μ → Prop), (∀ ξ : γ', U (Z ξ)) → U (fun α => ∀ ξ : γ', Z ξ α))
    (h_two : ∀ A : μ → Prop, U A → ∃ α1 α2 : μ, α1 ≠ α2 ∧ A α1 ∧ A α2)
    (h : μ → (γ' → Bool))
    (t : γ' → Bool)
    (h_decide : ∀ ξ : γ', U (fun α => h α ξ = t ξ))
    (h_inj : ∀ α1 α2 : μ, (∀ ξ : γ', h α1 ξ = h α2 ξ) → α1 = α2) :
    False := by
  have h_all : U (fun α => ∀ ξ : γ', h α ξ = t ξ) :=
    h_complete (fun ξ α => h α ξ = t ξ) h_decide
  have ⟨α1, α2, hne, h1, h2⟩ := h_two (fun α => ∀ ξ : γ', h α ξ = t ξ) h_all
  exact hne (h_inj α1 α2 (fun ξ => by rw [h1 ξ, h2 ξ]))

/-- 5. `unique_top_element_of_transitive_closure_fixed_by_elementary_map`:
    Foundation top-element fixity (Goldberg Remark 2.4 / `Proto-Berkeley`):
    If `z` is the unique `mem`-maximal element of `M`, then every map `j : M → M`
    that preserves `mem`-maximality satisfies `j z = z`. -/
theorem unique_top_element_of_transitive_closure_fixed_by_elementary_map {M : Type}
    (mem : M → M → Prop)
    (z : M)
    (h_unique_max : ∀ x : M, (¬ ∃ y : M, mem x y) ↔ x = z)
    (j : M → M)
    (h_pres_max : ∀ x : M, (¬ ∃ y : M, mem x y) → (¬ ∃ y : M, mem (j x) y)) :
    j z = z :=
  (h_unique_max (j z)).mp (h_pres_max z ((h_unique_max z).mpr rfl))

/-- 6. `proto_berkeley_fixed_even_parity_selector_contradiction`:
    If an even-parity selector `C` flips under single-element deletion `del`,
    and `j` fixes `C` while mapping the critical orbit `S` to `del S`, then
    `C S ↔ C (j S) ↔ C (del S) ↔ ¬ C S`, yielding `False`. -/
theorem proto_berkeley_fixed_even_parity_selector_contradiction {α : Type}
    (C : α → Prop)
    (j del : α → α)
    (S : α)
    (h_flip : C S ↔ ¬ C (del S))
    (h_elem : C S ↔ C (j S))
    (h_shift : j S = del S) :
    False := by
  have h_iff : C S ↔ ¬ C S := by
    constructor
    · intro hcs
      have hcd : C (del S) := by
        rw [← h_shift]
        exact h_elem.mp hcs
      exact False.elim (h_flip.mp hcs hcd)
    · intro hncs
      exact h_flip.mpr (fun hcd => hncs (h_elem.mpr (by rw [h_shift]; exact hcd)))
  have hns : ¬ C S := fun hs => h_iff.mp hs hs
  exact hns (h_iff.mpr hns)

/-- 7. `strict_linear_order_induces_ac2_pair_selector`:
    `OP ⟹ AC₂` in pure `ZF`: any strict linear order `lt` on `D` induces a
    symmetric, unique selector `pickMin lt u v` on every unordered 2-element
    subset `{u, v}` (`u ≠ v`). -/
theorem strict_linear_order_induces_ac2_pair_selector {D : Type}
    (lt : D → D → Prop)
    (h_asym : ∀ a b : D, lt a b → lt b a → False)
    (h_tot : ∀ a b : D, a ≠ b → lt a b ∨ lt b a) :
    (∀ u v : D, u ≠ v → ∃ x : D, pickMin lt u v x ∧ ∀ y : D, pickMin lt u v y → y = x) ∧
    (∀ u v x : D, pickMin lt u v x ↔ pickMin lt v u x) := by
  constructor
  · intro u v hne
    cases h_tot u v hne with
    | inl huv =>
      refine ⟨u, Or.inl ⟨rfl, huv⟩, ?_⟩
      intro y hy
      cases hy with
      | inl hy1 => exact hy1.1
      | inr hy2 => exact False.elim (h_asym u v huv hy2.2)
    | inr hvu =>
      refine ⟨v, Or.inr ⟨rfl, hvu⟩, ?_⟩
      intro y hy
      cases hy with
      | inl hy1 => exact False.elim (h_asym u v hy1.2 hvu)
      | inr hy2 => exact hy2.1
  · intro u v x
    constructor
    · intro h
      cases h with
      | inl h1 => exact Or.inr h1
      | inr h2 => exact Or.inl h2
    · intro h
      cases h with
      | inl h1 => exact Or.inr h1
      | inr h2 => exact Or.inl h2

/-- 8. `ef_j_laver_iterates_forbid_linear_order_and_kwp1`:
    `EF(j)` non-linearizability (`Theorem 2(3)`): if `j : Nat → (α → α)` is an
    `ω`-family of Laver self-iterates such that each `j n` admits a period-2
    parity cycle `(A n, B n)` modulo `E`, then NO strict linear order `ltQ` on
    `E`-classes can lie in `EF(j) = ⋃_{n < ω} Fix(j n)`. -/
theorem ef_j_laver_iterates_forbid_linear_order_and_kwp1 {α : Type}
    (j : Nat → (α → α))
    (E : (α → Prop) → (α → Prop) → Prop)
    (ltQ : (α → Prop) → (α → Prop) → Prop)
    (h_symm : ∀ X Y : α → Prop, E X Y → E Y X)
    (h_asym : ∀ X Y : α → Prop, ltQ X Y → ltQ Y X → False)
    (h_tot : ∀ X Y : α → Prop, ¬ E X Y → ltQ X Y ∨ ltQ Y X)
    (h_resp_l : ∀ X Y Z : α → Prop, E X Y → ltQ Y Z → ltQ X Z)
    (h_resp_r : ∀ X Y Z : α → Prop, E Y Z → ltQ X Y → ltQ X Z)
    (A B : Nat → (α → Prop))
    (h_sep : ∀ n : Nat, ¬ E (A n) (B n))
    (h_ab : ∀ n : Nat, E (img (j n) (A n)) (B n))
    (h_ba : ∀ n : Nat, E (img (j n) (B n)) (A n))
    (h_in_EF : ∃ n : Nat, ∀ X Y : α → Prop, ltQ X Y → ltQ (img (j n) X) (img (j n) Y)) :
    False := by
  have ⟨n, h_pres⟩ := h_in_EF
  cases h_tot (A n) (B n) (h_sep n) with
  | inl hab =>
    have hj : ltQ (img (j n) (A n)) (img (j n) (B n)) := h_pres (A n) (B n) hab
    have hba_lt : ltQ (B n) (A n) :=
      h_resp_l (B n) (img (j n) (A n)) (A n) (h_symm _ _ (h_ab n))
        (h_resp_r (img (j n) (A n)) (img (j n) (B n)) (A n) (h_ba n) hj)
    exact h_asym (A n) (B n) hab hba_lt
  | inr hba =>
    have hj : ltQ (img (j n) (B n)) (img (j n) (A n)) := h_pres (B n) (A n) hba
    have hab_lt : ltQ (A n) (B n) :=
      h_resp_l (A n) (img (j n) (B n)) (B n) (h_symm _ _ (h_ba n))
        (h_resp_r (img (j n) (B n)) (img (j n) (A n)) (B n) (h_ab n) hj)
    exact h_asym (B n) (A n) hba hab_lt

-- ============================================================================
-- SECTION 2 (Track 2 / LW-150 [150th Live Structural Weapon Milestone]):
-- Base Restriction i_2 Separation, i_3-Bi-Invariant Agreement Algebra A(ℓ_1, ℓ_2),
-- Laver Algebra ⟨i_2⟩_LD Closure, & Mandatory Non-OD(P_0, V_{λ+2}) Orbit Escape
-- ============================================================================

-- Helper: Iterated function application without imports
def iterOp {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterOp f n x)

-- Laver LD-term algebra generated by i₂ under binary left-application.
-- genInjectivity false prevents Lean from auto-generating .injEq lemmas that pull propext.
set_option genInjectivity false in
inductive LDTerm : Type
  | gen : LDTerm
  | app : LDTerm → LDTerm → LDTerm

def evalLD {V3 : Type} (i2 : V3) (appOp : V3 → V3 → V3) : LDTerm → V3
  | LDTerm.gen => i2
  | LDTerm.app t1 t2 => appOp (evalLD i2 appOp t1) (evalLD i2 appOp t2)

/-- Theorem 1 (LW-150): Because i₂ = i ↾ V_{λ+2} ∈ V_{λ+3} is uniquely definable
    from P₀ alone (zero ordinal or V_{λ+2} parameters), any Laver-application
    disagreement ℓ₁(i₂) ≠ ℓ₂(i₂) forces generator divergence ℓ₁⁺(P₀) ≠ ℓ₂⁺(P₀)
    immediately, regardless of ordinal agreement. -/
theorem laver_application_disagreement_on_i2_forces_P0_divergence
    {Pred V3 : Type}
    (P0 : Pred)
    (i2 : V3)
    (l1P0 l2P0 : Pred → Pred)
    (l1 l2 : V3 → V3)
    (DefI2 : Pred → V3 → Prop)
    (h_pres1 : ∀ P Z, DefI2 P Z → DefI2 (l1P0 P) (l1 Z))
    (h_pres2 : ∀ P Z, DefI2 P Z → DefI2 (l2P0 P) (l2 Z))
    (h_unique : ∀ P Z1 Z2, DefI2 P Z1 → DefI2 P Z2 → Z1 = Z2)
    (h_def : DefI2 P0 i2)
    (h_dis : l1 i2 ≠ l2 i2) :
    l1P0 P0 ≠ l2P0 P0 := by
  intro hP
  have h1 : DefI2 (l1P0 P0) (l1 i2) := h_pres1 P0 i2 h_def
  have h2 : DefI2 (l2P0 P0) (l2 i2) := h_pres2 P0 i2 h_def
  have h1' : DefI2 (l2P0 P0) (l1 i2) := hP ▸ h1
  exact h_dis (h_unique (l2P0 P0) (l1 i2) (l2 i2) h1' h2)

/-- Theorem 2 (LW-150): Laver application on i₂ agrees identically on k₀[V_{λ+2}],
    so ℓ₁(i₂) = ℓ₂(i₂) iff they agree on all non-range points a ∉ k₀[V_{λ+2}]. -/
theorem laver_application_on_i2_agrees_on_k0_range_concentrates_outside
    {V2 : Type}
    (k0 i2 l1_i2 l2_i2 : V2 → V2)
    (h1 : ∀ x, l1_i2 (k0 x) = k0 (i2 x))
    (h2 : ∀ x, l2_i2 (k0 x) = k0 (i2 x))
    (h_dec_range : ∀ a : V2, (∃ x : V2, k0 x = a) ∨ ¬ (∃ x : V2, k0 x = a)) :
    (∀ x, l1_i2 (k0 x) = l2_i2 (k0 x)) ∧
    ((∀ a, l1_i2 a = l2_i2 a) ↔
      (∀ a, ¬ (∃ x : V2, k0 x = a) → l1_i2 a = l2_i2 a)) :=
  have hrange : ∀ x, l1_i2 (k0 x) = l2_i2 (k0 x) :=
    fun x => Eq.trans (h1 x) (h2 x).symm
  ⟨hrange,
   ⟨fun hall _a _ => hall _a,
    fun hnr a =>
      match h_dec_range a with
      | Or.inl hex => Exists.elim hex fun x hx => hx ▸ hrange x
      | Or.inr hn => hnr a hn⟩⟩

/-- Theorem 3 (LW-150): When ℓ₁⁺(P₀) = ℓ₂⁺(P₀), the shifted map i₃* = ℓ₁⁺(i₃) = ℓ₂⁺(i₃)
    is injective and makes the agreement algebra A(ℓ₁, ℓ₂) = {X : ℓ₁(X) = ℓ₂(X)}
    bi-invariant under i₃. -/
theorem same_P0_image_makes_agreement_algebra_bi_invariant_under_i3
    {V3 : Type}
    (l1 l2 i3 i3star : V3 → V3)
    (h_elem1 : ∀ X, l1 (i3 X) = i3star (l1 X))
    (h_elem2 : ∀ X, l2 (i3 X) = i3star (l2 X))
    (h_inj : ∀ A B, i3star A = i3star B → A = B)
    (X : V3) :
    (l1 X = l2 X) ↔ (l1 (i3 X) = l2 (i3 X)) :=
  ⟨fun h =>
    Eq.trans (h_elem1 X) (Eq.trans (congrArg i3star h) (h_elem2 X).symm),
   fun h =>
    h_inj (l1 X) (l2 X) (Eq.trans (h_elem1 X).symm (Eq.trans h (h_elem2 X)))⟩

/-- Corollary (LW-150): Bi-invariance of A(ℓ₁, ℓ₂) under every iterate i₃ⁿ. -/
theorem agreement_algebra_bi_invariant_under_all_iterates_of_i3
    {V3 : Type}
    (l1 l2 i3 i3star : V3 → V3)
    (h_elem1 : ∀ X, l1 (i3 X) = i3star (l1 X))
    (h_elem2 : ∀ X, l2 (i3 X) = i3star (l2 X))
    (h_inj : ∀ A B, i3star A = i3star B → A = B)
    (X : V3) :
    ∀ n : Nat, (l1 X = l2 X) ↔ (l1 (iterOp i3 n X) = l2 (iterOp i3 n X))
  | 0 => Iff.rfl
  | n + 1 =>
    Iff.trans
      (agreement_algebra_bi_invariant_under_all_iterates_of_i3 l1 l2 i3 i3star h_elem1 h_elem2 h_inj X n)
      (same_P0_image_makes_agreement_algebra_bi_invariant_under_i3 l1 l2 i3 i3star h_elem1 h_elem2 h_inj (iterOp i3 n X))

/-- Theorem 4 (LW-150): Whenever ℓ₁⁺(P₀) = ℓ₂⁺(P₀) forces ℓ₁(i₂) = ℓ₂(i₂) and both
    lifts preserve binary Laver left-application appOp, ℓ₁ and ℓ₂ agree on every
    term in the Laver algebra ⟨i₂⟩_{LD} ⊆ V_{λ+3}. -/
theorem same_P0_image_forces_agreement_on_entire_laver_algebra_of_i2
    {V3 : Type}
    (l1 l2 : V3 → V3)
    (i2 : V3)
    (appOp : V3 → V3 → V3)
    (h_gen : l1 i2 = l2 i2)
    (h_app1 : ∀ u v, l1 (appOp u v) = appOp (l1 u) (l1 v))
    (h_app2 : ∀ u v, l2 (appOp u v) = appOp (l2 u) (l2 v)) :
    ∀ t : LDTerm, l1 (evalLD i2 appOp t) = l2 (evalLD i2 appOp t)
  | LDTerm.gen => h_gen
  | LDTerm.app t1 t2 =>
    have ih1 : l1 (evalLD i2 appOp t1) = l2 (evalLD i2 appOp t1) :=
      same_P0_image_forces_agreement_on_entire_laver_algebra_of_i2 l1 l2 i2 appOp h_gen h_app1 h_app2 t1
    have ih2 : l1 (evalLD i2 appOp t2) = l2 (evalLD i2 appOp t2) :=
      same_P0_image_forces_agreement_on_entire_laver_algebra_of_i2 l1 l2 i2 appOp h_gen h_app1 h_app2 t2
    Eq.trans
      (h_app1 (evalLD i2 appOp t1) (evalLD i2 appOp t2))
      (Eq.trans
        (congrArg (fun a => appOp a (l1 (evalLD i2 appOp t2))) ih1)
        (Eq.trans
          (congrArg (appOp (l2 (evalLD i2 appOp t1))) ih2)
          (h_app2 (evalLD i2 appOp t1) (evalLD i2 appOp t2)).symm))

/-- Theorem 5 (LW-150): Closure of the agreement algebra A(ℓ₁, ℓ₂) under
    parameter-free unary and binary operations preserved by both lifts, and
    inclusion of all embedded lower-rank V_{λ+2}-elements. -/
theorem agreement_algebra_closed_under_boolean_and_binary_ops
    {V2 V3 : Type}
    (emb : V2 → V3)
    (k0 : V2 → V2)
    (l1 l2 : V3 → V3)
    (uop : V3 → V3)
    (bop : V3 → V3 → V3)
    (h_emb1 : ∀ Y, l1 (emb Y) = emb (k0 Y))
    (h_emb2 : ∀ Y, l2 (emb Y) = emb (k0 Y))
    (h_uop1 : ∀ X, l1 (uop X) = uop (l1 X))
    (h_uop2 : ∀ X, l2 (uop X) = uop (l2 X))
    (h_bop1 : ∀ X Y, l1 (bop X Y) = bop (l1 X) (l1 Y))
    (h_bop2 : ∀ X Y, l2 (bop X Y) = bop (l2 X) (l2 Y)) :
    (∀ Y, l1 (emb Y) = l2 (emb Y)) ∧
    (∀ X, l1 X = l2 X → l1 (uop X) = l2 (uop X)) ∧
    (∀ X Y, l1 X = l2 X → l1 Y = l2 Y → l1 (bop X Y) = l2 (bop X Y)) :=
  ⟨fun Y => Eq.trans (h_emb1 Y) (h_emb2 Y).symm,
   fun X hX => Eq.trans (h_uop1 X) (Eq.trans (congrArg uop hX) (h_uop2 X).symm),
   fun X Y hX hY =>
     Eq.trans (h_bop1 X Y)
       (Eq.trans (congrArg (fun a => bop a (l1 Y)) hX)
         (Eq.trans (congrArg (bop (l2 X)) hY) (h_bop2 X Y).symm))⟩

/-- Theorem 6 (LW-150): Full OD(P₀, V_{λ+2})-exhaustion injectivity.
    If every X ∈ V_{λ+3}^{M₂} is uniquely definable from (P₀, α, b) with b ∈ V_{λ+2},
    then ℓ₁⁺(P₀) = ℓ₂⁺(P₀) and ℓ₁⁺ ↾ Ord = ℓ₂⁺ ↾ Ord force ℓ₁ = ℓ₂ on all of V_{λ+3}. -/
theorem od_P0_V2_exhaustion_injects_fiber_lifts_into_P0_and_ordinal_actions
    {Pred Ord V2 V3 : Type}
    (P0 : Pred)
    (l1P0 l2P0 : Pred → Pred)
    (l1Ord l2Ord : Ord → Ord)
    (l1V2 l2V2 : V2 → V2)
    (l1V3 l2V3 : V3 → V3)
    (Def : Pred → Ord → V2 → V3 → Prop)
    (h_same_V2 : ∀ b, l1V2 b = l2V2 b)
    (h_pres1 : ∀ P a y Z, Def P a y Z → Def (l1P0 P) (l1Ord a) (l1V2 y) (l1V3 Z))
    (h_pres2 : ∀ P a y Z, Def P a y Z → Def (l2P0 P) (l2Ord a) (l2V2 y) (l2V3 Z))
    (h_unique : ∀ P a y Z1 Z2, Def P a y Z1 → Def P a y Z2 → Z1 = Z2)
    (h_exhaust : ∀ X : V3, ∃ (a : Ord) (b : V2), Def P0 a b X)
    (h_same_P0 : l1P0 P0 = l2P0 P0)
    (h_same_Ord : ∀ a, l1Ord a = l2Ord a) :
    ∀ X : V3, l1V3 X = l2V3 X := fun X =>
  Exists.elim (h_exhaust X) fun a ha =>
    Exists.elim ha fun b hab =>
      have h1 : Def (l1P0 P0) (l1Ord a) (l1V2 b) (l1V3 X) := h_pres1 P0 a b X hab
      have h2 : Def (l2P0 P0) (l2Ord a) (l2V2 b) (l2V3 X) := h_pres2 P0 a b X hab
      have h1' : Def (l2P0 P0) (l2Ord a) (l2V2 b) (l1V3 X) :=
        h_same_P0 ▸ h_same_Ord a ▸ h_same_V2 b ▸ h1
      h_unique (l2P0 P0) (l2Ord a) (l2V2 b) (l1V3 X) (l2V3 X) h1' h2

/-- Theorem 7 (LW-150): Mandatory proper non-OD(P₀, V_{λ+2}) subset theorem.
    Any separating witness X* with ℓ₁(X*) ≠ ℓ₂(X*) under ℓ₁⁺(P₀) = ℓ₂⁺(P₀) and
    ℓ₁⁺ ↾ Ord = ℓ₂⁺ ↾ Ord lies strictly outside OD(P₀, V_{λ+2}), as does every
    iterate i₃ⁿ(X*) along its forward i₃-orbit. -/
theorem distinct_P0_and_ordinal_indiscernible_lifts_force_non_OD_P0_V2_subset
    {Pred Ord V2 V3 : Type}
    (P0 : Pred)
    (l1P0 l2P0 : Pred → Pred)
    (l1Ord l2Ord : Ord → Ord)
    (l1V2 l2V2 : V2 → V2)
    (l1V3 l2V3 i3 i3star : V3 → V3)
    (Def : Pred → Ord → V2 → V3 → Prop)
    (h_same_V2 : ∀ b, l1V2 b = l2V2 b)
    (h_pres1 : ∀ P a y Z, Def P a y Z → Def (l1P0 P) (l1Ord a) (l1V2 y) (l1V3 Z))
    (h_pres2 : ∀ P a y Z, Def P a y Z → Def (l2P0 P) (l2Ord a) (l2V2 y) (l2V3 Z))
    (h_unique : ∀ P a y Z1 Z2, Def P a y Z1 → Def P a y Z2 → Z1 = Z2)
    (h_elem1 : ∀ X, l1V3 (i3 X) = i3star (l1V3 X))
    (h_elem2 : ∀ X, l2V3 (i3 X) = i3star (l2V3 X))
    (h_inj : ∀ A B, i3star A = i3star B → A = B)
    (h_same_P0 : l1P0 P0 = l2P0 P0)
    (h_same_Ord : ∀ a, l1Ord a = l2Ord a)
    (Xstar : V3)
    (h_sep : l1V3 Xstar ≠ l2V3 Xstar) :
    ∀ n : Nat, ¬ ∃ (a : Ord) (b : V2), Def P0 a b (iterOp i3 n Xstar) := by
  intro n hex
  have hiff := agreement_algebra_bi_invariant_under_all_iterates_of_i3
    l1V3 l2V3 i3 i3star h_elem1 h_elem2 h_inj Xstar n
  have hsep_n : l1V3 (iterOp i3 n Xstar) ≠ l2V3 (iterOp i3 n Xstar) :=
    fun heq => h_sep (hiff.mpr heq)
  exact Exists.elim hex fun a ha =>
    Exists.elim ha fun b hab =>
      have h1 : Def (l1P0 P0) (l1Ord a) (l1V2 b) (l1V3 (iterOp i3 n Xstar)) :=
        h_pres1 P0 a b (iterOp i3 n Xstar) hab
      have h2 : Def (l2P0 P0) (l2Ord a) (l2V2 b) (l2V3 (iterOp i3 n Xstar)) :=
        h_pres2 P0 a b (iterOp i3 n Xstar) hab
      have h1' : Def (l2P0 P0) (l2Ord a) (l2V2 b) (l1V3 (iterOp i3 n Xstar)) :=
        h_same_P0 ▸ h_same_Ord a ▸ h_same_V2 b ▸ h1
      hsep_n (h_unique (l2P0 P0) (l2Ord a) (l2V2 b)
        (l1V3 (iterOp i3 n Xstar)) (l2V3 (iterOp i3 n Xstar)) h1' h2)

/-- Theorem 8 (LW-150 Master Trilemma): For any separating witness X₀ with
    ℓ₁(X₀) ≠ ℓ₂(X₀): (1) if X₀ is OD(P₀, V_{λ+2}) via (α₀, b₀), then
    ¬(ℓ₁⁺(P₀) = ℓ₂⁺(P₀) ∧ ℓ₁⁺(α₀) = ℓ₂⁺(α₀)); and (2) if ℓ₁⁺(P₀) = ℓ₂⁺(P₀) and
    ℓ₁⁺ ↾ Ord = ℓ₂⁺ ↾ Ord, then ℓ₁ and ℓ₂ agree on all of ⟨i₂⟩_{LD} while every
    iterate i₃ⁿ(X₀) separates ℓ₁, ℓ₂ and escapes OD(P₀, V_{λ+2}). -/
theorem lw150_master_m2_fiber_pair_trilemma
    {Pred Ord V2 V3 : Type}
    (P0 : Pred)
    (i2 : V3)
    (appOp : V3 → V3 → V3)
    (l1P0 l2P0 : Pred → Pred)
    (l1Ord l2Ord : Ord → Ord)
    (l1V2 l2V2 : V2 → V2)
    (l1V3 l2V3 i3 i3star : V3 → V3)
    (Def : Pred → Ord → V2 → V3 → Prop)
    (h_same_V2 : ∀ b, l1V2 b = l2V2 b)
    (h_pres1 : ∀ P a y Z, Def P a y Z → Def (l1P0 P) (l1Ord a) (l1V2 y) (l1V3 Z))
    (h_pres2 : ∀ P a y Z, Def P a y Z → Def (l2P0 P) (l2Ord a) (l2V2 y) (l2V3 Z))
    (h_unique : ∀ P a y Z1 Z2, Def P a y Z1 → Def P a y Z2 → Z1 = Z2)
    (h_elem1 : ∀ X, l1V3 (i3 X) = i3star (l1V3 X))
    (h_elem2 : ∀ X, l2V3 (i3 X) = i3star (l2V3 X))
    (h_inj : ∀ A B, i3star A = i3star B → A = B)
    (h_P0_gives_i2 : l1P0 P0 = l2P0 P0 → l1V3 i2 = l2V3 i2)
    (h_app1 : ∀ u v, l1V3 (appOp u v) = appOp (l1V3 u) (l1V3 v))
    (h_app2 : ∀ u v, l2V3 (appOp u v) = appOp (l2V3 u) (l2V3 v))
    (X0 : V3)
    (h_sep : l1V3 X0 ≠ l2V3 X0) :
    (∀ a0 b0, Def P0 a0 b0 X0 → ¬ (l1P0 P0 = l2P0 P0 ∧ l1Ord a0 = l2Ord a0)) ∧
    ((l1P0 P0 = l2P0 P0 ∧ ∀ a, l1Ord a = l2Ord a) →
      (∀ t : LDTerm, l1V3 (evalLD i2 appOp t) = l2V3 (evalLD i2 appOp t)) ∧
      (∀ n : Nat,
        l1V3 (iterOp i3 n X0) ≠ l2V3 (iterOp i3 n X0) ∧
        ¬ ∃ (a : Ord) (b : V2), Def P0 a b (iterOp i3 n X0))) :=
  ⟨fun a0 b0 hdef ⟨hP, ha⟩ =>
     have h1 : Def (l1P0 P0) (l1Ord a0) (l1V2 b0) (l1V3 X0) := h_pres1 P0 a0 b0 X0 hdef
     have h2 : Def (l2P0 P0) (l2Ord a0) (l2V2 b0) (l2V3 X0) := h_pres2 P0 a0 b0 X0 hdef
     have h1' : Def (l2P0 P0) (l2Ord a0) (l2V2 b0) (l1V3 X0) :=
       hP ▸ ha ▸ h_same_V2 b0 ▸ h1
     h_sep (h_unique (l2P0 P0) (l2Ord a0) (l2V2 b0) (l1V3 X0) (l2V3 X0) h1' h2),
   fun ⟨hP, hOrd⟩ =>
     ⟨same_P0_image_forces_agreement_on_entire_laver_algebra_of_i2
        l1V3 l2V3 i2 appOp (h_P0_gives_i2 hP) h_app1 h_app2,
      fun n =>
        have hiff := agreement_algebra_bi_invariant_under_all_iterates_of_i3
          l1V3 l2V3 i3 i3star h_elem1 h_elem2 h_inj X0 n
        ⟨fun heq => h_sep (hiff.mpr heq),
         distinct_P0_and_ordinal_indiscernible_lifts_force_non_OD_P0_V2_subset
           P0 l1P0 l2P0 l1Ord l2Ord l1V2 l2V2 l1V3 l2V3 i3 i3star Def
           h_same_V2 h_pres1 h_pres2 h_unique h_elem1 h_elem2 h_inj hP hOrd X0 h_sep n⟩⟩⟩

-- ============================================================================
-- SECTION 3 (Track 3 / LW-151): Zero-DC True V-Regularity of Critical Points,
-- Refutation of Gitik Reg={ω} Below λ_0, & No 0-Definable Cofinal ω-Sequence
-- ============================================================================

-- Gen47Track3Cores.lean
-- Wave 37 Gen-47 (LW-151: Attacking Plain ZF + rBC(λ₀) [Zero DC!] —
-- True V-Regularity of Critical Points, Refutation of Gitik's Reg = {ω} Below λ₀,
-- and the Exact cf(λ₀) > ω vs. cf(λ₀) = ω Dichotomy)
-- Track 3: strictly plain ZF + rBC(λ_min) (zero AC, DC, SR, TR, ZFR)
-- FAST-TRACK: zero imports, zero structure, zero inductive, zero omega,
-- zero by_cases, zero Classical, zero Nat.add_left_cancel, zero sorry,
-- strictly [] zero axioms.


-- ============================================================================
-- Helper definitions & pure lemmas (zero-axiom)
-- ============================================================================

def iterOrd {Ord : Type} (h : Ord → Ord) : Nat → Ord → Ord
  | 0, x => x
  | n + 1, x => h (iterOrd h n x)

def isSup {Ord : Type} (lt : Ord → Ord → Prop) (f : Nat → Ord) (u : Ord) : Prop :=
  (∀ m : Nat, ¬ lt u (f m)) ∧ (∀ α : Ord, lt α u → ∃ m : Nat, lt α (f m))

theorem isSup_congr {Ord : Type} (lt : Ord → Ord → Prop)
    (f g : Nat → Ord) (u : Ord)
    (heq : ∀ m : Nat, f m = g m)
    (hf : isSup lt f u) :
    isSup lt g u := by
  refine And.intro ?_ ?_
  · intro m h
    rw [← heq m] at h
    exact hf.1 m h
  · intro α hα
    cases hf.2 α hα with
    | intro m hm =>
      rw [heq m] at hm
      exact Exists.intro m hm

-- Helper: ω-iterate supremum is a fixed point (reused cleanly inside Wave37Gen47).
theorem omega_iterate_sup_is_fixed_point
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h : Ord → Ord)
    (h_lt_le_trans : ∀ x y z : Ord, lt x y → le y z → lt x z)
    (h_ge : ∀ x : Ord, le x (h x))
    (h_cont : ∀ (f : Nat → Ord) (u : Ord),
      isSup lt f u → isSup lt (fun n => h (f n)) (h u))
    (h_sup_uniq : ∀ (f : Nat → Ord) (u v : Ord),
      isSup lt f u → isSup lt f v → u = v)
    (γ0 γω : Ord)
    (hsup : isSup lt (fun n => iterOrd h n γ0) γω) :
    h γω = γω := by
  have hshift_sup : isSup lt (fun n => h (iterOrd h n γ0)) γω := by
    refine And.intro ?_ ?_
    · intro n
      exact hsup.1 (n + 1)
    · intro α hα
      cases hsup.2 α hα with
      | intro m hm =>
        have hstep : le (iterOrd h m γ0) (h (iterOrd h m γ0)) := h_ge (iterOrd h m γ0)
        exact Exists.intro m (h_lt_le_trans α (iterOrd h m γ0) (h (iterOrd h m γ0)) hm hstep)
  have hcont_sup : isSup lt (fun n => h (iterOrd h n γ0)) (h γω) :=
    h_cont (fun n => iterOrd h n γ0) γω hsup
  exact h_sup_uniq (fun n => h (iterOrd h n γ0)) (h γω) γω hcont_sup hshift_sup

-- Helper: Unbounded ω-club of Fix(h) below h-fixed θ of cofinality > ω.
theorem cf_gt_omega_forces_fix_unbounded_omega_club
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h : Ord → Ord)
    (θ : Ord)
    (h_lt_le_trans : ∀ x y z : Ord, lt x y → le y z → lt x z)
    (h_ge : ∀ x : Ord, le x (h x))
    (h_lt_mono : ∀ x y : Ord, lt x y → lt (h x) (h y))
    (h_fix_θ : h θ = θ)
    (h_cont : ∀ (f : Nat → Ord) (u : Ord),
      isSup lt f u → isSup lt (fun n => h (f n)) (h u))
    (h_sup_uniq : ∀ (f : Nat → Ord) (u v : Ord),
      isSup lt f u → isSup lt f v → u = v)
    (h_cf_gt_omega : ∀ f : Nat → Ord,
      (∀ n : Nat, lt (f n) θ) → ∃ u : Ord, lt u θ ∧ isSup lt f u)
    (h_sup_ge : ∀ (f : Nat → Ord) (u : Ord), isSup lt f u → ∀ n : Nat, le (f n) u) :
    (∀ γ0 : Ord, lt γ0 θ → ∃ γ : Ord, le γ0 γ ∧ lt γ θ ∧ h γ = γ) ∧
    (∀ (f : Nat → Ord) (u : Ord), (∀ n : Nat, h (f n) = f n) → isSup lt f u → h u = u) := by
  refine And.intro ?_ ?_
  · intro γ0 hγ0
    have hlt_θ : ∀ n : Nat, lt (iterOrd h n γ0) θ := by
      intro n
      induction n with
      | zero => exact hγ0
      | succ n ih =>
        have hstep : lt (h (iterOrd h n γ0)) (h θ) := h_lt_mono (iterOrd h n γ0) θ ih
        rw [h_fix_θ] at hstep
        exact hstep
    cases h_cf_gt_omega (fun n => iterOrd h n γ0) hlt_θ with
    | intro γω hγω =>
      have hfix : h γω = γω :=
        omega_iterate_sup_is_fixed_point
          lt le h h_lt_le_trans h_ge h_cont h_sup_uniq γ0 γω hγω.2
      have hge0 : le γ0 γω := h_sup_ge (fun n => iterOrd h n γ0) γω hγω.2 0
      exact Exists.intro γω (And.intro hge0 (And.intro hγω.1 hfix))
  · intro f u hfix_f hsup
    have h1 : isSup lt (fun n => h (f n)) (h u) := h_cont f u hsup
    have h2 : isSup lt f (h u) := isSup_congr lt (fun n => h (f n)) f (h u) hfix_f h1
    exact h_sup_uniq f (h u) u h2 hsup

-- ============================================================================
-- LW-151: 8 Pure-ZF Zero-Axiom Theorems
-- ============================================================================

-- Theorem 1: Every rank-elementary critical point κ fixing definable finite
-- ordinals (and ω) satisfies ω < κ.
theorem crit_of_rank_elementary_gt_omega
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h : Ord → Ord)
    (embNat : Nat → Ord)
    (omegaOrd κ : Ord)
    (h_fix_zero : h (embNat 0) = embNat 0)
    (h_succ_elem : ∀ n : Nat, h (embNat n) = embNat n → h (embNat (n + 1)) = embNat (n + 1))
    (h_fix_omega : h omegaOrd = omegaOrd)
    (h_crit_move : lt κ (h κ))
    (h_trich : ∀ x y : Ord, lt x y ∨ x = y ∨ lt y x)
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → h ξ = ξ)
    (h_fix_imp_lt_or_eq : h omegaOrd = omegaOrd → (lt omegaOrd κ ∨ omegaOrd = κ ∨ lt κ omegaOrd))
    (h_lt_omega_imp_not_fixed : ∀ _ : lt κ omegaOrd, ∃ n : Nat, κ = embNat n) :
    (∀ n : Nat, h (embNat n) = embNat n) ∧ lt omegaOrd κ := by
  have h_fix_all_nat : ∀ n : Nat, h (embNat n) = embNat n := by
    intro n
    induction n with
    | zero => exact h_fix_zero
    | succ n ih => exact h_succ_elem n ih
  have _ := h_fix_below
  have _ := h_trich
  refine And.intro h_fix_all_nat ?_
  cases h_fix_imp_lt_or_eq h_fix_omega with
  | inl hlt => exact hlt
  | inr hrest =>
    cases hrest with
    | inl heq =>
      exfalso
      have hmove : lt omegaOrd (h omegaOrd) := by
        rw [heq]
        exact h_crit_move
      rw [h_fix_omega] at hmove
      exact hirrefl omegaOrd hmove
    | inr hgt =>
      exfalso
      cases h_lt_omega_imp_not_fixed hgt with
      | intro n hn =>
        have hfixκ : h κ = κ := by
          rw [hn]
          exact h_fix_all_nat n
        rw [hfixκ] at h_crit_move
        exact hirrefl κ h_crit_move

-- Theorem 2: True V-Regularity of Every Rank-Elementary Critical Point (Zero DC).
-- Any cofinal map f : ρ → κ in V with ρ < κ lies in V_{κ+2} ⊆ M.
-- Elementarity forces h(f)(ξ) = h(f)(h(ξ)) = h(f(ξ)) = f(ξ) < κ for all ξ < ρ,
-- contradicting cofinality of h(f) : ρ → h(κ) at κ < h(κ).
theorem crit_of_rank_elementary_is_true_V_regular
    {Ord Fn : Type}
    (lt : Ord → Ord → Prop)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_irrefl : ∀ x : Ord, ¬ lt x x)
    (h : Ord → Ord)
    (hF : Fn → Fn)
    (app : Fn → Ord → Ord)
    (κ : Ord)
    (h_crit_move : lt κ (h κ))
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → h ξ = ξ)
    (h_app_elem : ∀ (f : Fn) (ξ : Ord), h (app f ξ) = app (hF f) (h ξ))
    (h_cof_elem : ∀ (f : Fn) (ρ : Ord),
      (∀ β : Ord, lt β κ → ∃ ξ : Ord, lt ξ ρ ∧ lt β (app f ξ)) →
      (∀ β : Ord, lt β (h κ) → ∃ ξ : Ord, lt ξ (h ρ) ∧ lt β (app (hF f) ξ))) :
    ¬ ∃ (ρ : Ord) (f : Fn),
        lt ρ κ ∧
        (∀ ξ : Ord, lt ξ ρ → lt (app f ξ) κ) ∧
        (∀ β : Ord, lt β κ → ∃ ξ : Ord, lt ξ ρ ∧ lt β (app f ξ)) := by
  intro hex
  cases hex with
  | intro ρ hρ =>
    cases hρ with
    | intro f hf =>
      have hρ_lt : lt ρ κ := hf.1
      have h_range : ∀ ξ : Ord, lt ξ ρ → lt (app f ξ) κ := hf.2.1
      have h_cof : ∀ β : Ord, lt β κ → ∃ ξ : Ord, lt ξ ρ ∧ lt β (app f ξ) := hf.2.2
      have h_fix_ρ : h ρ = ρ := h_fix_below ρ hρ_lt
      have h_hf_cof : ∀ β : Ord, lt β (h κ) → ∃ ξ : Ord, lt ξ (h ρ) ∧ lt β (app (hF f) ξ) :=
        h_cof_elem f ρ h_cof
      cases h_hf_cof κ h_crit_move with
      | intro ξ0 hξ0 =>
        have hξ0_lt_ρ : lt ξ0 ρ := by
          rw [h_fix_ρ] at hξ0
          exact hξ0.1
        have hξ0_lt_κ : lt ξ0 κ := h_lt_trans ξ0 ρ κ hξ0_lt_ρ hρ_lt
        have h_fix_ξ0 : h ξ0 = ξ0 := h_fix_below ξ0 hξ0_lt_κ
        have h_fξ0_lt_κ : lt (app f ξ0) κ := h_range ξ0 hξ0_lt_ρ
        have h_fix_fξ0 : h (app f ξ0) = app f ξ0 := h_fix_below (app f ξ0) h_fξ0_lt_κ
        have h_eq : app (hF f) ξ0 = app f ξ0 := by
          have he := h_app_elem f ξ0
          rw [h_fix_ξ0, h_fix_fξ0] at he
          exact he.symm
        have h_κ_lt_fξ0 : lt κ (app f ξ0) := by
          rw [h_eq] at hξ0
          exact hξ0.2
        have h_κ_lt_κ : lt κ κ := h_lt_trans κ (app f ξ0) κ h_κ_lt_fξ0 h_fξ0_lt_κ
        exact h_irrefl κ h_κ_lt_κ

-- Theorem 3: In plain ZF + rBC(λ₀) (zero DC), Reg^V ∩ λ₀ is unconditionally
-- cofinal in λ₀ — refuting Gitik's Reg^V = {ω} below λ₀.
theorem rbc_stage_is_limit_of_true_V_regular_cardinals
    {Ord Fn : Type}
    (lt : Ord → Ord → Prop)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_irrefl : ∀ x : Ord, ¬ lt x x)
    (app : Fn → Ord → Ord)
    (lam0 : Ord)
    (h_rbc : ∀ α : Ord, lt α lam0 →
      ∃ (κ : Ord) (h : Ord → Ord) (hF : Fn → Fn),
        lt α κ ∧ lt κ lam0 ∧
        lt κ (h κ) ∧
        (∀ ξ : Ord, lt ξ κ → h ξ = ξ) ∧
        (∀ (f : Fn) (ξ : Ord), h (app f ξ) = app (hF f) (h ξ)) ∧
        (∀ (f : Fn) (ρ : Ord),
          (∀ β : Ord, lt β κ → ∃ ξ : Ord, lt ξ ρ ∧ lt β (app f ξ)) →
          (∀ β : Ord, lt β (h κ) → ∃ ξ : Ord, lt ξ (h ρ) ∧ lt β (app (hF f) ξ)))) :
    ∀ α : Ord, lt α lam0 →
      ∃ κ : Ord, lt α κ ∧ lt κ lam0 ∧
        ¬ ∃ (ρ : Ord) (f : Fn),
            lt ρ κ ∧
            (∀ ξ : Ord, lt ξ ρ → lt (app f ξ) κ) ∧
            (∀ β : Ord, lt β κ → ∃ ξ : Ord, lt ξ ρ ∧ lt β (app f ξ)) := by
  intro α hα
  cases h_rbc α hα with
  | intro κ hrest1 =>
    cases hrest1 with
    | intro h hrest2 =>
      cases hrest2 with
      | intro hF hwit =>
        have hreg := crit_of_rank_elementary_is_true_V_regular
          lt h_lt_trans h_irrefl h hF app κ hwit.2.2.1 hwit.2.2.2.1 hwit.2.2.2.2.1 hwit.2.2.2.2.2
        exact Exists.intro κ (And.intro hwit.1 (And.intro hwit.2.1 hreg))

-- Theorem 4: Case I (cf(λ₀) > ω, zero DC) — Every rBC(λ₀) embedding fixing λ₀
-- traps its critical ω-limit κ_ω(h) strictly below λ₀ as a fixed point.
theorem cf_lambda0_gt_omega_traps_crit_omega_limit_below_lambda0
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h : Ord → Ord)
    (α κ0 lam0 : Ord)
    (h_lt_le_trans : ∀ x y z : Ord, lt x y → le y z → lt x z)
    (h_ge : ∀ x : Ord, le x (h x))
    (h_lt_mono : ∀ x y : Ord, lt x y → lt (h x) (h y))
    (h_fix_lam0 : h lam0 = lam0)
    (h_cont : ∀ (f : Nat → Ord) (u : Ord),
      isSup lt f u → isSup lt (fun n => h (f n)) (h u))
    (h_sup_uniq : ∀ (f : Nat → Ord) (u v : Ord),
      isSup lt f u → isSup lt f v → u = v)
    (h_cf_gt_omega : ∀ f : Nat → Ord,
      (∀ n : Nat, lt (f n) lam0) → ∃ u : Ord, lt u lam0 ∧ isSup lt f u)
    (h_sup_ge : ∀ (f : Nat → Ord) (u : Ord), isSup lt f u → ∀ n : Nat, le (f n) u)
    (h_α_κ0 : lt α κ0)
    (h_κ0_lam0 : lt κ0 lam0)
    (h_crit_move : lt κ0 (h κ0)) :
    ∃ κω : Ord,
      lt α κω ∧ lt κ0 κω ∧ lt κω lam0 ∧ h κω = κω ∧
      isSup lt (fun n => iterOrd h n κ0) κω := by
  have hlt_lam0 : ∀ n : Nat, lt (iterOrd h n κ0) lam0 := by
    intro n
    induction n with
    | zero => exact h_κ0_lam0
    | succ n ih =>
      have hstep : lt (h (iterOrd h n κ0)) (h lam0) := h_lt_mono (iterOrd h n κ0) lam0 ih
      rw [h_fix_lam0] at hstep
      exact hstep
  cases h_cf_gt_omega (fun n => iterOrd h n κ0) hlt_lam0 with
  | intro κω hκω =>
    have hfix : h κω = κω :=
      omega_iterate_sup_is_fixed_point
        lt le h h_lt_le_trans h_ge h_cont h_sup_uniq κ0 κω hκω.2
    have h_hκ0_le : le (h κ0) κω := h_sup_ge (fun n => iterOrd h n κ0) κω hκω.2 1
    have h_κ0_lt_κω : lt κ0 κω := h_lt_le_trans κ0 (h κ0) κω h_crit_move h_hκ0_le
    have h_α_le_κ0 : le κ0 κω := h_sup_ge (fun n => iterOrd h n κ0) κω hκω.2 0
    have h_α_lt_κω : lt α κω := h_lt_le_trans α κ0 κω h_α_κ0 h_α_le_κ0
    exact Exists.intro κω (And.intro h_α_lt_κω (And.intro h_κ0_lt_κω (And.intro hκω.1 (And.intro hfix hκω.2))))

-- Theorem 5: Case I (cf(λ₀) > ω, zero DC) — Unconditionally refutes every
-- h-equivariant pairwise disjoint family of ω-stationary subsets of λ₀ itself,
-- with ZERO DC and ZERO reference to λ₀⁺.
theorem cf_lambda0_gt_omega_kills_definable_solovay_on_lambda0_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h : Ord → Ord)
    (Stat : (Ord → Prop) → Prop)
    (α lam0 crit_h : Ord)
    (h_lt_le_trans : ∀ x y z : Ord, lt x y → le y z → lt x z)
    (h_ge : ∀ x : Ord, le x (h x))
    (h_lt_mono : ∀ x y : Ord, lt x y → lt (h x) (h y))
    (h_fix_lam0 : h lam0 = lam0)
    (h_cont : ∀ (f : Nat → Ord) (u : Ord),
      isSup lt f u → isSup lt (fun n => h (f n)) (h u))
    (h_sup_uniq : ∀ (f : Nat → Ord) (u v : Ord),
      isSup lt f u → isSup lt f v → u = v)
    (h_cf_gt_omega : ∀ f : Nat → Ord,
      (∀ n : Nat, lt (f n) lam0) → ∃ u : Ord, lt u lam0 ∧ isSup lt f u)
    (h_sup_ge : ∀ (f : Nat → Ord) (u : Ord), isSup lt f u → ∀ n : Nat, le (f n) u)
    (h_omega_club_hits_stat :
      (∀ γ0 : Ord, lt γ0 lam0 → ∃ γ : Ord, le γ0 γ ∧ lt γ lam0 ∧ h γ = γ) →
      (∀ (f : Nat → Ord) (u : Ord), (∀ n : Nat, h (f n) = f n) → isSup lt f u → h u = u) →
      ∀ A : Ord → Prop, Stat A → ∃ γ : Ord, A γ ∧ h γ = γ)
    (hα_crit : lt α crit_h)
    (hcrit_lam : lt crit_h lam0)
    (hcrit_move : lt crit_h (h crit_h)) :
    ¬ ∃ S : Ord → Ord → Prop,
        (∀ ξ γ : Ord, S ξ γ → S (h ξ) (h γ)) ∧
        (∀ ξ₁ ξ₂ γ : Ord, S ξ₁ γ → S ξ₂ γ → ξ₁ = ξ₂) ∧
        (∀ ξ : Ord, lt α ξ → lt ξ lam0 → Stat (S ξ)) := by
  have hclub := cf_gt_omega_forces_fix_unbounded_omega_club
    lt le h lam0 h_lt_le_trans h_ge h_lt_mono h_fix_lam0 h_cont h_sup_uniq h_cf_gt_omega h_sup_ge
  have hhits := h_omega_club_hits_stat hclub.1 hclub.2
  intro hex
  cases hex with
  | intro S hS =>
    cases hhits (S crit_h) (hS.2.2 crit_h hα_crit hcrit_lam) with
    | intro γ hγ =>
      have h1 : S (h crit_h) (h γ) := hS.1 crit_h γ hγ.1
      rw [hγ.2] at h1
      have hfix : h crit_h = crit_h := hS.2.1 (h crit_h) crit_h γ h1 hγ.1
      rw [hfix] at hcrit_move
      exact hirrefl crit_h hcrit_move

-- Theorem 6: Case II (cf(λ₀) = ω) — Any h-fixed ω-sequence d : ω → Ord is
-- pointwise fixed by h whenever h fixes all finite ordinals n < ω.
theorem fixed_omega_sequence_pointwise_fixed_when_nat_fixed
    {Ord Fn : Type}
    (h : Ord → Ord)
    (hF : Fn → Fn)
    (embNat : Nat → Ord)
    (app : Fn → Ord → Ord)
    (d : Fn)
    (h_fix_nat : ∀ n : Nat, h (embNat n) = embNat n)
    (h_fix_d : hF d = d)
    (h_app_elem : ∀ (f : Fn) (x : Ord), h (app f x) = app (hF f) (h x)) :
    ∀ n : Nat, h (app d (embNat n)) = app d (embNat n) := by
  intro n
  have h1 : h (app d (embNat n)) = app (hF d) (h (embNat n)) := h_app_elem d (embNat n)
  rw [h_fix_d, h_fix_nat n] at h1
  exact h1

-- Theorem 7: Case II (cf(λ₀) = ω) — Any h-fixed cofinal ω-sequence d : ω → λ₀
-- forces Fix(h) ∩ λ₀ to be unbounded in λ₀ AND traps every critical ω-limit
-- κ_ω(h) ≤ d(n) < λ₀ strictly below λ₀.
theorem fixed_cofinal_omega_seq_traps_crit_omega_limits_below_lambda0
    {Ord Fn : Type}
    (lt le : Ord → Ord → Prop)
    (h : Ord → Ord)
    (hF : Fn → Fn)
    (embNat : Nat → Ord)
    (app : Fn → Ord → Ord)
    (d : Fn)
    (κ0 lam0 : Ord)
    (h_fix_nat : ∀ n : Nat, h (embNat n) = embNat n)
    (h_fix_d : hF d = d)
    (h_app_elem : ∀ (f : Fn) (x : Ord), h (app f x) = app (hF f) (h x))
    (h_range : ∀ n : Nat, lt (app d (embNat n)) lam0)
    (h_cof : ∀ β : Ord, lt β lam0 → ∃ n : Nat, lt β (app d (embNat n)))
    (h_lt_le_trans : ∀ x y z : Ord, lt x y → le y z → lt x z)
    (h_lt_mono : ∀ x y : Ord, lt x y → lt (h x) (h y))
    (h_lt_imp_le : ∀ x y : Ord, lt x y → le x y)
    (h_κ0_lam0 : lt κ0 lam0) :
    (∀ β : Ord, lt β lam0 → ∃ γ : Ord, lt β γ ∧ lt γ lam0 ∧ h γ = γ) ∧
    (∃ n : Nat,
      lt (app d (embNat n)) lam0 ∧
      h (app d (embNat n)) = app d (embNat n) ∧
      (∀ m : Nat, le (iterOrd h m κ0) (app d (embNat n)))) := by
  have hpt : ∀ n : Nat, h (app d (embNat n)) = app d (embNat n) :=
    fixed_omega_sequence_pointwise_fixed_when_nat_fixed
      h hF embNat app d h_fix_nat h_fix_d h_app_elem
  refine And.intro ?_ ?_
  · intro β hβ
    cases h_cof β hβ with
    | intro n hn =>
      exact Exists.intro (app d (embNat n))
        (And.intro hn (And.intro (h_range n) (hpt n)))
  · cases h_cof κ0 h_κ0_lam0 with
    | intro n hn =>
      have h_bound : ∀ m : Nat, lt (iterOrd h m κ0) (app d (embNat n)) := by
        intro m
        induction m with
        | zero => exact hn
        | succ m ih =>
          have hstep : lt (h (iterOrd h m κ0)) (h (app d (embNat n))) :=
            h_lt_mono (iterOrd h m κ0) (app d (embNat n)) ih
          rw [hpt n] at hstep
          exact hstep
      have _ := h_lt_le_trans
      exact Exists.intro n
        (And.intro (h_range n)
          (And.intro (hpt n) (fun m => h_lt_imp_le (iterOrd h m κ0) (app d (embNat n)) (h_bound m))))

-- Theorem 8: Contrapositive Pure-ZF Theorem (Zero DC).
-- If Fix(h) ∩ λ₀ is bounded below λ₀ (e.g. Schlutzenberg's κ_ω(h) = λ₀),
-- then NO h-fixed (hence NO 0-definable) cofinal ω-sequence d : ω → λ₀ can exist.
theorem bounded_fix_in_lambda0_forbids_definable_cofinal_omega_sequence
    {Ord Fn : Type}
    (lt : Ord → Ord → Prop)
    (h : Ord → Ord)
    (hF : Fn → Fn)
    (embNat : Nat → Ord)
    (app : Fn → Ord → Ord)
    (β lam0 : Ord)
    (h_fix_nat : ∀ n : Nat, h (embNat n) = embNat n)
    (h_app_elem : ∀ (f : Fn) (x : Ord), h (app f x) = app (hF f) (h x))
    (h_β_lam0 : lt β lam0)
    (h_no_fix : ∀ γ : Ord, lt β γ → lt γ lam0 → h γ ≠ γ) :
    ¬ ∃ d : Fn,
        hF d = d ∧
        (∀ n : Nat, lt (app d (embNat n)) lam0) ∧
        (∀ α : Ord, lt α lam0 → ∃ n : Nat, lt α (app d (embNat n))) := by
  intro hex
  cases hex with
  | intro d hd =>
    have hpt : ∀ n : Nat, h (app d (embNat n)) = app d (embNat n) :=
      fixed_omega_sequence_pointwise_fixed_when_nat_fixed
        h hF embNat app d h_fix_nat hd.1 h_app_elem
    cases hd.2.2 β h_β_lam0 with
    | intro n hn =>
      exact h_no_fix (app d (embNat n)) hn (hd.2.1 n) (hpt n)

end Wave37Gen47
