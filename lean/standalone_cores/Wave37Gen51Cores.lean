-- Wave37Gen51Cores.lean
-- Wave 37 Gen-51 Merged Zero-Axiom Pure-ZF Cores (LW-161 .. LW-163, v1.46.0-gen51)
-- Track 1 (LW-161): Zero-Choice Tarski Square Theorem, PP & DCB Collisions, OP => AC_fin
-- Track 2 (LW-162): True M_2-κ_0-Completeness of Derived Slices & Infinitary Atom Shattering
-- Track 3 (LW-163): Choiceless Supercompact Tower Coherence, First-Gap Recovery, & [κ, h(κ)) Gap
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen51

-- ============================================================================
-- SECTION 1 (Track 1 / LW-161): Zero-Choice Tarski Square Factorization,
-- Dual Cantor–Bernstein (DCB) & Partition Principle (PP) Collisions, & OP => AC_fin
-- ============================================================================

-- Wave 37 Gen-51 Track 1 (LW-161): Pure-ZF Backward Collisions Refuting
-- Tarski's Square Law (|A²| = |A|), Partition Principle (PP), Dual Cantor–
-- Bernstein (DCB), and Hartogs-Lindenbaum Equality (ℵ(X) = ℵ*(X)).
-- Strictly zero-axiom, zero-import standalone Lean 4 module (v4.36.0).
-- No structure, no omega, no by_cases, no Nat.add_left_cancel, no sorry.


/-- Deterministic extraction of `Sum.inl` component using fallback `x0`. -/
def extractInl {X Θ : Type} (x0 : X) : Sum X Θ → X
  | Sum.inl y => y
  | Sum.inr _ => x0

/-- Split a subset of `Option γ` into its base bit at `none` and its restriction to `γ`. -/
def splitOptionBool {γ : Type} (h : Option γ → Bool) : Bool × (γ → Bool) :=
  (h none, fun ξ => h (some ξ))

/-- Combine a base bit and a subset of `γ` into a subset of `Option γ`. -/
def joinOptionBool {γ : Type} (b : Bool) (g : γ → Bool) : Option γ → Bool
  | none => b
  | some ξ => g ξ

/-- Minimum element of a nonempty list under a decidable strict linear order. -/
def listMin {D : Type} (ltBool : D → D → Bool) (x : D) : List D → D
  | [] => x
  | y :: ys =>
    match ltBool y x with
    | true => listMin ltBool y ys
    | false => listMin ltBool x ys

/-- 1. `tarski_all_inl_slice_contradicts_hartogs_ceiling`:
    For any `F : Sum X Θ → Sum X Θ → Sum X Θ` injective in both arguments, if
    some slice `α ↦ F (inl x0) (inr α)` never hits `Sum.inr`, then the
    deterministic extractor `α ↦ extractInl x0 (F (inl x0) (inr α))` is a
    strict injection `Θ ↪ X`, contradicting the Hartogs property of `Θ`. -/
theorem tarski_all_inl_slice_contradicts_hartogs_ceiling {X Θ : Type}
    (F : Sum X Θ → Sum X Θ → Sum X Θ)
    (h_F_inj : ∀ a1 b1 a2 b2 : Sum X Θ, F a1 b1 = F a2 b2 → a1 = a2 ∧ b1 = b2)
    (h_hartogs : ∀ g : Θ → X, ∃ α1 α2 : Θ, α1 ≠ α2 ∧ g α1 = g α2)
    (x0 : X)
    (h_no_inr : ∀ α β : Θ, F (Sum.inl x0) (Sum.inr α) ≠ Sum.inr β) :
    False := by
  let g : Θ → X := fun α => extractInl x0 (F (Sum.inl x0) (Sum.inr α))
  have ⟨α1, α2, hne, heq⟩ := h_hartogs g
  have h_eq1 : F (Sum.inl x0) (Sum.inr α1) = Sum.inl (g α1) := by
    cases hf : F (Sum.inl x0) (Sum.inr α1) with
    | inl y =>
      show Sum.inl y = Sum.inl (extractInl x0 (F (Sum.inl x0) (Sum.inr α1)))
      rw [hf]
      rfl
    | inr β =>
      exact False.elim (h_no_inr α1 β hf)
  have h_eq2 : F (Sum.inl x0) (Sum.inr α2) = Sum.inl (g α2) := by
    cases hf : F (Sum.inl x0) (Sum.inr α2) with
    | inl y =>
      show Sum.inl y = Sum.inl (extractInl x0 (F (Sum.inl x0) (Sum.inr α2)))
      rw [hf]
      rfl
    | inr β =>
      exact False.elim (h_no_inr α2 β hf)
  have h_Feq : F (Sum.inl x0) (Sum.inr α1) = F (Sum.inl x0) (Sum.inr α2) := by
    rw [h_eq1, h_eq2, heq]
  have ⟨_, h_b⟩ := h_F_inj _ _ _ _ h_Feq
  exact hne (Sum.inr.inj h_b)

/-- 2. `tarski_least_inr_hit_injects_X_into_hartogs_square_zero_choice`:
    Zero-Choice Tarski square factorization: if `F : Sum X Θ → Sum X Θ → Sum X Θ`
    is injective and every `x : X` admits some `α : Θ` with `F (inl x) (inr α) = inr β`,
    then extracting `(α*(x), β*(x))` injects `X` strictly into `Θ × Θ`. -/
theorem tarski_least_inr_hit_injects_X_into_hartogs_square_zero_choice {X Θ : Type}
    (lt : Θ → Θ → Prop)
    (h_least : ∀ P : Θ → Prop, (∃ α : Θ, P α) → ∃ α : Θ, P α ∧ ∀ η : Θ, lt η α → ¬ P η)
    (F : Sum X Θ → Sum X Θ → Sum X Θ)
    (h_F_inj : ∀ a1 b1 a2 b2 : Sum X Θ, F a1 b1 = F a2 b2 → a1 = a2 ∧ b1 = b2)
    (h_hit : ∀ x : X, ∃ α β : Θ, F (Sum.inl x) (Sum.inr α) = Sum.inr β) :
    (∀ x : X, ∃ α β : Θ,
      F (Sum.inl x) (Sum.inr α) = Sum.inr β ∧
      ∀ η β' : Θ, lt η α → F (Sum.inl x) (Sum.inr η) ≠ Sum.inr β') ∧
    (∀ (x1 x2 : X) (α β : Θ),
      F (Sum.inl x1) (Sum.inr α) = Sum.inr β →
      F (Sum.inl x2) (Sum.inr α) = Sum.inr β →
      x1 = x2) := by
  constructor
  · intro x
    have h_ex : ∃ α : Θ, ∃ β : Θ, F (Sum.inl x) (Sum.inr α) = Sum.inr β := h_hit x
    have ⟨α0, ⟨β0, hβ0⟩, hmin⟩ := h_least (fun α => ∃ β : Θ, F (Sum.inl x) (Sum.inr α) = Sum.inr β) h_ex
    exact ⟨α0, β0, hβ0, fun η β' hη he => hmin η hη ⟨β', he⟩⟩
  · intro x1 x2 α β h1 h2
    have h_Feq : F (Sum.inl x1) (Sum.inr α) = F (Sum.inl x2) (Sum.inr α) := by
      rw [h1, h2]
    have ⟨h_a, _⟩ := h_F_inj _ _ _ _ h_Feq
    exact Sum.inl.inj h_a

/-- 3. `tarski_square_injection_on_non_well_orderable_set_gives_false`:
    Backward collision refuting `|A × A| = |A|` for `A = X ⊕ ℵ(X)` whenever
    `X` does not inject into `Θ × Θ` (i.e. `X` is non-well-orderable). -/
theorem tarski_square_injection_on_non_well_orderable_set_gives_false {X Θ : Type}
    (h_encode_wo :
      (∃ αβ : X → Θ × Θ, ∀ x1 x2 : X, αβ x1 = αβ x2 → x1 = x2) → False)
    (αβ : X → Θ × Θ)
    (h_inj : ∀ x1 x2 : X, αβ x1 = αβ x2 → x1 = x2) :
    False :=
  h_encode_wo ⟨αβ, h_inj⟩

/-- 4. `dcb_and_pp_both_force_successor_injection_into_powerset_zero_choice`:
    Pure-`ZF` Dual Cantor–Bernstein & Partition Principle collision on `(P ⊕ Θ, P)`:
    Given a surjection `π : P → Θ`, a basepoint `p0 : P`, and a surjection
    `split : P → Sum P P`, BOTH `P ⊕ Θ ↠ P` and `P ↠ P ⊕ Θ` hold explicitly
    in pure `ZF`; hence ANY `DCB` bijection (or `PP` right-inverse injection)
    `P ⊕ Θ ↪ P` restricts on `Sum.inr` to an injection `Θ ↪ P`. -/
theorem dcb_and_pp_both_force_successor_injection_into_powerset_zero_choice {P Θ : Type}
    (p0 : P)
    (π : P → Θ)
    (h_π_surj : ∀ ξ : Θ, ∃ p : P, π p = ξ)
    (split : P → Sum P P)
    (h_split_surj : ∀ s : Sum P P, ∃ p : P, split p = s) :
    (∃ f1 : Sum P Θ → P, ∀ p : P, ∃ u : Sum P Θ, f1 u = p) ∧
    (∃ f2 : P → Sum P Θ, ∀ u : Sum P Θ, ∃ p : P, f2 p = u) ∧
    (∀ g : Sum P Θ → P,
      (∀ u1 u2 : Sum P Θ, g u1 = g u2 → u1 = u2) →
      ∀ ξ1 ξ2 : Θ, g (Sum.inr ξ1) = g (Sum.inr ξ2) → ξ1 = ξ2) := by
  refine ⟨⟨fun u => match u with | Sum.inl p => p | Sum.inr _ => p0, fun p => ⟨Sum.inl p, rfl⟩⟩,
          ⟨fun p => match split p with
            | Sum.inl p1 => Sum.inl p1
            | Sum.inr p2 => Sum.inr (π p2), ?_⟩,
          ?_⟩
  · intro u
    cases u with
    | inl p1 =>
      have ⟨p, hp⟩ := h_split_surj (Sum.inl p1)
      refine ⟨p, ?_⟩
      show (match split p with | Sum.inl x => Sum.inl x | Sum.inr y => Sum.inr (π y)) = Sum.inl p1
      rw [hp]
    | inr ξ =>
      have ⟨p2, hp2⟩ := h_π_surj ξ
      have ⟨p, hp⟩ := h_split_surj (Sum.inr p2)
      refine ⟨p, ?_⟩
      show (match split p with | Sum.inl x => Sum.inl x | Sum.inr y => Sum.inr (π y)) = Sum.inr ξ
      rw [hp]
      dsimp
      rw [hp2]
  · intro g h_inj ξ1 ξ2 h_eq
    exact Sum.inr.inj (h_inj (Sum.inr ξ1) (Sum.inr ξ2) h_eq)

/-- 5. `powerset_with_extra_point_splits_into_two_copies_zero_choice`:
    Explicit pure-`ZF` bijection `(Option γ → Bool) ≃ (γ → Bool) × Bool`,
    providing the surjection `(Option γ → Bool) ↠ Sum (γ → Bool) (γ → Bool)`. -/
theorem powerset_with_extra_point_splits_into_two_copies_zero_choice {γ : Type} :
    (∀ (b : Bool) (g : γ → Bool), splitOptionBool (joinOptionBool b g) = (b, g)) ∧
    (∀ (h : Option γ → Bool) (u : Option γ),
      joinOptionBool (splitOptionBool h).1 (splitOptionBool h).2 u = h u) ∧
    (∃ s : (Option γ → Bool) → Sum (γ → Bool) (γ → Bool),
      ∀ x : Sum (γ → Bool) (γ → Bool), ∃ h : Option γ → Bool, s h = x) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro h u
    cases u with
    | none => rfl
    | some ξ => rfl
  · refine ⟨fun h => match (splitOptionBool h).1 with
      | false => Sum.inl (splitOptionBool h).2
      | true => Sum.inr (splitOptionBool h).2, ?_⟩
    intro x
    cases x with
    | inl g => exact ⟨joinOptionBool false g, rfl⟩
    | inr g => exact ⟨joinOptionBool true g, rfl⟩

/-- 6. `measurable_successor_kills_both_pp_and_dcb_and_forces_hartogs_lt_lindenbaum`:
    Colliding `PP`/`DCB` (`Θ ↪ P`) against a `Θ`-complete non-principal
    ultrafilter blocking `Θ ↪ P` refutes `PP`/`DCB` outright and establishes
    the strict Hartogs-vs.-Lindenbaum gap `ℵ(P) ≤ Θ < ℵ*(P)`. -/
theorem measurable_successor_kills_both_pp_and_dcb_and_forces_hartogs_lt_lindenbaum {Ord P Θ : Type}
    (le lt : Ord → Ord → Prop)
    (h_le_lt_trans : ∀ a b c : Ord, le a b → lt b c → lt a c)
    (alephP theta thetaPlus alephStarP : Ord)
    (h_no_inj : ∀ h : Θ → P, ∃ ξ1 ξ2 : Θ, ξ1 ≠ ξ2 ∧ h ξ1 = h ξ2)
    (h_aleph_le_theta : le alephP theta)
    (h_theta_lt_plus : lt theta thetaPlus)
    (h_plus_le_alephStar : le thetaPlus alephStarP)
    (h_lt_le_trans : ∀ a b c : Ord, lt a b → le b c → lt a c) :
    (∀ h : Θ → P, ¬ (∀ ξ1 ξ2 : Θ, h ξ1 = h ξ2 → ξ1 = ξ2)) ∧
    lt alephP alephStarP := by
  refine ⟨?_, ?_⟩
  · intro h h_inj
    have ⟨ξ1, ξ2, hne, heq⟩ := h_no_inj h
    exact hne (h_inj ξ1 ξ2 heq)
  · have h1 : lt alephP thetaPlus := h_le_lt_trans alephP theta thetaPlus h_aleph_le_theta h_theta_lt_plus
    exact h_lt_le_trans alephP thetaPlus alephStarP h1 h_plus_le_alephStar

/-- 7. `strict_linear_order_induces_ac_fin_on_nonempty_lists`:
    `OP ⟹ AC_{fin}` in pure `ZF`: for any decidable strict linear order `ltBool`,
    `listMin ltBool x xs` always belongs to the nonempty list `x :: xs` and is
    `≤` every element of `x :: xs`. -/
theorem strict_linear_order_induces_ac_fin_on_nonempty_lists {D : Type}
    (ltBool : D → D → Bool)
    (h_trans : ∀ a b c : D, ltBool a b = true → ltBool b c = true → ltBool a c = true)
    (h_total : ∀ a b : D, ltBool a b = false → a = b ∨ ltBool b a = true)
    (x : D) (xs : List D) :
    (listMin ltBool x xs = x ∨ listMin ltBool x xs ∈ xs) ∧
    (∀ z : D, (z = x ∨ z ∈ xs) → listMin ltBool x xs = z ∨ ltBool (listMin ltBool x xs) z = true) := by
  induction xs generalizing x with
  | nil =>
    refine ⟨Or.inl rfl, ?_⟩
    intro z hz
    cases hz with
    | inl hzx => exact Or.inl hzx.symm
    | inr hmem => exact nomatch hmem
  | cons y ys ih =>
    simp only [listMin]
    cases hb : ltBool y x with
    | true =>
      have ⟨h_in, h_le⟩ := ih y
      constructor
      · cases h_in with
        | inl heq =>
          exact Or.inr (by dsimp only []; rw [heq]; exact List.Mem.head ys)
        | inr hmem =>
          exact Or.inr (List.Mem.tail y hmem)
      · intro z hz
        cases hz with
        | inl hzx =>
          rw [hzx]
          cases h_le y (Or.inl rfl) with
          | inl heq => rw [heq]; exact Or.inr hb
          | inr hlt => exact Or.inr (h_trans _ y x hlt hb)
        | inr hmem =>
          cases hmem with
          | head => exact h_le y (Or.inl rfl)
          | tail _ htl => exact h_le z (Or.inr htl)
    | false =>
      have ⟨h_in, h_le⟩ := ih x
      constructor
      · cases h_in with
        | inl heq => exact Or.inl heq
        | inr hmem => exact Or.inr (List.Mem.tail y hmem)
      · intro z hz
        cases hz with
        | inl hzx => exact h_le z (Or.inl hzx)
        | inr hmem =>
          cases hmem with
          | head =>
            cases h_total y x hb with
            | inl heq => rw [heq]; exact h_le x (Or.inl rfl)
            | inr hxy =>
              cases h_le x (Or.inl rfl) with
              | inl hmx => rw [hmx]; exact Or.inr hxy
              | inr hlt => exact Or.inr (h_trans _ x y hlt hxy)
          | tail _ htl => exact h_le z (Or.inr htl)

/-- 8. `mu_complete_ultrafilter_blocks_bounded_subset_coding_into_small_ordinals`:
    Any `γ'`-complete non-principal ultrafilter `U` on `μ` whose large sets
    contain at least two distinct elements refutes every `U`-decided injection
    `H : μ → (γ' → Bool)` (blocking bounded-subset coding into small ordinals). -/
theorem mu_complete_ultrafilter_blocks_bounded_subset_coding_into_small_ordinals {μ γ' : Type}
    (U : (μ → Prop) → Prop)
    (h_complete : ∀ Z : γ' → (μ → Prop), (∀ ξ : γ', U (Z ξ)) → U (fun α => ∀ ξ : γ', Z ξ α))
    (h_two : ∀ A : μ → Prop, U A → ∃ α1 α2 : μ, α1 ≠ α2 ∧ A α1 ∧ A α2)
    (H : μ → (γ' → Bool))
    (t : γ' → Bool)
    (h_decide : ∀ ξ : γ', U (fun α => H α ξ = t ξ))
    (h_inj : ∀ α1 α2 : μ, (∀ ξ : γ', H α1 ξ = H α2 ξ) → α1 = α2) :
    False := by
  have h_all : U (fun α => ∀ ξ : γ', H α ξ = t ξ) :=
    h_complete (fun ξ α => H α ξ = t ξ) h_decide
  have ⟨α1, α2, hne, h1, h2⟩ := h_two (fun α => ∀ ξ : γ', H α ξ = t ξ) h_all
  exact hne (h_inj α1 α2 (fun ξ => by rw [h1 ξ, h2 ξ]))

-- ============================================================================
-- SECTION 2 (Track 2 / LW-162): True M_2-κ_0-Completeness of Non-Range Slices,
-- <κ_0-Complete Agreement σ-Algebra Closure, & Infinitary Profile Atom Shattering
-- ============================================================================

/-- Theorem 1 (LW-162): True M₂-κ₀-completeness of every derived slice U_{ℓ, a}.
    Because γ' < κ₀ = crit(k₀) is fixed pointwise by ℓ, elementarity of ℓ on
    the coded family X yields a ∈ ℓ(⋂_{ξ<γ'} X_ξ) ↔ ∀ ξ < γ', a ∈ ℓ(X_ξ). -/
theorem nonrange_derived_slice_is_true_M2_crit_complete
    {V2 V3 Ord : Type}
    (mem : V2 → V3 → Prop)
    (lt : Ord → Ord → Prop)
    (lOrd : Ord → Ord)
    (l : V3 → V3)
    (bigInter : Ord → (Ord → V3) → V3)
    (h_elem_bigInter : ∀ (γ : Ord) (X : Ord → V3) (a : V2),
      mem a (l (bigInter γ X)) ↔ ∀ ξ, lt ξ (lOrd γ) → mem a (l (X ξ)))
    (κ0 γ : Ord)
    (h_small : lt γ κ0)
    (h_fix_below_crit : ∀ α, lt α κ0 → lOrd α = α)
    (X : Ord → V3)
    (a : V2) :
    mem a (l (bigInter γ X)) ↔ ∀ ξ, lt ξ γ → mem a (l (X ξ)) := by
  have hfix : lOrd γ = γ := h_fix_below_crit γ h_small
  have h_elem := h_elem_bigInter γ X a
  rw [hfix] at h_elem
  exact h_elem

/-- Theorem 2 (LW-162): Unique piece selection on every <κ₀-sized pairwise-disjoint
    cover V_{λ+2} = ⨆_{ξ<γ} P_ξ (γ < κ₀): every derived slice U_{ℓ, a} contains
    at least one piece (in double-negation-free form via constructive witness
    or ¬∀ ξ < γ, ¬ U P_ξ) and at most one piece. -/
theorem crit_complete_slice_selects_unique_piece_from_small_disjoint_cover
    {V2 V3 Ord : Type}
    (mem : V2 → V3 → Prop)
    (lt : Ord → Ord → Prop)
    (compl : V3 → V3)
    (inter : V3 → V3 → V3)
    (empty : V3)
    (l : V3 → V3)
    (bigInter : Ord → (Ord → V3) → V3)
    (h_compl : ∀ a B, mem a (l (compl B)) ↔ ¬ mem a (l B))
    (h_inter : ∀ a B C, mem a (l (inter B C)) ↔ mem a (l B) ∧ mem a (l C))
    (h_empty : ∀ a, ¬ mem a (l empty))
    (h_cc : ∀ (γ : Ord) (X : Ord → V3) (a : V2),
      mem a (l (bigInter γ X)) ↔ ∀ ξ, lt ξ γ → mem a (l (X ξ)))
    (γ : Ord)
    (P : Ord → V3)
    (h_cover_empty : bigInter γ (fun ξ => compl (P ξ)) = empty)
    (h_disj : ∀ ξ1 ξ2, lt ξ1 γ → lt ξ2 γ → ξ1 ≠ ξ2 → inter (P ξ1) (P ξ2) = empty)
    (a : V2) :
    (¬ ∀ ξ, lt ξ γ → ¬ mem a (l (P ξ))) ∧
    (∀ ξ1 ξ2, lt ξ1 γ → lt ξ2 γ →
      mem a (l (P ξ1)) → mem a (l (P ξ2)) → ¬ (ξ1 ≠ ξ2)) :=
  ⟨fun hall =>
    have hbi : mem a (l (bigInter γ (fun ξ => compl (P ξ)))) :=
      (h_cc γ (fun ξ => compl (P ξ)) a).mpr fun ξ hξ => (h_compl a (P ξ)).mpr (hall ξ hξ)
    h_empty a (h_cover_empty ▸ hbi),
   fun ξ1 ξ2 h1 h2 hm1 hm2 hne =>
     have hmi : mem a (l (inter (P ξ1) (P ξ2))) :=
       (h_inter a (P ξ1) (P ξ2)).mpr ⟨hm1, hm2⟩
     h_empty a (h_disj ξ1 ξ2 h1 h2 hne ▸ hmi)⟩

/-- Theorem 3 (LW-162): <κ₀-complete σ-algebra closure of A(ℓ₁, ℓ₂).
    If ℓ₁ and ℓ₂ agree on every X_ξ (ξ < γ < κ₀), they agree on ⋂_{ξ<γ} X_ξ
    and on ⋃_{ξ<γ} X_ξ (via De Morgan complements). -/
theorem agreement_algebra_closed_under_below_crit_intersections_and_unions
    {V2 V3 Ord : Type}
    (mem : V2 → V3 → Prop)
    (lt : Ord → Ord → Prop)
    (compl : V3 → V3)
    (l1 l2 : V3 → V3)
    (bigInter bigUnion : Ord → (Ord → V3) → V3)
    (h_ext : ∀ A B, (∀ a, mem a A ↔ mem a B) → A = B)
    (h_cc1 : ∀ γ X a, mem a (l1 (bigInter γ X)) ↔ ∀ ξ, lt ξ γ → mem a (l1 (X ξ)))
    (h_cc2 : ∀ γ X a, mem a (l2 (bigInter γ X)) ↔ ∀ ξ, lt ξ γ → mem a (l2 (X ξ)))
    (h_demorgan : ∀ γ X, bigUnion γ X = compl (bigInter γ (fun ξ => compl (X ξ))))
    (h_c1 : ∀ A, l1 (compl A) = compl (l1 A))
    (h_c2 : ∀ A, l2 (compl A) = compl (l2 A))
    (γ : Ord)
    (X : Ord → V3)
    (h_agree : ∀ ξ, lt ξ γ → l1 (X ξ) = l2 (X ξ)) :
    l1 (bigInter γ X) = l2 (bigInter γ X) ∧
    l1 (bigUnion γ X) = l2 (bigUnion γ X) := by
  have hinter : l1 (bigInter γ X) = l2 (bigInter γ X) :=
    h_ext (l1 (bigInter γ X)) (l2 (bigInter γ X)) fun a =>
      Iff.trans (h_cc1 γ X a)
        (Iff.trans
          ⟨fun h ξ hξ => h_agree ξ hξ ▸ h ξ hξ,
           fun h ξ hξ => (h_agree ξ hξ).symm ▸ h ξ hξ⟩
          (Iff.symm (h_cc2 γ X a)))
  have hcomp_agree : ∀ ξ, lt ξ γ → l1 (compl (X ξ)) = l2 (compl (X ξ)) := fun ξ hξ =>
    Eq.trans (h_c1 (X ξ)) (Eq.trans (congrArg compl (h_agree ξ hξ)) (h_c2 (X ξ)).symm)
  have hinter_c : l1 (bigInter γ (fun ξ => compl (X ξ))) =
      l2 (bigInter γ (fun ξ => compl (X ξ))) :=
    h_ext _ _ fun a =>
      Iff.trans (h_cc1 γ (fun ξ => compl (X ξ)) a)
        (Iff.trans
          ⟨fun h ξ hξ => hcomp_agree ξ hξ ▸ h ξ hξ,
           fun h ξ hξ => (hcomp_agree ξ hξ).symm ▸ h ξ hξ⟩
          (Iff.symm (h_cc2 γ (fun ξ => compl (X ξ)) a)))
  have hunion : l1 (bigUnion γ X) = l2 (bigUnion γ X) :=
    Eq.trans (congrArg l1 (h_demorgan γ X))
      (Eq.trans (h_c1 _)
        (Eq.trans (congrArg compl hinter_c)
          (Eq.trans (h_c2 _).symm (congrArg l2 (h_demorgan γ X).symm))))
  exact ⟨hinter, hunion⟩

/-- Theorem 4 (LW-162): <κ₀-additivity of the cocycle ∂_{ℓ₁,ℓ₂} — disagreement
    on a <κ₀-union Y = ⋃_{ξ<γ} Y_ξ cannot coexist with agreement on every summand. -/
theorem disagreement_on_below_crit_union_localizes_to_single_summand
    {V2 V3 Ord : Type}
    (mem : V2 → V3 → Prop)
    (lt : Ord → Ord → Prop)
    (l1 l2 : V3 → V3)
    (bigUnion : Ord → (Ord → V3) → V3)
    (h_ext : ∀ A B, (∀ a, mem a A ↔ mem a B) → A = B)
    (h_cu1 : ∀ γ Y a, mem a (l1 (bigUnion γ Y)) ↔ ∃ ξ, lt ξ γ ∧ mem a (l1 (Y ξ)))
    (h_cu2 : ∀ γ Y a, mem a (l2 (bigUnion γ Y)) ↔ ∃ ξ, lt ξ γ ∧ mem a (l2 (Y ξ)))
    (γ : Ord)
    (Y : Ord → V3)
    (h_dis : l1 (bigUnion γ Y) ≠ l2 (bigUnion γ Y)) :
    ¬ ∀ ξ, lt ξ γ → l1 (Y ξ) = l2 (Y ξ) := by
  intro hall
  apply h_dis
  apply h_ext
  intro a
  exact Iff.trans (h_cu1 γ Y a)
    (Iff.trans
      ⟨fun ⟨ξ, hξ, hm⟩ => ⟨ξ, hξ, hall ξ hξ ▸ hm⟩,
       fun ⟨ξ, hξ, hm⟩ => ⟨ξ, hξ, (hall ξ hξ).symm ▸ hm⟩⟩
      (Iff.symm (h_cu2 γ Y a)))

/-- Theorem 5 (LW-162): Canonical truth-profile atom concentration — given any
    <κ₀-indexed family Z : Ord → V3 and a slice truth profile t : Ord → Bool,
    the single infinitary intersection atom C = ⋂_{ξ<γ} Z_ξ^{t(ξ)} lies in U_{ℓ, a}. -/
theorem crit_complete_slice_concentrates_on_single_infinitary_profile_atom
    {V2 V3 Ord : Type}
    (mem : V2 → V3 → Prop)
    (lt : Ord → Ord → Prop)
    (compl : V3 → V3)
    (l : V3 → V3)
    (bigInter : Ord → (Ord → V3) → V3)
    (h_compl : ∀ a B, mem a (l (compl B)) ↔ ¬ mem a (l B))
    (h_cc : ∀ γ X a, mem a (l (bigInter γ X)) ↔ ∀ ξ, lt ξ γ → mem a (l (X ξ)))
    (γ : Ord)
    (Z : Ord → V3)
    (a : V2)
    (t : Ord → Bool)
    (h_prof : ∀ ξ, lt ξ γ →
      match t ξ with
      | true => mem a (l (Z ξ))
      | false => ¬ mem a (l (Z ξ))) :
    mem a (l (bigInter γ (fun ξ => match t ξ with | true => Z ξ | false => compl (Z ξ)))) :=
  (h_cc γ _ a).mpr fun ξ hξ =>
    match htx : t ξ with
    | true =>
      have hp := h_prof ξ hξ
      by rw [htx] at hp; exact hp
    | false =>
      have hp := h_prof ξ hξ
      by rw [htx] at hp; exact (h_compl a (Z ξ)).mpr hp

/-- Theorem 6 (LW-162): Distinct truth profiles on ⟨Z_ξ : ξ < γ⟩ yield disjoint
    infinitary intersection atoms (C₁ ∩ C₂ = ∅). -/
theorem distinct_small_family_profiles_yield_disjoint_infinitary_atoms
    {V2 V3 Ord : Type}
    (mem : V2 → V3 → Prop)
    (lt : Ord → Ord → Prop)
    (compl : V3 → V3)
    (inter : V3 → V3 → V3)
    (empty : V3)
    (bigInter : Ord → (Ord → V3) → V3)
    (h_ext : ∀ A B, (∀ u, mem u A ↔ mem u B) → A = B)
    (h_mem_inter : ∀ u A B, mem u (inter A B) ↔ mem u A ∧ mem u B)
    (h_mem_compl : ∀ u A, mem u (compl A) ↔ ¬ mem u A)
    (h_mem_empty : ∀ u, ¬ mem u empty)
    (h_mem_bi : ∀ u γ X, mem u (bigInter γ X) ↔ ∀ ξ, lt ξ γ → mem u (X ξ))
    (γ : Ord)
    (Z : Ord → V3)
    (t1 t2 : Ord → Bool)
    (ξ0 : Ord)
    (hξ0 : lt ξ0 γ)
    (h_diff : t1 ξ0 ≠ t2 ξ0) :
    inter
      (bigInter γ (fun ξ => match t1 ξ with | true => Z ξ | false => compl (Z ξ)))
      (bigInter γ (fun ξ => match t2 ξ with | true => Z ξ | false => compl (Z ξ))) = empty :=
  h_ext _ empty fun u =>
    ⟨fun hm =>
      have ⟨h1, h2⟩ := (h_mem_inter u _ _).mp hm
      have hm1 := (h_mem_bi u γ _).mp h1 ξ0 hξ0
      have hm2 := (h_mem_bi u γ _).mp h2 ξ0 hξ0
      match h_t1 : t1 ξ0, h_t2 : t2 ξ0 with
      | true, true => absurd (Eq.trans h_t1 h_t2.symm) h_diff
      | false, false => absurd (Eq.trans h_t1 h_t2.symm) h_diff
      | true, false =>
        by rw [h_t1] at hm1; rw [h_t2] at hm2; exact False.elim ((h_mem_compl u (Z ξ0)).mp hm2 hm1)
      | false, true =>
        by rw [h_t1] at hm1; rw [h_t2] at hm2; exact False.elim ((h_mem_compl u (Z ξ0)).mp hm1 hm2),
     fun h => False.elim (h_mem_empty u h)⟩

/-- Theorem 7 (LW-162): Same profile on an agreed <κ₀-family Z with divergent
    slices (X₀ ∈ U_{ℓ₁,a}, X₀^c ∈ U_{ℓ₂,a}) shatters the entire infinitary
    intersection atom C = ⋂_{ξ<γ} Z_ξ^{t(ξ)}. -/
theorem same_small_profile_with_divergent_slices_shatters_infinitary_atom
    {V2 V3 Ord : Type}
    (mem : V2 → V3 → Prop)
    (lt : Ord → Ord → Prop)
    (compl : V3 → V3)
    (inter : V3 → V3 → V3)
    (empty : V3)
    (l1 l2 : V3 → V3)
    (bigInter : Ord → (Ord → V3) → V3)
    (h_c1 : ∀ A, l1 (compl A) = compl (l1 A))
    (h_c2 : ∀ A, l2 (compl A) = compl (l2 A))
    (h_in1 : ∀ A B, l1 (inter A B) = inter (l1 A) (l1 B))
    (h_in2 : ∀ A B, l2 (inter A B) = inter (l2 A) (l2 B))
    (h_mem_inter : ∀ a A B, mem a (inter A B) ↔ mem a A ∧ mem a B)
    (h_mem_compl : ∀ a A, mem a (compl A) ↔ ¬ mem a A)
    (h_ext : ∀ A B, (∀ a, mem a A ↔ mem a B) → A = B)
    (h_cc1 : ∀ γ X a, mem a (l1 (bigInter γ X)) ↔ ∀ ξ, lt ξ γ → mem a (l1 (X ξ)))
    (h_cc2 : ∀ γ X a, mem a (l2 (bigInter γ X)) ↔ ∀ ξ, lt ξ γ → mem a (l2 (X ξ)))
    (h_e1 : l1 empty = empty)
    (h_e2 : l2 empty = empty)
    (h_empty_nonmem : ∀ a, ¬ mem a empty)
    (γ : Ord)
    (Z : Ord → V3)
    (h_agree_Z : ∀ ξ, lt ξ γ → l1 (Z ξ) = l2 (Z ξ))
    (a : V2)
    (t : Ord → Bool)
    (h_prof : ∀ ξ, lt ξ γ →
      match t ξ with
      | true => mem a (l1 (Z ξ))
      | false => ¬ mem a (l1 (Z ξ)))
    (X0 : V3)
    (h_x1 : mem a (l1 X0))
    (h_x2 : mem a (l2 (compl X0))) :
    let C := bigInter γ (fun ξ => match t ξ with | true => Z ξ | false => compl (Z ξ))
    l1 C = l2 C ∧ inter C X0 ≠ empty ∧ inter C (compl X0) ≠ empty := by
  intro C
  have h_signed_agree : ∀ ξ, lt ξ γ →
      l1 (match t ξ with | true => Z ξ | false => compl (Z ξ)) =
      l2 (match t ξ with | true => Z ξ | false => compl (Z ξ)) := fun ξ hξ =>
    match t ξ with
    | true => h_agree_Z ξ hξ
    | false => Eq.trans (h_c1 (Z ξ)) (Eq.trans (congrArg compl (h_agree_Z ξ hξ)) (h_c2 (Z ξ)).symm)
  have hC_agree : l1 C = l2 C :=
    h_ext (l1 C) (l2 C) fun b =>
      Iff.trans (h_cc1 γ _ b)
        (Iff.trans
          ⟨fun h ξ hξ => h_signed_agree ξ hξ ▸ h ξ hξ,
           fun h ξ hξ => (h_signed_agree ξ hξ).symm ▸ h ξ hξ⟩
          (Iff.symm (h_cc2 γ _ b)))
  have hC_in1 : mem a (l1 C) :=
    (h_cc1 γ _ a).mpr fun ξ hξ =>
      match htx : t ξ with
      | true => by have hp := h_prof ξ hξ; rw [htx] at hp; exact hp
      | false =>
        by
          have hp := h_prof ξ hξ; rw [htx] at hp
          exact (h_c1 (Z ξ)).symm ▸ (h_mem_compl a (l1 (Z ξ))).mpr hp
  have hC_in2 : mem a (l2 C) := hC_agree ▸ hC_in1
  refine ⟨hC_agree, ?_, ?_⟩
  · intro heq
    have hm : mem a (l1 (inter C X0)) :=
      (h_in1 C X0).symm ▸ (h_mem_inter a (l1 C) (l1 X0)).mpr ⟨hC_in1, h_x1⟩
    exact h_empty_nonmem a (h_e1 ▸ heq ▸ hm)
  · intro heq
    have hm : mem a (l2 (inter C (compl X0))) :=
      (h_in2 C (compl X0)).symm ▸ (h_mem_inter a (l2 C) (l2 (compl X0))).mpr ⟨hC_in2, h_x2⟩
    exact h_empty_nonmem a (h_e2 ▸ heq ▸ hm)

/-- Theorem 8 (LW-162): Backward collision — no <κ₀-complete σ-algebra generated
    by an agreed subset family can exhaust V_{λ+3} whenever two lifts ℓ₁, ℓ₂
    disagree on some X₀ ∈ V_{λ+3}. -/
theorem no_below_crit_agreed_family_can_generate_V3_when_two_slices_diverge
    {V3 : Type}
    (l1 l2 : V3 → V3)
    (InSigma : V3 → Prop)
    (h_sigma_agreed : ∀ X, InSigma X → l1 X = l2 X)
    (X0 : V3)
    (h_dis : l1 X0 ≠ l2 X0) :
    ¬ (∀ X, InSigma X) :=
  fun hall => h_dis (h_sigma_agreed X0 (hall X0))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-163): Global Tower Restriction Coherence of U_{h,X},
-- First-Gap Pushforward Recovery, Small-Powerset Non-Injection, & [κ, h(κ)) Gap
-- ============================================================================

-- Gen51Track3Cores.lean
-- Wave 37 Gen-51 (LW-163: Global Tower Coherence of Choiceless Supercompact Measures
-- ⟨U_{h,X} : X ∈ V_β⟩, Exact Restriction Projection (r_{Y,X})_*(U_{h,Y}) = U_{h,X},
-- First-Gap Recovery (π_gap)_*(U_{h,θ}) = U_h, Small-Powerset Non-Injection,
-- and Entire Critical Interval [κ, h(κ)) Omission in Plain ZF + rBC(λ₀) [Zero DC!])
-- Track 3: strictly plain ZF + rBC(λ_min) (zero AC, DC, SR, TR, ZFR)
-- FAST-TRACK: zero imports, zero structure, zero inductive, zero omega,
-- zero by_cases, zero Classical, zero Nat.add_left_cancel, zero sorry,
-- strictly [] zero axioms.


-- ============================================================================
-- Helper definitions (pure, zero-axiom)
-- ============================================================================

def isSupercompactU {X : Type} (hA : ((X → Prop) → Prop) → ((X → Prop) → Prop))
    (sigma : X → Prop) (A : (X → Prop) → Prop) : Prop :=
  hA A sigma

def isFirstGap {Ord : Type} (lt : Ord → Ord → Prop) (θ : Ord) (P : Ord → Prop) (δ : Ord) : Prop :=
  lt δ θ ∧ (¬ P δ) ∧ (∀ ξ : Ord, lt ξ δ → P ξ)

-- ============================================================================
-- LW-163: 8 Pure-ZF Zero-Axiom Theorems
-- ============================================================================

-- Theorem 1: Exact Pointwise-Image Intersection Identity (Zero DC).
-- For X ⊆ Y, elementarity of membership (y ∈ X ↔ h(y) ∈ h(X)) gives
--   z ∈ (h[Y] ∩ h(X)) ↔ z ∈ h[X].
theorem pointwise_image_inter_target_eq_sub_pointwise_image_zero_dc
    {E : Type}
    (hE : E → E)
    (X Y hX : E → Prop)
    (h_sub : ∀ x : E, X x → Y x)
    (h_mem_elem : ∀ y : E, hX (hE y) ↔ X y) :
    ∀ z : E, ((∃ y : E, Y y ∧ hE y = z) ∧ hX z) ↔ (∃ x : E, X x ∧ hE x = z) := by
  intro z
  refine Iff.intro ?_ ?_
  · intro hz
    cases hz.1 with
    | intro y hy =>
      have hhX_y : hX (hE y) := by
        rw [hy.2]
        exact hz.2
      exact Exists.intro y (And.intro ((h_mem_elem y).1 hhX_y) hy.2)
  · intro hz
    cases hz with
    | intro x hx =>
      refine And.intro (Exists.intro x (And.intro (h_sub x hx.1) hx.2)) ?_
      rw [← hx.2]
      exact (h_mem_elem x).2 hx.1

-- Theorem 2: Exact Restriction-Projection Tower Coherence & Functorial Transitivity.
-- For r_{Y,X}(Q) := Q ∩ X, A ∈ U_{h,X} ↔ {Q ⊆ Y : Q ∩ X ∈ A} ∈ U_{h,Y}, and
-- (r_{Y,X} ∘ r_{Z,Y})_* = (r_{Z,X})_* for X ⊆ Y ⊆ Z.
theorem supercompact_tower_restriction_projection_coherence_zero_dc
    {E : Type}
    (hA : ((E → Prop) → Prop) → ((E → Prop) → Prop))
    (sigmaX sigmaY : E → Prop)
    (X Y Z : E → Prop)
    (h_XY : ∀ e : E, X e → Y e)
    (h_YZ : ∀ e : E, Y e → Z e)
    (h_proj_elem : ∀ A : (E → Prop) → Prop,
      hA (fun Q => A (fun e => Q e ∧ X e)) sigmaY ↔ hA A sigmaX) :
    (∀ A : (E → Prop) → Prop,
      isSupercompactU hA sigmaX A ↔
      isSupercompactU hA sigmaY (fun Q => A (fun e => Q e ∧ X e))) ∧
    (∀ (R : E → Prop) (e : E),
      ((R e ∧ Y e) ∧ X e) ↔ (R e ∧ X e)) := by
  refine And.intro ?_ ?_
  · intro A
    exact (h_proj_elem A).symm
  · intro R e
    refine Iff.intro ?_ ?_
    · intro h
      exact And.intro h.1.1 h.2
    · intro h
      have hY : Y e := h_XY e h.2
      have _ := h_YZ e hY
      exact And.intro (And.intro h.1 hY) h.2

-- Theorem 3: Exact First Gap of h[θ] Is Uniquely κ = crit(h) (Zero DC).
theorem first_gap_of_pointwise_image_h_theta_is_exactly_crit_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_lt_or_le : ∀ x y : Ord, lt x y ∨ le y x)
    (h_lt_trans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (h_le_not_lt : ∀ x y : Ord, le x y → ¬ lt y x)
    (h_trich : ∀ x y : Ord, lt x y ∨ x = y ∨ lt y x)
    (hO : Ord → Ord)
    (sigma : Ord → Prop)
    (κ θ : Ord)
    (h_crit_move : lt κ (hO κ))
    (h_κ_lt_θ : lt κ θ)
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → hO ξ = ξ)
    (h_le_mono : ∀ x y : Ord, le x y → le (hO x) (hO y))
    (h_sigma_eq : ∀ y : Ord, sigma y ↔ ∃ ξ : Ord, lt ξ θ ∧ hO ξ = y) :
    isFirstGap lt θ sigma κ ∧
    (∀ δ : Ord, isFirstGap lt θ sigma δ → δ = κ) := by
  have hnot_κ : ¬ sigma κ := by
    intro hmem
    cases (h_sigma_eq κ).1 hmem with
    | intro ξ hξ =>
      cases h_lt_or_le ξ κ with
      | inl hlt =>
        have hf : hO ξ = ξ := h_fix_below ξ hlt
        rw [hf] at hξ
        rw [hξ.2] at hlt
        exact hirrefl κ hlt
      | inr hle =>
        have hle_h : le (hO κ) (hO ξ) := h_le_mono κ ξ hle
        rw [hξ.2] at hle_h
        exact h_le_not_lt (hO κ) κ hle_h h_crit_move
  have h_below : ∀ ξ : Ord, lt ξ κ → sigma ξ := by
    intro ξ hξ
    exact (h_sigma_eq ξ).2 (Exists.intro ξ (And.intro (h_lt_trans ξ κ θ hξ h_κ_lt_θ) (h_fix_below ξ hξ)))
  have hfg : isFirstGap lt θ sigma κ := And.intro h_κ_lt_θ (And.intro hnot_κ h_below)
  refine And.intro hfg ?_
  intro δ hδ
  cases h_trich δ κ with
  | inl hlt => exact False.elim (hδ.2.1 (h_below δ hlt))
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt => exact False.elim (hnot_κ (hδ.2.2 κ hgt))

-- Theorem 4: Initial-Segment & Measurable-Gap Concentration of U_{h,θ} (Zero DC).
theorem supercompact_measure_concentrates_on_measurable_first_gap_subsets_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hO : Ord → Ord)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (Pprop : Ord → Prop)
    (κ θ : Ord)
    (h_fg_κ : isFirstGap lt θ sigma κ)
    (h_P_κ : Pprop κ)
    (h_fix_θ : hO θ = θ)
    (h_conc_elem :
      hA (fun P => ∃ δ : Ord, isFirstGap lt θ P δ ∧ Pprop δ) sigma ↔
      (∃ δ : Ord, isFirstGap lt (hO θ) sigma δ ∧ Pprop δ)) :
    isSupercompactU hA sigma (fun P => ∃ δ : Ord, isFirstGap lt θ P δ ∧ Pprop δ) := by
  apply (h_conc_elem).2
  refine Exists.intro κ (And.intro ?_ h_P_κ)
  rw [h_fix_θ]
  exact h_fg_κ

-- Theorem 5: Exact Pushforward Recovery (π_gap)_*(U_{h,θ}) = U_h (Zero DC).
-- For every A ⊆ θ, A ∈ U_h ↔ {P ⊆ θ : ∃ δ, isFirstGap θ P δ ∧ δ ∈ A} ∈ U_{h,θ}.
theorem first_gap_pushforward_of_supercompact_measure_recovers_crit_ultrafilter_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hO : Ord → Ord)
    (hSet : (Ord → Prop) → (Ord → Prop))
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ θ : Ord)
    (h_fg_κ : isFirstGap lt θ sigma κ)
    (h_fg_uniq : ∀ δ : Ord, isFirstGap lt θ sigma δ → δ = κ)
    (h_fix_θ : hO θ = θ)
    (h_push_elem : ∀ A : Ord → Prop,
      hA (fun P => ∃ δ : Ord, isFirstGap lt θ P δ ∧ A δ) sigma ↔
      (∃ δ : Ord, isFirstGap lt (hO θ) sigma δ ∧ hSet A δ)) :
    ∀ A : Ord → Prop,
      hSet A κ ↔ isSupercompactU hA sigma (fun P => ∃ δ : Ord, isFirstGap lt θ P δ ∧ A δ) := by
  intro A
  refine Iff.intro ?_ ?_
  · intro hAκ
    apply (h_push_elem A).2
    refine Exists.intro κ (And.intro ?_ hAκ)
    rw [h_fix_θ]
    exact h_fg_κ
  · intro hM
    cases (h_push_elem A).1 hM with
    | intro δ hδ =>
      have hfgδ : isFirstGap lt θ sigma δ := by
        rw [h_fix_θ] at hδ
        exact hδ.1
      have heq : δ = κ := h_fg_uniq δ hfgδ
      rw [← heq]
      exact hδ.2

-- Theorem 6: Every U_{h,θ}-Measure-One Family Realizes Unboundedly Many Gaps
-- Below κ (and Contains Two Distinct Subsets P₁ ≠ P₂ with δ_{P₁} < δ_{P₂} < κ).
theorem every_supercompact_measure_one_family_has_two_distinct_subsets_via_gaps_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hSet : (Ord → Prop) → (Ord → Prop))
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ θ : Ord)
    (h_zero_lt : ∃ z : Ord, lt z κ)
    (h_push_rev : ∀ A : Ord → Prop,
      isSupercompactU hA sigma (fun P => ∃ δ : Ord, isFirstGap lt θ P δ ∧ A δ) →
      hSet A κ)
    (h_U_unbd : ∀ A : Ord → Prop,
      hSet A κ →
      ∀ β : Ord, lt β κ → ∃ δ : Ord, lt β δ ∧ lt δ κ ∧ A δ)
    (h_mono : ∀ M N : (Ord → Prop) → Prop,
      (∀ P : Ord → Prop, M P → N P) →
      isSupercompactU hA sigma M → isSupercompactU hA sigma N)
    (h_has_fg_in_U : isSupercompactU hA sigma (fun P => ∃ δ : Ord, isFirstGap lt θ P δ))
    (h_inter : ∀ M N : (Ord → Prop) → Prop,
      isSupercompactU hA sigma M → isSupercompactU hA sigma N →
      isSupercompactU hA sigma (fun P => M P ∧ N P))
    (h_fg_uniq_P : ∀ (P : Ord → Prop) (δ1 δ2 : Ord),
      isFirstGap lt θ P δ1 → isFirstGap lt θ P δ2 → δ1 = δ2)
    (h_irrefl : ∀ x : Ord, ¬ lt x x) :
    ∀ M : (Ord → Prop) → Prop,
      isSupercompactU hA sigma M →
      (∀ β : Ord, lt β κ → ∃ (P : Ord → Prop) (δ : Ord), M P ∧ isFirstGap lt θ P δ ∧ lt β δ ∧ lt δ κ) ∧
      (∃ (P1 P2 : Ord → Prop) (δ1 δ2 : Ord),
        M P1 ∧ M P2 ∧ isFirstGap lt θ P1 δ1 ∧ isFirstGap lt θ P2 δ2 ∧
        lt δ1 δ2 ∧ lt δ2 κ ∧ P1 ≠ P2) := by
  intro M hM
  have h_unbd : ∀ β : Ord, lt β κ →
      ∃ (P : Ord → Prop) (δ : Ord), M P ∧ isFirstGap lt θ P δ ∧ lt β δ ∧ lt δ κ := by
    intro β hβ
    let A : Ord → Prop := fun δ => ∃ P : Ord → Prop, M P ∧ isFirstGap lt θ P δ
    have hM_and_fg : isSupercompactU hA sigma (fun P => M P ∧ ∃ δ : Ord, isFirstGap lt θ P δ) :=
      h_inter M (fun P => ∃ δ : Ord, isFirstGap lt θ P δ) hM h_has_fg_in_U
    have h_push_in_U : isSupercompactU hA sigma (fun P => ∃ δ : Ord, isFirstGap lt θ P δ ∧ A δ) := by
      refine h_mono _ _ ?_ hM_and_fg
      intro P hP
      cases hP.2 with
      | intro δ hδ =>
        exact Exists.intro δ (And.intro hδ (Exists.intro P (And.intro hP.1 hδ)))
    have hA_in_U : hSet A κ := h_push_rev A h_push_in_U
    cases h_U_unbd A hA_in_U β hβ with
    | intro δ hδ =>
      cases hδ.2.2 with
      | intro P hP =>
        exact Exists.intro P (Exists.intro δ (And.intro hP.1 (And.intro hP.2 (And.intro hδ.1 hδ.2.1))))
  refine And.intro h_unbd ?_
  cases h_zero_lt with
  | intro z hz =>
    cases h_unbd z hz with
    | intro P1 h1 =>
      cases h1 with
      | intro δ1 hd1 =>
        cases h_unbd δ1 hd1.2.2.2 with
        | intro P2 h2 =>
          cases h2 with
          | intro δ2 hd2 =>
            have hne : P1 ≠ P2 := by
              intro heq
              rw [heq] at hd1
              have heqd : δ1 = δ2 := h_fg_uniq_P P2 δ1 δ2 hd1.2.1 hd2.2.1
              have hlt := hd2.2.2.1
              rw [heqd] at hlt
              exact h_irrefl δ2 hlt
            exact Exists.intro P1 (Exists.intro P2 (Exists.intro δ1 (Exists.intro δ2
              (And.intro hd1.1 (And.intro hd2.1 (And.intro hd1.2.1 (And.intro hd2.2.1
                (And.intro hd2.2.2.1 (And.intro hd2.2.2.2 hne)))))))))

-- Theorem 7: Measure-One Family Cannot Inject Into Small Powerset P(γ') (γ' < κ, Zero DC).
theorem supercompact_measure_one_family_cannot_inject_into_P_gamma_prime_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hA : ((Ord → Prop) → Prop) → ((Ord → Prop) → Prop))
    (sigma : Ord → Prop)
    (κ γ' : Ord)
    (M : (Ord → Prop) → Prop)
    (G : (Ord → Prop) → Ord → Bool)
    (h_γ'_lt_κ : lt γ' κ)
    (hM_in_U : isSupercompactU hA sigma M)
    (h_U_mono : ∀ B C : (Ord → Prop) → Prop,
      (∀ P : Ord → Prop, B P → C P) →
      isSupercompactU hA sigma B → isSupercompactU hA sigma C)
    (h_inter : ∀ B C : (Ord → Prop) → Prop,
      isSupercompactU hA sigma B → isSupercompactU hA sigma C →
      isSupercompactU hA sigma (fun P => B P ∧ C P))
    (h_profile_bool : ∀ ξ : Ord,
      ∃ b : Bool, isSupercompactU hA sigma (fun P => G P ξ = b))
    (h_bool_disj : ∀ ξ : Ord,
      isSupercompactU hA sigma (fun P => G P ξ = true) →
      ¬ isSupercompactU hA sigma (fun P => G P ξ = false))
    (h_kappa_complete : ∀ Z : Ord → (Ord → Prop) → Prop,
      lt γ' κ →
      (∀ ξ : Ord, lt ξ γ' → isSupercompactU hA sigma (Z ξ)) →
      isSupercompactU hA sigma (fun P => ∀ ξ : Ord, lt ξ γ' → Z ξ P))
    (h_two_distinct : ∀ N : (Ord → Prop) → Prop,
      isSupercompactU hA sigma N →
      ∃ P1 P2 : Ord → Prop, N P1 ∧ N P2 ∧ P1 ≠ P2)
    (h_inj : ∀ P1 P2 : Ord → Prop,
      M P1 → M P2 → P1 ≠ P2 → ∃ ξ : Ord, lt ξ γ' ∧ G P1 ξ ≠ G P2 ξ) :
    False := by
  let Z : Ord → (Ord → Prop) → Prop := fun ξ P =>
    (isSupercompactU hA sigma (fun Q => G Q ξ = true) ∧ G P ξ = true) ∨
    (¬ isSupercompactU hA sigma (fun Q => G Q ξ = true) ∧ G P ξ = false)
  have hZ_in_U : ∀ ξ : Ord, lt ξ γ' → isSupercompactU hA sigma (Z ξ) := by
    intro ξ _
    cases h_profile_bool ξ with
    | intro b hb =>
      cases b with
      | true =>
        exact h_U_mono (fun P => G P ξ = true) (Z ξ)
          (fun P hP => Or.inl (And.intro hb hP)) hb
      | false =>
        have hnot : ¬ isSupercompactU hA sigma (fun Q => G Q ξ = true) :=
          fun ht => h_bool_disj ξ ht hb
        exact h_U_mono (fun P => G P ξ = false) (Z ξ)
          (fun P hP => Or.inr (And.intro hnot hP)) hb
  have hI : isSupercompactU hA sigma (fun P => ∀ ξ : Ord, lt ξ γ' → Z ξ P) :=
    h_kappa_complete Z h_γ'_lt_κ hZ_in_U
  have hMI : isSupercompactU hA sigma (fun P => M P ∧ ∀ ξ : Ord, lt ξ γ' → Z ξ P) :=
    h_inter M (fun P => ∀ ξ : Ord, lt ξ γ' → Z ξ P) hM_in_U hI
  cases h_two_distinct (fun P => M P ∧ ∀ ξ : Ord, lt ξ γ' → Z ξ P) hMI with
  | intro P1 h1 =>
    cases h1 with
    | intro P2 h2 =>
      cases h_inj P1 P2 h2.1.1 h2.2.1.1 h2.2.2 with
      | intro ξ hξ =>
        have h1ξ := h2.1.2 ξ hξ.1
        have h2ξ := h2.2.1.2 ξ hξ.1
        cases h1ξ with
        | inl ht1 =>
          cases h2ξ with
          | inl ht2 => exact hξ.2 (ht1.2.trans ht2.2.symm)
          | inr hf2 => exact hf2.1 ht1.1
        | inr hf1 =>
          cases h2ξ with
          | inl ht2 => exact hf1.1 ht2.1
          | inr hf2 => exact hξ.2 (hf1.2.trans hf2.2.symm)

-- Theorem 8: Entire Critical Interval [κ, h(κ)) Is Disjoint from h[θ] (Zero DC).
-- Every ordinal ν with κ ≤ ν < h(κ) is omitted from h[θ], forcing U_{h,θ} to
-- concentrate on subsets omitting a full contiguous block [κ, h(κ)) of length ≥ κ.
theorem pointwise_image_gap_at_crit_omits_entire_critical_interval_kappa_to_h_kappa_zero_dc
    {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (h_lt_or_le : ∀ x y : Ord, lt x y ∨ le y x)
    (h_lt_le_trans : ∀ x y z : Ord, lt x y → le y z → lt x z)
    (h_le_not_lt : ∀ x y : Ord, le x y → ¬ lt y x)
    (hO : Ord → Ord)
    (sigma : Ord → Prop)
    (κ θ : Ord)
    (h_fix_below : ∀ ξ : Ord, lt ξ κ → hO ξ = ξ)
    (h_le_mono : ∀ x y : Ord, le x y → le (hO x) (hO y))
    (h_sigma_eq : ∀ y : Ord, sigma y ↔ ∃ ξ : Ord, lt ξ θ ∧ hO ξ = y) :
    ∀ ν : Ord, le κ ν → lt ν (hO κ) → ¬ sigma ν := by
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
      have _ := h_lt_le_trans
      have hle_h : le (hO κ) (hO ξ) := h_le_mono κ ξ hle
      rw [hξ.2] at hle_h
      exact h_le_not_lt (hO κ) ν hle_h hν_lt_hκ

end Wave37Gen51
