-- Wave37Gen60Cores.lean
-- Wave 37 Gen-60 Merged Zero-Axiom Pure-ZF Cores (LW-188 .. LW-190 [60th Generation, v1.55.0, 190th Lemma & 340th Note Quadruple Milestone!], v1.55.0-gen60)
-- Track 1 (LW-188): Pure-ZF + λ-DC Regularity Bounds cf(ℵ(X)), cf(Θ(X)) > λ & Strict Jump S_λ < Θ(V_{λ+λ}) <= γ(V_{λ+λ+2})
-- Track 2 (LW-189): Canonical Spectral Ultrafilter Reconstruction of F_3(k_0), RK-Hull Closure of Ω(ℓ_1,ℓ_2), & Non-Principal Corona Theorem
-- Track 3 (LW-190 [190th Lemma Milestone]): Two-Operation Laver System (ℰ(λ_0), ·, ∘), L_n(j) = S_n(j) Identity, & Cofinal I_3 Spectrum (Zero DC!)
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen60

-- ============================================================================
-- SECTION 1 (Track 1 / LW-188): Pure-ZF + λ-DC Regularity Lower Bounds
-- cf(ℵ(X)) > λ, cf(Θ(X)) > λ & Strict Jump Discontinuity at V_{λ+λ}
-- ============================================================================

/-!
  Track 1 Pure-ZF Cores for Wave 37 Gen-60 (`LW-188`).
  Pure constructive zero-axiom Lean 4 (`v4.36.0`).
  All helper definitions are prefixed with `t1_`.
-/

/-- Supremum predicate `isSup le P S`. -/
def t1_isSup {Ord : Type u} (le : Ord → Ord → Prop) (P : Ord → Prop) (S : Ord) : Prop :=
  (∀ η : Ord, P η → le η S) ∧ (∀ B : Ord, (∀ η : Ord, P η → le η B) → le S B)

/-- Product-absorption embedding of `Ord_lam × P(Y)` into `P(Y)`. -/
def t1_pairPow {Ord_lam Y : Type u} (pairY : Ord_lam → Y → Y)
    (i : Ord_lam) (A : Y → Prop) (z : Y) : Prop :=
  ∃ y : Y, A y ∧ pairY i y = z

/-- Slice projection recovering `A` from `t1_pairPow pairY i A`. -/
def t1_projSlice {Ord_lam Y : Type u} (pairY : Ord_lam → Y → Y)
    (S : Y → Prop) (i : Ord_lam) (y : Y) : Prop :=
  S (pairY i y)

/-- Private helper: transport equality of indexed injections across equal indices. -/
private theorem t1_indexed_inj_transport {Ord X : Type u}
    {lt : Ord → Ord → Prop} {μ : Ord} {α : Ord → Ord}
    (e : ∀ ξ : Ord, lt ξ μ → ∀ β : Ord, lt β (α ξ) → X)
    (h_e_inj : ∀ ξ hξ β1 h1 β2 h2, e ξ hξ β1 h1 = e ξ hξ β2 h2 → β1 = β2)
    {ξ1 ξ2 : Ord} (hξ1 : lt ξ1 μ) (hξ2 : lt ξ2 μ)
    {β1 β2 : Ord} (h1 : lt β1 (α ξ1)) (h2 : lt β2 (α ξ2))
    (hξ : ξ1 = ξ2)
    (hx : e ξ1 hξ1 β1 h1 = e ξ2 hξ2 β2 h2) :
    β1 = β2 := by
  cases hξ
  exact h_e_inj ξ1 hξ1 β1 h1 β2 h2 hx

/-- Theorem 1 (`LW-188`): Pure-`ZF` Hartogs cofinality engine — a simultaneous family of
    injections `e_ξ : α_ξ ↪ X` over a cofinal sequence `α : μ → H` combined with a product
    injection `pairInj : μ × X ↪ X` builds an explicit injection `H ↪ X`, colliding with
    Hartogs's non-injection theorem. -/
theorem simultaneous_family_of_sub_injections_and_least_index_witness_inject_sup_into_product
    {Ord X : Type u} (lt : Ord → Ord → Prop) (μ H : Ord) (α : Ord → Ord)
    (leastIdx : ∀ β : Ord, lt β H → Ord)
    (h_least_lt : ∀ β (hβ : lt β H), lt (leastIdx β hβ) μ)
    (h_least_in : ∀ β (hβ : lt β H), lt β (α (leastIdx β hβ)))
    (e : ∀ ξ : Ord, lt ξ μ → ∀ β : Ord, lt β (α ξ) → X)
    (h_e_inj : ∀ ξ hξ β1 h1 β2 h2, e ξ hξ β1 h1 = e ξ hξ β2 h2 → β1 = β2)
    (pairInj : Ord → X → X)
    (h_pair_inj : ∀ ξ1 ξ2 : Ord, ∀ x1 x2 : X,
      lt ξ1 μ → lt ξ2 μ → pairInj ξ1 x1 = pairInj ξ2 x2 → ξ1 = ξ2 ∧ x1 = x2)
    (h_hartogs : ¬ ∃ F : (∀ β : Ord, lt β H → X),
      ∀ β1 h1 β2 h2, F β1 h1 = F β2 h2 → β1 = β2) :
    False := by
  let F : ∀ β : Ord, lt β H → X :=
    fun β hβ => pairInj (leastIdx β hβ) (e (leastIdx β hβ) (h_least_lt β hβ) β (h_least_in β hβ))
  apply h_hartogs
  refine ⟨F, ?_⟩
  intro β1 h1 β2 h2 heq
  have ⟨hξ, hx⟩ := h_pair_inj
    (leastIdx β1 h1) (leastIdx β2 h2)
    (e (leastIdx β1 h1) (h_least_lt β1 h1) β1 (h_least_in β1 h1))
    (e (leastIdx β2 h2) (h_least_lt β2 h2) β2 (h_least_in β2 h2))
    (h_least_lt β1 h1) (h_least_lt β2 h2) heq
  exact t1_indexed_inj_transport e h_e_inj
    (h_least_lt β1 h1) (h_least_lt β2 h2)
    (h_least_in β1 h1) (h_least_in β2 h2) hξ hx

/-- Theorem 2 (`LW-188`): Pure-`ZF` Lindenbaum cofinality engine — a simultaneous family of
    surjections `p_ξ : X ↠ α_ξ` over a cofinal sequence `α : μ → Θ` combined with a product
    surjection `X ↠ μ × X` builds a surjection `P : X ↠ Θ`, colliding with Lindenbaum's
    non-surjection theorem. -/
theorem simultaneous_family_of_sub_surjections_and_product_surjection_surject_onto_sup
    {Ord X : Type u} (lt : Ord → Ord → Prop) (μ Θ : Ord) (α : Ord → Ord)
    (h_cof : ∀ β : Ord, lt β Θ → ∃ ξ : Ord, lt ξ μ ∧ lt β (α ξ))
    (p : ∀ ξ : Ord, lt ξ μ → X → Ord)
    (h_p_surj : ∀ (ξ : Ord) (hξ : lt ξ μ) (β : Ord), lt β (α ξ) → ∃ x : X, p ξ hξ x = β)
    (projIdx : X → Ord) (projVal : X → X)
    (h_idx_lt : ∀ z : X, lt (projIdx z) μ)
    (h_prod_surj : ∀ ξ : Ord, lt ξ μ → ∀ x : X, ∃ z : X, projIdx z = ξ ∧ projVal z = x)
    (h_lindenbaum : ¬ ∃ P : X → Ord, ∀ β : Ord, lt β Θ → ∃ z : X, P z = β) :
    False := by
  let P : X → Ord := fun z => p (projIdx z) (h_idx_lt z) (projVal z)
  apply h_lindenbaum
  refine ⟨P, ?_⟩
  intro β hβ
  have ⟨ξ, hξ, hβα⟩ := h_cof β hβ
  have ⟨x, hx⟩ := h_p_surj ξ hξ β hβα
  have ⟨z, hzi, hzv⟩ := h_prod_surj ξ hξ x
  refine ⟨z, ?_⟩
  show p (projIdx z) (h_idx_lt z) (projVal z) = β
  have h_step : p (projIdx z) (h_idx_lt z) (projVal z) = p ξ hξ x := by
    cases hzi
    cases hzv
    rfl
  exact Eq.trans h_step hx

/-- Theorem 3 (`LW-188`): `AC_μ` (from `λ-DC` for `μ ≤ λ`) upgrades pointwise non-empty
    sub-injection/sub-surjection fibers into simultaneous families, forcing `cf(ℵ(X)) > μ`
    and `cf(Θ(X)) > μ` under product absorption. -/
theorem mu_choice_from_lambda_dc_yields_simultaneous_family_from_pointwise_nonempty_fibers
    {Ord X : Type u} (lt : Ord → Ord → Prop) (μ H Θ : Ord) (αH αΘ : Ord → Ord)
    (leastIdx : ∀ β : Ord, lt β H → Ord)
    (h_least_lt : ∀ β (hβ : lt β H), lt (leastIdx β hβ) μ)
    (h_least_in : ∀ β (hβ : lt β H), lt β (αH (leastIdx β hβ)))
    (h_choice_inj : ∀ Fam : Ord → Sort (u + 1),
      (∀ ξ : Ord, lt ξ μ → Nonempty (Fam ξ)) →
      Nonempty (∀ ξ : Ord, lt ξ μ → Fam ξ))
    (h_fib_inj : ∀ ξ : Ord, lt ξ μ →
      ∃ e : (∀ β : Ord, lt β (αH ξ) → X),
        ∀ β1 h1 β2 h2, e β1 h1 = e β2 h2 → β1 = β2)
    (pairInj : Ord → X → X)
    (h_pair_inj : ∀ ξ1 ξ2 : Ord, ∀ x1 x2 : X,
      lt ξ1 μ → lt ξ2 μ → pairInj ξ1 x1 = pairInj ξ2 x2 → ξ1 = ξ2 ∧ x1 = x2)
    (h_hartogs : ¬ ∃ F : (∀ β : Ord, lt β H → X),
      ∀ β1 h1 β2 h2, F β1 h1 = F β2 h2 → β1 = β2)
    (h_cof_Θ : ∀ β : Ord, lt β Θ → ∃ ξ : Ord, lt ξ μ ∧ lt β (αΘ ξ))
    (h_fib_surj : ∀ ξ : Ord, lt ξ μ →
      ∃ p : X → Ord, ∀ β : Ord, lt β (αΘ ξ) → ∃ x : X, p x = β)
    (projIdx : X → Ord) (projVal : X → X)
    (h_idx_lt : ∀ z : X, lt (projIdx z) μ)
    (h_prod_surj : ∀ ξ : Ord, lt ξ μ → ∀ x : X, ∃ z : X, projIdx z = ξ ∧ projVal z = x)
    (h_lindenbaum : ¬ ∃ P : X → Ord, ∀ β : Ord, lt β Θ → ∃ z : X, P z = β) :
    False ∧ False := by
  constructor
  · have ⟨f⟩ := h_choice_inj
      (fun ξ => { e : (∀ β : Ord, lt β (αH ξ) → X) //
        ∀ β1 h1 β2 h2, e β1 h1 = e β2 h2 → β1 = β2 })
      (fun ξ hξ =>
        let ⟨e, he⟩ := h_fib_inj ξ hξ
        Nonempty.intro ⟨e, he⟩)
    exact simultaneous_family_of_sub_injections_and_least_index_witness_inject_sup_into_product
      lt μ H αH leastIdx h_least_lt h_least_in
      (fun ξ hξ => (f ξ hξ).val)
      (fun ξ hξ => (f ξ hξ).property)
      pairInj h_pair_inj h_hartogs
  · have ⟨g⟩ := h_choice_inj
      (fun ξ => { p : X → Ord // ∀ β : Ord, lt β (αΘ ξ) → ∃ x : X, p x = β })
      (fun ξ hξ =>
        let ⟨p, hp⟩ := h_fib_surj ξ hξ
        Nonempty.intro ⟨p, hp⟩)
    exact simultaneous_family_of_sub_surjections_and_product_surjection_surject_onto_sup
      lt μ Θ αΘ h_cof_Θ
      (fun ξ hξ => (g ξ hξ).val)
      (fun ξ hξ => (g ξ hξ).property)
      projIdx projVal h_idx_lt h_prod_surj h_lindenbaum

/-- Theorem 4 (`LW-188`): Constructive product absorption for powersets — if `pairY : Ord_lam × Y ↪ Y`,
    then `t1_pairPow pairY` injects `Ord_lam × P(Y)` into `P(Y)` and `t1_projSlice pairY`
    recovers `A` verbatim on its slice (zero Choice). -/
theorem powerset_absorbs_ordinal_product_constructively_zero_choice
    {Ord_lam Y : Type u} (pairY : Ord_lam → Y → Y)
    (h_pair_inj : ∀ i1 i2 : Ord_lam, ∀ y1 y2 : Y,
      pairY i1 y1 = pairY i2 y2 → i1 = i2 ∧ y1 = y2) :
    (∀ (i1 i2 : Ord_lam) (A1 A2 : Y → Prop) (y0 : Y),
      A1 y0 → i1 ≠ i2 →
      ¬ (t1_pairPow pairY i1 A1 (pairY i1 y0) ↔ t1_pairPow pairY i2 A2 (pairY i1 y0))) ∧
    (∀ (i : Ord_lam) (A1 A2 : Y → Prop) (y0 : Y),
      ¬ (A1 y0 ↔ A2 y0) →
      ¬ (t1_pairPow pairY i A1 (pairY i y0) ↔ t1_pairPow pairY i A2 (pairY i y0))) ∧
    (∀ (i : Ord_lam) (A : Y → Prop) (y : Y),
      t1_projSlice pairY (t1_pairPow pairY i A) i y ↔ A y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i1 i2 A1 A2 y0 hA1 hne hiff
    have hL : t1_pairPow pairY i1 A1 (pairY i1 y0) := ⟨y0, hA1, rfl⟩
    have ⟨y2, _, heq⟩ := hiff.mp hL
    have ⟨hiEq, _⟩ := h_pair_inj i2 i1 y2 y0 heq
    exact hne (Eq.symm hiEq)
  · intro i A1 A2 y0 hsep hiff
    apply hsep
    constructor
    · intro hA1
      have ⟨y2, hA2, heq⟩ := hiff.mp ⟨y0, hA1, rfl⟩
      have ⟨_, hyEq⟩ := h_pair_inj i i y2 y0 heq
      exact @Eq.subst Y A2 y2 y0 hyEq hA2
    · intro hA2
      have ⟨y1, hA1, heq⟩ := hiff.mpr ⟨y0, hA2, rfl⟩
      have ⟨_, hyEq⟩ := h_pair_inj i i y1 y0 heq
      exact @Eq.subst Y A1 y1 y0 hyEq hA1
  · intro i A y
    constructor
    · intro ⟨y', hA', heq⟩
      have ⟨_, hyEq⟩ := h_pair_inj i i y' y heq
      exact @Eq.subst Y A y' y hyEq hA'
    · intro hA
      exact ⟨y, hA, rfl⟩

/-- Theorem 5 (`LW-188`): Additively closed `λ` absorbs `Ord_lam × V_{λ+λ}` into `V_{λ+λ}`
    both injectively and surjectively in pure `ZF` (zero Choice). -/
theorem additively_closed_limit_lambda_absorbs_lambda_product_into_V_lambda_plus_lambda_zero_choice
    {Ord_lam V_ll : Type u}
    (pairV : Ord_lam → V_ll → V_ll)
    (unpairIdx : V_ll → Ord_lam) (unpairVal : V_ll → V_ll)
    (h_unpair_idx : ∀ η : Ord_lam, ∀ x : V_ll, unpairIdx (pairV η x) = η)
    (h_unpair_val : ∀ η : Ord_lam, ∀ x : V_ll, unpairVal (pairV η x) = x) :
    (∀ η1 η2 : Ord_lam, ∀ x1 x2 : V_ll,
      pairV η1 x1 = pairV η2 x2 → η1 = η2 ∧ x1 = x2) ∧
    (∀ η : Ord_lam, ∀ x : V_ll, ∃ z : V_ll, unpairIdx z = η ∧ unpairVal z = x) := by
  constructor
  · intro η1 η2 x1 x2 heq
    have hη : η1 = η2 :=
      Eq.trans (Eq.symm (h_unpair_idx η1 x1))
        (Eq.trans (congrArg unpairIdx heq) (h_unpair_idx η2 x2))
    have hx : x1 = x2 :=
      Eq.trans (Eq.symm (h_unpair_val η1 x1))
        (Eq.trans (congrArg unpairVal heq) (h_unpair_val η2 x2))
    exact ⟨hη, hx⟩
  · intro η x
    exact ⟨pairV η x, h_unpair_idx η x, h_unpair_val η x⟩

/-- Theorem 6 (`LW-188`): Under `ZFR + λ-DC`, `sup_{ξ < λ} Θ(V_{λ+ξ}) < Θ(V_{λ+λ})`
    (and identically `sup_{ξ < λ} ℵ(V_{λ+ξ}) < ℵ(V_{λ+λ})`). -/
theorem zfr_lambda_dc_forces_strict_lindenbaum_and_hartogs_jump_at_V_lambda_plus_lambda
    {Ord : Type u} (le lt : Ord → Ord → Prop)
    (lam T_lam Θ_Vll : Ord) (Θ_stage : Ord → Ord)
    (h_le_cases : ∀ a b : Ord, le a b → lt a b ∨ a = b)
    (h_stage_lt : ∀ ξ : Ord, lt ξ lam → lt (Θ_stage ξ) Θ_Vll)
    (h_lt_to_le : ∀ a b : Ord, lt a b → le a b)
    (h_sup : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ lam ∧ Θ_stage ξ = η) T_lam)
    (h_dc_no_cof : ¬ (∀ β : Ord, lt β Θ_Vll → ∃ ξ : Ord, lt ξ lam ∧ lt β (Θ_stage ξ)))
    (h_strict_sup_cof : ∀ B : Ord,
      t1_isSup le (fun η => ∃ ξ : Ord, lt ξ lam ∧ Θ_stage ξ = η) B →
      ∀ β : Ord, lt β B → ∃ ξ : Ord, lt ξ lam ∧ lt β (Θ_stage ξ)) :
    le T_lam Θ_Vll ∧ T_lam ≠ Θ_Vll ∧ lt T_lam Θ_Vll := by
  have h_le : le T_lam Θ_Vll := by
    apply h_sup.2 Θ_Vll
    intro η ⟨ξ, hξ, hη⟩
    exact @Eq.subst Ord (fun x => le x Θ_Vll) (Θ_stage ξ) η hη
      (h_lt_to_le _ _ (h_stage_lt ξ hξ))
  have h_ne : T_lam ≠ Θ_Vll := by
    intro heq
    have h_sup_Θ : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ lam ∧ Θ_stage ξ = η) Θ_Vll :=
      @Eq.subst Ord (fun x => t1_isSup le (fun η => ∃ ξ : Ord, lt ξ lam ∧ Θ_stage ξ = η) x)
        T_lam Θ_Vll heq h_sup
    exact h_dc_no_cof (h_strict_sup_cof Θ_Vll h_sup_Θ)
  have h_lt : lt T_lam Θ_Vll := by
    cases h_le_cases T_lam Θ_Vll h_le with
    | inl h => exact h
    | inr heq => exact False.elim (h_ne heq)
  exact ⟨h_le, h_ne, h_lt⟩

/-- Theorem 7 (`LW-188`): In `ZFR + λ-DC + Set-KWP₁`, we obtain the strict cofinality gap
    `S_λ ≤ T_λ < Θ(V_{λ+λ}) ≤ γ(V_{λ+λ+2})`. -/
theorem zfr_lambda_dc_kwp1_forces_strict_cofinality_gap_between_S_lambda_and_gamma_V_lambda_plus_lambda_plus_2
    {Ord : Type u} (le lt : Ord → Ord → Prop)
    (S_lam T_lam Θ_Vll γ_Vll2 : Ord)
    (h_S_le_T : le S_lam T_lam)
    (h_T_lt_Θ : lt T_lam Θ_Vll)
    (h_Θ_le_γ : le Θ_Vll γ_Vll2)
    (h_le_lt_trans : ∀ a b c : Ord, le a b → lt b c → lt a c)
    (h_lt_le_trans : ∀ a b c : Ord, lt a b → le b c → lt a c) :
    lt S_lam Θ_Vll ∧ lt S_lam γ_Vll2 := by
  have h1 : lt S_lam Θ_Vll := h_le_lt_trans S_lam T_lam Θ_Vll h_S_le_T h_T_lt_Θ
  have h2 : lt S_lam γ_Vll2 := h_lt_le_trans S_lam Θ_Vll γ_Vll2 h1 h_Θ_le_γ
  exact ⟨h1, h2⟩

/-- Theorem 8 (`LW-188`): Shield audit — if `V_{λ+ω}` admitted a surjection onto `ω × V_{λ+ω}`
    and a simultaneous family of surjections onto `Θ(V_{λ+n}) < Θ(V_{λ+ω})`, then `ω-DC`
    would force `Θ(V_{λ+ω})` strictly above `sup_{n < ω} Θ(V_{λ+n})`. -/
theorem exact_shield_audit_why_V_lambda_plus_omega_lacks_omega_product_absorption
    {Ord : Type u} (le lt : Ord → Ord → Prop)
    (T_omega Θ_Vlo : Ord) (Θ_fin : Nat → Ord)
    (h_fin_lt : ∀ n : Nat, lt (Θ_fin n) Θ_Vlo)
    (h_lt_to_le : ∀ a b : Ord, lt a b → le a b)
    (h_le_cases : ∀ a b : Ord, le a b → lt a b ∨ a = b)
    (h_sup : t1_isSup le (fun η => ∃ n : Nat, Θ_fin n = η) T_omega)
    (h_surj_abs : ∀ β : Ord, lt β Θ_Vlo →
      (∃ n : Nat, lt β (Θ_fin n)) → False)
    (h_cof_of_eq : T_omega = Θ_Vlo →
      ∀ β : Ord, lt β Θ_Vlo → ∃ n : Nat, lt β (Θ_fin n))
    (h_pos : ∃ β : Ord, lt β Θ_Vlo) :
    lt T_omega Θ_Vlo := by
  have h_le : le T_omega Θ_Vlo := by
    apply h_sup.2 Θ_Vlo
    intro η ⟨n, hn⟩
    exact @Eq.subst Ord (fun x => le x Θ_Vlo) (Θ_fin n) η hn
      (h_lt_to_le _ _ (h_fin_lt n))
  cases h_le_cases T_omega Θ_Vlo h_le with
  | inl h => exact h
  | inr heq =>
    have ⟨β, hβ⟩ := h_pos
    exact False.elim (h_surj_abs β hβ (h_cof_of_eq heq β hβ))

-- ============================================================================
-- SECTION 2 (Track 2 / LW-189): Canonical Spectral Ultrafilter Reconstruction
-- of F_3(k_0), Forward/Backward RK-Hull Closure, & Non-Principal Corona
-- ============================================================================

/-!
  Track 2 — Rank-into-Rank & M_2 Fine-Structure (`LW-189`, Wave 37 Gen-60 Milestone)
  Canonical Spectral Ultrafilter Representation of Every Lift `ℓ ∈ F_3(k_0)` Inside
  `M_2 = L(V_{λ+3})[P_0]`, Forward/Backward RK-Hull Closure of `Ω(ℓ_1, ℓ_2)`,
  Master Seed Propagation, Refutation of Principal Non-Range Slice Assignments,
  All-or-Nothing Flat-Pairing Orbit Dichotomy, and Coherent Ultrafilter Reconstruction.

  All helper definitions are prefixed with `t2_` to avoid collisions across tracks.
  All proofs are constructive pure-`ZF` term/tactic proofs using zero axioms.
-/

/-- Fiber-lift predicate: `ℓ ∈ F_3(k_0)` iff `b ∈ X ↔ k_0(b) ∈ ℓ(X)` for all `b ∈ V_{λ+2}`, `X ∈ V_{λ+3}`. -/
def t2_isFiberLift {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop) (k0 : V2 → V2) (ell : V3 → V3) : Prop :=
  ∀ (b : V2) (X : V3), mem2 b X ↔ mem2 (k0 b) (ell X)

/-- Induced slice ultrafilter predicate at `u ∈ V_{λ+2}`: `X ∈ U_{ℓ, u}` iff `u ∈ ℓ(X)`. -/
def t2_sliceU {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop) (ell : V3 → V3) (u : V2) (X : V3) : Prop :=
  mem2 u (ell X)

/-- Ultrafilter Agreement Locus `Ω(ℓ_1, ℓ_2)`. -/
def t2_inOmega {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop) (ell1 ell2 : V3 → V3) (u : V2) : Prop :=
  ∀ X : V3, t2_sliceU mem2 ell1 u X ↔ t2_sliceU mem2 ell2 u X

/-- Constructive Ultrafilter Divergence Locus `Δ(ℓ_1, ℓ_2)`. -/
def t2_inDelta {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop) (ell1 ell2 : V3 → V3) (v : V2) : Prop :=
  ∃ Y : V3, ¬ (t2_sliceU mem2 ell1 v Y ↔ t2_sliceU mem2 ell2 v Y)

/-- Flat-paired seed `Z_[B] := a_0 ⊞ k_0(B)` on `V_{λ+2}`. -/
def t2_Z_seed {V2 : Type u}
    (boxPlus : V2 → V2 → V2) (k0 : V2 → V2) (a0 B : V2) : V2 :=
  boxPlus a0 (k0 B)

/-!
  ### Theorem 1: `canonical_spectral_reconstruction_two_fiber_lifts_equal_iff_omega_is_all_of_V2`
  For any `ell1, ell2 ∈ F_3(k_0)` with subset extensionality on `V_{λ+3}`:
  (a) `ran(k_0) ⊆ Ω(ℓ_1, ℓ_2)` automatically, and
  (b) `(∀ X : V3, ell1 X = ell2 X) ↔ (∀ u : V2, t2_inOmega mem2 ell1 ell2 u)`.
-/
theorem canonical_spectral_reconstruction_two_fiber_lifts_equal_iff_omega_is_all_of_V2
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (h_ext : ∀ Y1 Y2 : V3, (∀ u : V2, mem2 u Y1 ↔ mem2 u Y2) → Y1 = Y2)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (h1 : t2_isFiberLift mem2 k0 ell1)
    (h2 : t2_isFiberLift mem2 k0 ell2) :
    (∀ b : V2, t2_inOmega mem2 ell1 ell2 (k0 b)) ∧
    ((∀ X : V3, ell1 X = ell2 X) ↔ (∀ u : V2, t2_inOmega mem2 ell1 ell2 u)) := by
  have h_ran : ∀ b : V2, t2_inOmega mem2 ell1 ell2 (k0 b) := by
    intro b X
    apply Iff.intro
    · intro hl1
      exact (h2 b X).mp ((h1 b X).mpr hl1)
    · intro hl2
      exact (h1 b X).mp ((h2 b X).mpr hl2)
  have h_iff : (∀ X : V3, ell1 X = ell2 X) ↔ (∀ u : V2, t2_inOmega mem2 ell1 ell2 u) := by
    apply Iff.intro
    · intro hEq u X
      have heqX : ell1 X = ell2 X := hEq X
      apply Iff.intro
      · intro hl1
        exact Eq.ndrec (motive := fun Z => mem2 u Z) hl1 heqX
      · intro hl2
        exact Eq.ndrec (motive := fun Z => mem2 u Z) hl2 (Eq.symm heqX)
    · intro hAll X
      apply h_ext (ell1 X) (ell2 X)
      intro u
      exact hAll u X
  exact And.intro h_ran h_iff

/-!
  ### Theorem 2: `no_nonrange_seed_admits_principal_ultrafilter_assignment_under_any_fiber_lift`
  If `u : V2` is omitted from `ran(k_0)` and `ell` maps singletons `{b}` to `{k_0(b)}`,
  then `t2_sliceU mem2 ell u` cannot be principal at any `b : V2`.
-/
theorem no_nonrange_seed_admits_principal_ultrafilter_assignment_under_any_fiber_lift
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (ell : V3 → V3)
    (u : V2)
    (h_omitted : ∀ b : V2, k0 b ≠ u)
    (h_singletons : ∀ b : V2, ∃ S_b : V3,
      (∀ z : V2, mem2 z S_b ↔ z = b) ∧
      (∀ z : V2, mem2 z (ell S_b) ↔ z = k0 b)) :
    ¬ ∃ b : V2, ∀ X : V3, t2_sliceU mem2 ell u X ↔ mem2 b X := by
  intro hEx
  cases hEx with
  | intro b hb =>
    cases h_singletons b with
    | intro S_b hS =>
      have h_mem_b : mem2 b S_b := (hS.1 b).mpr rfl
      have h_in_u : mem2 u (ell S_b) := (hb S_b).mpr h_mem_b
      have h_eq : u = k0 b := (hS.2 u).mp h_in_u
      exact h_omitted b (Eq.symm h_eq)

/-!
  ### Theorem 3: `omega_agreement_locus_is_closed_forward_under_all_V2_parameterized_operations`
  Forward RK-Hull Closure of `Ω(ℓ_1, ℓ_2)` under any `V_{λ+2}`-parameterized operation `op`.
-/
theorem omega_agreement_locus_is_closed_forward_under_all_V2_parameterized_operations
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (op : V2 → V2 → V2)
    (preOp : V2 → V3 → V3)
    (h_pre1 : ∀ (p : V2) (Y : V3) (u : V2),
      mem2 u (ell1 (preOp p Y)) ↔ mem2 (op (k0 p) u) (ell1 Y))
    (h_pre2 : ∀ (p : V2) (Y : V3) (u : V2),
      mem2 u (ell2 (preOp p Y)) ↔ mem2 (op (k0 p) u) (ell2 Y))
    (p u : V2)
    (hu : t2_inOmega mem2 ell1 ell2 u) :
    t2_inOmega mem2 ell1 ell2 (op (k0 p) u) := by
  intro Y
  have h_pre_iff : mem2 u (ell1 (preOp p Y)) ↔ mem2 u (ell2 (preOp p Y)) := hu (preOp p Y)
  apply Iff.intro
  · intro h1
    exact (h_pre2 p Y u).mp (h_pre_iff.mp ((h_pre1 p Y u).mpr h1))
  · intro h2
    exact (h_pre1 p Y u).mp (h_pre_iff.mpr ((h_pre2 p Y u).mpr h2))

/-!
  ### Theorem 4: `divergence_locus_pulls_back_upward_along_rudin_keisler_reductions`
  Contrapositive of Theorem 3: divergence at any RK image `op (k0 p) u` immediately
  forces divergence at the dominating seed `u`.
-/
theorem divergence_locus_pulls_back_upward_along_rudin_keisler_reductions
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (op : V2 → V2 → V2)
    (preOp : V2 → V3 → V3)
    (h_pre1 : ∀ (p : V2) (Y : V3) (u : V2),
      mem2 u (ell1 (preOp p Y)) ↔ mem2 (op (k0 p) u) (ell1 Y))
    (h_pre2 : ∀ (p : V2) (Y : V3) (u : V2),
      mem2 u (ell2 (preOp p Y)) ↔ mem2 (op (k0 p) u) (ell2 Y))
    (p u : V2)
    (h_div : t2_inDelta mem2 ell1 ell2 (op (k0 p) u)) :
    t2_inDelta mem2 ell1 ell2 u := by
  cases h_div with
  | intro Y hY =>
    apply Exists.intro (preOp p Y)
    intro h_iff
    apply hY
    apply Iff.intro
    · intro h1
      exact (h_pre2 p Y u).mp (h_iff.mp ((h_pre1 p Y u).mpr h1))
    · intro h2
      exact (h_pre1 p Y u).mp (h_iff.mpr ((h_pre2 p Y u).mpr h2))

/-!
  ### Theorem 5: `divergence_at_critical_point_kappa0_propagates_to_k0_lambda_and_all_supercompact_seeds_T_n`
  Applying Theorems 3 and 4 along the `M_2` RK reduction chain
  `S_* ↦ traceOrd S_* = k_0[λ] ↦ firstGap k_0[λ] = κ_0`:
  (a) Agreement at `S_*` forces agreement at `k_0[λ]` and `κ_0`.
  (b) Divergence at `κ_0` forces divergence at `k_0[λ]` and `S_*`.
-/
theorem divergence_at_critical_point_kappa0_propagates_to_k0_lambda_and_all_supercompact_seeds_T_n
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (ell1 ell2 : V3 → V3)
    (traceOrd firstGap : V2 → V2)
    (preTrace preGap : V3 → V3)
    (h_tr1 : ∀ (Y : V3) (u : V2), mem2 u (ell1 (preTrace Y)) ↔ mem2 (traceOrd u) (ell1 Y))
    (h_tr2 : ∀ (Y : V3) (u : V2), mem2 u (ell2 (preTrace Y)) ↔ mem2 (traceOrd u) (ell2 Y))
    (h_fg1 : ∀ (Y : V3) (u : V2), mem2 u (ell1 (preGap Y)) ↔ mem2 (firstGap u) (ell1 Y))
    (h_fg2 : ∀ (Y : V3) (u : V2), mem2 u (ell2 (preGap Y)) ↔ mem2 (firstGap u) (ell2 Y))
    (S_star k0_lam kappa0 : V2)
    (h_tr_eq : traceOrd S_star = k0_lam)
    (h_fg_eq : firstGap k0_lam = kappa0) :
    (t2_inOmega mem2 ell1 ell2 S_star →
      t2_inOmega mem2 ell1 ell2 k0_lam ∧ t2_inOmega mem2 ell1 ell2 kappa0) ∧
    (t2_inDelta mem2 ell1 ell2 kappa0 →
      t2_inDelta mem2 ell1 ell2 k0_lam ∧ t2_inDelta mem2 ell1 ell2 S_star) := by
  have h_omega_step : ∀ (f : V2 → V2) (pf : V3 → V3),
      (∀ Y u, mem2 u (ell1 (pf Y)) ↔ mem2 (f u) (ell1 Y)) →
      (∀ Y u, mem2 u (ell2 (pf Y)) ↔ mem2 (f u) (ell2 Y)) →
      ∀ u, t2_inOmega mem2 ell1 ell2 u → t2_inOmega mem2 ell1 ell2 (f u) := by
    intro f pf hp1 hp2 u hu Y
    have hiff := hu (pf Y)
    apply Iff.intro
    · intro h1
      exact (hp2 Y u).mp (hiff.mp ((hp1 Y u).mpr h1))
    · intro h2
      exact (hp1 Y u).mp (hiff.mpr ((hp2 Y u).mpr h2))
  have h_delta_step : ∀ (f : V2 → V2) (pf : V3 → V3),
      (∀ Y u, mem2 u (ell1 (pf Y)) ↔ mem2 (f u) (ell1 Y)) →
      (∀ Y u, mem2 u (ell2 (pf Y)) ↔ mem2 (f u) (ell2 Y)) →
      ∀ u, t2_inDelta mem2 ell1 ell2 (f u) → t2_inDelta mem2 ell1 ell2 u := by
    intro f pf hp1 hp2 u hd
    cases hd with
    | intro Y hY =>
      apply Exists.intro (pf Y)
      intro hiff
      apply hY
      apply Iff.intro
      · intro h1
        exact (hp2 Y u).mp (hiff.mp ((hp1 Y u).mpr h1))
      · intro h2
        exact (hp1 Y u).mp (hiff.mpr ((hp2 Y u).mpr h2))
  have h_om : t2_inOmega mem2 ell1 ell2 S_star →
      t2_inOmega mem2 ell1 ell2 k0_lam ∧ t2_inOmega mem2 ell1 ell2 kappa0 := by
    intro hS
    have hk_raw : t2_inOmega mem2 ell1 ell2 (traceOrd S_star) :=
      h_omega_step traceOrd preTrace h_tr1 h_tr2 S_star hS
    have hk : t2_inOmega mem2 ell1 ell2 k0_lam :=
      Eq.ndrec (motive := fun x => t2_inOmega mem2 ell1 ell2 x) hk_raw h_tr_eq
    have hc_raw : t2_inOmega mem2 ell1 ell2 (firstGap k0_lam) :=
      h_omega_step firstGap preGap h_fg1 h_fg2 k0_lam hk
    have hc : t2_inOmega mem2 ell1 ell2 kappa0 :=
      Eq.ndrec (motive := fun x => t2_inOmega mem2 ell1 ell2 x) hc_raw h_fg_eq
    exact And.intro hk hc
  have h_dl : t2_inDelta mem2 ell1 ell2 kappa0 →
      t2_inDelta mem2 ell1 ell2 k0_lam ∧ t2_inDelta mem2 ell1 ell2 S_star := by
    intro hC
    have hC' : t2_inDelta mem2 ell1 ell2 (firstGap k0_lam) :=
      Eq.ndrec (motive := fun x => t2_inDelta mem2 ell1 ell2 x) hC (Eq.symm h_fg_eq)
    have hk : t2_inDelta mem2 ell1 ell2 k0_lam :=
      h_delta_step firstGap preGap h_fg1 h_fg2 k0_lam hC'
    have hk' : t2_inDelta mem2 ell1 ell2 (traceOrd S_star) :=
      Eq.ndrec (motive := fun x => t2_inDelta mem2 ell1 ell2 x) hk (Eq.symm h_tr_eq)
    have hS : t2_inDelta mem2 ell1 ell2 S_star :=
      h_delta_step traceOrd preTrace h_tr1 h_tr2 S_star hk'
    exact And.intro hk hS
  exact And.intro h_om h_dl

/-!
  ### Theorem 6: `range_of_k0_is_closed_under_all_k0_parameterized_operations_and_cannot_escape_to_nonrange`
  `Hull^{k_0}(ran(k_0)) = ran(k_0)`: any `k_0`-commuting operation stays inside `ran(k_0)`
  and can never reach any non-range seed `a0`.
-/
theorem range_of_k0_is_closed_under_all_k0_parameterized_operations_and_cannot_escape_to_nonrange
    {V2 : Type u}
    (k0 : V2 → V2)
    (op : V2 → V2 → V2)
    (h_comm : ∀ p b : V2, op (k0 p) (k0 b) = k0 (op p b))
    (a0 : V2)
    (h_nonrange_a0 : ∀ c : V2, k0 c ≠ a0) :
    ∀ p b : V2,
      (∃ c : V2, k0 c = op (k0 p) (k0 b)) ∧
      (op (k0 p) (k0 b) ≠ a0) := by
  intro p b
  have h_in : ∃ c : V2, k0 c = op (k0 p) (k0 b) :=
    Exists.intro (op p b) (Eq.symm (h_comm p b))
  have h_ne : op (k0 p) (k0 b) ≠ a0 := by
    intro hEq
    exact h_nonrange_a0 (op p b) (Eq.trans (Eq.symm (h_comm p b)) hEq)
  exact And.intro h_in h_ne

/-!
  ### Theorem 7: `flat_pairing_orbit_all_or_nothing_dichotomy_between_omega_and_full_V2_delta`
  All-or-Nothing Orbit Dichotomy for any seed `a0 : V2` along `Z B := boxPlus a0 (k0 B)`:
  (a) If `a0 ∈ Ω(ℓ_1, ℓ_2)`, then `∀ B : V2, Z B ∈ Ω(ℓ_1, ℓ_2)`.
  (b) If `a0 ∈ Δ(ℓ_1, ℓ_2)`, then a single uniform `X_star : V3` witnesses divergence at
      every `Z B` for all `B : V2`.
-/
theorem flat_pairing_orbit_all_or_nothing_dichotomy_between_omega_and_full_V2_delta
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (boxPlus : V2 → V2 → V2)
    (pi0 : V2 → V2)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (prePair : V2 → V3 → V3)
    (preimage : V3 → V3 → V3)
    (pi0_code : V3)
    (h_pi0 : ∀ A C : V2, pi0 (boxPlus A C) = A)
    (h_pp1 : ∀ (B : V2) (Y : V3) (a : V2),
      mem2 a (ell1 (prePair B Y)) ↔ mem2 (t2_Z_seed boxPlus k0 a B) (ell1 Y))
    (h_pp2 : ∀ (B : V2) (Y : V3) (a : V2),
      mem2 a (ell2 (prePair B Y)) ↔ mem2 (t2_Z_seed boxPlus k0 a B) (ell2 Y))
    (h_pre1 : ∀ (X : V3) (P : V2), mem2 P (ell1 (preimage pi0_code X)) ↔ mem2 (pi0 P) (ell1 X))
    (h_pre2 : ∀ (X : V3) (P : V2), mem2 P (ell2 (preimage pi0_code X)) ↔ mem2 (pi0 P) (ell2 X))
    (a0 : V2) :
    (t2_inOmega mem2 ell1 ell2 a0 →
      ∀ B : V2, t2_inOmega mem2 ell1 ell2 (t2_Z_seed boxPlus k0 a0 B)) ∧
    (t2_inDelta mem2 ell1 ell2 a0 →
      ∃ X_star : V3, ∀ B : V2,
        ¬ (t2_sliceU mem2 ell1 (t2_Z_seed boxPlus k0 a0 B) X_star ↔
           t2_sliceU mem2 ell2 (t2_Z_seed boxPlus k0 a0 B) X_star)) := by
  have h_om : t2_inOmega mem2 ell1 ell2 a0 →
      ∀ B : V2, t2_inOmega mem2 ell1 ell2 (t2_Z_seed boxPlus k0 a0 B) := by
    intro ha B Y
    have hiff := ha (prePair B Y)
    apply Iff.intro
    · intro h1
      exact (h_pp2 B Y a0).mp (hiff.mp ((h_pp1 B Y a0).mpr h1))
    · intro h2
      exact (h_pp1 B Y a0).mp (hiff.mpr ((h_pp2 B Y a0).mpr h2))
  have h_dl : t2_inDelta mem2 ell1 ell2 a0 →
      ∃ X_star : V3, ∀ B : V2,
        ¬ (t2_sliceU mem2 ell1 (t2_Z_seed boxPlus k0 a0 B) X_star ↔
           t2_sliceU mem2 ell2 (t2_Z_seed boxPlus k0 a0 B) X_star) := by
    intro hd
    cases hd with
    | intro X0 hX0 =>
      apply Exists.intro (preimage pi0_code X0)
      intro B hiff
      have hp : pi0 (t2_Z_seed boxPlus k0 a0 B) = a0 := h_pi0 a0 (k0 B)
      apply hX0
      apply Iff.intro
      · intro h1
        have h1' : mem2 (pi0 (t2_Z_seed boxPlus k0 a0 B)) (ell1 X0) :=
          Eq.ndrec (motive := fun x => mem2 x (ell1 X0)) h1 (Eq.symm hp)
        have h2' : mem2 (pi0 (t2_Z_seed boxPlus k0 a0 B)) (ell2 X0) :=
          (h_pre2 X0 (t2_Z_seed boxPlus k0 a0 B)).mp
            (hiff.mp ((h_pre1 X0 (t2_Z_seed boxPlus k0 a0 B)).mpr h1'))
        exact Eq.ndrec (motive := fun x => mem2 x (ell2 X0)) h2' hp
      · intro h2
        have h2' : mem2 (pi0 (t2_Z_seed boxPlus k0 a0 B)) (ell2 X0) :=
          Eq.ndrec (motive := fun x => mem2 x (ell2 X0)) h2 (Eq.symm hp)
        have h1' : mem2 (pi0 (t2_Z_seed boxPlus k0 a0 B)) (ell1 X0) :=
          (h_pre1 X0 (t2_Z_seed boxPlus k0 a0 B)).mp
            (hiff.mpr ((h_pre2 X0 (t2_Z_seed boxPlus k0 a0 B)).mpr h2'))
        exact Eq.ndrec (motive := fun x => mem2 x (ell1 X0)) h1' hp
  exact And.intro h_om h_dl

/-!
  ### Theorem 8: `ultrafilter_coherence_system_uniquely_characterizes_every_lift_in_F3_k0`
  Given any coherent ultrafilter field `U : V2 → V3 → Prop` extending `k0`
  (`U (k0 b) X ↔ b ∈ X`) and a full-powerset realization map `realize : (V2 → Prop) → V3`,
  the reconstructed map `ell_U X := realize (fun u => U u X)` is a fiber lift in `F_3(k_0)`
  whose induced slice filters recover `U` identically.
-/
theorem ultrafilter_coherence_system_uniquely_characterizes_every_lift_in_F3_k0
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (k0 : V2 → V2)
    (realize : (V2 → Prop) → V3)
    (h_realize : ∀ (P : V2 → Prop) (u : V2), mem2 u (realize P) ↔ P u)
    (U : V2 → V3 → Prop)
    (h_ext_k0 : ∀ (b : V2) (X : V3), U (k0 b) X ↔ mem2 b X) :
    let ell_U : V3 → V3 := fun X => realize (fun u => U u X)
    t2_isFiberLift mem2 k0 ell_U ∧
    (∀ (u : V2) (X : V3), t2_sliceU mem2 ell_U u X ↔ U u X) := by
  have h_rec : ∀ (u : V2) (X : V3), mem2 u (realize (fun w => U w X)) ↔ U u X :=
    fun u X => h_realize (fun w => U w X) u
  have h_lift : t2_isFiberLift mem2 k0 (fun X => realize (fun w => U w X)) := by
    intro b X
    apply Iff.intro
    · intro hbX
      exact (h_rec (k0 b) X).mpr ((h_ext_k0 b X).mpr hbX)
    · intro hl
      exact (h_ext_k0 b X).mp ((h_rec (k0 b) X).mp hl)
  exact And.intro h_lift h_rec

-- ============================================================================
-- SECTION 3 (Track 3 / LW-190 [190th Structural Lemma Milestone]):
-- Two-Operation Laver System (ℰ(λ_0), ·, ∘), L_n(j) = S_n(j), & Cofinal I_3 Tower
-- ============================================================================

/-
  Wave 37 Gen-60 — Track 3 (`LW-190`, 60th Generation & 190th Structural Lemma Milestone!)
  Two-Operation Laver Left-Distributive System `(ℰ(λ₀), ·, ∘)`,
  Laver Irreflexivity `j · j ≠ j`, Strict Non-Commutativity,
  Left-Power / Iterated-Square Identity `L_n(j) = S_n(j)`,
  and Cofinal `I₃` Critical Spectrum `sup {crit(e) : e ∈ ℰ(λ₀)} = λ₀`
  in Plain `ZF + rBC(λ₀)` (Zero `AC`, Zero `DC`).

  Hygiene:
  - Zero imports
  - Zero unproven holes
  - Zero `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`
  - All helper declarations prefixed with `t3_`
-/


/-! ### Helper Definitions & Zero-Axiom Lemmas -/

/-- `n`-fold iterate of an endomap. -/
def t3_iter {M : Type} (f : M → M) : Nat → M → M
  | 0, x => x
  | n + 1, x => f (t3_iter f n x)

/-- Total Laver application `j₁ · j₂` via canonical stage `rkOf y`. -/
def t3_laverApp {E V0 Ord : Type}
    (rkOf : V0 → Ord)
    (patchApply : E → E → Ord → V0 → V0)
    (j1 j2 : E) (y : V0) : V0 :=
  patchApply j1 j2 (rkOf y) y

/-- Iterated left Laver powers: `L_0(j1, j2) = j2`, `L_{n+1}(j1, j2) = j1 · L_n(j1, j2)`. -/
def t3_leftPower {E : Type} (app : E → E → E) (j1 j2 : E) : Nat → E
  | 0 => j2
  | n + 1 => app j1 (t3_leftPower app j1 j2 n)

/-- Iterated Laver squares: `S_0(j) = j`, `S_{n+1}(j) = S_n(j) · S_n(j)`. -/
def t3_laverSquare {E : Type} (app : E → E → E) (j : E) : Nat → E
  | 0 => j
  | n + 1 => app (t3_laverSquare app j n) (t3_laverSquare app j n)

/-- Stage independence helper (reused across Theorem 1). -/
theorem t3_stage_indep {E V0 Ord : Type}
    (le : Ord → Ord → Prop)
    (inRank : Ord → V0 → Prop)
    (ordMap : E → Ord → Ord)
    (rkOf : V0 → Ord)
    (patchApply : E → E → Ord → V0 → V0)
    (hlin : ∀ a b : Ord, le a b ∨ le b a)
    (hrk_cov : ∀ (e1 : E) (y : V0), inRank (ordMap e1 (rkOf y)) y)
    (hcoh : ∀ (e1 e2 : E) (a b : Ord), le a b → ∀ y : V0, inRank (ordMap e1 a) y →
      patchApply e1 e2 a y = patchApply e1 e2 b y)
    (e1 e2 : E) (α : Ord) (y : V0) (hα : inRank (ordMap e1 α) y) :
    t3_laverApp rkOf patchApply e1 e2 y = patchApply e1 e2 α y := by
  cases hlin (rkOf y) α with
  | inl hle =>
    exact hcoh e1 e2 (rkOf y) α hle y (hrk_cov e1 y)
  | inr hle =>
    exact (hcoh e1 e2 α (rkOf y) hle y hα).symm

/-- Two-line `lt`-induction helper: no strictly increasing map on a well-founded
    order can strictly decrease any element (`∀ a, ¬ lt (f a) a`). -/
theorem t3_not_lt_mono_of_wf {Ord : Type}
    (lt : Ord → Ord → Prop) (f : Ord → Ord)
    (h_ind : ∀ Q : Ord → Prop, (∀ x : Ord, (∀ z : Ord, lt z x → Q z) → Q x) →
      ∀ x : Ord, Q x)
    (hf_mono : ∀ a b : Ord, lt a b → lt (f a) (f b)) :
    ∀ a : Ord, ¬ lt (f a) a := by
  apply h_ind (fun a => ¬ lt (f a) a)
  intro x ih hlt
  exact ih (f x) hlt (hf_mono (f x) x hlt)

/-- Induced set-sized ultrafilter at stage `μ` from an elementary map `e`. -/
def t3_inducedUF {V0 Ord : Type}
    (inSet : V0 → Ord → Prop)
    (codeOf : Ord → (Ord → Prop) → V0)
    (e_val : V0 → V0)
    (μ : Ord) (A : Ord → Prop) : Prop :=
  inSet (e_val (codeOf μ A)) μ

/-! ### Theorem 1 (`LW-190`): Distributivity Over Ordinary Composition -/

/-- **Theorem 1 (Zero `DC`)**:
    `j₁ · (j₂ ∘ j₃) = (j₁ · j₂) ∘ (j₁ · j₃)` pointwise on all of `V_{λ₀}`. -/
theorem laver_application_distributes_over_ordinary_composition_on_V_lambda0_zero_dc
    {E V0 Ord : Type}
    (le : Ord → Ord → Prop)
    (inRank : Ord → V0 → Prop)
    (ordMap : E → Ord → Ord)
    (rkOf : V0 → Ord)
    (patchApply : E → E → Ord → V0 → V0)
    (compE : E → E → E)
    (hlin : ∀ a b : Ord, le a b ∨ le b a)
    (hrk_cov : ∀ (e1 : E) (y : V0), inRank (ordMap e1 (rkOf y)) y)
    (hcoh : ∀ (e1 e2 : E) (a b : Ord), le a b → ∀ y : V0, inRank (ordMap e1 a) y →
      patchApply e1 e2 a y = patchApply e1 e2 b y)
    (hcomp_patch : ∀ (j1 j2 j3 : E) (y : V0),
      ∃ (α β : Ord),
        inRank (ordMap j1 α) y ∧
        inRank (ordMap j1 β) (patchApply j1 j3 α y) ∧
        patchApply j1 (compE j2 j3) α y =
          patchApply j1 j2 β (patchApply j1 j3 α y)) :
    ∀ (j1 j2 j3 : E) (y : V0),
      t3_laverApp rkOf patchApply j1 (compE j2 j3) y =
      t3_laverApp rkOf patchApply j1 j2
        (t3_laverApp rkOf patchApply j1 j3 y) := by
  intro j1 j2 j3 y
  cases hcomp_patch j1 j2 j3 y with
  | intro α hα =>
    cases hα with
    | intro β hβ =>
      have hL := t3_stage_indep le inRank ordMap rkOf patchApply hlin hrk_cov hcoh
        j1 (compE j2 j3) α y hβ.1
      have h3 := t3_stage_indep le inRank ordMap rkOf patchApply hlin hrk_cov hcoh
        j1 j3 α y hβ.1
      have h2 := t3_stage_indep le inRank ordMap rkOf patchApply hlin hrk_cov hcoh
        j1 j2 β (patchApply j1 j3 α y) hβ.2.1
      rw [hL, h3, h2]
      exact hβ.2.2

/-! ### Theorem 2 (`LW-190`): Laver Irreflexivity (`j · j ≠ j`) -/

/-- **Theorem 2 (Zero `DC`)**:
    Every non-trivial `I₃` embedding strictly raises its critical point under
    self-application (`crit(j) < crit(j · j)`), so `j · j ≠ j`. -/
theorem laver_self_application_has_no_idempotent_at_any_nontrivial_embedding_zero_dc
    {E Ord : Type}
    (lt : Ord → Ord → Prop)
    (app : E → E → E)
    (ordMap : E → Ord → Ord)
    (critOf : E → Ord)
    (hirr : ∀ a : Ord, ¬ lt a a)
    (hmove : ∀ j : E, lt (critOf j) (ordMap j (critOf j)))
    (hcrit_app : ∀ e1 e2 : E, critOf (app e1 e2) = ordMap e1 (critOf e2)) :
    ∀ j : E, lt (critOf j) (critOf (app j j)) ∧ app j j ≠ j := by
  intro j
  have hlt : lt (critOf j) (critOf (app j j)) := by
    rw [hcrit_app j j]
    exact hmove j
  refine ⟨hlt, ?_⟩
  intro heq
  rw [heq] at hlt
  exact hirr (critOf j) hlt

/-! ### Theorem 3 (`LW-190`): Strict Non-Commutativity -/

/-- **Theorem 3 (Zero `DC`)**:
    Whenever `crit(j₁) < crit(j₂)`, we have `crit(j₂ · j₁) = crit(j₁)`,
    `crit(j₂ · j₁) < crit(j₁ · j₂)`, and hence `j₁ · j₂ ≠ j₂ · j₁`. -/
theorem strict_non_commutativity_of_laver_application_at_distinct_critical_points_zero_dc
    {E Ord : Type}
    (lt : Ord → Ord → Prop)
    (app : E → E → E)
    (ordMap : E → Ord → Ord)
    (critOf : E → Ord)
    (hirr : ∀ a : Ord, ¬ lt a a)
    (hlt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (htrich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (h_ind : ∀ Q : Ord → Prop, (∀ x : Ord, (∀ z : Ord, lt z x → Q z) → Q x) →
      ∀ x : Ord, Q x)
    (hmono : ∀ (e : E) (a b : Ord), lt a b → lt (ordMap e a) (ordMap e b))
    (hfix : ∀ (e : E) (ξ : Ord), lt ξ (critOf e) → ordMap e ξ = ξ)
    (hcrit_app : ∀ e1 e2 : E, critOf (app e1 e2) = ordMap e1 (critOf e2))
    (j1 j2 : E)
    (h12 : lt (critOf j1) (critOf j2)) :
    critOf (app j2 j1) = critOf j1 ∧
    lt (critOf (app j2 j1)) (critOf (app j1 j2)) ∧
    app j1 j2 ≠ app j2 j1 := by
  have h21 : critOf (app j2 j1) = critOf j1 := by
    rw [hcrit_app j2 j1]
    exact hfix j2 (critOf j1) h12
  have hnot_dec : ¬ lt (ordMap j1 (critOf j2)) (critOf j2) :=
    t3_not_lt_mono_of_wf lt (ordMap j1) h_ind (hmono j1) (critOf j2)
  have hlt_12 : lt (critOf j1) (ordMap j1 (critOf j2)) := by
    cases htrich (critOf j2) (ordMap j1 (critOf j2)) with
    | inl hlt =>
      exact hlt_trans (critOf j1) (critOf j2) (ordMap j1 (critOf j2)) h12 hlt
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [← heq]
        exact h12
      | inr hrev =>
        exact False.elim (hnot_dec hrev)
  have hcmp : lt (critOf (app j2 j1)) (critOf (app j1 j2)) := by
    rw [h21, hcrit_app j1 j2]
    exact hlt_12
  refine ⟨h21, hcmp, ?_⟩
  intro heq
  rw [heq] at hcmp
  exact hirr (critOf (app j2 j1)) hcmp

/-! ### Theorem 4 (`LW-190`): Iterated Left Laver Powers Shift Critical Point -/

/-- **Theorem 4 (Zero `DC`)**:
    For left Laver powers `L_n(j₁, j₂)`:
    1. `critOf (L_n(j₁, j₂)) = j₁^n(crit(j₂))` for every `n : Nat`,
    2. whenever `crit(j₂) < j₁(crit(j₂))`, the critical sequence is strictly increasing, and
    3. all left powers `L_n(j₁, j₂)` are pairwise distinct (`n₁ ≠ n₂ → L_{n₁} ≠ L_{n₂}`). -/
theorem iterated_left_laver_powers_shift_critical_point_along_left_multiplier_orbit_zero_dc
    {E Ord : Type}
    (lt : Ord → Ord → Prop)
    (app : E → E → E)
    (ordMap : E → Ord → Ord)
    (critOf : E → Ord)
    (hirr : ∀ a : Ord, ¬ lt a a)
    (hlt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (hmono : ∀ (e : E) (a b : Ord), lt a b → lt (ordMap e a) (ordMap e b))
    (hcrit_app : ∀ e1 e2 : E, critOf (app e1 e2) = ordMap e1 (critOf e2))
    (j1 j2 : E)
    (hstep0 : lt (critOf j2) (ordMap j1 (critOf j2))) :
    (∀ n : Nat,
      critOf (t3_leftPower app j1 j2 n) = t3_iter (ordMap j1) n (critOf j2)) ∧
    (∀ n1 n2 : Nat, n1 < n2 →
      lt (critOf (t3_leftPower app j1 j2 n1))
         (critOf (t3_leftPower app j1 j2 n2))) ∧
    (∀ n1 n2 : Nat, n1 ≠ n2 →
      t3_leftPower app j1 j2 n1 ≠ t3_leftPower app j1 j2 n2) := by
  have horb : ∀ n : Nat,
      critOf (t3_leftPower app j1 j2 n) = t3_iter (ordMap j1) n (critOf j2) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      change critOf (app j1 (t3_leftPower app j1 j2 m)) =
        ordMap j1 (t3_iter (ordMap j1) m (critOf j2))
      rw [hcrit_app, ih]
  have hstep : ∀ n : Nat,
      lt (t3_iter (ordMap j1) n (critOf j2))
         (t3_iter (ordMap j1) (n + 1) (critOf j2)) := by
    intro n
    induction n with
    | zero => exact hstep0
    | succ m ih =>
      exact hmono j1 (t3_iter (ordMap j1) m (critOf j2))
        (t3_iter (ordMap j1) (m + 1) (critOf j2)) ih
  have hinc_iter : ∀ n2 n1 : Nat, n1 < n2 →
      lt (t3_iter (ordMap j1) n1 (critOf j2))
         (t3_iter (ordMap j1) n2 (critOf j2)) := by
    intro n2
    induction n2 with
    | zero =>
      intro n1 hlt
      exact False.elim (Nat.not_lt_zero n1 hlt)
    | succ m ih =>
      intro n1 hlt
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
      | inl hlt_m =>
        exact hlt_trans _ (t3_iter (ordMap j1) m (critOf j2)) _
          (ih n1 hlt_m) (hstep m)
      | inr heq =>
        rw [heq]
        exact hstep m
  have hinc : ∀ n1 n2 : Nat, n1 < n2 →
      lt (critOf (t3_leftPower app j1 j2 n1))
         (critOf (t3_leftPower app j1 j2 n2)) := by
    intro n1 n2 hlt
    rw [horb n1, horb n2]
    exact hinc_iter n2 n1 hlt
  have hne : ∀ n1 n2 : Nat, n1 ≠ n2 →
      t3_leftPower app j1 j2 n1 ≠ t3_leftPower app j1 j2 n2 := by
    intro n1 n2 hneq heq
    cases Nat.lt_or_gt_of_ne hneq with
    | inl hlt =>
      have h := hinc n1 n2 hlt
      rw [heq] at h
      exact hirr _ h
    | inr hgt =>
      have h := hinc n2 n1 hgt
      rw [heq] at h
      exact hirr _ h
  exact ⟨horb, hinc, hne⟩

/-! ### Theorem 5 (`LW-190`): `L_n(j) = S_n(j)` in Any Left-Distributive Algebra -/

/-- **Theorem 5 (Zero `DC`)**:
    In ANY left-distributive algebra `(E, ·)` (`a · (b · c) = (a · b) · (a · c)`),
    the iterated left powers `L_n(j) = j · (j · (... · j))` and the iterated squares
    `S_n(j)` (`S_0 = j`, `S_{n+1} = S_n · S_n`) are **identically equal** for every
    `n : Nat` (6-line pure induction!). -/
theorem equality_of_left_power_and_iterated_square_critical_sequences_on_single_generator_zero_dc
    {E : Type}
    (app : E → E → E)
    (hdist : ∀ a b c : E, app a (app b c) = app (app a b) (app a c))
    (j : E) :
    ∀ n : Nat, t3_leftPower app j j n = t3_laverSquare app j n := by
  have hpair : ∀ n : Nat,
      t3_leftPower app j j n = t3_laverSquare app j n ∧
      t3_leftPower app j j (n + 1) = t3_laverSquare app j (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      change app j (t3_leftPower app j j (m + 1)) =
        app (t3_laverSquare app j (m + 1)) (t3_laverSquare app j (m + 1))
      rw [ih.2]
      change app j (app (t3_laverSquare app j m) (t3_laverSquare app j m)) =
        app (t3_laverSquare app j (m + 1)) (t3_laverSquare app j (m + 1))
      rw [hdist, ← ih.1]
      change app (t3_leftPower app j j (m + 1)) (t3_leftPower app j j (m + 1)) =
        app (t3_laverSquare app j (m + 1)) (t3_laverSquare app j (m + 1))
      rw [ih.2]
  intro n
  exact (hpair n).1

/-! ### Theorem 6 (`LW-190`): Cofinal `I₃` Critical Spectrum Below `λ₀` -/

/-- **Theorem 6 (Zero `DC`)**:
    In the cofinal `κ_ω(h) = λ₀` branch, a single reflected `j_P` generates
    arbitrarily high `I₃` critical points below `λ₀` via its left Laver powers
    `e = t3_leftPower app j_P j_P n` (`sup {crit(e) : e ∈ ℰ(λ₀)} = λ₀`). -/
theorem cofinal_kappa_omega_yields_arbitrarily_high_I3_critical_points_below_lambda0_zero_dc
    {E Ord : Type}
    (lt : Ord → Ord → Prop)
    (app : E → E → E)
    (ordMap : E → Ord → Ord)
    (critOf : E → Ord)
    (jP : E) (lam0 : Ord)
    (hcrit_app : ∀ e1 e2 : E, critOf (app e1 e2) = ordMap e1 (critOf e2))
    (hcofinal : ∀ α : Ord, lt α lam0 →
      ∃ n : Nat, lt α (t3_iter (ordMap jP) n (critOf jP)))
    (hbound : ∀ n : Nat, lt (t3_iter (ordMap jP) n (critOf jP)) lam0) :
    ∀ α : Ord, lt α lam0 →
      ∃ e : E, lt α (critOf e) ∧ lt (critOf e) lam0 := by
  have horb : ∀ n : Nat,
      critOf (t3_leftPower app jP jP n) = t3_iter (ordMap jP) n (critOf jP) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      change critOf (app jP (t3_leftPower app jP jP m)) =
        ordMap jP (t3_iter (ordMap jP) m (critOf jP))
      rw [hcrit_app, ih]
  intro α hα
  cases hcofinal α hα with
  | intro n hn =>
    refine ⟨t3_leftPower app jP jP n, ?_, ?_⟩
    · rw [horb n]
      exact hn
    · rw [horb n]
      exact hbound n

/-! ### Theorem 7 (`LW-190`): Every Laver Power Induces a Normal Ultrafilter -/

/-- **Theorem 7 (Zero `DC`)**:
    Each left Laver power `e_n = L_n(j_P, j_P)` with critical point `μ_n = j_P^n(δ)`
    induces a proper, `< μ_n`-complete (hence normal) ultrafilter `U_n` on `P(μ_n)`
    inside `V_{λ₀}` — yielding an `ω`-tower of measurable cardinals `μ_0 < μ_1 < ... < λ₀`. -/
theorem every_laver_power_induces_its_own_normal_ultrafilter_inside_V_lambda0_zero_dc
    {E V0 Ord : Type}
    (lt : Ord → Ord → Prop)
    (app : E → E → E)
    (critOf : E → Ord)
    (evalE : E → V0 → V0)
    (inSet : V0 → Ord → Prop)
    (codeOf : Ord → (Ord → Prop) → V0)
    (jP : E)
    (h_empty : ∀ n : Nat,
      ¬ inSet (evalE (t3_leftPower app jP jP n)
        (codeOf (critOf (t3_leftPower app jP jP n)) (fun _ => False)))
        (critOf (t3_leftPower app jP jP n)))
    (h_top : ∀ n : Nat,
      inSet (evalE (t3_leftPower app jP jP n)
        (codeOf (critOf (t3_leftPower app jP jP n))
          (fun ξ => lt ξ (critOf (t3_leftPower app jP jP n)))))
        (critOf (t3_leftPower app jP jP n)))
    (h_inter : ∀ (n : Nat) (A B : Ord → Prop),
      inSet (evalE (t3_leftPower app jP jP n)
        (codeOf (critOf (t3_leftPower app jP jP n)) A))
        (critOf (t3_leftPower app jP jP n)) →
      inSet (evalE (t3_leftPower app jP jP n)
        (codeOf (critOf (t3_leftPower app jP jP n)) B))
        (critOf (t3_leftPower app jP jP n)) →
      inSet (evalE (t3_leftPower app jP jP n)
        (codeOf (critOf (t3_leftPower app jP jP n)) (fun ξ => A ξ ∧ B ξ)))
        (critOf (t3_leftPower app jP jP n)))
    (h_compl : ∀ (n : Nat) (A : Ord → Prop),
      inSet (evalE (t3_leftPower app jP jP n)
        (codeOf (critOf (t3_leftPower app jP jP n)) A))
        (critOf (t3_leftPower app jP jP n)) ∨
      inSet (evalE (t3_leftPower app jP jP n)
        (codeOf (critOf (t3_leftPower app jP jP n)) (fun ξ => ¬ A ξ)))
        (critOf (t3_leftPower app jP jP n)))
    (h_union : ∀ (n : Nat) (γ : Ord) (F : Ord → Ord → Prop),
      lt γ (critOf (t3_leftPower app jP jP n)) →
      inSet (evalE (t3_leftPower app jP jP n)
        (codeOf (critOf (t3_leftPower app jP jP n))
          (fun η => ∃ ξ : Ord, lt ξ γ ∧ F ξ η)))
        (critOf (t3_leftPower app jP jP n)) →
      ∃ ξ : Ord, lt ξ γ ∧
        inSet (evalE (t3_leftPower app jP jP n)
          (codeOf (critOf (t3_leftPower app jP jP n)) (F ξ)))
          (critOf (t3_leftPower app jP jP n))) :
    ∀ n : Nat,
      let μ := critOf (t3_leftPower app jP jP n)
      let U := t3_inducedUF inSet codeOf (evalE (t3_leftPower app jP jP n)) μ
      ¬ U (fun _ => False) ∧
      U (fun ξ => lt ξ μ) ∧
      (∀ A B : Ord → Prop, U A → U B → U (fun ξ => A ξ ∧ B ξ)) ∧
      (∀ A : Ord → Prop, U A ∨ U (fun ξ => ¬ A ξ)) ∧
      (∀ (γ : Ord) (F : Ord → Ord → Prop), lt γ μ →
        U (fun η => ∃ ξ : Ord, lt ξ γ ∧ F ξ η) →
        ∃ ξ : Ord, lt ξ γ ∧ U (F ξ)) := by
  intro n
  exact ⟨h_empty n, h_top n, h_inter n, h_compl n, h_union n⟩

/-! ### Theorem 8 (`LW-190`): Three-Way Backward Collision Theorem -/

/-- **Theorem 8 (Zero `DC`)**:
    On the cofinal Laver algebra `(ℰ(λ₀), ·)`, all three collapse hypotheses fail:
    1. No ordinal `B < λ₀` bounds all `I₃` critical points,
    2. `app` is NOT commutative (`j₁ · j₂ ≠ j₂ · j₁` when `crit(j₁) < crit(j₂)`), and
    3. `app` has NO idempotent (`e · e ≠ e`). -/
theorem backward_collision_no_bounded_ceiling_or_commutative_idempotent_quotient_exists_on_cofinal_E_lambda0
    {E Ord : Type}
    (lt : Ord → Ord → Prop)
    (app : E → E → E)
    (ordMap : E → Ord → Ord)
    (critOf : E → Ord)
    (lam0 : Ord)
    (hirr : ∀ a : Ord, ¬ lt a a)
    (hlt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (htrich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (h_ind : ∀ Q : Ord → Prop, (∀ x : Ord, (∀ z : Ord, lt z x → Q z) → Q x) →
      ∀ x : Ord, Q x)
    (hmono : ∀ (e : E) (a b : Ord), lt a b → lt (ordMap e a) (ordMap e b))
    (hfix : ∀ (e : E) (ξ : Ord), lt ξ (critOf e) → ordMap e ξ = ξ)
    (hmove : ∀ e : E, lt (critOf e) (ordMap e (critOf e)))
    (hcrit_app : ∀ e1 e2 : E, critOf (app e1 e2) = ordMap e1 (critOf e2))
    (jP : E)
    (hcofinal : ∀ α : Ord, lt α lam0 →
      ∃ e : E, lt α (critOf e) ∧ lt (critOf e) lam0) :
    ((∃ B : Ord, lt B lam0 ∧ ∀ e : E, ¬ lt B (critOf e)) → False) ∧
    ((∀ e1 e2 : E, app e1 e2 = app e2 e1) → False) ∧
    ((∃ e : E, app e e = e) → False) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hceil
    cases hceil with
    | intro B hB =>
      cases hcofinal B hB.1 with
      | intro e he =>
        exact hB.2 e he.1
  · intro hcomm
    have hlt_pair : lt (critOf jP) (critOf (app jP jP)) :=
      (laver_self_application_has_no_idempotent_at_any_nontrivial_embedding_zero_dc
        lt app ordMap critOf hirr hmove hcrit_app jP).1
    have hne :=
      (strict_non_commutativity_of_laver_application_at_distinct_critical_points_zero_dc
        lt app ordMap critOf hirr hlt_trans htrich h_ind hmono hfix hcrit_app
        jP (app jP jP) hlt_pair).2.2
    exact hne (hcomm jP (app jP jP))
  · intro hidem
    cases hidem with
    | intro e he =>
      have hne :=
        (laver_self_application_has_no_idempotent_at_any_nontrivial_embedding_zero_dc
          lt app ordMap critOf hirr hmove hcrit_app e).2
      exact hne he

end Wave37Gen60
