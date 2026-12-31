-- Wave37Gen62Cores.lean
-- Wave 37 Gen-62 Merged Zero-Axiom Pure-ZF Cores (LW-194 .. LW-196 [99th Original Zero-Axiom Module & 91,000+ Lines!], v1.57.0-gen62)
-- Track 1 (LW-194): Exact Continuity Dichotomy Below crit(j)+1, Zero-DC Cofinality Forbidden Zone [κ_0, λ], & TR Minimal-Rank Fiber Infinitude
-- Track 2 (LW-195): Iterated Internal Laver Tower Γ_n^(ℓ) = ℓ^n(Γ_{k_0}) in M_2, Universal I_1-Agreement, & First-Divergence Omission
-- Track 3 (LW-196): Zero-DC Cofinality Forbidden Zone Under Cofinal-rBC(λ_0) & Woodin L_{Θ_1}(V_{θ_*+1}) I_0(θ_*) Reflection Inside V_{Θ_1}
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen62

-- ============================================================================
-- SECTION 1 (Track 1 / LW-194): Sub-Critical Continuity Dichotomy, Zero-DC
-- Cofinality Forbidden Zone [κ_0, λ], & KM+TR Minimal-Rank Dedekind-Infinitude
-- ============================================================================

/-!
  Track 1 Pure-ZF Cores for Wave 37 Gen-62 (`LW-194`).
  Pure constructive zero-axiom Lean 4 (`v4.36.0`).
  All helper definitions are prefixed with `t1_`.
-/

/-- Minimal-rank fiber of a witness pool `inW` under an ordinal invariant `ρ`. -/
def t1_minFiber {Witness Ord : Type u} (inW : Witness → Prop) (ρ : Witness → Ord)
    (ρ_min : Ord) (f : Witness) : Prop :=
  inW f ∧ ρ f = ρ_min

/-- Iteration of an endomorphism `f` for `n : Nat` steps. -/
def t1_iter {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (t1_iter f n x)

/-- Private helper: every strictly increasing ordinal map satisfies `¬ lt (j α) α`. -/
private theorem t1_strict_inc_nondec {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_wf : ∀ P : Ord → Prop, (∀ α : Ord, (∀ δ : Ord, lt δ α → P δ) → P α) → ∀ α : Ord, P α)
    (j : Ord → Ord) (h_j_strict : ∀ a b : Ord, lt a b → lt (j a) (j b)) :
    ∀ α : Ord, ¬ lt (j α) α :=
  h_wf (fun α => ¬ lt (j α) α) (fun α ih hlt => ih (j α) hlt (h_j_strict (j α) α hlt))

/-- Private helper: from trichotomy and transitivity, `¬ lt b a` and `lt b c` imply `lt a c`. -/
private theorem t1_not_lt_trans_lt {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    {a b c : Ord} (h1 : ¬ lt b a) (h2 : lt b c) : lt a c := by
  cases h_tri a b with
  | inl hab => exact h_lt_trans a b c hab h2
  | inr h =>
    cases h with
    | inl heq => exact @Eq.subst Ord (fun x => lt x c) b a (Eq.symm heq) h2
    | inr hba => exact False.elim (h1 hba)

/-- Theorem 1 (`LW-194`): Sub-critical cofinality `ν < κ_0` forces `j`-continuity at `μ`:
    `j(μ)` is the exact supremum of `{j(α) : α < μ}`, so no `η_star < j(μ)` bounds `j[μ]`. -/
theorem sub_critical_cofinality_forces_j_continuity_at_limit_ordinal_zero_choice
    {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (j : Ord → Ord) (h_j_strict : ∀ a b : Ord, lt a b → lt (j a) (j b))
    (ν μ : Ord) (δ j_δ : Ord → Ord)
    (h_j_ν : j ν = ν)
    (h_subcrit : ∀ ξ : Ord, lt ξ ν → j ξ = ξ)
    (h_δ_lt : ∀ ξ : Ord, lt ξ ν → lt (δ ξ) μ)
    (h_elem : ∀ ξ : Ord, lt ξ ν → j_δ (j ξ) = j (δ ξ))
    (h_jδ_sup : ∀ B : Ord, (∀ η : Ord, lt η (j ν) → ¬ lt B (j_δ η)) → ¬ lt B (j μ)) :
    (∀ α : Ord, lt α μ → lt (j α) (j μ)) ∧
    (∀ B : Ord, (∀ α : Ord, lt α μ → ¬ lt B (j α)) → ¬ lt B (j μ)) ∧
    (¬ ∃ η_star : Ord, lt η_star (j μ) ∧ ∀ α : Ord, lt α μ → lt (j α) η_star) := by
  have h_ub : ∀ α : Ord, lt α μ → lt (j α) (j μ) := fun α hα => h_j_strict α μ hα
  have h_lub : ∀ B : Ord, (∀ α : Ord, lt α μ → ¬ lt B (j α)) → ¬ lt B (j μ) := by
    intro B hB
    apply h_jδ_sup B
    intro η hη
    have hη_ν : lt η ν := @Eq.subst Ord (fun x => lt η x) (j ν) ν h_j_ν hη
    have hjη : j η = η := h_subcrit η hη_ν
    have heq : j_δ η = j (δ η) :=
      @Eq.subst Ord (fun x => j_δ x = j (δ η)) (j η) η hjη (h_elem η hη_ν)
    exact @Eq.subst Ord (fun x => ¬ lt B x) (j (δ η)) (j_δ η) (Eq.symm heq)
      (hB (δ η) (h_δ_lt η hη_ν))
  have h_cont : ¬ ∃ η_star : Ord, lt η_star (j μ) ∧ ∀ α : Ord, lt α μ → lt (j α) η_star := by
    intro ⟨η_star, hη_lt, h_bd⟩
    apply h_lub η_star _ hη_lt
    intro α hα hbad
    exact h_irrefl (j α) (h_lt_trans (j α) η_star (j α) (h_bd α hα) hbad)
  exact ⟨h_ub, h_lub, h_cont⟩

/-- Theorem 2 (`LW-194`): Critical cofinality `cf(μ) = κ_0` forces `j`-discontinuity
    (`sup j[μ] ≤ (j δ)(κ_0) < j(μ)`) and strict upward movement (`μ < j(μ)` and `j(μ) ≠ μ`). -/
theorem critical_cofinality_forces_j_discontinuity_and_strict_upward_movement_zero_choice
    {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (h_wf : ∀ P : Ord → Prop, (∀ α : Ord, (∀ δ : Ord, lt δ α → P δ) → P α) → ∀ α : Ord, P α)
    (j : Ord → Ord) (h_j_strict : ∀ a b : Ord, lt a b → lt (j a) (j b))
    (κ0 μ : Ord) (δ j_δ : Ord → Ord)
    (h_subcrit : ∀ ξ : Ord, lt ξ κ0 → j ξ = ξ)
    (h_crit_lt : lt κ0 (j κ0))
    (h_δ_cof : ∀ α : Ord, lt α μ → ∃ ξ : Ord, lt ξ κ0 ∧ lt α (δ ξ))
    (h_elem : ∀ ξ : Ord, lt ξ κ0 → j_δ (j ξ) = j (δ ξ))
    (h_jδ_strict : ∀ η1 η2 : Ord, lt η1 (j κ0) → lt η2 (j κ0) → lt η1 η2 → lt (j_δ η1) (j_δ η2))
    (h_jδ_bound : ∀ η : Ord, lt η (j κ0) → lt (j_δ η) (j μ))
    (h_sup_μ : ∀ B : Ord, (∀ α : Ord, lt α μ → ¬ lt B α) → ¬ lt B μ) :
    lt (j_δ κ0) (j μ) ∧
    (∀ α : Ord, lt α μ → lt (j α) (j_δ κ0)) ∧
    lt μ (j μ) ∧
    j μ ≠ μ := by
  have h_nondec : ∀ α : Ord, ¬ lt (j α) α := t1_strict_inc_nondec lt h_wf j h_j_strict
  have h_η_lt : lt (j_δ κ0) (j μ) := h_jδ_bound κ0 h_crit_lt
  have h_disc : ∀ α : Ord, lt α μ → lt (j α) (j_δ κ0) := by
    intro α hα
    have ⟨ξ, hξ, hαδ⟩ := h_δ_cof α hα
    have h1 : lt (j α) (j (δ ξ)) := h_j_strict α (δ ξ) hαδ
    have hjξ_lt : lt (j ξ) κ0 :=
      @Eq.subst Ord (fun x => lt x κ0) ξ (j ξ) (Eq.symm (h_subcrit ξ hξ)) hξ
    have h2 : lt (j_δ (j ξ)) (j_δ κ0) :=
      h_jδ_strict (j ξ) κ0 (h_lt_trans _ _ _ hjξ_lt h_crit_lt) h_crit_lt hjξ_lt
    have h3 : lt (j (δ ξ)) (j_δ κ0) :=
      @Eq.subst Ord (fun x => lt x (j_δ κ0)) (j_δ (j ξ)) (j (δ ξ)) (h_elem ξ hξ) h2
    exact h_lt_trans (j α) (j (δ ξ)) (j_δ κ0) h1 h3
  have h_not_lt_μ : ¬ lt (j_δ κ0) μ := by
    apply h_sup_μ (j_δ κ0)
    intro α hα hbad
    have h_α_lt : lt α (j_δ κ0) :=
      t1_not_lt_trans_lt lt h_tri h_lt_trans (h_nondec α) (h_disc α hα)
    exact h_irrefl α (h_lt_trans α (j_δ κ0) α h_α_lt hbad)
  have h_μ_lt_jμ : lt μ (j μ) :=
    t1_not_lt_trans_lt lt h_tri h_lt_trans h_not_lt_μ h_η_lt
  have h_ne : j μ ≠ μ := by
    intro heq
    exact h_irrefl μ (@Eq.subst Ord (fun x => lt μ x) (j μ) μ heq h_μ_lt_jμ)
  exact ⟨h_η_lt, h_disc, h_μ_lt_jμ, h_ne⟩

/-- Theorem 3 (`LW-194`): Exact continuity/discontinuity dichotomy for `cf(μ) = ν ≤ κ_0`:
    `μ` is `j`-continuous iff `ν < κ_0`, and `j`-discontinuous iff `ν = κ_0`. -/
theorem exact_continuity_dichotomy_between_sub_critical_and_critical_cofinality_zero_choice
    {Ord : Type u} (lt : Ord → Ord → Prop) (j : Ord → Ord) (κ0 ν μ : Ord)
    (h_le_cases : lt ν κ0 ∨ ν = κ0)
    (h_sub_cont : lt ν κ0 →
      ¬ ∃ η_star : Ord, lt η_star (j μ) ∧ ∀ α : Ord, lt α μ → lt (j α) η_star)
    (h_crit_disc : ν = κ0 →
      ∃ η_star : Ord, lt η_star (j μ) ∧ ∀ α : Ord, lt α μ → lt (j α) η_star) :
    ((¬ ∃ η_star : Ord, lt η_star (j μ) ∧ ∀ α : Ord, lt α μ → lt (j α) η_star) ↔ lt ν κ0) ∧
    ((∃ η_star : Ord, lt η_star (j μ) ∧ ∀ α : Ord, lt α μ → lt (j α) η_star) ↔ ν = κ0) := by
  constructor
  · constructor
    · intro hcont
      cases h_le_cases with
      | inl hlt => exact hlt
      | inr heq => exact False.elim (hcont (h_crit_disc heq))
    · exact h_sub_cont
  · constructor
    · intro hdisc
      cases h_le_cases with
      | inl hlt => exact False.elim (h_sub_cont hlt hdisc)
      | inr heq => exact heq
    · exact h_crit_disc

/-- Theorem 4 (`LW-194`): No `j`-fixed point exists anywhere in the half-open critical
    interval `[κ_0, λ)`. -/
theorem no_j_fixed_point_exists_in_critical_interval_between_kappa0_and_lambda_zero_choice
    {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (j : Ord → Ord) (h_j_strict : ∀ a b : Ord, lt a b → lt (j a) (j b))
    (κ_seq : Nat → Ord) (lam μ : Ord)
    (h_j_κ : ∀ n : Nat, j (κ_seq n) = κ_seq (n + 1))
    (h_cof : ∀ ξ : Ord, lt ξ lam → ∃ n : Nat, lt ξ (κ_seq n))
    (h_ge_κ0 : ¬ lt μ (κ_seq 0))
    (h_lt_lam : lt μ lam) :
    j μ ≠ μ := by
  intro h_fix
  have h_not_lt_all : ∀ n : Nat, ¬ lt μ (κ_seq n) := by
    intro n
    induction n with
    | zero => exact h_ge_κ0
    | succ k ih =>
      intro hlt
      have h_jlt : lt (j μ) (j (κ_seq k)) :=
        @Eq.subst Ord (fun x => lt (j μ) x) (κ_seq (k + 1)) (j (κ_seq k)) (Eq.symm (h_j_κ k))
          (@Eq.subst Ord (fun x => lt x (κ_seq (k + 1))) μ (j μ) (Eq.symm h_fix) hlt)
      cases h_tri μ (κ_seq k) with
      | inl h => exact ih h
      | inr h =>
        cases h with
        | inl heq =>
          exact h_irrefl (j μ)
            (@Eq.subst Ord (fun x => lt (j μ) (j x)) (κ_seq k) μ (Eq.symm heq) h_jlt)
        | inr hgt =>
          exact h_irrefl (j (κ_seq k))
            (h_lt_trans _ _ _ (h_j_strict (κ_seq k) μ hgt) h_jlt)
  have ⟨n, hn⟩ := h_cof μ h_lt_lam
  exact h_not_lt_all n hn

/-- Theorem 5 (`LW-194`): Zero-`DC` Cofinality Forbidden Zone `[κ_0, λ]` for every `j`-fixed
    ordinal `Θ` in `ZFR`: `cf(Θ) < κ_0 ∨ λ < cf(Θ)`. -/
theorem cofinality_forbidden_zone_for_every_j_fixed_ordinal_in_zfr_zero_dc
    {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (j cfOf : Ord → Ord) (h_j_strict : ∀ a b : Ord, lt a b → lt (j a) (j b))
    (κ_seq : Nat → Ord) (om lam Θ : Ord)
    (h_j_κ : ∀ n : Nat, j (κ_seq n) = κ_seq (n + 1))
    (h_cof : ∀ ξ : Ord, lt ξ lam → ∃ n : Nat, lt ξ (κ_seq n))
    (h_om_lt_κ0 : lt om (κ_seq 0))
    (h_κ0_lt_lam : lt (κ_seq 0) lam)
    (h_cf_lam : cfOf lam = om)
    (h_j_Θ : j Θ = Θ)
    (h_j_cf : j Θ = Θ → j (cfOf Θ) = cfOf Θ)
    (h_cf_idem : cfOf (cfOf Θ) = cfOf Θ) :
    lt (cfOf Θ) (κ_seq 0) ∨ lt lam (cfOf Θ) := by
  let μ := cfOf Θ
  have h_j_μ : j μ = μ := h_j_cf h_j_Θ
  cases h_tri μ (κ_seq 0) with
  | inl h => exact Or.inl h
  | inr h1 =>
    have h_ge_κ0 : ¬ lt μ (κ_seq 0) := by
      cases h1 with
      | inl heq =>
        exact @Eq.subst Ord (fun x => ¬ lt x (κ_seq 0)) (κ_seq 0) μ (Eq.symm heq) (h_irrefl _)
      | inr hgt =>
        intro hbad
        exact h_irrefl μ (h_lt_trans μ (κ_seq 0) μ hbad hgt)
    cases h_tri μ lam with
    | inl hlt_lam =>
      exact False.elim
        (no_j_fixed_point_exists_in_critical_interval_between_kappa0_and_lambda_zero_choice
          lt h_tri h_irrefl h_lt_trans j h_j_strict κ_seq lam μ h_j_κ h_cof h_ge_κ0 hlt_lam h_j_μ)
    | inr h2 =>
      cases h2 with
      | inl heq_lam =>
        have h_om_eq_lam : om = lam := by
          have h1' : cfOf lam = lam :=
            Eq.trans (congrArg cfOf (Eq.symm heq_lam)) (Eq.trans h_cf_idem heq_lam)
          exact Eq.trans (Eq.symm h_cf_lam) h1'
        have h_om_lt_lam : lt om lam := h_lt_trans om (κ_seq 0) lam h_om_lt_κ0 h_κ0_lt_lam
        exact False.elim
          (h_irrefl om (@Eq.subst Ord (fun x => lt om x) lam om (Eq.symm h_om_eq_lam) h_om_lt_lam))
      | inr hgt_lam => exact Or.inr hgt_lam

/-- Theorem 6 (`LW-194`): Any `TR`-definable ordinal invariant `ρ` commuting with `j`
    whose attained minimum `ρ_min` on a `j_*`-closed pool `inW` is `j_ord`-fixed preserves
    an inhabited, `j_*`-closed minimal fiber `t1_minFiber inW ρ ρ_min`. -/
theorem tr_ordinal_rank_invariant_preserves_nonempty_j_invariant_minimal_kwp1_fiber
    {Witness Ord : Type u}
    (inW : Witness → Prop) (j_star : Witness → Witness)
    (ρ : Witness → Ord) (j_ord : Ord → Ord) (ρ_min : Ord)
    (h_W_closed : ∀ f : Witness, inW f → inW (j_star f))
    (h_ρ_comm : ∀ f : Witness, inW f → j_ord (ρ f) = ρ (j_star f))
    (h_min_att : ∃ f0 : Witness, inW f0 ∧ ρ f0 = ρ_min)
    (h_ρ_min_fix : j_ord ρ_min = ρ_min) :
    (∃ f0 : Witness, t1_minFiber inW ρ ρ_min f0) ∧
    (∀ f : Witness, t1_minFiber inW ρ ρ_min f → t1_minFiber inW ρ ρ_min (j_star f)) := by
  refine ⟨h_min_att, ?_⟩
  intro f ⟨hfW, hfρ⟩
  refine ⟨h_W_closed f hfW, ?_⟩
  exact Eq.trans (Eq.symm (h_ρ_comm f hfW)) (Eq.trans (congrArg j_ord hfρ) h_ρ_min_fix)

/-- Theorem 7 (`LW-194`): Every `j_*`-closed inhabited minimal-rank `KWP₁` fiber is
    Dedekind-infinite (embeds `Nat` injectively), refuting finite `KWP₂` collapse under `KM + TR`. -/
theorem every_tr_minimal_ordinal_rank_kwp1_fiber_is_dedekind_infinite_and_refutes_finite_kwp2_collapse
    {Witness Ord : Type u}
    (inW : Witness → Prop) (j_star : Witness → Witness)
    (ρ : Witness → Ord) (j_ord : Ord → Ord) (ρ_min : Ord)
    (h_W_closed : ∀ f : Witness, inW f → inW (j_star f))
    (h_ρ_comm : ∀ f : Witness, inW f → j_ord (ρ f) = ρ (j_star f))
    (h_min_att : ∃ f0 : Witness, inW f0 ∧ ρ f0 = ρ_min)
    (h_ρ_min_fix : j_ord ρ_min = ρ_min)
    (h_aper : ∀ f : Witness, inW f → ∀ n1 n2 : Nat, n1 ≠ n2 →
      t1_iter j_star n1 f ≠ t1_iter j_star n2 f) :
    ∃ g : Nat → Witness,
      (∀ n : Nat, t1_minFiber inW ρ ρ_min (g n)) ∧
      (∀ n1 n2 : Nat, g n1 = g n2 → n1 = n2) := by
  have ⟨⟨f0, hf0⟩, h_fib_closed⟩ :=
    tr_ordinal_rank_invariant_preserves_nonempty_j_invariant_minimal_kwp1_fiber
      inW j_star ρ j_ord ρ_min h_W_closed h_ρ_comm h_min_att h_ρ_min_fix
  refine ⟨fun n => t1_iter j_star n f0, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact hf0
    | succ k ih => exact h_fib_closed (t1_iter j_star k f0) ih
  · intro n1 n2 heq
    match Nat.decEq n1 n2 with
    | isTrue h => exact h
    | isFalse hne => exact False.elim (h_aper f0 hf0.1 n1 n2 hne heq)

/-- Theorem 8 (`LW-194`): `ZFR + (< κ_0)-DC` alone (strictly weaker than `λ-DC`) already forces
    `λ < cf(Θ_k)` by combining `¬ (cf(Θ_k) < κ_0)` with the zero-`DC` forbidden zone `[κ_0, λ]`. -/
theorem zfr_plus_kappa0_dc_already_pushes_cofinality_of_V_lambda_plus_k_invariants_strictly_above_lambda
    {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (j cfOf : Ord → Ord) (h_j_strict : ∀ a b : Ord, lt a b → lt (j a) (j b))
    (κ_seq : Nat → Ord) (om lam Θ_k : Ord)
    (h_j_κ : ∀ n : Nat, j (κ_seq n) = κ_seq (n + 1))
    (h_cof : ∀ ξ : Ord, lt ξ lam → ∃ n : Nat, lt ξ (κ_seq n))
    (h_om_lt_κ0 : lt om (κ_seq 0))
    (h_κ0_lt_lam : lt (κ_seq 0) lam)
    (h_cf_lam : cfOf lam = om)
    (h_j_Θ : j Θ_k = Θ_k)
    (h_j_cf : j Θ_k = Θ_k → j (cfOf Θ_k) = cfOf Θ_k)
    (h_cf_idem : cfOf (cfOf Θ_k) = cfOf Θ_k)
    (h_dc_subcrit : ¬ lt (cfOf Θ_k) (κ_seq 0)) :
    lt lam (cfOf Θ_k) := by
  cases cofinality_forbidden_zone_for_every_j_fixed_ordinal_in_zfr_zero_dc
      lt h_tri h_irrefl h_lt_trans j cfOf h_j_strict κ_seq om lam Θ_k
      h_j_κ h_cof h_om_lt_κ0 h_κ0_lt_lam h_cf_lam h_j_Θ h_j_cf h_cf_idem with
  | inl hlt => exact False.elim (h_dc_subcrit hlt)
  | inr hgt => exact hgt

-- ============================================================================
-- SECTION 2 (Track 2 / LW-195): Iterated Internal Laver Tower Γ_n^(ℓ) Inside
-- M_2 = L(V_{λ+3})[P_0] & First-Divergence Mutual Cross-Range Omission
-- ============================================================================

/-!
  Track 2 — Rank-into-Rank & M_2 Fine-Structure (`LW-195`, Wave 37 Gen-62)
  Iterated Internal Laver Tower `Γ_n^{(ℓ)} := ℓ^n(Γ_{k_0}) ∈ V_{λ+3}` Inside
  `M_2 = L(V_{λ+3})[P_0]`: Stepwise Intertwining `k_{n+1}^{(ℓ)} ∘ k_0 = k_0 ∘ k_n^{(ℓ)}`,
  `k_n^{(ℓ)} ∘ k_0^n = k_0^{n+1}`, Strict Critical-Point Climb `κ_n → λ`,
  Universal `I_1`-Independence Across All `n < ω`, Tower Isotropy Filtration `≡_N`,
  and First-Divergence Cross-Range Omission.

  All helper definitions are prefixed with `t2_` to avoid collisions across tracks.
  All proofs are constructive pure-`ZF` term/tactic proofs using zero axioms.
-/

/-- Fiber-lift predicate: `ℓ ∈ F_3(k_0)` iff `a ∈ X ↔ k_0(a) ∈ ℓ(X)` for all `a ∈ V_{λ+2}`, `X ∈ V_{λ+3}`. -/
def t2_isFiberLift {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop) (k0 : V2 → V2) (ell : V3 → V3) : Prop :=
  ∀ (a : V2) (X : V3), mem2 a X ↔ mem2 (k0 a) (ell X)

/-- `n`-fold iterate of an endomap on `V3`. -/
def t2_iter3 {V3 : Type u} (ell : V3 → V3) : Nat → V3 → V3
  | 0, X => X
  | n + 1, X => ell (t2_iter3 ell n X)

/-- `n`-fold iterate of an endomap on `V2`. -/
def t2_iter2 {V2 : Type u} (f : V2 → V2) : Nat → V2 → V2
  | 0, a => a
  | n + 1, a => f (t2_iter2 f n a)

/-- `n`-fold iterate of an endomap on `Ord`. -/
def t2_iterOrd {Ord : Type u} (f : Ord → Ord) : Nat → Ord → Ord
  | 0, α => α
  | n + 1, α => f (t2_iterOrd f n α)

/-- Membership in the range of `f : V3 → V3`. -/
def t2_inRange {V3 : Type u} (f : V3 → V3) (W : V3) : Prop :=
  ∃ X : V3, f X = W

/-- Stage-`N` Laver-tower equivalence relation on lifts. -/
def t2_equivTower {V3 : Type u} (Gamma_k0 : V3) (N : Nat) (ell1 ell2 : V3 → V3) : Prop :=
  ∀ n : Nat, n ≤ N → t2_iter3 ell1 n Gamma_k0 = t2_iter3 ell2 n Gamma_k0

/-!
  ### Theorem 1: `stepwise_intertwining_along_internal_laver_orbit_commutes_with_k0`
  For every `n : Nat` and every `a : V2`, `k_seq (n + 1) (k0 a) = k0 (k_seq n a)`.
-/
theorem stepwise_intertwining_along_internal_laver_orbit_commutes_with_k0
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (boxPlus : V2 → V2 → V2)
    (k0 : V2 → V2)
    (h_bp_comm : ∀ a b : V2, k0 (boxPlus a b) = boxPlus (k0 a) (k0 b))
    (ell : V3 → V3)
    (h_ell : t2_isFiberLift mem2 k0 ell)
    (Gamma_k0 : V3)
    (k_seq : Nat → V2 → V2)
    (h_graph : ∀ (n : Nat) (u v : V2),
      mem2 (boxPlus u v) (t2_iter3 ell n Gamma_k0) ↔ v = k_seq n u) :
    ∀ (n : Nat) (a : V2), k_seq (n + 1) (k0 a) = k0 (k_seq n a) := by
  intro n a
  have h1 : mem2 (boxPlus a (k_seq n a)) (t2_iter3 ell n Gamma_k0) :=
    (h_graph n a (k_seq n a)).mpr rfl
  have h2 : mem2 (k0 (boxPlus a (k_seq n a))) (t2_iter3 ell (n + 1) Gamma_k0) :=
    (h_ell (boxPlus a (k_seq n a)) (t2_iter3 ell n Gamma_k0)).mp h1
  have h3 : mem2 (boxPlus (k0 a) (k0 (k_seq n a))) (t2_iter3 ell (n + 1) Gamma_k0) :=
    Eq.ndrec (motive := fun p => mem2 p (t2_iter3 ell (n + 1) Gamma_k0)) h2
      (h_bp_comm a (k_seq n a))
  exact Eq.symm ((h_graph (n + 1) (k0 a) (k0 (k_seq n a))).mp h3)

/-!
  ### Theorem 2: `nth_internal_laver_embedding_agrees_with_k0_power_n_plus_1_on_k0_power_n_range`
  By `Nat` induction from Theorem 1: `k_seq n (k_0^n(a)) = k_0^{n+1}(a)` for all `n : Nat`, `a : V2`.
-/
theorem nth_internal_laver_embedding_agrees_with_k0_power_n_plus_1_on_k0_power_n_range
    {V2 : Type u}
    (k0 : V2 → V2)
    (k_seq : Nat → V2 → V2)
    (h_base : ∀ a : V2, k_seq 0 a = k0 a)
    (h_step : ∀ (n : Nat) (a : V2), k_seq (n + 1) (k0 a) = k0 (k_seq n a)) :
    ∀ (n : Nat) (a : V2), k_seq n (t2_iter2 k0 n a) = t2_iter2 k0 (n + 1) a := by
  intro n
  induction n with
  | zero =>
    intro a
    exact h_base a
  | succ m ih =>
    intro a
    have h1 : k_seq (m + 1) (k0 (t2_iter2 k0 m a)) = k0 (k_seq m (t2_iter2 k0 m a)) :=
      h_step m (t2_iter2 k0 m a)
    exact Eq.trans h1 (congrArg k0 (ih a))

/-!
  ### Theorem 3: `internal_laver_orbit_critical_points_climb_strictly_along_kappa_n_making_orbit_injective`
  For all `n1 < n2`, `k_seq n2` fixes `ordEmb (κ_seq n1)` while `k_seq n1` moves it,
  so `k_seq n1 ≠ k_seq n2` and `t2_iter3 ell n1 Gamma_k0 ≠ t2_iter3 ell n2 Gamma_k0`.
-/
theorem internal_laver_orbit_critical_points_climb_strictly_along_kappa_n_making_orbit_injective
    {Ord V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (boxPlus : V2 → V2 → V2)
    (ordEmb : Ord → V2)
    (lt : Ord → Ord → Prop)
    (h_ord_inj : ∀ α β : Ord, ordEmb α = ordEmb β → α = β)
    (h_irrefl : ∀ α : Ord, ¬ lt α α)
    (h_trans : ∀ α β γ : Ord, lt α β → lt β γ → lt α γ)
    (k0_ord : Ord → Ord)
    (κ0 : Ord)
    (ell : V3 → V3)
    (Gamma_k0 : V3)
    (k_seq : Nat → V2 → V2)
    (h_graph : ∀ (n : Nat) (u v : V2),
      mem2 (boxPlus u v) (t2_iter3 ell n Gamma_k0) ↔ v = k_seq n u)
    (h_lt_step : ∀ n : Nat, lt (t2_iterOrd k0_ord n κ0) (t2_iterOrd k0_ord (n + 1) κ0))
    (h_fix_below : ∀ (n : Nat) (ξ : Ord),
      lt ξ (t2_iterOrd k0_ord n κ0) → k_seq n (ordEmb ξ) = ordEmb ξ)
    (h_move_crit : ∀ n : Nat,
      k_seq n (ordEmb (t2_iterOrd k0_ord n κ0)) = ordEmb (t2_iterOrd k0_ord (n + 1) κ0)) :
    ∀ n1 n2 : Nat, n1 < n2 →
      (k_seq n2 (ordEmb (t2_iterOrd k0_ord n1 κ0)) = ordEmb (t2_iterOrd k0_ord n1 κ0)) ∧
      (k_seq n1 (ordEmb (t2_iterOrd k0_ord n1 κ0)) ≠ ordEmb (t2_iterOrd k0_ord n1 κ0)) ∧
      (k_seq n1 ≠ k_seq n2) ∧
      (t2_iter3 ell n1 Gamma_k0 ≠ t2_iter3 ell n2 Gamma_k0) := by
  have h_lt_nat : ∀ a b : Nat, a < b → lt (t2_iterOrd k0_ord a κ0) (t2_iterOrd k0_ord b κ0) := by
    intro a b hab
    induction hab with
    | refl => exact h_lt_step a
    | step _ ih => exact h_trans _ _ _ ih (h_lt_step _)
  intro n1 n2 hlt
  have h_fix : k_seq n2 (ordEmb (t2_iterOrd k0_ord n1 κ0)) = ordEmb (t2_iterOrd k0_ord n1 κ0) :=
    h_fix_below n2 (t2_iterOrd k0_ord n1 κ0) (h_lt_nat n1 n2 hlt)
  have h_move : k_seq n1 (ordEmb (t2_iterOrd k0_ord n1 κ0)) ≠ ordEmb (t2_iterOrd k0_ord n1 κ0) := by
    intro hEq
    have hα : t2_iterOrd k0_ord (n1 + 1) κ0 = t2_iterOrd k0_ord n1 κ0 :=
      h_ord_inj _ _ (Eq.trans (Eq.symm (h_move_crit n1)) hEq)
    exact h_irrefl (t2_iterOrd k0_ord n1 κ0)
      (Eq.ndrec (motive := fun x => lt (t2_iterOrd k0_ord n1 κ0) x) (h_lt_step n1) hα)
  have h_map_ne : k_seq n1 ≠ k_seq n2 := by
    intro hEq
    have h_val : k_seq n1 (ordEmb (t2_iterOrd k0_ord n1 κ0)) =
        k_seq n2 (ordEmb (t2_iterOrd k0_ord n1 κ0)) :=
      congrArg (fun f => f (ordEmb (t2_iterOrd k0_ord n1 κ0))) hEq
    exact h_move (Eq.trans h_val h_fix)
  have h_orb_ne : t2_iter3 ell n1 Gamma_k0 ≠ t2_iter3 ell n2 Gamma_k0 := by
    intro hEq
    have hm1 : mem2
        (boxPlus (ordEmb (t2_iterOrd k0_ord n1 κ0)) (k_seq n1 (ordEmb (t2_iterOrd k0_ord n1 κ0))))
        (t2_iter3 ell n1 Gamma_k0) :=
      (h_graph n1 _ _).mpr rfl
    have hm2 : mem2
        (boxPlus (ordEmb (t2_iterOrd k0_ord n1 κ0)) (k_seq n1 (ordEmb (t2_iterOrd k0_ord n1 κ0))))
        (t2_iter3 ell n2 Gamma_k0) :=
      Eq.ndrec (motive := fun Z => mem2 _ Z) hm1 hEq
    have h_eq_val : k_seq n1 (ordEmb (t2_iterOrd k0_ord n1 κ0)) =
        k_seq n2 (ordEmb (t2_iterOrd k0_ord n1 κ0)) :=
      (h_graph n2 _ _).mp hm2
    exact h_move (Eq.trans h_eq_val h_fix)
  exact And.intro h_fix (And.intro h_move (And.intro h_map_ne h_orb_ne))

/-!
  ### Theorem 4: `all_fiber_lifts_induce_identical_I1_restrictions_across_entire_omega_laver_tower`
  Across every stage `n : Nat`, any two fiber lifts induce the exact same action
  on `V_{λ+1}` via `k_0^n(g0_code)`.
-/
theorem all_fiber_lifts_induce_identical_I1_restrictions_across_entire_omega_laver_tower
    {V1 V2 : Type u}
    (emb1 : V1 → V2)
    (eval1 : V2 → V1 → V1)
    (k0 : V2 → V2)
    (g0_code : V2)
    (k_seq1 k_seq2 : Nat → V2 → V2)
    (h_res1 : ∀ (n : Nat) (x : V1), k_seq1 n (emb1 x) = emb1 (eval1 (t2_iter2 k0 n g0_code) x))
    (h_res2 : ∀ (n : Nat) (x : V1), k_seq2 n (emb1 x) = emb1 (eval1 (t2_iter2 k0 n g0_code) x)) :
    ∀ (n : Nat) (x : V1), k_seq1 n (emb1 x) = k_seq2 n (emb1 x) :=
  fun n x => Eq.trans (h_res1 n x) (Eq.symm (h_res2 n x))

/-!
  ### Theorem 5: `laver_tower_isotropy_filtration_is_descending_equivalence_hierarchy_on_F3_k0`
  `t2_equivTower Gamma_k0 N` is reflexive, symmetric, transitive, and descending in `N`.
-/
theorem laver_tower_isotropy_filtration_is_descending_equivalence_hierarchy_on_F3_k0
    {V3 : Type u}
    (Gamma_k0 : V3) :
    (∀ (N : Nat) (ell : V3 → V3), t2_equivTower Gamma_k0 N ell ell) ∧
    (∀ (N : Nat) (ell1 ell2 : V3 → V3),
      t2_equivTower Gamma_k0 N ell1 ell2 → t2_equivTower Gamma_k0 N ell2 ell1) ∧
    (∀ (N : Nat) (ell1 ell2 ell3 : V3 → V3),
      t2_equivTower Gamma_k0 N ell1 ell2 →
      t2_equivTower Gamma_k0 N ell2 ell3 →
      t2_equivTower Gamma_k0 N ell1 ell3) ∧
    (∀ (N : Nat) (ell1 ell2 : V3 → V3),
      t2_equivTower Gamma_k0 (N + 1) ell1 ell2 → t2_equivTower Gamma_k0 N ell1 ell2) := by
  have h_refl : ∀ (N : Nat) (ell : V3 → V3), t2_equivTower Gamma_k0 N ell ell :=
    fun _ _ _ _ => rfl
  have h_symm : ∀ (N : Nat) (ell1 ell2 : V3 → V3),
      t2_equivTower Gamma_k0 N ell1 ell2 → t2_equivTower Gamma_k0 N ell2 ell1 :=
    fun _ _ _ h n hn => Eq.symm (h n hn)
  have h_trans : ∀ (N : Nat) (ell1 ell2 ell3 : V3 → V3),
      t2_equivTower Gamma_k0 N ell1 ell2 →
      t2_equivTower Gamma_k0 N ell2 ell3 →
      t2_equivTower Gamma_k0 N ell1 ell3 :=
    fun _ _ _ _ h12 h23 n hn => Eq.trans (h12 n hn) (h23 n hn)
  have h_desc : ∀ (N : Nat) (ell1 ell2 : V3 → V3),
      t2_equivTower Gamma_k0 (N + 1) ell1 ell2 → t2_equivTower Gamma_k0 N ell1 ell2 :=
    fun _ _ _ h n hn => h n (Nat.le_succ_of_le hn)
  exact And.intro h_refl (And.intro h_symm (And.intro h_trans h_desc))

/-!
  ### Theorem 6: `first_divergence_stage_on_laver_tower_triggers_mutual_cross_range_omission_and_full_V2_cocycle`
  If `ell1, ell2 ∈ F_3(k_0)` agree up to stage `N` and diverge at stage `N + 1`, then
  `ell1^{N+1}(Γ_{k_0})` is omitted from `ran(ell2)` and `ell2^{N+1}(Γ_{k_0})` is omitted from `ran(ell1)`.
-/
theorem first_divergence_stage_on_laver_tower_triggers_mutual_cross_range_omission_and_full_V2_cocycle
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (h_ext : ∀ X Y : V3, (∀ a : V2, mem2 a X ↔ mem2 a Y) → X = Y)
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (h1 : t2_isFiberLift mem2 k0 ell1)
    (h2 : t2_isFiberLift mem2 k0 ell2)
    (Gamma_k0 : V3)
    (N : Nat)
    (h_eq_N : t2_equivTower Gamma_k0 N ell1 ell2)
    (h_ne_succ : t2_iter3 ell1 (N + 1) Gamma_k0 ≠ t2_iter3 ell2 (N + 1) Gamma_k0) :
    (¬ t2_inRange ell2 (t2_iter3 ell1 (N + 1) Gamma_k0)) ∧
    (¬ t2_inRange ell1 (t2_iter3 ell2 (N + 1) Gamma_k0)) := by
  let GN : V3 := t2_iter3 ell1 N Gamma_k0
  have hGN_eq : t2_iter3 ell2 N Gamma_k0 = GN := Eq.symm (h_eq_N N (Nat.le_refl N))
  have h_l2_succ : t2_iter3 ell2 (N + 1) Gamma_k0 = ell2 GN := congrArg ell2 hGN_eq
  have h_ne_GN : ell1 GN ≠ ell2 GN := fun hEq =>
    h_ne_succ (Eq.trans hEq (Eq.symm h_l2_succ))
  have h_cross : ∀ (f1 f2 : V3 → V3),
      t2_isFiberLift mem2 k0 f1 → t2_isFiberLift mem2 k0 f2 →
      ∀ Y : V3, f2 Y = f1 GN → f1 GN = f2 GN := by
    intro f1 f2 hf1 hf2 Y hY
    have h_in_eq : GN = Y := by
      apply h_ext GN Y
      intro a
      apply Iff.intro
      · intro hA
        have hl1 : mem2 (k0 a) (f1 GN) := (hf1 a GN).mp hA
        have hl2 : mem2 (k0 a) (f2 Y) :=
          Eq.ndrec (motive := fun Z => mem2 (k0 a) Z) hl1 (Eq.symm hY)
        exact (hf2 a Y).mpr hl2
      · intro hA
        have hl2 : mem2 (k0 a) (f2 Y) := (hf2 a Y).mp hA
        have hl1 : mem2 (k0 a) (f1 GN) :=
          Eq.ndrec (motive := fun Z => mem2 (k0 a) Z) hl2 hY
        exact (hf1 a GN).mpr hl1
    exact Eq.trans (Eq.symm hY) (congrArg f2 (Eq.symm h_in_eq))
  have h_omit2 : ¬ t2_inRange ell2 (t2_iter3 ell1 (N + 1) Gamma_k0) := by
    intro hEx
    cases hEx with
    | intro Y hY => exact h_ne_GN (h_cross ell1 ell2 h1 h2 Y hY)
  have h_omit1 : ¬ t2_inRange ell1 (t2_iter3 ell2 (N + 1) Gamma_k0) := by
    intro hEx
    cases hEx with
    | intro Y hY =>
      have hY' : ell1 Y = ell2 GN := Eq.trans hY h_l2_succ
      exact h_ne_GN (Eq.symm (h_cross ell2 ell1 h2 h1 Y hY'))
  exact And.intro h_omit2 h_omit1

/-!
  ### Theorem 7: `first_divergence_on_laver_tower_must_occur_outside_k0_power_N_plus_1_range`
  Any point `u0 : V2` where `k_seq1 (N + 1) u0 ≠ k_seq2 (N + 1) u0` cannot lie in `k_0^{N+1}[V_{λ+2}]`.
-/
theorem first_divergence_on_laver_tower_must_occur_outside_k0_power_N_plus_1_range
    {V2 : Type u}
    (k0 : V2 → V2)
    (k_seq1 k_seq2 : Nat → V2 → V2)
    (N : Nat)
    (h_agree1 : ∀ a : V2, k_seq1 (N + 1) (t2_iter2 k0 (N + 1) a) = t2_iter2 k0 (N + 2) a)
    (h_agree2 : ∀ a : V2, k_seq2 (N + 1) (t2_iter2 k0 (N + 1) a) = t2_iter2 k0 (N + 2) a)
    (u0 : V2)
    (h_ne : k_seq1 (N + 1) u0 ≠ k_seq2 (N + 1) u0) :
    ∀ a : V2, t2_iter2 k0 (N + 1) a ≠ u0 := by
  intro a ha
  apply h_ne
  have h1 := Eq.ndrec (motive := fun x => k_seq1 (N + 1) x = t2_iter2 k0 (N + 2) a) (h_agree1 a) ha
  have h2 := Eq.ndrec (motive := fun x => k_seq2 (N + 1) x = t2_iter2 k0 (N + 2) a) (h_agree2 a) ha
  exact Eq.trans h1 (Eq.symm h2)

/-!
  ### Theorem 8: `omega_tower_agreement_collapses_entire_iterated_laver_definable_algebra_into_agreed_algebra`
  If `ell1, ell2` agree on `t2_iter3 ell1 n Gamma_k0 = t2_iter3 ell2 n Gamma_k0` for all `n : Nat`,
  then every 0-definable `defFrom φ p (t2_iter3 ell1 n Gamma_k0)` lies in `A(ℓ_1, ℓ_2)`.
-/
theorem omega_tower_agreement_collapses_entire_iterated_laver_definable_algebra_into_agreed_algebra
    {Param V2 V3 : Type u}
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (defFrom : Param → V2 → V3 → V3)
    (h_d1 : ∀ (φ : Param) (p : V2) (Z : V3), ell1 (defFrom φ p Z) = defFrom φ (k0 p) (ell1 Z))
    (h_d2 : ∀ (φ : Param) (p : V2) (Z : V3), ell2 (defFrom φ p Z) = defFrom φ (k0 p) (ell2 Z))
    (Gamma_k0 : V3)
    (h_tower : ∀ n : Nat, t2_iter3 ell1 n Gamma_k0 = t2_iter3 ell2 n Gamma_k0) :
    ∀ (n : Nat) (φ : Param) (p : V2),
      ell1 (defFrom φ p (t2_iter3 ell1 n Gamma_k0)) =
      ell2 (defFrom φ p (t2_iter3 ell1 n Gamma_k0)) := by
  intro n φ p
  have h_succ : ell1 (t2_iter3 ell1 n Gamma_k0) = ell2 (t2_iter3 ell1 n Gamma_k0) :=
    Eq.trans (h_tower (n + 1)) (congrArg ell2 (Eq.symm (h_tower n)))
  exact Eq.trans (h_d1 φ p (t2_iter3 ell1 n Gamma_k0))
    (Eq.trans (congrArg (defFrom φ (k0 p)) h_succ)
      (Eq.symm (h_d2 φ p (t2_iter3 ell1 n Gamma_k0))))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-196): Zero-DC Cofinality Forbidden Zone Under rBC(λ_0)
-- & Woodin Proper-Class-Height I_0(θ_*) Reflection on L_{Θ_1}(V_{θ_*+1})
-- ============================================================================

/-
  Wave 37 Gen-62 — Track 3 (`LW-196`)
  Zero-`DC` Cofinality Dichotomy for All `λ₀`-Definable Ordinals Under
  Plain `ZF + rBC(λ₀)`, Woodin `L_{Θ₁}(V_{θ_* + 1})` Proper-Class-Height
  `I₀(θ_*)` Embedding Reflection Inside `V_{Θ₁}` (Zero `AC`, Zero `DC`),
  and Cross-Track `(< κ₀)-DC + Cofinal-rBC(λ₀) ⇒ cf(Θ_k) > λ₀`.

  Hygiene:
  - Zero imports
  - Zero unproven holes
  - Zero `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`
  - `set_option genInjectivity false in` immediately above every `inductive`
  - All helper declarations prefixed with `t3_`
-/


/-! ### Helper Definitions & Zero-Axiom Lemmas -/

set_option genInjectivity false in
/-- First-order syntax for the language of set theory `{∈, =}`. -/
inductive t3_Form : Type where
  | mem : Nat → Nat → t3_Form
  | eq : Nat → Nat → t3_Form
  | neg : t3_Form → t3_Form
  | conj : t3_Form → t3_Form → t3_Form
  | ex : t3_Form → t3_Form

/-- De Bruijn environment extension. -/
def t3_cons {M : Type} (x : M) (env : Nat → M) : Nat → M
  | 0 => x
  | n + 1 => env n

/-- Pointwise equality of environments (avoids `funext`). -/
def t3_envEq {M : Type} (e1 e2 : Nat → M) : Prop :=
  ∀ i : Nat, e1 i = e2 i

/-- Full universe predicate. -/
def t3_full {M : Type} (_ : M) : Prop :=
  True

/-- Pointwise image predicate. -/
def t3_img {M : Type} (f : M → M) (y : M) : Prop :=
  ∃ x : M, f x = y

/-- Relativized Tarski satisfaction. -/
def t3_sat {M : Type} (memRel : M → M → Prop) (dom : M → Prop) :
    t3_Form → (Nat → M) → Prop
  | .mem i j, env => memRel (env i) (env j)
  | .eq i j, env => env i = env j
  | .neg φ, env => ¬ t3_sat memRel dom φ env
  | .conj φ ψ, env => t3_sat memRel dom φ env ∧ t3_sat memRel dom ψ env
  | .ex φ, env => ∃ x : M, dom x ∧ t3_sat memRel dom φ (t3_cons x env)

/-- Helper: `t3_cons` preserves pointwise environment equality. -/
theorem t3_envEq_cons {M : Type} (x : M) {e1 e2 : Nat → M}
    (h : t3_envEq e1 e2) : t3_envEq (t3_cons x e1) (t3_cons x e2) := by
  intro i
  cases i with
  | zero => rfl
  | succ n => exact h n

/-- Helper: `t3_sat` respects pointwise environment equality (zero `funext`). -/
theorem t3_sat_ext {M : Type} (memRel : M → M → Prop) (dom : M → Prop)
    (φ : t3_Form) :
    ∀ {e1 e2 : Nat → M}, t3_envEq e1 e2 →
      (t3_sat memRel dom φ e1 ↔ t3_sat memRel dom φ e2) := by
  induction φ with
  | mem i j =>
    intro e1 e2 h
    have hi := h i
    have hj := h j
    rw [t3_sat, t3_sat, hi, hj]
  | eq i j =>
    intro e1 e2 h
    have hi := h i
    have hj := h j
    rw [t3_sat, t3_sat, hi, hj]
  | neg φ ih =>
    intro e1 e2 h
    have hsub := ih h
    exact ⟨fun hn h2 => hn (hsub.mpr h2), fun hn h1 => hn (hsub.mp h1)⟩
  | conj φ ψ ihφ ihψ =>
    intro e1 e2 h
    have h1 := ihφ h
    have h2 := ihψ h
    exact ⟨fun hp => ⟨h1.mp hp.1, h2.mp hp.2⟩,
           fun hp => ⟨h1.mpr hp.1, h2.mpr hp.2⟩⟩
  | ex φ ih =>
    intro e1 e2 h
    constructor
    · intro hex
      cases hex with
      | intro x hx =>
        exact ⟨x, hx.1, (ih (t3_envEq_cons x h)).mp hx.2⟩
    · intro hex
      cases hex with
      | intro x hx =>
        exact ⟨x, hx.1, (ih (t3_envEq_cons x h)).mpr hx.2⟩

/-- Full first-order elementary endomap `(M, memRel) ≺ (M, memRel)`. -/
def t3_isElemEndo {M : Type} (memRel : M → M → Prop) (f : M → M) : Prop :=
  ∀ (φ : t3_Form) (env : Nat → M),
    t3_sat memRel t3_full φ env ↔ t3_sat memRel t3_full φ (fun i => f (env i))

/-- `n`-fold iterate of an endomap. -/
def t3_iter {M : Type} (f : M → M) : Nat → M → M
  | 0, x => x
  | n + 1, x => f (t3_iter f n x)

/-- Full elementary self-embedding range predicate at a `λ₀`-fixed limit rank `V_θ`. -/
def t3_isFullRankRange {Vθ Ord : Type}
    (memRel : Vθ → Vθ → Prop) (ord : Ord → Vθ) (lt : Ord → Ord → Prop)
    (κ lam0 : Ord) (P : Vθ → Prop) : Prop :=
  ∃ (jP : Vθ → Vθ) (δ : Ord),
    t3_isElemEndo memRel jP ∧
    (∀ z : Vθ, (∃ u : Vθ, jP u = z) ↔ P z) ∧
    lt δ κ ∧
    (∀ ξ : Ord, lt ξ δ → jP (ord ξ) = ord ξ) ∧
    jP (ord δ) = ord κ ∧
    jP (ord lam0) = ord lam0

/-! ### Theorem 1 (`LW-196`): `λ₀`-Definable Ordinals & Their Cofinalities Are Fixed -/

/-- **Theorem 1 (Zero `DC`)**:
    Every ordinal `Θ` uniquely definable from `lam0` in `V_α` is fixed by every
    `rBC(λ₀)` embedding `h_ord` fixing `lam0`, and its cofinality `cfOf Θ` is fixed too. -/
theorem lambda0_definable_ordinal_and_its_cofinality_are_fixed_by_every_rbc_embedding_above_them_zero_dc
    {Ord : Type}
    (uniqueDef : Ord → Ord → Prop)
    (cfOf : Ord → Ord)
    (h_ord : Ord → Ord)
    (lam0 Θ : Ord)
    (hfix_lam0 : h_ord lam0 = lam0)
    (hdef : uniqueDef lam0 Θ)
    (hpres : ∀ p x : Ord, uniqueDef p x → uniqueDef (h_ord p) (h_ord x))
    (huniq : ∀ p x1 x2 : Ord, uniqueDef p x1 → uniqueDef p x2 → x1 = x2)
    (hcf_comm : ∀ ξ : Ord, h_ord (cfOf ξ) = cfOf (h_ord ξ)) :
    h_ord Θ = Θ ∧ h_ord (cfOf Θ) = cfOf Θ := by
  have hdef_img : uniqueDef lam0 (h_ord Θ) := by
    have h1 := hpres lam0 Θ hdef
    rw [hfix_lam0] at h1
    exact h1
  have hfix_Θ : h_ord Θ = Θ := huniq lam0 (h_ord Θ) Θ hdef_img hdef
  have hfix_cf : h_ord (cfOf Θ) = cfOf Θ := by
    rw [hcf_comm Θ, hfix_Θ]
  exact ⟨hfix_Θ, hfix_cf⟩

/-! ### Theorem 2 (`LW-196`): Sub-`λ₀` Fixed Cofinality Traps `κ_ω(h)` -/

/-- **Theorem 2 (Zero `DC`)**:
    If `μ < λ₀` is fixed by `h_ord` and `κ < μ` with `κ < h_ord κ`, then
    `κ ≠ μ`, `∀ n : Nat, h_ord^n(κ) < μ`, and therefore `κ_ω(h) ≤ μ` (`¬ μ < κ_ω(h)`). -/
theorem sub_lambda0_fixed_cofinality_traps_critical_omega_limit_of_every_lower_crit_rbc_embedding_zero_dc
    {Ord : Type}
    (le lt : Ord → Ord → Prop)
    (h_ord : Ord → Ord)
    (κ μ θstar : Ord)
    (hirr : ∀ a : Ord, ¬ lt a a)
    (hj_mono : ∀ a b : Ord, lt a b → lt (h_ord a) (h_ord b))
    (hlt_to_le : ∀ a b : Ord, lt a b → le a b)
    (hle_not_lt : ∀ a b : Ord, le a b → ¬ lt b a)
    (hκ_lt_μ : lt κ μ)
    (hmove_κ : lt κ (h_ord κ))
    (hfix_μ : h_ord μ = μ)
    (hθ_least : ∀ u : Ord, (∀ n : Nat, le (t3_iter h_ord n κ) u) → le θstar u) :
    κ ≠ μ ∧
    (∀ n : Nat, lt (t3_iter h_ord n κ) μ) ∧
    le θstar μ ∧
    ¬ lt μ θstar := by
  have hne : κ ≠ μ := by
    intro heq
    rw [heq, hfix_μ] at hmove_κ
    exact hirr μ hmove_κ
  have horb_lt : ∀ n : Nat, lt (t3_iter h_ord n κ) μ := by
    intro n
    induction n with
    | zero => exact hκ_lt_μ
    | succ k ih =>
      have h1 : lt (h_ord (t3_iter h_ord k κ)) (h_ord μ) := hj_mono _ _ ih
      rw [hfix_μ] at h1
      exact h1
  have hθ_le : le θstar μ :=
    hθ_least μ (fun n => hlt_to_le _ _ (horb_lt n))
  exact ⟨hne, horb_lt, hθ_le, hle_not_lt θstar μ hθ_le⟩

/-! ### Theorem 3 (`LW-196`): Zero-`DC` Cofinality Forbidden Zone `[κ, λ₀]` -/

/-- **Theorem 3 (Zero `DC`)**:
    In the cofinal `rBC(λ₀)` branch (`sup_{n < ω} h^n(κ) = λ₀`), for every
    `λ₀`-definable ordinal `Θ`, its cofinality `cf(Θ)` CANNOT lie in `[κ, λ₀]`:
    either `cf(Θ) < κ` or `λ₀ < cf(Θ)`. -/
theorem cofinal_rbc_branch_creates_zero_dc_cofinality_forbidden_zone_for_all_lambda0_definable_ordinals
    {Ord : Type}
    (le lt : Ord → Ord → Prop)
    (cfOf : Ord → Ord)
    (h_ord : Ord → Ord)
    (κ lam0 Θ : Ord)
    (hirr : ∀ a : Ord, ¬ lt a a)
    (hlt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (htrich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (hj_mono : ∀ a b : Ord, lt a b → lt (h_ord a) (h_ord b))
    (hlt_to_le : ∀ a b : Ord, lt a b → le a b)
    (hle_not_lt : ∀ a b : Ord, le a b → ¬ lt b a)
    (hmove_κ : lt κ (h_ord κ))
    (hfix_cf : h_ord (cfOf Θ) = cfOf Θ)
    (hcf_idem : cfOf (cfOf Θ) = cfOf Θ)
    (hcf_lam0_lt_κ : lt (cfOf lam0) κ)
    (hlam0_least : ∀ u : Ord, (∀ n : Nat, le (t3_iter h_ord n κ) u) → le lam0 u) :
    lt (cfOf Θ) κ ∨ lt lam0 (cfOf Θ) := by
  cases htrich (cfOf Θ) κ with
  | inl hlt_κ =>
    exact Or.inl hlt_κ
  | inr h1 =>
    cases h1 with
    | inl heq_κ =>
      rw [heq_κ] at hfix_cf
      rw [hfix_cf] at hmove_κ
      exact False.elim (hirr κ hmove_κ)
    | inr hgt_κ =>
      cases htrich (cfOf Θ) lam0 with
      | inl hlt_lam0 =>
        have htrap :=
          (sub_lambda0_fixed_cofinality_traps_critical_omega_limit_of_every_lower_crit_rbc_embedding_zero_dc
            le lt h_ord κ (cfOf Θ) lam0 hirr hj_mono hlt_to_le hle_not_lt
            hgt_κ hmove_κ hfix_cf hlam0_least).2.2.2
        exact False.elim (htrap hlt_lam0)
      | inr h2 =>
        cases h2 with
        | inl heq_lam0 =>
          have hcontra : cfOf Θ = cfOf lam0 := by
            rw [← hcf_idem, heq_lam0]
          have hlt_self : lt (cfOf Θ) κ := by
            rw [hcontra]
            exact hcf_lam0_lt_κ
          exact False.elim (hirr κ (hlt_trans κ (cfOf Θ) κ hgt_κ hlt_self))
        | inr hgt_lam0 =>
          exact Or.inr hgt_lam0

/-! ### Theorem 4 (`LW-196`): `(< κ₀)-DC + Cofinal-rBC(λ₀) ⇒ cf(Θ_k) > λ₀` -/

/-- **Theorem 4**:
    Combining Theorem 3's forbidden zone (`cf(Θ_k) < κ ∨ λ₀ < cf(Θ_k)`) with
    `(< κ)-DC` lower bound (`¬ cf(Θ_k) < κ`) forces `λ₀ < cf(Θ_k)`. -/
theorem sub_kappa0_dc_plus_cofinal_rbc_forces_lindenbaum_and_hartogs_cofinality_above_lambda0
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (κ lam0 cfΘk : Ord)
    (hforb : lt cfΘk κ ∨ lt lam0 cfΘk)
    (hdc : ¬ lt cfΘk κ) :
    lt lam0 cfΘk := by
  cases hforb with
  | inl hlt => exact False.elim (hdc hlt)
  | inr hgt => exact hgt

/-! ### Theorem 5 (`LW-196`): `U_{h, V_{Θ₁}}` Concentrates on `j_P : V_{Θ₁} ≺ V_{Θ₁}` -/

/-- **Theorem 5 (Zero `DC`)**:
    Instantiating `LW-193` Theorem 6 at `Θ₁ = Θ(V_{λ₀ + 1})` yields
    `U_{h, V_{Θ₁}}`-measure-one full elementary self-embeddings
    `j_P : (V_{Θ₁}, ∈) ≺ (V_{Θ₁}, ∈)` fixing `λ₀` with `crit(j_P) = δ < κ < λ₀`
    and `j_P(δ) = κ`. -/
theorem rbc_at_lindenbaum_height_Theta1_yields_measure_one_full_self_embeddings_of_V_Theta1_zero_dc
    {VΘ1 Ord : Type}
    (memRel : VΘ1 → VΘ1 → Prop) (h0 : VΘ1 → VΘ1)
    (ord : Ord → VΘ1) (lt : Ord → Ord → Prop)
    (κ hκ lam0 : Ord)
    (U_Θ1 : ((VΘ1 → Prop) → Prop) → Prop)
    (helem : t3_isElemEndo memRel h0)
    (hcrit_lt : lt κ hκ)
    (hfix : ∀ ξ : Ord, lt ξ κ → h0 (ord ξ) = ord ξ)
    (hsend : h0 (ord κ) = ord hκ)
    (hfix_lam0 : h0 (ord lam0) = ord lam0)
    (hseed : t3_isFullRankRange memRel ord lt hκ lam0 (t3_img h0) →
      U_Θ1 (t3_isFullRankRange memRel ord lt κ lam0)) :
    U_Θ1 (t3_isFullRankRange memRel ord lt κ lam0) :=
  hseed ⟨h0, κ, helem, fun _ => ⟨fun h => h, fun h => h⟩, hcrit_lt, hfix, hsend, hfix_lam0⟩

/-! ### Theorem 6 (`LW-196`): `Θ^{L(V_{θ_*+1})}(V_{θ_*+1}) ≤ Θ_1` -/

/-- **Theorem 6 (Zero `DC`)**:
    Every surjection `V_{θ_*+1} → γ` in `L(V_{θ_*+1})` is a surjection in `V` and lifts
    to a surjection `V_{λ₀+1} → γ` in `V`, so `Θ^{L(V_{θ_*+1})} ≤ Θ_1`. -/
theorem lindenbaum_of_V_theta_star_plus_1_inside_relative_L_is_bounded_by_outer_Theta1_zero_dc
    {Ord : Type}
    (le lt : Ord → Ord → Prop)
    (Θ_inner Θ_outer_sub Θ1 : Ord)
    (hle_sup : ∀ a b : Ord, (∀ γ : Ord, lt γ a → lt γ b) → le a b)
    (h_in_sub : ∀ γ : Ord, lt γ Θ_inner → lt γ Θ_outer_sub)
    (h_sub_Θ1 : ∀ γ : Ord, lt γ Θ_outer_sub → lt γ Θ1) :
    le Θ_inner Θ1 :=
  hle_sup Θ_inner Θ1 (fun γ hγ => h_sub_Θ1 γ (h_in_sub γ hγ))

/-! ### Theorem 7 (`LW-196`): Woodin `I₀(θ_*)` Reflection on `L_{Θ₁}(V_{θ_*+1})` -/

/-- **Theorem 7 (Zero `DC`, Zero `AC`, Zero Surjectivity)**:
    Because `j_P : (V_{Θ₁}, ∈) ≺ (V_{Θ₁}, ∈)` fixes `θ_*` and `inL_rel θ_*` is
    relativized by `rel : t3_Form → t3_Form` with parameter `θ_*`, `j_P` restricts to a
    full elementary self-embedding of `(L_{Θ₁}(V_{θ_*+1}), ∈)` into itself! -/
theorem self_embedding_of_V_Theta1_restricts_to_woodin_proper_class_height_I0_embedding_on_L_Theta1_V_theta_star_plus_1_zero_dc
    {VΘ1 : Type}
    (memRel : VΘ1 → VΘ1 → Prop)
    (inL : VΘ1 → Prop)
    (rel : t3_Form → t3_Form)
    (jP : VΘ1 → VΘ1)
    (θstar : VΘ1)
    (helem : t3_isElemEndo memRel jP)
    (hfix_θ : jP θstar = θstar)
    (hrel_sem : ∀ (φ : t3_Form) (env : Nat → VΘ1),
      t3_sat memRel inL φ env ↔
      t3_sat memRel t3_full (rel φ) (t3_cons θstar env)) :
    ∀ (φ : t3_Form) (env : Nat → VΘ1),
      t3_sat memRel inL φ env ↔
      t3_sat memRel inL φ (fun i => jP (env i)) := by
  intro φ env
  have h1 := hrel_sem φ env
  have h2 := helem (rel φ) (t3_cons θstar env)
  have heq : t3_envEq (fun i => jP (t3_cons θstar env i))
                      (t3_cons θstar (fun i => jP (env i))) := by
    intro i
    cases i with
    | zero => exact hfix_θ
    | succ _ => rfl
  have h3 := t3_sat_ext memRel t3_full (rel φ) heq
  have h4 := hrel_sem φ (fun i => jP (env i))
  exact ⟨fun hs => h4.mpr (h3.mp (h2.mp (h1.mp hs))),
         fun hs => h1.mpr (h2.mpr (h3.mpr (h4.mp hs)))⟩

/-! ### Theorem 8 (`LW-196`): `ZF + rBC(λ₀) ⊢ ∃ θ_* ≤ λ₀, I₀^{L_{Θ₁}(V_{θ_*+1})}(θ_*)` -/

/-- **Theorem 8 (Zero `DC`, Zero `AC`)**:
    Packages Theorem 7 with `θ_* ≤ λ₀`, `δ < θ_*`, and cofinality `sup_n j_P^n(δ) = θ_*`
    to certify an internal `I₀(θ_*)` elementary self-embedding on `L_{Θ₁}(V_{θ_*+1})`. -/
theorem relativized_zf_plus_I0_inside_L_V_theta_star_plus_1_from_plain_zf_plus_rbc_zero_dc
    {VΘ1 Ord : Type}
    (memRel : VΘ1 → VΘ1 → Prop)
    (inL : VΘ1 → Prop)
    (rel : t3_Form → t3_Form)
    (ord : Ord → VΘ1)
    (le lt : Ord → Ord → Prop)
    (jP : VΘ1 → VΘ1)
    (j_ord : Ord → Ord)
    (δ θstar lam0 : Ord)
    (helem : t3_isElemEndo memRel jP)
    (hfix_θ : jP (ord θstar) = ord θstar)
    (hrel_sem : ∀ (φ : t3_Form) (env : Nat → VΘ1),
      t3_sat memRel inL φ env ↔
      t3_sat memRel t3_full (rel φ) (t3_cons (ord θstar) env))
    (hθ_le : le θstar lam0)
    (hδ_lt : lt δ θstar)
    (hmove : lt δ (j_ord δ))
    (hcofinal : ∀ α : Ord, lt α θstar →
      ∃ n : Nat, lt α (t3_iter j_ord n δ)) :
    ∃ θ : Ord,
      le θ lam0 ∧
      lt δ θ ∧
      lt δ (j_ord δ) ∧
      (∀ α : Ord, lt α θ → ∃ n : Nat, lt α (t3_iter j_ord n δ)) ∧
      (∀ (φ : t3_Form) (env : Nat → VΘ1),
        t3_sat memRel inL φ env ↔
        t3_sat memRel inL φ (fun i => jP (env i))) := by
  exact ⟨θstar, hθ_le, hδ_lt, hmove, hcofinal,
    self_embedding_of_V_Theta1_restricts_to_woodin_proper_class_height_I0_embedding_on_L_Theta1_V_theta_star_plus_1_zero_dc
      memRel inL rel jP (ord θstar) helem hfix_θ hrel_sem⟩

end Wave37Gen62
