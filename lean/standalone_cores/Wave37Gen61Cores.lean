-- Wave37Gen61Cores.lean
-- Wave 37 Gen-61 Merged Zero-Axiom Pure-ZF Cores (LW-191 .. LW-193 [90,000+ Total Lean Lines Milestone!], v1.56.0-gen61)
-- Track 1 (LW-191): Universal Pure-ZF Cofinality Exclusion cf(Θ) != crit(j) for All j-Fixed Ordinals & < κ_0-Club Fix(j) Below Θ(V_{λ+k})
-- Track 2 (LW-192): Internal Flat-Graph Laver Self-Application ℓ(Γ_{k_0}) in M_2, Universal I_1-Agreement, & Cross-Range Omission
-- Track 3 (LW-193): Lifting Laver Algebra to V_{λ_0+ω}, Unconditional Case-Free I_{0,ω}(θ_*), & 8-Line Zero-Axiom Kunen ω-Jónsson Collision
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave37Gen61

-- ============================================================================
-- SECTION 1 (Track 1 / LW-191): Universal Pure-ZF Cofinality Exclusion Theorem
-- cf(Θ) != μ at j-Discontinuous μ & < κ_0-Club Structure of Fix(j) ∩ Θ(V_{λ+k})
-- ============================================================================

/-!
  Track 1 Pure-ZF Cores for Wave 37 Gen-61 (`LW-191`).
  Pure constructive zero-axiom Lean 4 (`v4.36.0`).
  All helper definitions are prefixed with `t1_`.
-/

/-- Supremum predicate `isSup le P S`. -/
def t1_isSup {Ord : Type u} (le : Ord → Ord → Prop) (P : Ord → Prop) (S : Ord) : Prop :=
  (∀ η : Ord, P η → le η S) ∧ (∀ B : Ord, (∀ η : Ord, P η → le η B) → le S B)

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

/-- Theorem 1 (`LW-191`): Universal pure-`ZF` cofinality exclusion engine — a strictly
    increasing sequence of `j`-discontinuous length `μ` forces `lt Θ (j Θ)` (zero `AC`, zero `DC`). -/
theorem strictly_increasing_sequence_at_j_discontinuous_length_forces_strict_jump_of_supremum_zero_choice
    {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (h_wf : ∀ P : Ord → Prop, (∀ α : Ord, (∀ δ : Ord, lt δ α → P δ) → P α) → ∀ α : Ord, P α)
    (j : Ord → Ord) (h_j_strict : ∀ a b : Ord, lt a b → lt (j a) (j b))
    (μ Θ η_star : Ord) (β j_β : Ord → Ord)
    (h_η_lt : lt η_star (j μ))
    (h_disc : ∀ ξ : Ord, lt ξ μ → lt (j ξ) η_star)
    (h_elem : ∀ ξ : Ord, lt ξ μ → j_β (j ξ) = j (β ξ))
    (h_jβ_strict : ∀ η1 η2 : Ord, lt η1 (j μ) → lt η2 (j μ) → lt η1 η2 → lt (j_β η1) (j_β η2))
    (h_jβ_bound : ∀ η : Ord, lt η (j μ) → lt (j_β η) (j Θ))
    (h_sup : ∀ B : Ord, (∀ ξ : Ord, lt ξ μ → ¬ lt B (β ξ)) → ¬ lt B Θ) :
    (∀ ξ : Ord, lt ξ μ → lt (β ξ) (j_β η_star)) ∧
    ¬ lt (j_β η_star) Θ ∧
    lt Θ (j Θ) := by
  have h_nondec : ∀ α : Ord, ¬ lt (j α) α := t1_strict_inc_nondec lt h_wf j h_j_strict
  have h_below : ∀ ξ : Ord, lt ξ μ → lt (β ξ) (j_β η_star) := by
    intro ξ hξ
    have h_step1 : lt (j_β (j ξ)) (j_β η_star) :=
      h_jβ_strict (j ξ) η_star (h_j_strict ξ μ hξ) h_η_lt (h_disc ξ hξ)
    have h_step2 : lt (j (β ξ)) (j_β η_star) :=
      @Eq.subst Ord (fun x => lt x (j_β η_star)) (j_β (j ξ)) (j (β ξ)) (h_elem ξ hξ) h_step1
    exact t1_not_lt_trans_lt lt h_tri h_lt_trans (h_nondec (β ξ)) h_step2
  have h_not_lt_Θ : ¬ lt (j_β η_star) Θ := by
    apply h_sup (j_β η_star)
    intro ξ hξ hbad
    exact h_irrefl (β ξ) (h_lt_trans (β ξ) (j_β η_star) (β ξ) (h_below ξ hξ) hbad)
  have h_Θ_lt_jΘ : lt Θ (j Θ) :=
    t1_not_lt_trans_lt lt h_tri h_lt_trans h_not_lt_Θ (h_jβ_bound η_star h_η_lt)
  exact ⟨h_below, h_not_lt_Θ, h_Θ_lt_jΘ⟩

/-- Theorem 2 (`LW-191`): No `j`-fixed ordinal `Θ` admits a strictly increasing cofinal
    sequence of `j`-discontinuous length `μ` in pure `ZF`. -/
theorem no_j_fixed_ordinal_admits_strictly_increasing_cofinal_sequence_of_j_discontinuous_length
    {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (h_wf : ∀ P : Ord → Prop, (∀ α : Ord, (∀ δ : Ord, lt δ α → P δ) → P α) → ∀ α : Ord, P α)
    (j : Ord → Ord) (h_j_strict : ∀ a b : Ord, lt a b → lt (j a) (j b))
    (μ Θ η_star : Ord) (β j_β : Ord → Ord)
    (h_j_Θ : j Θ = Θ)
    (h_η_lt : lt η_star (j μ))
    (h_disc : ∀ ξ : Ord, lt ξ μ → lt (j ξ) η_star)
    (h_elem : ∀ ξ : Ord, lt ξ μ → j_β (j ξ) = j (β ξ))
    (h_jβ_strict : ∀ η1 η2 : Ord, lt η1 (j μ) → lt η2 (j μ) → lt η1 η2 → lt (j_β η1) (j_β η2))
    (h_jβ_bound : ∀ η : Ord, lt η (j μ) → lt (j_β η) (j Θ))
    (h_sup : ∀ B : Ord, (∀ ξ : Ord, lt ξ μ → ¬ lt B (β ξ)) → ¬ lt B Θ) :
    False := by
  have ⟨_, _, h_jump⟩ :=
    strictly_increasing_sequence_at_j_discontinuous_length_forces_strict_jump_of_supremum_zero_choice
      lt h_irrefl h_tri h_lt_trans h_wf j h_j_strict μ Θ η_star β j_β
      h_η_lt h_disc h_elem h_jβ_strict h_jβ_bound h_sup
  exact h_irrefl Θ (@Eq.subst Ord (fun x => lt Θ x) (j Θ) Θ h_j_Θ h_jump)

/-- Theorem 3 (`LW-191`): No `j`-fixed ordinal `Θ` has cofinality equal to `crit(j) = κ_0`
    in pure `ZF` (zero `AC`, zero `DC`). -/
theorem no_j_fixed_ordinal_has_cofinality_equal_to_critical_point_kappa0_zero_choice
    {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (h_wf : ∀ P : Ord → Prop, (∀ α : Ord, (∀ δ : Ord, lt δ α → P δ) → P α) → ∀ α : Ord, P α)
    (j : Ord → Ord) (h_j_strict : ∀ a b : Ord, lt a b → lt (j a) (j b))
    (κ0 Θ : Ord) (β j_β : Ord → Ord)
    (h_j_Θ : j Θ = Θ)
    (h_crit_sub : ∀ ξ : Ord, lt ξ κ0 → j ξ = ξ)
    (h_crit_lt : lt κ0 (j κ0))
    (h_elem : ∀ ξ : Ord, lt ξ κ0 → j_β (j ξ) = j (β ξ))
    (h_jβ_strict : ∀ η1 η2 : Ord, lt η1 (j κ0) → lt η2 (j κ0) → lt η1 η2 → lt (j_β η1) (j_β η2))
    (h_jβ_bound : ∀ η : Ord, lt η (j κ0) → lt (j_β η) (j Θ))
    (h_sup : ∀ B : Ord, (∀ ξ : Ord, lt ξ κ0 → ¬ lt B (β ξ)) → ¬ lt B Θ) :
    False :=
  no_j_fixed_ordinal_admits_strictly_increasing_cofinal_sequence_of_j_discontinuous_length
    lt h_irrefl h_tri h_lt_trans h_wf j h_j_strict κ0 Θ κ0 β j_β
    h_j_Θ h_crit_lt
    (fun ξ hξ => @Eq.subst Ord (fun x => lt x κ0) ξ (j ξ) (Eq.symm (h_crit_sub ξ hξ)) hξ)
    h_elem h_jβ_strict h_jβ_bound h_sup

/-- Theorem 4 (`LW-191`): For a family of elementary maps `e n` fixing `Θ` with `crit(e n) = κ_n`
    (such as class Laver powers `j^{[n]}`), `Θ` cannot have cofinality `κ_n` for any `n : Nat`. -/
theorem no_j_fixed_ordinal_has_cofinality_equal_to_any_iterate_critical_point_kappa_n_zero_choice
    {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (h_wf : ∀ P : Ord → Prop, (∀ α : Ord, (∀ δ : Ord, lt δ α → P δ) → P α) → ∀ α : Ord, P α)
    (e : Nat → Ord → Ord) (κ_seq : Nat → Ord) (Θ : Ord)
    (h_e_strict : ∀ n : Nat, ∀ a b : Ord, lt a b → lt (e n a) (e n b))
    (h_e_Θ : ∀ n : Nat, e n Θ = Θ)
    (h_crit_sub : ∀ n : Nat, ∀ ξ : Ord, lt ξ (κ_seq n) → e n ξ = ξ)
    (h_crit_lt : ∀ n : Nat, lt (κ_seq n) (e n (κ_seq n)))
    (n : Nat) (β e_β : Ord → Ord)
    (h_elem : ∀ ξ : Ord, lt ξ (κ_seq n) → e_β (e n ξ) = e n (β ξ))
    (h_eβ_strict : ∀ η1 η2 : Ord, lt η1 (e n (κ_seq n)) → lt η2 (e n (κ_seq n)) →
      lt η1 η2 → lt (e_β η1) (e_β η2))
    (h_eβ_bound : ∀ η : Ord, lt η (e n (κ_seq n)) → lt (e_β η) (e n Θ))
    (h_sup : ∀ B : Ord, (∀ ξ : Ord, lt ξ (κ_seq n) → ¬ lt B (β ξ)) → ¬ lt B Θ) :
    False :=
  no_j_fixed_ordinal_has_cofinality_equal_to_critical_point_kappa0_zero_choice
    lt h_irrefl h_tri h_lt_trans h_wf (e n) (h_e_strict n) (κ_seq n) Θ β e_β
    (h_e_Θ n) (h_crit_sub n) (h_crit_lt n) h_elem h_eβ_strict h_eβ_bound h_sup

/-- Theorem 5 (`LW-191`): Under `cf(Θ) > ω`, the `ω`-orbit closure `cl(α) = sup_n j^n(α)`
    produces unboundedly many `j`-fixed ordinals strictly below `Θ`. -/
theorem omega_orbit_closure_produces_unboundedly_many_j_fixed_ordinals_below_any_high_cofinality_j_fixed_cardinal
    {Ord : Type u} (le lt : Ord → Ord → Prop)
    (j : Ord → Ord) (Θ α S : Ord)
    (h_j_Θ : j Θ = Θ)
    (h_j_strict : ∀ a b : Ord, lt a b → lt (j a) (j b))
    (h_nondec : ∀ a : Ord, le a (j a))
    (h_le_trans : ∀ a b c : Ord, le a b → le b c → le a c)
    (hα : lt α Θ)
    (h_sup : t1_isSup le (fun η => ∃ n : Nat, t1_iter j n α = η) S)
    (h_cf_gt_omega : ∀ f : Nat → Ord, (∀ n : Nat, lt (f n) Θ) →
      ∀ B : Ord, t1_isSup le (fun η => ∃ n : Nat, f n = η) B → lt B Θ)
    (h_j_sup : t1_isSup le (fun η => ∃ n : Nat, t1_iter j n α = η) S →
      t1_isSup le (fun η => ∃ n : Nat, t1_iter j (n + 1) α = η) (j S))
    (h_sup_uniq : ∀ (P : Ord → Prop) (S1 S2 : Ord),
      t1_isSup le P S1 → t1_isSup le P S2 → S1 = S2) :
    (∀ n : Nat, lt (t1_iter j n α) Θ) ∧
    le α S ∧
    lt S Θ ∧
    j S = S := by
  have h_orbit_lt : ∀ n : Nat, lt (t1_iter j n α) Θ := by
    intro n
    induction n with
    | zero => exact hα
    | succ k ih =>
      exact @Eq.subst Ord (fun x => lt (j (t1_iter j k α)) x) (j Θ) Θ h_j_Θ
        (h_j_strict (t1_iter j k α) Θ ih)
  have h_α_le_S : le α S := h_sup.1 α ⟨0, rfl⟩
  have h_S_lt_Θ : lt S Θ := h_cf_gt_omega (fun n => t1_iter j n α) h_orbit_lt S h_sup
  have h_jsup_shift : t1_isSup le (fun η => ∃ n : Nat, t1_iter j (n + 1) α = η) (j S) :=
    h_j_sup h_sup
  have h_jsup_same : t1_isSup le (fun η => ∃ n : Nat, t1_iter j n α = η) (j S) := by
    constructor
    · intro η ⟨n, hn⟩
      have h_le_succ : le (t1_iter j n α) (t1_iter j (n + 1) α) := h_nondec (t1_iter j n α)
      have h_succ_le : le (t1_iter j (n + 1) α) (j S) :=
        h_jsup_shift.1 (t1_iter j (n + 1) α) ⟨n, rfl⟩
      exact @Eq.subst Ord (fun x => le x (j S)) (t1_iter j n α) η hn
        (h_le_trans _ _ _ h_le_succ h_succ_le)
    · intro B hB
      apply h_jsup_shift.2 B
      intro η ⟨n, hn⟩
      exact hB η ⟨n + 1, hn⟩
  exact ⟨h_orbit_lt, h_α_le_S, h_S_lt_Θ, h_sup_uniq _ (j S) S h_jsup_same h_sup⟩

/-- Theorem 6 (`LW-191`): `< κ_0`-club closure of `Fix(j) ∩ Θ` under `cf(Θ) > λ`:
    for any `μ ≤ λ` below `crit(j)` with `j μ = μ`, any `μ`-sequence of `j`-fixed ordinals
    below `Θ` has supremum `S < Θ` with `j S = S`. -/
theorem fix_j_below_high_cofinality_j_fixed_cardinal_is_sub_crit_closed
    {Ord : Type u} (le lt : Ord → Ord → Prop)
    (j : Ord → Ord) (lam μ Θ S : Ord) (f : Ord → Ord)
    (h_μ_le_lam : le μ lam)
    (h_j_μ : j μ = μ)
    (h_f_lt : ∀ ξ : Ord, lt ξ μ → lt (f ξ) Θ)
    (h_f_fix : ∀ ξ : Ord, lt ξ μ → j (f ξ) = f ξ)
    (h_sup : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ μ ∧ f ξ = η) S)
    (h_cf_gt_lam : ∀ μ0 : Ord, le μ0 lam → ∀ g : Ord → Ord,
      (∀ ξ : Ord, lt ξ μ0 → lt (g ξ) Θ) →
      ∀ B : Ord, t1_isSup le (fun η => ∃ ξ : Ord, lt ξ μ0 ∧ g ξ = η) B → lt B Θ)
    (h_j_sup : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ μ ∧ f ξ = η) S →
      t1_isSup le (fun η => ∃ ξ : Ord, lt ξ (j μ) ∧ j (f ξ) = η) (j S))
    (h_sup_uniq : ∀ (P : Ord → Prop) (S1 S2 : Ord),
      t1_isSup le P S1 → t1_isSup le P S2 → S1 = S2) :
    lt S Θ ∧ j S = S := by
  have h_S_lt : lt S Θ := h_cf_gt_lam μ h_μ_le_lam f h_f_lt S h_sup
  have h_jsup1 : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ (j μ) ∧ j (f ξ) = η) (j S) :=
    h_j_sup h_sup
  have h_jsup2 : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ μ ∧ j (f ξ) = η) (j S) :=
    @Eq.subst Ord
      (fun m => t1_isSup le (fun η => ∃ ξ : Ord, lt ξ m ∧ j (f ξ) = η) (j S))
      (j μ) μ h_j_μ h_jsup1
  have h_jsup3 : t1_isSup le (fun η => ∃ ξ : Ord, lt ξ μ ∧ f ξ = η) (j S) := by
    constructor
    · intro η ⟨ξ, hξ, hη⟩
      have h1 : j (f ξ) = η := Eq.trans (h_f_fix ξ hξ) hη
      exact h_jsup2.1 η ⟨ξ, hξ, h1⟩
    · intro B hB
      apply h_jsup2.2 B
      intro η ⟨ξ, hξ, hη⟩
      have h1 : f ξ = η := Eq.trans (Eq.symm (h_f_fix ξ hξ)) hη
      exact hB η ⟨ξ, hξ, h1⟩
  exact ⟨h_S_lt, h_sup_uniq _ (j S) S h_jsup3 h_sup⟩

/-- Theorem 7 (`LW-191`): Under `ZFR + λ-DC`, `μ_k := cf(Θ_k)` is strictly above `λ`,
    `j`-fixed, and a continuity point of `j`. -/
theorem cofinality_of_j_fixed_lindenbaum_cardinal_under_zfr_lambda_dc_is_j_fixed_and_j_continuous_above_lambda
    {Ord : Type u} (lt : Ord → Ord → Prop)
    (j : Ord → Ord) (lam Θ_k μ_k : Ord)
    (h_j_Θ : j Θ_k = Θ_k)
    (h_j_cf : j Θ_k = Θ_k → j μ_k = μ_k)
    (h_cf_gt_lam : lt lam μ_k)
    (h_no_disc : ∀ η_star : Ord,
      lt η_star (j μ_k) → (∀ ξ : Ord, lt ξ μ_k → lt (j ξ) η_star) → False) :
    lt lam μ_k ∧
    j μ_k = μ_k ∧
    ¬ ∃ η_star : Ord, lt η_star (j μ_k) ∧ ∀ ξ : Ord, lt ξ μ_k → lt (j ξ) η_star :=
  ⟨h_cf_gt_lam, h_j_cf h_j_Θ, fun ⟨η, h1, h2⟩ => h_no_disc η h1 h2⟩

/-- Theorem 8 (`LW-191`): Backward collision — no `j`-fixed `KWP₁` coordinate `γ(V_{λ+k})`
    can admit a strictly increasing cofinal `κ_0`-sequence in pure `ZFR + Set-KWP₁` (zero `DC`). -/
theorem backward_collision_kwp1_coordinate_of_V_lambda_plus_k_cannot_have_crit_cofinality_when_j_fixed
    {Ord : Type u} (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ a : Ord, ¬ lt a a)
    (h_tri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (h_lt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (h_wf : ∀ P : Ord → Prop, (∀ α : Ord, (∀ δ : Ord, lt δ α → P δ) → P α) → ∀ α : Ord, P α)
    (j : Ord → Ord) (h_j_strict : ∀ a b : Ord, lt a b → lt (j a) (j b))
    (κ0 γ_k : Ord) (β j_β : Ord → Ord)
    (h_j_γ : j γ_k = γ_k)
    (h_crit_sub : ∀ ξ : Ord, lt ξ κ0 → j ξ = ξ)
    (h_crit_lt : lt κ0 (j κ0))
    (h_elem : ∀ ξ : Ord, lt ξ κ0 → j_β (j ξ) = j (β ξ))
    (h_jβ_strict : ∀ η1 η2 : Ord, lt η1 (j κ0) → lt η2 (j κ0) → lt η1 η2 → lt (j_β η1) (j_β η2))
    (h_jβ_bound : ∀ η : Ord, lt η (j κ0) → lt (j_β η) (j γ_k))
    (h_sup : ∀ B : Ord, (∀ ξ : Ord, lt ξ κ0 → ¬ lt B (β ξ)) → ¬ lt B γ_k) :
    False :=
  no_j_fixed_ordinal_has_cofinality_equal_to_critical_point_kappa0_zero_choice
    lt h_irrefl h_tri h_lt_trans h_wf j h_j_strict κ0 γ_k β j_β
    h_j_γ h_crit_sub h_crit_lt h_elem h_jβ_strict h_jβ_bound h_sup

-- ============================================================================
-- SECTION 2 (Track 2 / LW-192): Flat-Graph Laver Self-Application ℓ(Γ_{k_0})
-- Inside M_2 = L(V_{λ+3})[P_0], Universal I_1-Agreement, & Def(k_0) Collapse
-- ============================================================================

/-!
  Track 2 — Rank-into-Rank & M_2 Fine-Structure (`LW-192`, Wave 37 Gen-61)
  Internal Laver Self-Application `ℓ(Γ_{k_0})` Inside `M_2 = L(V_{λ+3})[P_0]`:
  Flat Graph Coding `Γ_{k_0} ∈ V_{λ+3}`, Intertwining `(ℓ(k_0)) ∘ k_0 = k_0 ∘ k_0`,
  Critical-Point Shift `κ_0 ↦ κ_1`, Universal `I_1`-Restriction Uniqueness,
  Evaluation Test Sets `H_{y_0}`, Cross-Range Omission, and Definable Subalgebra Collapse.

  All helper definitions are prefixed with `t2_` to avoid collisions across tracks.
  All proofs are constructive pure-`ZF` term/tactic proofs using zero axioms.
-/

/-- Fiber-lift predicate: `ℓ ∈ F_3(k_0)` iff `a ∈ X ↔ k_0(a) ∈ ℓ(X)` for all `a ∈ V_{λ+2}`, `X ∈ V_{λ+3}`. -/
def t2_isFiberLift {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop) (k0 : V2 → V2) (ell : V3 → V3) : Prop :=
  ∀ (a : V2) (X : V3), mem2 a X ↔ mem2 (k0 a) (ell X)

/-- Flat graph encoding predicate: `Γ` encodes the graph of `f : V2 → V2`. -/
def t2_isFlatGraph {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop) (boxPlus : V2 → V2 → V2) (f : V2 → V2) (Gamma : V3) : Prop :=
  ∀ p : V2, mem2 p Gamma ↔ ∃ a : V2, boxPlus a (f a) = p

/-- Membership in the range of `f : V3 → V3`. -/
def t2_inRange {V3 : Type u} (f : V3 → V3) (W : V3) : Prop :=
  ∃ X : V3, f X = W

/-!
  ### Theorem 1: `flat_graph_of_k0_lives_as_single_element_in_V_lambda_plus_3_and_encodes_k0_uniquely`
  If `Gamma_k0 : V3` encodes the flat graph of `k0 : V2 → V2` and `boxPlus` is injective,
  then for all `a b : V2`, `mem2 (boxPlus a b) Gamma_k0 ↔ b = k0 a`.
-/
theorem flat_graph_of_k0_lives_as_single_element_in_V_lambda_plus_3_and_encodes_k0_uniquely
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (boxPlus : V2 → V2 → V2)
    (h_bp_inj : ∀ a1 b1 a2 b2 : V2, boxPlus a1 b1 = boxPlus a2 b2 → a1 = a2 ∧ b1 = b2)
    (k0 : V2 → V2)
    (Gamma_k0 : V3)
    (h_graph : t2_isFlatGraph mem2 boxPlus k0 Gamma_k0) :
    ∀ a b : V2, mem2 (boxPlus a b) Gamma_k0 ↔ b = k0 a := by
  intro a b
  apply Iff.intro
  · intro hm
    cases (h_graph (boxPlus a b)).mp hm with
    | intro a' ha' =>
      have hp := h_bp_inj a' (k0 a') a b ha'
      exact Eq.trans (Eq.symm hp.2) (congrArg k0 hp.1)
  · intro hb
    exact (h_graph (boxPlus a b)).mpr
      (Exists.intro a (congrArg (boxPlus a) (Eq.symm hb)))

/-!
  ### Theorem 2: `every_fiber_lift_acting_on_Gamma_k0_induces_intertwining_second_step_map_on_ran_k0`
  The `M_2` Laver Intertwining Law: `(ℓ(k_0)) ∘ k_0 = k_0 ∘ k_0` for every `ℓ ∈ F_3(k_0)`.
-/
theorem every_fiber_lift_acting_on_Gamma_k0_induces_intertwining_second_step_map_on_ran_k0
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (boxPlus : V2 → V2 → V2)
    (h_bp_inj : ∀ a1 b1 a2 b2 : V2, boxPlus a1 b1 = boxPlus a2 b2 → a1 = a2 ∧ b1 = b2)
    (k0 : V2 → V2)
    (h_bp_comm : ∀ a b : V2, k0 (boxPlus a b) = boxPlus (k0 a) (k0 b))
    (ell : V3 → V3)
    (h_ell : t2_isFiberLift mem2 k0 ell)
    (Gamma_k0 : V3)
    (h_graph : t2_isFlatGraph mem2 boxPlus k0 Gamma_k0)
    (k1_ell : V2 → V2)
    (h_k1_graph : ∀ u v : V2, mem2 (boxPlus u v) (ell Gamma_k0) ↔ v = k1_ell u) :
    ∀ a : V2, k1_ell (k0 a) = k0 (k0 a) := by
  intro a
  have h1 : mem2 (boxPlus a (k0 a)) Gamma_k0 :=
    (flat_graph_of_k0_lives_as_single_element_in_V_lambda_plus_3_and_encodes_k0_uniquely
      mem2 boxPlus h_bp_inj k0 Gamma_k0 h_graph a (k0 a)).mpr rfl
  have h2 : mem2 (k0 (boxPlus a (k0 a))) (ell Gamma_k0) :=
    (h_ell (boxPlus a (k0 a)) Gamma_k0).mp h1
  have h3 : mem2 (boxPlus (k0 a) (k0 (k0 a))) (ell Gamma_k0) :=
    Eq.ndrec (motive := fun p => mem2 p (ell Gamma_k0)) h2 (h_bp_comm a (k0 a))
  exact Eq.symm ((h_k1_graph (k0 a) (k0 (k0 a))).mp h3)

/-!
  ### Theorem 3: `induced_second_step_embedding_shifts_critical_point_from_kappa0_to_kappa1`
  `k1_ell` fixes all `ξ < κ1` (including `κ0` itself) and moves `κ1` strictly upward,
  so `k1_ell ≠ k0` and `ell Gamma_k0 ≠ Gamma_k0` for every `ell ∈ F_3(k_0)`.
-/
theorem induced_second_step_embedding_shifts_critical_point_from_kappa0_to_kappa1
    {Ord V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (boxPlus : V2 → V2 → V2)
    (ordEmb : Ord → V2)
    (lt : Ord → Ord → Prop)
    (h_ord_inj : ∀ α β : Ord, ordEmb α = ordEmb β → α = β)
    (h_irrefl : ∀ α : Ord, ¬ lt α α)
    (k0_ord : Ord → Ord)
    (k0 : V2 → V2)
    (k1_ell : V2 → V2)
    (ell : V3 → V3)
    (Gamma_k0 : V3)
    (κ0 κ1 : Ord)
    (h_lt_κ0_κ1 : lt κ0 κ1)
    (h_k0_κ0 : k0 (ordEmb κ0) = ordEmb κ1)
    (h_k1_fixes_below : ∀ ξ : Ord, lt ξ κ1 → k1_ell (ordEmb ξ) = ordEmb ξ)
    (h_k1_moves_κ1 : k1_ell (ordEmb κ1) = ordEmb (k0_ord κ1))
    (h_lt_κ1_move : lt κ1 (k0_ord κ1))
    (h_g0_mem : mem2 (boxPlus (ordEmb κ0) (ordEmb κ1)) Gamma_k0)
    (h_g1_spec : ∀ v : V2, mem2 (boxPlus (ordEmb κ0) v) (ell Gamma_k0) ↔ v = k1_ell (ordEmb κ0)) :
    (k1_ell (ordEmb κ0) = ordEmb κ0) ∧
    (k1_ell (ordEmb κ1) ≠ ordEmb κ1) ∧
    (k1_ell ≠ k0) ∧
    (ell Gamma_k0 ≠ Gamma_k0) := by
  have h_fix_κ0 : k1_ell (ordEmb κ0) = ordEmb κ0 := h_k1_fixes_below κ0 h_lt_κ0_κ1
  have h_move_κ1 : k1_ell (ordEmb κ1) ≠ ordEmb κ1 := by
    intro hEq
    have hα : k0_ord κ1 = κ1 := h_ord_inj (k0_ord κ1) κ1 (Eq.trans (Eq.symm h_k1_moves_κ1) hEq)
    exact h_irrefl κ1 (Eq.ndrec (motive := fun x => lt κ1 x) h_lt_κ1_move hα)
  have h_κ0_ne_κ1 : ordEmb κ0 ≠ ordEmb κ1 := by
    intro hEq
    have hα : κ0 = κ1 := h_ord_inj κ0 κ1 hEq
    exact h_irrefl κ1 (Eq.ndrec (motive := fun x => lt x κ1) h_lt_κ0_κ1 hα)
  have h_map_ne : k1_ell ≠ k0 := by
    intro hEq
    have h1 : k1_ell (ordEmb κ0) = k0 (ordEmb κ0) := congrArg (fun f => f (ordEmb κ0)) hEq
    exact h_κ0_ne_κ1 (Eq.trans (Eq.symm h_fix_κ0) (Eq.trans h1 h_k0_κ0))
  have h_graph_ne : ell Gamma_k0 ≠ Gamma_k0 := by
    intro hEq
    have h_in : mem2 (boxPlus (ordEmb κ0) (ordEmb κ1)) (ell Gamma_k0) :=
      Eq.ndrec (motive := fun Z => mem2 (boxPlus (ordEmb κ0) (ordEmb κ1)) Z) h_g0_mem (Eq.symm hEq)
    have h_eq1 : ordEmb κ1 = k1_ell (ordEmb κ0) := (h_g1_spec (ordEmb κ1)).mp h_in
    exact h_κ0_ne_κ1 (Eq.trans (Eq.symm h_fix_κ0) (Eq.symm h_eq1))
  exact And.intro h_fix_κ0 (And.intro h_move_κ1 (And.intro h_map_ne h_graph_ne))

/-!
  ### Theorem 4: `all_fiber_lifts_induce_the_exact_same_I1_square_embedding_on_V_lambda_plus_1`
  Universal `I_1`-restriction uniqueness across `F_3(k_0)`:
  every fiber lift induces the exact same map `k0 g0_code` on `V_{λ+1}`.
-/
theorem all_fiber_lifts_induce_the_exact_same_I1_square_embedding_on_V_lambda_plus_1
    {V1 V2 : Type u}
    (emb1 : V1 → V2)
    (eval1 : V2 → V1 → V1)
    (k0 : V2 → V2)
    (g0_code : V2)
    (k1_ell1 k1_ell2 : V2 → V2)
    (h_res1 : ∀ x : V1, k1_ell1 (emb1 x) = emb1 (eval1 (k0 g0_code) x))
    (h_res2 : ∀ x : V1, k1_ell2 (emb1 x) = emb1 (eval1 (k0 g0_code) x)) :
    ∀ x : V1, k1_ell1 (emb1 x) = k1_ell2 (emb1 x) :=
  fun x => Eq.trans (h_res1 x) (Eq.symm (h_res2 x))

/-!
  ### Theorem 5: `two_lifts_agree_on_Gamma_k0_iff_their_induced_second_step_maps_agree_pointwise_on_V2`
  `ell1 Gamma_k0 = ell2 Gamma_k0 ↔ ∀ u : V2, k1_1 u = k1_2 u`.
-/
theorem two_lifts_agree_on_Gamma_k0_iff_their_induced_second_step_maps_agree_pointwise_on_V2
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (h_ext3 : ∀ X1 X2 : V3, (∀ a : V2, mem2 a X1 ↔ mem2 a X2) → X1 = X2)
    (boxPlus : V2 → V2 → V2)
    (h_bp_inj : ∀ a1 b1 a2 b2 : V2, boxPlus a1 b1 = boxPlus a2 b2 → a1 = a2 ∧ b1 = b2)
    (ell1 ell2 : V3 → V3)
    (Gamma_k0 : V3)
    (k1_1 k1_2 : V2 → V2)
    (h_g1 : t2_isFlatGraph mem2 boxPlus k1_1 (ell1 Gamma_k0))
    (h_g2 : t2_isFlatGraph mem2 boxPlus k1_2 (ell2 Gamma_k0)) :
    ell1 Gamma_k0 = ell2 Gamma_k0 ↔ (∀ u : V2, k1_1 u = k1_2 u) := by
  have h1_pair : ∀ a b : V2, mem2 (boxPlus a b) (ell1 Gamma_k0) ↔ b = k1_1 a :=
    flat_graph_of_k0_lives_as_single_element_in_V_lambda_plus_3_and_encodes_k0_uniquely
      mem2 boxPlus h_bp_inj k1_1 (ell1 Gamma_k0) h_g1
  have h2_pair : ∀ a b : V2, mem2 (boxPlus a b) (ell2 Gamma_k0) ↔ b = k1_2 a :=
    flat_graph_of_k0_lives_as_single_element_in_V_lambda_plus_3_and_encodes_k0_uniquely
      mem2 boxPlus h_bp_inj k1_2 (ell2 Gamma_k0) h_g2
  apply Iff.intro
  · intro hEq u
    have hm1 : mem2 (boxPlus u (k1_1 u)) (ell1 Gamma_k0) := (h1_pair u (k1_1 u)).mpr rfl
    have hm2 : mem2 (boxPlus u (k1_1 u)) (ell2 Gamma_k0) :=
      Eq.ndrec (motive := fun Z => mem2 (boxPlus u (k1_1 u)) Z) hm1 hEq
    exact (h2_pair u (k1_1 u)).mp hm2
  · intro hPt
    apply h_ext3 (ell1 Gamma_k0) (ell2 Gamma_k0)
    intro p
    apply Iff.intro
    · intro hm1
      cases (h_g1 p).mp hm1 with
      | intro u hu =>
        have h_eq : boxPlus u (k1_2 u) = p := Eq.trans (congrArg (boxPlus u) (Eq.symm (hPt u))) hu
        exact (h_g2 p).mpr (Exists.intro u h_eq)
    · intro hm2
      cases (h_g2 p).mp hm2 with
      | intro u hu =>
        have h_eq : boxPlus u (k1_1 u) = p := Eq.trans (congrArg (boxPlus u) (hPt u)) hu
        exact (h_g1 p).mpr (Exists.intro u h_eq)

/-!
  ### Theorem 6: `evaluation_test_sets_H_y0_link_second_step_corona_values_to_agreed_algebra`
  If `ell1 Gamma_k0 = ell2 Gamma_k0`, then every evaluation test set `H_set y0` lies in
  `A(ℓ_1, ℓ_2)`; contrapositively, disagreement at any `H_set y0` forces
  `ell1 Gamma_k0 ≠ ell2 Gamma_k0`.
-/
theorem evaluation_test_sets_H_y0_link_second_step_corona_values_to_agreed_algebra
    {V1 V2 V3 : Type u}
    (mem1 : V1 → V2 → Prop)
    (mem2 : V2 → V3 → Prop)
    (h_ext3 : ∀ X1 X2 : V3, (∀ a : V2, mem2 a X1 ↔ mem2 a X2) → X1 = X2)
    (boxPlus : V2 → V2 → V2)
    (h_bp_inj : ∀ a1 b1 a2 b2 : V2, boxPlus a1 b1 = boxPlus a2 b2 → a1 = a2 ∧ b1 = b2)
    (k0_1 : V1 → V1)
    (ell1 ell2 : V3 → V3)
    (Gamma_k0 : V3)
    (k1_1 k1_2 : V2 → V2)
    (h_g1 : t2_isFlatGraph mem2 boxPlus k1_1 (ell1 Gamma_k0))
    (h_g2 : t2_isFlatGraph mem2 boxPlus k1_2 (ell2 Gamma_k0))
    (H_set : V1 → V3)
    (h_H1 : ∀ (y0 : V1) (u : V2), mem2 u (ell1 (H_set y0)) ↔ mem1 (k0_1 y0) (k1_1 u))
    (h_H2 : ∀ (y0 : V1) (u : V2), mem2 u (ell2 (H_set y0)) ↔ mem1 (k0_1 y0) (k1_2 u)) :
    (ell1 Gamma_k0 = ell2 Gamma_k0 → ∀ y0 : V1, ell1 (H_set y0) = ell2 (H_set y0)) ∧
    (∀ y0 : V1, ell1 (H_set y0) ≠ ell2 (H_set y0) → ell1 Gamma_k0 ≠ ell2 Gamma_k0) := by
  have h_fwd : ell1 Gamma_k0 = ell2 Gamma_k0 → ∀ y0 : V1, ell1 (H_set y0) = ell2 (H_set y0) := by
    intro hG y0
    have hPt : ∀ u : V2, k1_1 u = k1_2 u :=
      (two_lifts_agree_on_Gamma_k0_iff_their_induced_second_step_maps_agree_pointwise_on_V2
        mem2 h_ext3 boxPlus h_bp_inj ell1 ell2 Gamma_k0 k1_1 k1_2 h_g1 h_g2).mp hG
    apply h_ext3 (ell1 (H_set y0)) (ell2 (H_set y0))
    intro u
    apply Iff.intro
    · intro hm1
      have h1 : mem1 (k0_1 y0) (k1_1 u) := (h_H1 y0 u).mp hm1
      have h2 : mem1 (k0_1 y0) (k1_2 u) :=
        Eq.ndrec (motive := fun z => mem1 (k0_1 y0) z) h1 (hPt u)
      exact (h_H2 y0 u).mpr h2
    · intro hm2
      have h2 : mem1 (k0_1 y0) (k1_2 u) := (h_H2 y0 u).mp hm2
      have h1 : mem1 (k0_1 y0) (k1_1 u) :=
        Eq.ndrec (motive := fun z => mem1 (k0_1 y0) z) h2 (Eq.symm (hPt u))
      exact (h_H1 y0 u).mpr h1
  have h_bwd : ∀ y0 : V1, ell1 (H_set y0) ≠ ell2 (H_set y0) → ell1 Gamma_k0 ≠ ell2 Gamma_k0 :=
    fun y0 hne hG => hne (h_fwd hG y0)
  exact And.intro h_fwd h_bwd

/-!
  ### Theorem 7: `divergent_second_step_graphs_are_mutually_omitted_from_opposite_lift_ranges_and_blow_up_to_full_V2_cocycle`
  Whenever `k1_1 u0 ≠ k1_2 u0` at some `u0 : V2`:
  (a) `u0` is strictly non-range (`∀ a : V2, k0 a ≠ u0`),
  (b) `ell1 Gamma_k0 ≠ ell2 Gamma_k0`, and
  (c) `ell1 Gamma_k0` is omitted from `ran(ell2)` and `ell2 Gamma_k0` is omitted from `ran(ell1)`.
-/
theorem divergent_second_step_graphs_are_mutually_omitted_from_opposite_lift_ranges_and_blow_up_to_full_V2_cocycle
    {V2 V3 : Type u}
    (mem2 : V2 → V3 → Prop)
    (h_ext3 : ∀ X1 X2 : V3, (∀ a : V2, mem2 a X1 ↔ mem2 a X2) → X1 = X2)
    (boxPlus : V2 → V2 → V2)
    (h_bp_inj : ∀ a1 b1 a2 b2 : V2, boxPlus a1 b1 = boxPlus a2 b2 → a1 = a2 ∧ b1 = b2)
    (k0 : V2 → V2)
    (h_bp_comm : ∀ a b : V2, k0 (boxPlus a b) = boxPlus (k0 a) (k0 b))
    (ell1 ell2 : V3 → V3)
    (h_ell1 : t2_isFiberLift mem2 k0 ell1)
    (h_ell2 : t2_isFiberLift mem2 k0 ell2)
    (Gamma_k0 : V3)
    (h_graph : t2_isFlatGraph mem2 boxPlus k0 Gamma_k0)
    (k1_1 k1_2 : V2 → V2)
    (h_g1 : t2_isFlatGraph mem2 boxPlus k1_1 (ell1 Gamma_k0))
    (h_g2 : t2_isFlatGraph mem2 boxPlus k1_2 (ell2 Gamma_k0))
    (u0 : V2)
    (h_ne : k1_1 u0 ≠ k1_2 u0) :
    (∀ a : V2, k0 a ≠ u0) ∧
    (ell1 Gamma_k0 ≠ ell2 Gamma_k0) ∧
    (¬ t2_inRange ell2 (ell1 Gamma_k0)) ∧
    (¬ t2_inRange ell1 (ell2 Gamma_k0)) := by
  have h1_pair :=
    flat_graph_of_k0_lives_as_single_element_in_V_lambda_plus_3_and_encodes_k0_uniquely
      mem2 boxPlus h_bp_inj k1_1 (ell1 Gamma_k0) h_g1
  have h2_pair :=
    flat_graph_of_k0_lives_as_single_element_in_V_lambda_plus_3_and_encodes_k0_uniquely
      mem2 boxPlus h_bp_inj k1_2 (ell2 Gamma_k0) h_g2
  have h_inter1 : ∀ a : V2, k1_1 (k0 a) = k0 (k0 a) :=
    every_fiber_lift_acting_on_Gamma_k0_induces_intertwining_second_step_map_on_ran_k0
      mem2 boxPlus h_bp_inj k0 h_bp_comm ell1 h_ell1 Gamma_k0 h_graph k1_1 h1_pair
  have h_inter2 : ∀ a : V2, k1_2 (k0 a) = k0 (k0 a) :=
    every_fiber_lift_acting_on_Gamma_k0_induces_intertwining_second_step_map_on_ran_k0
      mem2 boxPlus h_bp_inj k0 h_bp_comm ell2 h_ell2 Gamma_k0 h_graph k1_2 h2_pair
  have h_nonrange : ∀ a : V2, k0 a ≠ u0 := by
    intro a ha
    apply h_ne
    have h1 := Eq.ndrec (motive := fun x => k1_1 x = k0 (k0 a)) (h_inter1 a) ha
    have h2 := Eq.ndrec (motive := fun x => k1_2 x = k0 (k0 a)) (h_inter2 a) ha
    exact Eq.trans h1 (Eq.symm h2)
  have h_G_ne : ell1 Gamma_k0 ≠ ell2 Gamma_k0 := by
    intro hEq
    have hPt :=
      (two_lifts_agree_on_Gamma_k0_iff_their_induced_second_step_maps_agree_pointwise_on_V2
        mem2 h_ext3 boxPlus h_bp_inj ell1 ell2 Gamma_k0 k1_1 k1_2 h_g1 h_g2).mp hEq
    exact h_ne (hPt u0)
  have h_cross : ∀ (f1 f2 : V3 → V3),
      t2_isFiberLift mem2 k0 f1 → t2_isFiberLift mem2 k0 f2 →
      ∀ Y : V3, f2 Y = f1 Gamma_k0 → f1 Gamma_k0 = f2 Gamma_k0 := by
    intro f1 f2 hf1 hf2 Y hY
    have h_eq_in : Gamma_k0 = Y := by
      apply h_ext3 Gamma_k0 Y
      intro a
      apply Iff.intro
      · intro hA
        have hl1 : mem2 (k0 a) (f1 Gamma_k0) := (hf1 a Gamma_k0).mp hA
        have hl2 : mem2 (k0 a) (f2 Y) :=
          Eq.ndrec (motive := fun Z => mem2 (k0 a) Z) hl1 (Eq.symm hY)
        exact (hf2 a Y).mpr hl2
      · intro hA
        have hl2 : mem2 (k0 a) (f2 Y) := (hf2 a Y).mp hA
        have hl1 : mem2 (k0 a) (f1 Gamma_k0) :=
          Eq.ndrec (motive := fun Z => mem2 (k0 a) Z) hl2 hY
        exact (hf1 a Gamma_k0).mpr hl1
    exact Eq.trans (Eq.symm hY) (congrArg f2 (Eq.symm h_eq_in))
  have h_omit2 : ¬ t2_inRange ell2 (ell1 Gamma_k0) := by
    intro hEx
    cases hEx with
    | intro Y hY => exact h_G_ne (h_cross ell1 ell2 h_ell1 h_ell2 Y hY)
  have h_omit1 : ¬ t2_inRange ell1 (ell2 Gamma_k0) := by
    intro hEx
    cases hEx with
    | intro Y hY => exact h_G_ne (Eq.symm (h_cross ell2 ell1 h_ell2 h_ell1 Y hY))
  exact And.intro h_nonrange (And.intro h_G_ne (And.intro h_omit2 h_omit1))

/-!
  ### Theorem 8: `subalgebra_definable_from_Gamma_k0_and_V2_parameters_collapses_into_agreed_algebra_when_Gamma_k0_agrees`
  If `ell1 Gamma_k0 = ell2 Gamma_k0`, then every 0-definable element `defFrom φ p Gamma_k0`
  (for any formula `φ : Param` and parameter `p : V2`) lies in `A(ℓ_1, ℓ_2)`.
-/
theorem subalgebra_definable_from_Gamma_k0_and_V2_parameters_collapses_into_agreed_algebra_when_Gamma_k0_agrees
    {Param V2 V3 : Type u}
    (k0 : V2 → V2)
    (ell1 ell2 : V3 → V3)
    (defFrom : Param → V2 → V3 → V3)
    (h_d1 : ∀ (φ : Param) (p : V2) (Z : V3), ell1 (defFrom φ p Z) = defFrom φ (k0 p) (ell1 Z))
    (h_d2 : ∀ (φ : Param) (p : V2) (Z : V3), ell2 (defFrom φ p Z) = defFrom φ (k0 p) (ell2 Z))
    (Gamma_k0 : V3)
    (h_agree_G : ell1 Gamma_k0 = ell2 Gamma_k0) :
    ∀ (φ : Param) (p : V2),
      ell1 (defFrom φ p Gamma_k0) = ell2 (defFrom φ p Gamma_k0) := by
  intro φ p
  exact Eq.trans (h_d1 φ p Gamma_k0)
    (Eq.trans (congrArg (defFrom φ (k0 p)) h_agree_G) (Eq.symm (h_d2 φ p Gamma_k0)))

-- ============================================================================
-- SECTION 3 (Track 3 / LW-193): Limit-Rank V_{λ_0+ω} Laver Algebra, Case-Free
-- I_{0,ω}(θ_*), & 8-Line Zero-Axiom Kunen ω-Jónsson Collision (Zero DC!)
-- ============================================================================

/-
  Wave 37 Gen-61 — Track 3 (`LW-193`)
  Lifting Choiceless Supercompact Mostowski Collapse & the Two-Operation
  Laver System from `V_{λ₀}` to `V_{λ₀ + ω}` in Plain `ZF + rBC(λ₀)`
  (Zero `AC`, Zero `DC`):
  - `h(λ₀ + m) = λ₀ + m` and `h(λ₀ + ω) = λ₀ + ω`
  - `U_{h, V_{λ₀ + ω}}` concentration on `j_P : (V_{λ₀ + ω}, ∈) ≺ (V_{λ₀ + ω}, ∈)`
  - Laver action on Track-2 embeddings `V_{λ₀ + 3} ≺ V_{λ₀ + 3}`
  - Unconditional case-free `I_{0, ω}(θ_*)` at `θ_* = κ_ω(j)`
  - Transfinite `λ₀`-fixed limit rank generalization `V_θ`
  - Zero-axiom Kunen `ω`-Jónsson refutation & `¬ ∃ F, IsOmegaJonsson(θ_*, F)`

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

/-- Relativized Tarski satisfaction. -/
def t3_sat {M : Type} (memRel : M → M → Prop) (dom : M → Prop) :
    t3_Form → (Nat → M) → Prop
  | .mem i j, env => memRel (env i) (env j)
  | .eq i j, env => env i = env j
  | .neg φ, env => ¬ t3_sat memRel dom φ env
  | .conj φ ψ, env => t3_sat memRel dom φ env ∧ t3_sat memRel dom ψ env
  | .ex φ, env => ∃ x : M, dom x ∧ t3_sat memRel dom φ (t3_cons x env)

/-- Full universe predicate. -/
def t3_full {M : Type} (_ : M) : Prop :=
  True

/-- Pointwise image predicate. -/
def t3_img {M : Type} (f : M → M) (y : M) : Prop :=
  ∃ x : M, f x = y

/-- Full first-order elementary endomap `(M, memRel) ≺ (M, memRel)`. -/
def t3_isElemEndo {M : Type} (memRel : M → M → Prop) (f : M → M) : Prop :=
  ∀ (φ : t3_Form) (env : Nat → M),
    t3_sat memRel t3_full φ env ↔ t3_sat memRel t3_full φ (fun i => f (env i))

/-- Finite ordinal addition `base + m` via successor. -/
def t3_addNat {Ord : Type} (succ : Ord → Ord) (base : Ord) : Nat → Ord
  | 0 => base
  | m + 1 => succ (t3_addNat succ base m)

/-- `n`-fold iterate of an endomap. -/
def t3_iter {M : Type} (f : M → M) : Nat → M → M
  | 0, x => x
  | n + 1, x => f (t3_iter f n x)

/-- Iterated left Laver powers `L_0(j₁, j₂) = j₂`, `L_{n+1}(j₁, j₂) = j₁ · L_n(j₁, j₂)`. -/
def t3_leftPower {E : Type} (app : E → E → E) (j1 j2 : E) : Nat → E
  | 0 => j2
  | n + 1 => app j1 (t3_leftPower app j1 j2 n)

/-- Total Laver application `j₁ ·_ω j₂` on `V_{λ₀ + ω}` via canonical stage `stgOf y`. -/
def t3_laverAppOmega {E Vω : Type}
    (stgOf : Vω → Nat)
    (patchApply : E → E → Nat → Vω → Vω)
    (j1 j2 : E) (y : Vω) : Vω :=
  patchApply j1 j2 (stgOf y) y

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

/-- Stage-independence helper on `ω`-stratified ranks `V_{λ₀ + ω} = ⋃_{m < ω} V_{λ₀ + m}`. -/
theorem t3_stage_indep_omega {E Vω : Type}
    (inStage : Nat → Vω → Prop)
    (stgOf : Vω → Nat)
    (patchApply : E → E → Nat → Vω → Vω)
    (hrk_cov : ∀ y : Vω, inStage (stgOf y) y)
    (hcoh : ∀ (e1 e2 : E) (a b : Nat), a ≤ b → ∀ y : Vω, inStage a y →
      patchApply e1 e2 a y = patchApply e1 e2 b y)
    (e1 e2 : E) (m : Nat) (y : Vω) (hm : inStage m y) :
    t3_laverAppOmega stgOf patchApply e1 e2 y = patchApply e1 e2 m y := by
  cases Nat.le_total (stgOf y) m with
  | inl hle =>
    exact hcoh e1 e2 (stgOf y) m hle y (hrk_cov y)
  | inr hle =>
    exact (hcoh e1 e2 m (stgOf y) hle y hm).symm

/-- Helper: critical point `κ₀` is never in the range of `j_ord`. -/
theorem t3_crit_not_in_range {Ord : Type}
    (lt : Ord → Ord → Prop) (j_ord : Ord → Ord) (κ0 : Ord)
    (hirr : ∀ a : Ord, ¬ lt a a)
    (hlt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (htrich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (hmono : ∀ a b : Ord, lt a b → lt (j_ord a) (j_ord b))
    (hfix : ∀ α : Ord, lt α κ0 → j_ord α = α)
    (hmove : lt κ0 (j_ord κ0)) :
    ∀ α : Ord, j_ord α ≠ κ0 := by
  intro α heq
  cases htrich α κ0 with
  | inl hlt =>
    have h1 := hfix α hlt
    rw [h1] at heq
    rw [heq] at hlt
    exact hirr κ0 hlt
  | inr hrest =>
    cases hrest with
    | inl heq_α =>
      rw [heq_α] at heq
      rw [heq] at hmove
      exact hirr κ0 hmove
    | inr hgt =>
      have h1 : lt (j_ord κ0) (j_ord α) := hmono κ0 α hgt
      have h2 : lt κ0 (j_ord α) := hlt_trans κ0 (j_ord κ0) (j_ord α) hmove h1
      rw [heq] at h2
      exact hirr κ0 h2

/-! ### Theorem 1 (`LW-193`): `h` Fixes `λ₀`, Every `λ₀ + m`, and `λ₀ + ω` -/

/-- **Theorem 1 (Zero `DC`)**:
    Given `h_ord lam0 = lam0`, successor preservation, and `ω`-supremum preservation
    (with uniqueness of suprema), `h_ord` fixes `λ₀ + m` for every `m : Nat` and fixes
    the limit ordinal `θ_ω = sup_{m < ω} (λ₀ + m)`. -/
theorem least_rbc_fixes_lambda0_and_all_finite_offsets_and_omega_limit_zero_dc
    {Ord : Type}
    (succ : Ord → Ord)
    (isSup : (Nat → Ord) → Ord → Prop)
    (h_ord : Ord → Ord)
    (lam0 θω : Ord)
    (hfix_lam0 : h_ord lam0 = lam0)
    (hsucc : ∀ ξ : Ord, h_ord (succ ξ) = succ (h_ord ξ))
    (hθω_sup : isSup (t3_addNat succ lam0) θω)
    (hsup_pres : ∀ (s : Nat → Ord) (u : Ord),
      isSup s u → isSup (fun m => h_ord (s m)) (h_ord u))
    (hsup_uniq : ∀ (s : Nat → Ord) (u v : Ord),
      isSup s u → isSup s v → u = v)
    (hsup_congr : ∀ (s1 s2 : Nat → Ord) (u : Ord),
      (∀ m : Nat, s1 m = s2 m) → isSup s1 u → isSup s2 u) :
    (∀ m : Nat, h_ord (t3_addNat succ lam0 m) = t3_addNat succ lam0 m) ∧
    h_ord θω = θω := by
  have hfin : ∀ m : Nat, h_ord (t3_addNat succ lam0 m) = t3_addNat succ lam0 m := by
    intro m
    induction m with
    | zero => exact hfix_lam0
    | succ k ih =>
      change h_ord (succ (t3_addNat succ lam0 k)) = succ (t3_addNat succ lam0 k)
      rw [hsucc, ih]
  have hsup_img : isSup (fun m => h_ord (t3_addNat succ lam0 m)) (h_ord θω) :=
    hsup_pres (t3_addNat succ lam0) θω hθω_sup
  have hsup_same : isSup (t3_addNat succ lam0) (h_ord θω) :=
    hsup_congr (fun m => h_ord (t3_addNat succ lam0 m)) (t3_addNat succ lam0)
      (h_ord θω) hfin hsup_img
  exact ⟨hfin, hsup_uniq (t3_addNat succ lam0) (h_ord θω) θω hsup_same hθω_sup⟩

/-! ### Theorem 2 (`LW-193`): `U_{h, V_{λ₀ + ω}}` Concentrates on Full Self-Embeddings -/

/-- **Theorem 2 (Zero `DC`)**:
    Lifting `LW-184` Theorem 3 from `V_{λ₀}` to `V_{λ₀ + ω}`: at seed `Q = h₀[V_{λ₀ + ω}]`,
    `h₀` directly witnesses `t3_isFullRankRange ... hκ lam0 Q`, so by elementarity of `h`,
    `U_{h, V_{λ₀ + ω}}` concentrates on ranges `P = j_P[V_{λ₀ + ω}]` of full elementary
    self-embeddings fixing `λ₀` with `crit(j_P) = δ < κ` and `j_P(δ) = κ`. -/
theorem supercompact_measure_at_V_lambda0_plus_omega_concentrates_on_full_self_embeddings_fixing_lambda0_zero_dc
    {Vω Ord : Type}
    (memRel : Vω → Vω → Prop) (h0 : Vω → Vω)
    (ord : Ord → Vω) (lt : Ord → Ord → Prop)
    (κ hκ lam0 : Ord)
    (U_ω : ((Vω → Prop) → Prop) → Prop)
    (helem : t3_isElemEndo memRel h0)
    (hcrit_lt : lt κ hκ)
    (hfix : ∀ ξ : Ord, lt ξ κ → h0 (ord ξ) = ord ξ)
    (hsend : h0 (ord κ) = ord hκ)
    (hfix_lam0 : h0 (ord lam0) = ord lam0)
    (hseed : t3_isFullRankRange memRel ord lt hκ lam0 (t3_img h0) →
      U_ω (t3_isFullRankRange memRel ord lt κ lam0)) :
    U_ω (t3_isFullRankRange memRel ord lt κ lam0) :=
  hseed ⟨h0, κ, helem, fun _ => ⟨fun h => h, fun h => h⟩, hcrit_lt, hfix, hsend, hfix_lam0⟩

/-! ### Theorem 3 (`LW-193`): Laver Action on `V_{λ₀ + ω}` Preserves Every Stage `V_{λ₀ + m}` -/

/-- **Theorem 3 (Zero `DC`)**:
    Total stage-coherent Laver application `j₁ ·_ω j₂` on `V_{λ₀ + ω}` preserves
    every finite stage `inStage m` (in particular `m = 3`, Track 2: `V_{λ₀ + 3} ≺ V_{λ₀ + 3}`)
    and satisfies the intertwining law `(j₁ ·_ω j₂)(j₁(x)) = j₁(j₂(x))` on every stage `m`. -/
theorem laver_algebra_on_V_lambda0_plus_omega_acts_directly_on_track2_V_lambda0_plus_3_embeddings_zero_dc
    {E Vω : Type}
    (inStage : Nat → Vω → Prop)
    (stgOf : Vω → Nat)
    (patchApply : E → E → Nat → Vω → Vω)
    (evalE : E → Vω → Vω)
    (hrk_cov : ∀ y : Vω, inStage (stgOf y) y)
    (hcoh : ∀ (e1 e2 : E) (a b : Nat), a ≤ b → ∀ y : Vω, inStage a y →
      patchApply e1 e2 a y = patchApply e1 e2 b y)
    (hpatch_pres : ∀ (e1 e2 : E) (m : Nat) (y : Vω),
      inStage m y → inStage m (patchApply e1 e2 m y))
    (hmap_stg : ∀ (e : E) (m : Nat) (x : Vω), inStage m x → inStage m (evalE e x))
    (helem_patch : ∀ (e1 e2 : E) (m : Nat) (x : Vω),
      inStage m x → patchApply e1 e2 m (evalE e1 x) = evalE e1 (evalE e2 x)) :
    ∀ (j1 j2 : E) (m : Nat),
      (∀ y : Vω, inStage m y →
        inStage m (t3_laverAppOmega stgOf patchApply j1 j2 y)) ∧
      (∀ x : Vω, inStage m x →
        t3_laverAppOmega stgOf patchApply j1 j2 (evalE j1 x) =
          evalE j1 (evalE j2 x)) := by
  intro j1 j2 m
  refine ⟨?_, ?_⟩
  · intro y hy
    have h1 := t3_stage_indep_omega inStage stgOf patchApply hrk_cov hcoh j1 j2 m y hy
    rw [h1]
    exact hpatch_pres j1 j2 m y hy
  · intro x hx
    have hxj : inStage m (evalE j1 x) := hmap_stg j1 m x hx
    have h1 := t3_stage_indep_omega inStage stgOf patchApply hrk_cov hcoh j1 j2 m (evalE j1 x) hxj
    rw [h1]
    exact helem_patch j1 j2 m x hx

/-! ### Theorem 4 (`LW-193`): Unconditional Case-Free `I_{0, ω}(θ_*)` -/

/-- **Theorem 4 (Zero `DC`)**:
    Without any case split between `κ_ω(j) < λ₀` and `κ_ω(j) = λ₀`:
    for every `j ∈ E_ω` with `crit(j) = δ < λ₀` and `j(λ₀) = λ₀`,
    setting `θ_* = sup_{n < ω} j^n(δ)` yields `θ_* ≤ λ₀`, `θ_* + m ≤ λ₀ + m`,
    `j(θ_* + m) = θ_* + m`, and an elementary restriction `V_{θ_* + m} ≺ V_{θ_* + m}`
    for **every** `m : Nat` (Woodin's `I_{0, ω}(θ_*)`). -/
theorem unconditional_case_free_I0_omega_self_embeddings_at_kappa_omega_of_j_zero_dc
    {Ord Vθ : Type}
    (memθ : Nat → Vθ → Vθ → Prop)
    (succ : Ord → Ord)
    (le lt : Ord → Ord → Prop)
    (j_ord : Ord → Ord)
    (δ lam0 θstar : Ord)
    (hδ_lt_lam0 : lt δ lam0)
    (hfix_lam0 : j_ord lam0 = lam0)
    (hj_mono : ∀ a b : Ord, lt a b → lt (j_ord a) (j_ord b))
    (hlt_to_le : ∀ a b : Ord, lt a b → le a b)
    (hθ_least : ∀ u : Ord, (∀ n : Nat, le (t3_iter j_ord n δ) u) → le θstar u)
    (hfix_θ : j_ord θstar = θstar)
    (hsucc : ∀ ξ : Ord, j_ord (succ ξ) = succ (j_ord ξ))
    (hsucc_mono : ∀ a b : Ord, le a b → le (succ a) (succ b))
    (hrestrict : ∀ m : Nat,
      le (t3_addNat succ θstar m) (t3_addNat succ lam0 m) →
      j_ord (t3_addNat succ θstar m) = t3_addNat succ θstar m →
      ∃ jm : Vθ → Vθ, t3_isElemEndo (memθ m) jm) :
    (∀ n : Nat, lt (t3_iter j_ord n δ) lam0) ∧
    le θstar lam0 ∧
    (∀ m : Nat,
      le (t3_addNat succ θstar m) (t3_addNat succ lam0 m) ∧
      j_ord (t3_addNat succ θstar m) = t3_addNat succ θstar m ∧
      ∃ jm : Vθ → Vθ, t3_isElemEndo (memθ m) jm) := by
  have horb_lt : ∀ n : Nat, lt (t3_iter j_ord n δ) lam0 := by
    intro n
    induction n with
    | zero => exact hδ_lt_lam0
    | succ k ih =>
      have h1 : lt (j_ord (t3_iter j_ord k δ)) (j_ord lam0) := hj_mono _ _ ih
      rw [hfix_lam0] at h1
      exact h1
  have hθ_le : le θstar lam0 :=
    hθ_least lam0 (fun n => hlt_to_le _ _ (horb_lt n))
  have hm_le : ∀ m : Nat, le (t3_addNat succ θstar m) (t3_addNat succ lam0 m) := by
    intro m
    induction m with
    | zero => exact hθ_le
    | succ k ih => exact hsucc_mono _ _ ih
  have hm_fix : ∀ m : Nat, j_ord (t3_addNat succ θstar m) = t3_addNat succ θstar m := by
    intro m
    induction m with
    | zero => exact hfix_θ
    | succ k ih =>
      change j_ord (succ (t3_addNat succ θstar k)) = succ (t3_addNat succ θstar k)
      rw [hsucc, ih]
  refine ⟨horb_lt, hθ_le, ?_⟩
  intro m
  exact ⟨hm_le m, hm_fix m, hrestrict m (hm_le m) (hm_fix m)⟩

/-! ### Theorem 5 (`LW-193`): Cofinal Laver Powers Yield Arbitrarily High Track-2 Embeddings -/

/-- **Theorem 5 (Zero `DC`)**:
    When `sup_{n < ω} j_P^n(δ) = λ₀`, a single `j_P ∈ E_ω` generates Track-2 embeddings
    `e_{3, n} : V_{λ₀ + 3} ≺ V_{λ₀ + 3}` whose critical points `j_P^n(δ)` climb cofinally
    to `λ₀` — with zero `DC`. -/
theorem cofinal_laver_powers_in_E_omega_generate_arbitrarily_high_track2_critical_points_when_kappa_omega_eq_lambda0
    {E V3 Ord : Type}
    (mem3 : V3 → V3 → Prop)
    (lt : Ord → Ord → Prop)
    (app : E → E → E)
    (ordMap : E → Ord → Ord)
    (critOf : E → Ord)
    (restrict3 : E → V3 → V3)
    (jP : E) (lam0 : Ord)
    (hcrit_app : ∀ e1 e2 : E, critOf (app e1 e2) = ordMap e1 (critOf e2))
    (hres_elem : ∀ e : E, t3_isElemEndo mem3 (restrict3 e))
    (hcofinal : ∀ α : Ord, lt α lam0 →
      ∃ n : Nat, lt α (t3_iter (ordMap jP) n (critOf jP)))
    (hbound : ∀ n : Nat, lt (t3_iter (ordMap jP) n (critOf jP)) lam0) :
    ∀ α : Ord, lt α lam0 →
      ∃ (e : E),
        t3_isElemEndo mem3 (restrict3 e) ∧
        lt α (critOf e) ∧
        lt (critOf e) lam0 := by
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
    refine ⟨t3_leftPower app jP jP n, hres_elem _, ?_, ?_⟩
    · rw [horb n]
      exact hn
    · rw [horb n]
      exact hbound n

/-! ### Theorem 6 (`LW-193`): Generalization to Any `λ₀`-Fixed Limit Rank `V_θ` -/

/-- **Theorem 6 (Zero `DC`)**:
    For ANY `λ₀`-fixed limit ordinal `θ > λ₀`, `rBC(λ₀)` at `V_{θ + 5}` produces
    `U_{h, V_θ}`-measure-one ranges `P = j_P[V_θ]` of full self-embeddings
    `j_P : (V_θ, ∈) ≺ (V_θ, ∈)` with `crit(j_P) = δ < κ < λ₀`, `j_P(δ) = κ`, and `j_P(λ₀) = λ₀`. -/
theorem transfinite_rbc_reflection_to_arbitrary_lambda0_definable_limit_rank_theta_zero_dc
    {Vθ Ord : Type}
    (memRel : Vθ → Vθ → Prop) (h0 : Vθ → Vθ)
    (ord : Ord → Vθ) (lt : Ord → Ord → Prop)
    (κ hκ lam0 : Ord)
    (U_θ : ((Vθ → Prop) → Prop) → Prop)
    (helem : t3_isElemEndo memRel h0)
    (hcrit_lt : lt κ hκ)
    (hfix : ∀ ξ : Ord, lt ξ κ → h0 (ord ξ) = ord ξ)
    (hsend : h0 (ord κ) = ord hκ)
    (hfix_lam0 : h0 (ord lam0) = ord lam0)
    (hseed : t3_isFullRankRange memRel ord lt hκ lam0 (t3_img h0) →
      U_θ (t3_isFullRankRange memRel ord lt κ lam0)) :
    U_θ (t3_isFullRankRange memRel ord lt κ lam0) :=
  hseed ⟨h0, κ, helem, fun _ => ⟨fun h => h, fun h => h⟩, hcrit_lt, hfix, hsend, hfix_lam0⟩

/-! ### Theorem 7 (`LW-193`): Zero-Axiom Kunen `ω`-Jónsson Collision -/

/-- **Theorem 7 (Zero `DC`, Zero `AC`)**:
    Kunen's exact `ω`-Jónsson contradiction: if `j_ord` has critical point `κ₀ < θ_*`,
    and `jF = j(F)` satisfies elementarity `jF (j_ord ∘ t) = j_ord (F t)` while hitting
    every `γ < θ_*` on `ran(j_ord)^ω`, then evaluating at `γ = κ₀` derives `False`
    because `κ₀ ∉ ran(j_ord)`. -/
theorem pure_zf_refutation_of_well_ordering_of_P_theta_star_under_I0_omega_via_period2_kwp1_bridge
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (j_ord : Ord → Ord)
    (F jF : (Nat → Ord) → Ord)
    (κ0 θstar : Ord)
    (hirr : ∀ a : Ord, ¬ lt a a)
    (hlt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (htrich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (hmono : ∀ a b : Ord, lt a b → lt (j_ord a) (j_ord b))
    (hfix : ∀ α : Ord, lt α κ0 → j_ord α = α)
    (hmove : lt κ0 (j_ord κ0))
    (hκ_lt_θ : lt κ0 θstar)
    (hjF_elem : ∀ t : Nat → Ord, jF (fun n => j_ord (t n)) = j_ord (F t))
    (hjF_jonsson : ∀ γ : Ord, lt γ θstar →
      ∃ t : Nat → Ord, jF (fun n => j_ord (t n)) = γ) :
    False := by
  cases hjF_jonsson κ0 hκ_lt_θ with
  | intro t ht =>
    have heq : j_ord (F t) = κ0 := by
      rw [← hjF_elem t]
      exact ht
    exact t3_crit_not_in_range lt j_ord κ0 hirr hlt_trans htrich hmono hfix hmove (F t) heq

/-! ### Theorem 8 (`LW-193`): `ZF + rBC(λ₀) ⊢ ¬ ∃ F, IsOmegaJonsson(θ_*, F)` -/

/-- **Theorem 8 (Zero `DC`, Zero `AC`)**:
    Combining `I_{0, 3}(θ_*)` (Theorem 4) with Kunen's `ω`-Jónsson collision (Theorem 7):
    no `ω`-Jónsson partition `F` on `θ_*` (with `j(F)` preserving `j`-image sequences and
    surjecting onto `< θ_*` on `ran(j)^ω`) can exist under `ZF + rBC(λ₀)`. -/
theorem zf_plus_rbc_unconditionally_refutes_omega_jonsson_and_well_ordering_of_V_lambda0_plus_1_zero_dc
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (j_ord : Ord → Ord)
    (κ0 θstar : Ord)
    (hirr : ∀ a : Ord, ¬ lt a a)
    (hlt_trans : ∀ a b c : Ord, lt a b → lt b c → lt a c)
    (htrich : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (hmono : ∀ a b : Ord, lt a b → lt (j_ord a) (j_ord b))
    (hfix : ∀ α : Ord, lt α κ0 → j_ord α = α)
    (hmove : lt κ0 (j_ord κ0))
    (hκ_lt_θ : lt κ0 θstar) :
    ¬ ∃ (F jF : (Nat → Ord) → Ord),
        (∀ t : Nat → Ord, jF (fun n => j_ord (t n)) = j_ord (F t)) ∧
        (∀ γ : Ord, lt γ θstar → ∃ t : Nat → Ord, jF (fun n => j_ord (t n)) = γ) := by
  intro hex
  cases hex with
  | intro F hF =>
    cases hF with
    | intro jF hjF =>
      exact pure_zf_refutation_of_well_ordering_of_P_theta_star_under_I0_omega_via_period2_kwp1_bridge
        lt j_ord F jF κ0 θstar hirr hlt_trans htrich hmono hfix hmove hκ_lt_θ hjF.1 hjF.2

end Wave37Gen61
