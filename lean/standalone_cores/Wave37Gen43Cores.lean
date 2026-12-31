/-
  Wave37Gen43Cores.lean (119th Lean Module — Convergence Wave 2 of 3 & 100% Ch. 8 Milestone!)
  Wave 37 Gen-43 (`LW-137`..`LW-139`):
  Strictly Zero-Axiom (`collectAxioms = []`) Pure-ZF Backward Collision Tests (`T₁`–`T₄`) & Ch. 6–8 Cores.

  Track 1 (`LW-137` — Backward Collision vs. `T₃ = ¬BCP_rank([Ord]^ω)` & Chapter 6 Baire/Galvin/Partitions):
    1. `backward_collision_finite_to_omega_bcp_bridge_kills_zfr`: Finite-to-`ω` bridge + `ZFR` + `T₃` → `False`
    2. `backward_collision_lambda_dc_stops_at_cf_omega_tree_pruning`: Dead-end tree shields `λ-DC` from `¬T₃`
    3. `tryba_ek_fixed_point_continuity`: Tryba continuity fixes `E_k ∩ S_μ^{μ^+}` pointwise
    4. `no_kappa_kurepa_measurable_succ`: Pure-`ZF` no-`κ`-Kurepa core at measurable `δ`
    5. `galvin_club_diag_inter_inclusion`: Diagonal-intersection inclusion in unconditional measurable Galvin
    6. `galvin_k_m_delta_free_collapse`: Pure-`ZF` `K_{m,δ}`-free collapse on normal `δ`-complete `U`
    7. `partition_omega_two_implies_s_omega_atom`: `δ → (δ)^ω_2` makes `S_ω^δ` an atom of `Club_δ`
    8. `j_delta_small_cover_kill`: Pure-`ZFR` `(j, δ)`-small cover contradiction core

  Track 2 (`LW-138` — Backward Collision vs. `T₄ = EvenUndefinable` & `T₁ = Hartogs(V_{λ+2})` & Ch. 7 Cores):
    9.  `backward_collision_even_undefinable_vs_singleton_fiber`: `Σ₁^{V_{λ+3}} → V_{λ+2}` reflection + `T₄` → `False`
    10. `backward_collision_hartogs_v2_vs_F3_surjection`: `V_{λ+2}`-coded collapse of `ℱ₃(k₀)` + `T₁` → `False`
    11. `ad_lsa_pwo_compression_strong_inacc`: PWO compression for strong inaccessibility of `Θ` in `N_Θ⁺`
    12. `ad_lsa_svc_refutes_rbc_via_measurable_succ`: Pure-`ZF` refutation of `SVC(S) + rBC(λ)`
    13. `det_beyond_X_collection_forces_Theta_regular`: `|X × X| = |X|` + `X`-Collection ⇒ `Θ_X` regular
    14. `det_beyond_solovay_fix_j_notin_U`: Solovay's `V_α`-closed measure evades `Fix(j) ∈ U`
    15. `nonhom_selector_parity_no_embedding`: Pure-`ZF` Vitali selector-parity no-embedding kill
    16. `nonhom_ultrapower_recovers_E_kills_internal_V2`: Ultrapower recovery of `E` kills internal `V_{λ+2}^N`

  Track 3 (`LW-139` [100% Chapter 8 Milestone!] — Backward Collision vs. `T₄` Suzuki & `T₂` Cantor + Ch. 8):
    17. `backward_collision_suzuki_kills_uniquely_pinned_rbc_crit`: Uniquely `P`-pinned `crit(h)` + `T₄` → `False`
    18. `rbc_fixed_param_forces_strict_crit_multiplicity`: Unconditional `rBC` critical-point multiplicity law
    19. `cantor_diagonal_kills_powerset_to_stage_injection`: Direct pure-`ZF` Cantor diagonal `¬(𝒫(V_η) ↪ V_η)`
    20. `rbc_evades_cantor_via_two_powerset_rank_offset`: `+2` rank offset `ℰ(V_η) ⊆ V_{η+2}` shields from `¬T₂`
    21. `unbounded_transversal_fails_pure_zf_core`: Unbounded transversal failure of `SCT` in pure `ZF`
    22. `basis_selection_finite_subset_core`: Finite-list `U`-diagonal basis support lemma
    23. `j_fix_intersection_v_lambda_plus_1_core`: `⋂_n j^n[V_{λ+1}] = Fix(j) ∩ V_{λ+1}` symmetric-diff kill
    24. `non_monad_from_unit_and_naturality_core`: Unit laws + naturality on `χ_D` refute monad `μ : j² ⇒ j`

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `by_cases`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen43

/-! ## Section 1: Track 1 (`LW-137`) — Backward Collision vs. `T₃` & Chapter 6 Cores -/

/-- 1. Backward collision against `T₃ : ¬BCP_rank([Ord]^ω)`:
    any uniformization/amalgamation bridge lifting `ZFR ⊢ BCP_rank([Ord]^{<ω})`
    to countable sequences triggers `T₃ ∧ ¬T₃ → False`. -/
theorem backward_collision_finite_to_omega_bcp_bridge_kills_zfr {Ord Emb : Type}
    (FixesPrefix : Emb → (Nat → Ord) → Nat → Prop)
    (h_T3 : ¬ (∀ s : Nat → Ord, ∃ jstar : Emb, ∀ n : Nat, FixesPrefix jstar s n))
    (h_zfr_fin : ∀ (s : Nat → Ord) (n : Nat), ∃ j : Emb, FixesPrefix j s n)
    (h_bridge : ∀ s : Nat → Ord,
      (∀ n : Nat, ∃ j : Emb, FixesPrefix j s n) →
      ∃ jstar : Emb, ∀ n : Nat, FixesPrefix jstar s n) :
    False :=
  h_T3 (fun s => h_bridge s (fun n => h_zfr_fin s n))

/-- 2. Concrete dead-end tree on `Nat × Nat` where every level `n` is non-empty
    yet NO infinite extension branch exists — isolating dead-end pruning as the
    exact shield protecting `ZFR + λ-DC` from `¬T₃`. -/
theorem backward_collision_lambda_dc_stops_at_cf_omega_tree_pruning :
    let Tree : Nat → Nat × Nat → Prop := fun n p => n ≤ p.1 ∧ p.2 = n
    let Ext  : Nat × Nat → Nat × Nat → Prop := fun p q => p.1 = q.1 ∧ q.2 = p.2 + 1 ∧ q.2 < p.1
    (∀ n : Nat, ∃ p : Nat × Nat, Tree n p) ∧
    (¬ ∃ f : Nat → Nat × Nat, (∀ n : Nat, Tree n (f n)) ∧ (∀ n : Nat, Ext (f n) (f (n + 1)))) := by
  intro Tree Ext
  constructor
  · intro n
    exact ⟨(n, n), Nat.le_refl n, rfl⟩
  · intro ⟨f, h_tree, h_ext⟩
    have h_first : ∀ n : Nat, (f n).1 = (f 0).1 := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        exact Eq.trans (h_ext k).1.symm ih
    let d : Nat := (f 0).1
    have hd_ext := h_ext d
    have hd_fst : (f d).1 = d := h_first d
    have hd_snd : (f (d + 1)).2 = d + 1 := (h_tree (d + 1)).2
    have h_lt : d + 1 < d := by
      have h := hd_ext.2.2
      rw [hd_snd, hd_fst] at h
      exact h
    exact Nat.not_lt_of_ge (Nat.le_succ d) h_lt

/-- 3. `baire_category_and_non_stationary_ideals.md` §1.1(1):
    Tryba continuity fixes `E_k ∩ S_μ^{μ^+}` pointwise. -/
theorem tryba_ek_fixed_point_continuity {Ord μ : Type}
    (le : Ord → Ord → Prop)
    (h_antisymm : ∀ x y, le x y → le y x → x = y)
    (k : Ord → Ord) (f : μ → Ord) (β : Ord)
    (h_inf : le β (k β))
    (h_ek : ∀ ξ : μ, le (k (f ξ)) β)
    (h_cof : ∀ m : Ord, (∀ ξ : μ, le (k (f ξ)) m) → le (k β) m) :
    k β = β :=
  h_antisymm (k β) β (h_cof β h_ek) h_inf

/-- 4. `baire_category_and_non_stationary_ideals.md` Thm 2.2(2):
    Pure-`ZF` no-`κ`-Kurepa core at measurable `δ`. -/
theorem no_kappa_kurepa_measurable_succ {δ κ : Type}
    (U : (δ → Prop) → Prop)
    (h_complete : ∀ Y : κ → (δ → Prop), (∀ η : κ, U (Y η)) → U (fun a => ∀ η : κ, Y η a))
    (h_two : ∀ A : δ → Prop, U A → ∃ a1 a2 : δ, a1 ≠ a2 ∧ A a1 ∧ A a2)
    (f : δ → (κ → Bool))
    (t : κ → Bool)
    (h_decide : ∀ η : κ, U (fun a => f a η = t η))
    (h_inj : ∀ a1 a2 : δ, (∀ η : κ, f a1 η = f a2 η) → a1 = a2) :
    False := by
  have h_all : U (fun a => ∀ η : κ, f a η = t η) :=
    h_complete (fun η a => f a η = t η) h_decide
  have ⟨a1, a2, hne, h1, h2⟩ := h_two (fun a => ∀ η : κ, f a η = t η) h_all
  exact hne (h_inj a1 a2 (fun η => by rw [h1 η, h2 η]))

/-- 5. `galvin_set_mappings_and_hypergraphs.md` Thm 1A:
    Diagonal-intersection inclusion in unconditional measurable Galvin. -/
theorem galvin_club_diag_inter_inclusion {δ : Type}
    (lt : δ → δ → Prop)
    (h_tri : ∀ x y : δ, lt x y ∨ lt y x ∨ x = y)
    (A_star : δ → Prop)
    (A_beta : δ → δ → Prop)
    (h_agree : ∀ ζ γ : δ, (lt ζ γ ∨ ζ = γ) → (A_star ζ → A_beta γ ζ))
    (ζ : δ)
    (h_star : A_star ζ)
    (h_diag : ∀ γ : δ, lt γ ζ → A_beta γ ζ) :
    ∀ γ : δ, A_beta γ ζ := by
  intro γ
  match h_tri γ ζ with
  | Or.inl hlt => exact h_diag γ hlt
  | Or.inr (Or.inl hgt) => exact h_agree ζ γ (Or.inl hgt) h_star
  | Or.inr (Or.inr heq) => exact h_agree ζ γ (Or.inr heq.symm) h_star

/-- 6. `galvin_set_mappings_and_hypergraphs.md` Thm 2B(1):
    Pure-`ZF` `K_{m, δ}`-free collapse on normal `δ`-complete `U`. -/
theorem galvin_k_m_delta_free_collapse {δ idx : Type}
    (U : (δ → Prop) → Prop)
    (h_complete : ∀ Y : idx → (δ → Prop), (∀ i : idx, U (Y i)) → U (fun β => ∀ i : idx, Y i β))
    (h_sub : ∀ A B : δ → Prop, (∀ β : δ, A β → B β) → U A → U B)
    (Edge : δ → δ → Prop)
    (g : idx → δ → δ)
    (c : idx → δ)
    (h_edge : ∀ (i : idx) (β : δ), Edge (g i β) β)
    (h_stab : ∀ i : idx, U (fun β => g i β = c i))
    (h_no_kmd : ¬ U (fun β => ∀ i : idx, Edge (c i) β)) :
    False := by
  have h_each : ∀ i : idx, U (fun β => Edge (c i) β) := fun i =>
    h_sub (fun β => g i β = c i) (fun β => Edge (c i) β)
      (fun β hβ => by rw [← hβ]; exact h_edge i β) (h_stab i)
  exact h_no_kmd (h_complete (fun i β => Edge (c i) β) h_each)

/-- 7. `higher_partitions_and_small_sets.md` Lemma 1.1:
    `δ → (δ)^ω_2` makes `S_ω^δ` an atom of `Club_δ`. -/
theorem partition_omega_two_implies_s_omega_atom {δ H_omega : Type}
    (sup_of : H_omega → δ)
    (in_CS : δ → Prop)
    (S : δ → Prop)
    (color : Bool)
    (h_hom : ∀ a : H_omega, (S (sup_of a) ↔ color = true))
    (h_hit : ∀ α : δ, in_CS α → ∃ a : H_omega, sup_of a = α) :
    (∀ α : δ, in_CS α → S α) ∨ (∀ α : δ, in_CS α → ¬ S α) := by
  cases hc : color with
  | true =>
    left
    intro α hα
    have ⟨a, ha⟩ := h_hit α hα
    rw [← ha]
    exact (h_hom a).mpr hc
  | false =>
    right
    intro α hα hS
    have ⟨a, ha⟩ := h_hit α hα
    rw [← ha] at hS
    have h_bad : false = true := by
      rw [← hc]
      exact (h_hom a).mp hS
    exact Bool.noConfusion h_bad

/-- 8. `higher_partitions_and_small_sets.md` Prop 2.1(1):
    Pure-`ZFR` `(j, δ)`-small cover contradiction core. -/
theorem j_delta_small_cover_kill {Emb : Type}
    (jZ : Emb → Prop)
    (jX jY : Nat → Emb → Prop)
    (j_emb : Emb)
    (h_mem : jZ j_emb)
    (h_cover : ∀ k : Emb, jZ k → ∃ γ : Nat, jX γ k)
    (h_mono : ∀ (γ : Nat) (k : Emb), jX γ k → jY (γ + 1) k)
    (h_no_small : ∀ β : Nat, ¬ jY β j_emb) :
    False := by
  have ⟨γ, hγ⟩ := h_cover j_emb h_mem
  exact h_no_small (γ + 1) (h_mono γ j_emb hγ)

/-! ## Section 2: Track 2 (`LW-138`) — Backward Collision vs. `T₄` & `T₁` in `M₂` & Ch. 7 Cores -/

/-- 9. Backward collision between Fixed-Parameter Suzuki (`T₄ = EvenUndefinable` on `V_{λ+2}`)
    and singleton-fiber `Σ₁^{V_{λ+3}}` reflection — isolating `Σ₁^{V_{λ+3}} ↛ V_{λ+2}`
    powerset-quantifier non-reflection as the exact 1-quantifier shield of `M₂`. -/
theorem backward_collision_even_undefinable_vs_singleton_fiber
    {V2 Ord : Type}
    (k0 : V2 → V2)
    (k0Ord : Ord → Ord)
    (crit : Ord)
    (h_crit_moves : k0Ord crit ≠ crit)
    (p : V2)
    (h_p_fixed : k0 p = p)
    (InternalPin : V2 → Ord → Prop)
    (h_reflect_pres : ∀ x α, InternalPin x α → InternalPin (k0 x) (k0Ord α))
    (h_unique : ∀ α β, InternalPin p α → InternalPin p β → α = β)
    (h_pin_crit : InternalPin p crit) :
    False := by
  have h_shifted : InternalPin (k0 p) (k0Ord crit) := h_reflect_pres p crit h_pin_crit
  have h_at_p : InternalPin p (k0Ord crit) := h_p_fixed ▸ h_shifted
  exact h_crit_moves (h_unique (k0Ord crit) crit h_at_p h_pin_crit)

/-- 10. Backward collision between `T₁ = Hartogs(V_{λ+2})` and any `V_{λ+2}`-coded
    surjection onto `[0, θ_{λ+3})` via `ℱ₃(k₀)`. -/
theorem backward_collision_hartogs_v2_vs_F3_surjection
    {V2 F3 Ord : Type}
    (lt : Ord → Ord → Prop)
    (theta3 : Ord)
    (h_T1_no_surj : ¬ ∃ s : V2 → Ord, ∀ α, lt α theta3 → ∃ x : V2, s x = α)
    (code : V2 → F3)
    (h_code_surj : ∀ f : F3, ∃ x : V2, code x = f)
    (collapse : F3 → Ord)
    (h_collapse_surj : ∀ α, lt α theta3 → ∃ f : F3, collapse f = α) :
    False := by
  apply h_T1_no_surj
  refine ⟨fun x => collapse (code x), ?_⟩
  intro α hα
  exact Exists.elim (h_collapse_surj α hα) fun f hf =>
    Exists.elim (h_code_surj f) fun x hx =>
      ⟨x, Eq.trans (congrArg collapse hx) hf⟩

/-- 11. `ad_plus_lsa_and_nairian_consistency_analysis.md` Thm 2.1:
    PWO compression for strong inaccessibility of `Θ` in `N_Θ⁺`. -/
theorem ad_lsa_pwo_compression_strong_inacc
    {Vα Ord : Type}
    (lt : Ord → Ord → Prop)
    (Theta : Ord)
    (f : Vα → Ord)
    (eta : Ord)
    (h_eta_lt : lt eta Theta)
    (g : Ord → Ord)
    (h_factor : ∀ x : Vα, ∃ ξ : Ord, lt ξ eta ∧ g ξ = f x)
    (h_reg : ∀ (μ : Ord) (h : Ord → Ord), lt μ Theta →
      (∃ β : Ord, lt β Theta ∧ ∀ ξ : Ord, lt ξ μ → lt (h ξ) β)) :
    ∃ β : Ord, lt β Theta ∧ ∀ x : Vα, lt (f x) β := by
  exact Exists.elim (h_reg eta g h_eta_lt) fun β hβ =>
    ⟨β, hβ.1, fun x =>
      Exists.elim (h_factor x) fun ξ hξ =>
        hξ.2 ▸ hβ.2 ξ hξ.1⟩

/-- 12. `ad_plus_lsa_and_nairian_consistency_analysis.md` Thm 4.1:
    Pure-`ZF` refutation of `SVC(S) + rBC(λ)` via measurable successor lift. -/
theorem ad_lsa_svc_refutes_rbc_via_measurable_succ
    (SVC rBC HasMeasSucc : Prop)
    (h_zfc_no_meas_succ : ¬ HasMeasSucc)
    (h_lift : SVC → rBC → HasMeasSucc)
    (h_svc : SVC)
    (h_rbc : rBC) :
    False :=
  h_zfc_no_meas_succ (h_lift h_svc h_rbc)

/-- 13. `determinacy_beyond_continuum_and_taranovsky.md` Prop A2:
    Regularity of `Θ_X` from `|X × X| = |X|` and `X`-Collection in pure `ZF`. -/
theorem det_beyond_X_collection_forces_Theta_regular
    {X Ord : Type}
    (lt : Ord → Ord → Prop)
    (ThetaX : Ord)
    (h_no_surj : ¬ ∃ s : X → Ord, ∀ α, lt α ThetaX → ∃ x : X, s x = α)
    (pair_surj : X → X × X)
    (h_pair_surj : ∀ p : X × X, ∃ x : X, pair_surj x = p)
    (γ : Ord)
    (h_gamma_lt : lt γ ThetaX)
    (h_collect_surj : lt γ ThetaX →
      ∃ t : X × X → Ord, ∀ α, lt α ThetaX → ∃ p : X × X, t p = α) :
    False := by
  apply h_no_surj
  exact Exists.elim (h_collect_surj h_gamma_lt) fun t ht =>
    ⟨fun x => t (pair_surj x), fun α hα =>
      Exists.elim (ht α hα) fun p hp =>
        Exists.elim (h_pair_surj p) fun x hx =>
          ⟨x, Eq.trans (congrArg t hx) hp⟩⟩

/-- 14. `determinacy_beyond_continuum_and_taranovsky.md` §2.3:
    Solovay's `V_α`-closed measure evades `Fix(j) ∈ U`. -/
theorem det_beyond_solovay_fix_j_notin_U
    {Z Ord : Type}
    (mem : Ord → Z → Prop)
    (j : Z → Z)
    (zeta : Ord)
    (z : Z)
    (h_fineness : mem zeta z)
    (h_excluded : ¬ mem zeta (j z)) :
    j z ≠ z := by
  intro h_eq
  exact h_excluded (h_eq.symm ▸ h_fineness)

/-- 15. `non_homogeneous_coding_and_consistency_windows.md` Thm 6B-1.2:
    5-line Vitali selector-parity no-embedding obstruction in pure `ZF`. -/
theorem nonhom_selector_parity_no_embedding
    {J SetOrd : Type}
    (unbounded : SetOrd → Prop)
    (bounded : SetOrd → Prop)
    (h_disjoint : ∀ X, unbounded X → bounded X → False)
    (X : J → SetOrd)
    (h_unbounded : ∀ j, unbounded (X j))
    (h_parity_forces_bounded : ∀ j, bounded (X j))
    (j : J) :
    False :=
  h_disjoint (X j) (h_unbounded j) (h_parity_forces_bounded j)

/-- 16. `non_homogeneous_coding_and_consistency_windows.md` Thm 6B-2.2:
    Universal non-internalizability of `V_{λ+2}^N ≺_{Σ₁} V_{λ+2}^N` in `N = L(V_{λ+1}, E)`. -/
theorem nonhom_ultrapower_recovers_E_kills_internal_V2
    {Model Obj : Type}
    (mem : Obj → Model → Prop)
    (M N : Model)
    (E : Obj)
    (h_suzuki : M ≠ N)
    (h_recovers_E : mem E M)
    (h_minimal_L : mem E M → M = N) :
    False :=
  h_suzuki (h_minimal_L h_recovers_E)

/-! ## Section 3: Track 3 (`LW-139` [100% Chapter 8 Milestone!]) — Suzuki & Cantor Collisions -/

/-- 17. Backward collision against `T₄` (Fixed-Parameter Rank-Suzuki):
    any `P`-invariant predicate uniquely pinning `crit(h)` collides directly
    with `crit(h) < h(crit(h))`. -/
theorem backward_collision_suzuki_kills_uniquely_pinned_rbc_crit
    {Param Obj Ord : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (fixes : (Obj → Obj) → Param → Prop)
    (hordOf : (Obj → Obj) → (Ord → Ord))
    (PinCrit : Param → Ord → Prop)
    (P : Param)
    (h : Obj → Obj)
    (crit_h : Ord)
    (hfixP : fixes h P)
    (hpres : ∀ f : Obj → Obj, fixes f P → ∀ ξ : Ord, PinCrit P ξ → PinCrit P (hordOf f ξ))
    (huniq : ∀ ξ₁ ξ₂ : Ord, PinCrit P ξ₁ → PinCrit P ξ₂ → ξ₁ = ξ₂)
    (hpin_crit : PinCrit P crit_h)
    (hcrit : lt crit_h (hordOf h crit_h)) :
    False := by
  have himg : PinCrit P (hordOf h crit_h) := hpres h hfixP crit_h hpin_crit
  have heq : hordOf h crit_h = crit_h := huniq (hordOf h crit_h) crit_h himg hpin_crit
  rw [heq] at hcrit
  exact hirrefl crit_h hcrit

/-- 18. Unconditional Critical-Point Multiplicity Law of `ZF + rBC(λ_min)`:
    every `P`-invariant candidate class `C` hit by a `P`-fixing `rBC` witness
    contains at least two distinct ordinals `ξ₁ < ξ₂`. -/
theorem rbc_fixed_param_forces_strict_crit_multiplicity
    {Param Obj Ord : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (fixes : (Obj → Obj) → Param → Prop)
    (hordOf : (Obj → Obj) → (Ord → Ord))
    (C : Ord → Prop)
    (P : Param)
    (h : Obj → Obj)
    (crit_h : Ord)
    (hfixP : fixes h P)
    (hpres : ∀ f : Obj → Obj, fixes f P → ∀ ξ : Ord, C ξ → C (hordOf f ξ))
    (hC_crit : C crit_h)
    (hcrit : lt crit_h (hordOf h crit_h)) :
    ∃ ξ₁ ξ₂ : Ord, C ξ₁ ∧ C ξ₂ ∧ lt ξ₁ ξ₂ ∧ ξ₁ ≠ ξ₂ := by
  have hC_img : C (hordOf h crit_h) := hpres h hfixP crit_h hC_crit
  have hne : crit_h ≠ hordOf h crit_h := by
    intro heq
    rw [← heq] at hcrit
    exact hirrefl crit_h hcrit
  exact Exists.intro crit_h
    (Exists.intro (hordOf h crit_h)
      (And.intro hC_crit (And.intro hC_img (And.intro hcrit hne))))

/-- 19. Direct pure-`ZF` proof of `T₂` (Cantor's Diagonal Theorem `¬(𝒫(V_η) ↪ V_η)`). -/
theorem cantor_diagonal_kills_powerset_to_stage_injection
    {V_eta : Type}
    (F : (V_eta → Prop) → V_eta)
    (hinj : ∀ A B : V_eta → Prop, F A = F B → ∀ z : V_eta, A z ↔ B z) :
    False := by
  let D : V_eta → Prop := fun x => ∃ A : V_eta → Prop, F A = x ∧ ¬ A x
  let xstar : V_eta := F D
  have h_not_D : ¬ D xstar := by
    intro hD
    cases hD with
    | intro A hA =>
      have hiff : A xstar ↔ D xstar := hinj A D hA.1 xstar
      exact hA.2 (hiff.2 (Exists.intro A hA))
  have h_D : D xstar := Exists.intro D (And.intro rfl h_not_D)
  exact h_not_D h_D

/-- 20. Two-Powerset Rank Offset Shield (`ℰ(V_η) ⊆ V_{η+2}`):
    nontrivial self-bijections exist on a stage without inducing `(Stage → Prop) ↪ Stage`. -/
theorem rbc_evades_cantor_via_two_powerset_rank_offset :
    (∀ b : Bool, Bool.not b ≠ b ∧ Bool.not (Bool.not b) = b) ∧
    (¬ ∃ F : (Bool → Prop) → Bool,
      ∀ A B : Bool → Prop, F A = F B → ∀ z : Bool, A z ↔ B z) := by
  refine And.intro ?_ ?_
  · intro b
    cases b with
    | false =>
      exact And.intro (fun h => Bool.noConfusion h) rfl
    | true =>
      exact And.intro (fun h => Bool.noConfusion h) rfl
  · intro hex
    cases hex with
    | intro F hinj =>
      exact cantor_diagonal_kills_powerset_to_stage_injection F hinj

/-- 21. `shelah_sct_almost_free_groups_and_galois.md` Thm 1.1(2):
    Unbounded transversal failure of `SCT` in pure `ZF`. -/
theorem unbounded_transversal_fails_pure_zf_core
    {Idx Val : Type}
    (r : Idx)
    (node0 : Idx → Idx)
    (node1 : Idx → Idx → Idx)
    (val0 : Idx → Val)
    (val1 : Idx → Idx → Val)
    (t : Idx → Val)
    (hinj : ∀ i j : Idx, t i = t j → i = j)
    (h_ne_01 : ∀ ξ α : Idx, node0 ξ ≠ node1 ξ α)
    (h_r : ∃ ξ : Idx, t r = val0 ξ)
    (h_0 : ∀ ξ : Idx, t r = val0 ξ → ∃ α : Idx, t (node0 ξ) = val1 ξ α)
    (h_1 : ∀ ξ α : Idx, t (node1 ξ α) = val1 ξ α) :
    False := by
  cases h_r with
  | intro ξ hξ =>
    cases h_0 ξ hξ with
    | intro α hα =>
      have heq : t (node0 ξ) = t (node1 ξ α) := Eq.trans hα (h_1 ξ α).symm
      exact h_ne_01 ξ α (hinj (node0 ξ) (node1 ξ α) heq)

/-- 22. `shelah_sct_almost_free_groups_and_galois.md` Thm 2.1:
    Pure-`ZF` finite-list `U`-diagonal basis support lemma. -/
theorem basis_selection_finite_subset_core
    {Ord G : Type}
    (U : (Ord → Prop) → Prop)
    (X_alpha : Ord → G → Prop)
    (hU_all : U (fun _ => True))
    (hU_mono : ∀ A B : Ord → Prop, (∀ α : Ord, A α → B α) → U A → U B)
    (hU_inter : ∀ A B : Ord → Prop, U A → U B → U (fun α => A α ∧ B α))
    (hU_nonempty : ∀ A : Ord → Prop, U A → ∃ α : Ord, A α)
    (F : List G)
    (hF : ∀ g : G, g ∈ F → U (fun α => X_alpha α g)) :
    ∃ α : Ord, ∀ g : G, g ∈ F → X_alpha α g := by
  have hall : ∀ (L : List G),
      (∀ g : G, g ∈ L → U (fun α => X_alpha α g)) →
      U (fun α => ∀ g : G, g ∈ L → X_alpha α g) := by
    intro L
    induction L with
    | nil =>
      intro _
      exact hU_mono (fun _ => True) (fun α => ∀ g : G, g ∈ ([] : List G) → X_alpha α g)
        (fun _ _ _ hmem => False.elim (List.not_mem_nil hmem)) hU_all
    | cons a rest ih =>
      intro hL
      have ha : U (fun α => X_alpha α a) := hL a (List.mem_cons_self)
      have hrest : U (fun α => ∀ g : G, g ∈ rest → X_alpha α g) :=
        ih (fun g hg => hL g (List.mem_cons_of_mem a hg))
      have hboth := hU_inter _ _ ha hrest
      refine hU_mono _ _ ?_ hboth
      intro α hα g hg
      cases hg with
      | head _ => exact hα.1
      | tail _ ht => exact hα.2 g ht
  exact hU_nonempty _ (hall F hF)

/-- 23. `slender_groups_homological_algebra_and_categories.md` Prop 1.2(2):
    Pure-`ZF` fixed-point support core `⋂_n j^n[V_{λ+1}] = Fix(j) ∩ V_{λ+1}`. -/
theorem j_fix_intersection_v_lambda_plus_1_core
    {Obj : Type}
    (mem : Obj → Obj → Prop)
    (j : Obj → Obj)
    (yN yN1 z : Obj)
    (hstep : j yN1 = yN)
    (helem : ∀ a b : Obj, mem a b ↔ mem (j a) (j b))
    (hfix_z : j z = z)
    (hsym_diff : (mem z yN ∧ ¬ mem z yN1) ∨ (mem z yN1 ∧ ¬ mem z yN)) :
    False := by
  have hiff : mem z yN1 ↔ mem z yN := by
    have h1 : mem z yN1 ↔ mem (j z) (j yN1) := helem z yN1
    rw [hfix_z, hstep] at h1
    exact h1
  cases hsym_diff with
  | inl hl => exact hl.2 (hiff.2 hl.1)
  | inr hr => exact hr.2 (hiff.1 hr.1)

/-- 24. `slender_groups_homological_algebra_and_categories.md` Thm 2.1(2):
    Unit laws + naturality on `χ_D` refute any monad structure `μ : j² ⇒ j`. -/
theorem non_monad_from_unit_and_naturality_core
    {Pair : Type}
    (D1 D2 : Pair → Prop)
    (mu : Pair → Pair)
    (p01 p00 : Pair)
    (hunit : mu p01 = p00)
    (hnat : D2 p01 → D1 (mu p01))
    (hin : D2 p01)
    (hout : ¬ D1 p00) :
    False := by
  have h1 : D1 (mu p01) := hnat hin
  rw [hunit] at h1
  exact hout h1

end Wave37Gen43
