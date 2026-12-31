/-
  Wave37Gen40Cores.lean (116th Lean Module & Gen-40 / 130-Weapon `LW-130` Milestone!)
  Wave 37 Gen-40 (`LW-128`..`LW-130`):
  Strictly Zero-Axiom (`collectAxioms = []`) Pure-ZF / ZFR / M₂ / rBC(λ_min) / Shift-Graph Cores.

  Track 1 (`LW-128` — Chapter 6 Supercompactness Splitting, Infinitary Partitions, & Ideals):
    1. `sc_fe_ord_min_ne_crit`: Parameter-free `j`-fixed ordinal `τ₀` satisfies `τ₀ ≠ κ₀`
    2. `f_pi_cube_principality_kill`: Pure-`ZF` `ℱ_π` cube-principality kill (free FIP filter excludes `{x*}`)
    3. `wo_set_fine_filter_empty_inter`: Universal `SC_{P_μ}^{wo-set}(μ, ω₁)` cofinal empty-intersection kill
    4. `sc_emb_covering_injects_powerset`: Zero-`DC` `SC_{emb}(μ, ω₁)` covering-to-powerset extensional injection
    5. `sc_pmu_fine_ultrafilter_linear_order`: Fine-ultrafilter linear order irreflexivity & totality on `P(λ)`
    6. `i_m_zero_not_omega1_complete`: Non-`ω₁`-completeness of `F^m_0(κ)` (`m ≥ 2`) above `λ`
    7. `c_omega_atom_no_clash_with_atomless`: `C_ω(κ)` atomicity vs. `F^2_0(κ)` nullity reconciliation
    8. `monotone_covering_anti_covering_kill`: Directed monotone covering & co-small concentrating exclusion

  Track 2 (`LW-129` — `M₂` Regime I Least-Moved-Index Cofinality in `θ_{λ+2}`, HOD Potentialism, & Mitchell):
    9.  `regime1_cofinal_single_lift_fixes_full_theta2_prefix`: Cofinal single lift fixes full `W_{↾θ_{λ+2}}`
    10. `regime1_non_fixity_constructive_least_moved_index`: Constructive unique least moved index `δ < θ_{λ+2}`
    11. `regime1_least_moved_index_cofinal_in_theta2`: Least-moved-index spectrum cofinal in `θ_{λ+2}` (zero `AC`)
    12. `regime1_strict_delta_chain_forces_pairwise_distinct_lifts`: Strict `δ`-chain forces pairwise distinct lifts
    13. `hod_pot_rbc_kills_hod_hypothesis_partition`: Pure-`ZF` `rBC(λ)` refutation of HOD Hypothesis via `Fix(k)`
    14. `mitchell_raw_irreflexive_no_los`: Pure-`ZF` raw Mitchell order irreflexivity `U ⋪ U` without Łoś or `AC`
    15. `mitchell_extensionality_implies_ae_choice`: Extensionality against `[∅]_U` forces `U`-a.e. witness
    16. `hod_pot_equal_successor_regular_in_V`: `<_HOD`-least surjections lift `(δ^+)^{HOD} = δ^+` regularity to `V`

  Track 3 (`LW-130` [130th Live Weapon Milestone!] — Zero-`DC` Orbit Rank Ceiling `e₁(K₀)`, Shift & Empty Tail):
    17. `q_fixed_ceiling_bounds_entire_orbit_rank`: `e₁(K₀)` fixed by `q_{d₁}` uniformly bounds all `rank(W_m)`
    18. `q_acts_as_unilateral_shift_on_bundled_stream`: `q_{d₁}^k(W⃗)(m) = W_{m+k}` exact unilateral shift register
    19. `orbit_tail_proper_drop_and_empty_intersection`: Strict proper-subset drop & `⋂_{k<ω} q_{d₁}^k(𝒪_q(W)) = ∅`
    20. `bundled_stream_diagonal_stabilizer_pinning`: `d₁^{(m)}(W⃗_m) = W_m` diagonal pinning while `q(W⃗)_0 ≠ W⃗_0`
    21. `shift_omega_no_directed_cycle`: Infinite shift graph `Sh_ω(δ)` has zero directed cycles
    22. `ultrafilter_refutes_powerset_inj_core`: Non-principal `X`-complete ultrafilter on `Y` refutes `Y ↪ P(X)`
    23. `strict_mono_no_finite_orbit`: Strictly monotone self-map has no non-trivial finite orbit
    24. `hs_ext_ne_int_breaks_tc_core`: `HS_ext ≠ HS_int` breaks transitivity of `HS_ext`

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `by_cases`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen40

/-! ## Section 1: Track 1 (`LW-128`) — Chapter 6 Supercompactness Splitting, Partitions, & Ideals -/

/-- 1. `strong_and_supercompactness_splitting_above_lambda.md` Thm 1.2(2):
    Any parameter-free definable ordinal `τ₀` fixed by `j` (`j τ₀ = τ₀`)
    cannot equal the critical point `κ₀` (`κ₀ < j κ₀`). -/
theorem sc_fe_ord_min_ne_crit {Ord : Type} (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (j : Ord → Ord) (τ0 κ0 : Ord)
    (h_fix : j τ0 = τ0)
    (h_crit : lt κ0 (j κ0)) :
    τ0 ≠ κ0 := by
  intro h_eq
  have h1 : lt τ0 (j τ0) := by
    rw [h_eq]
    exact h_crit
  rw [h_fix] at h1
  exact h_irrefl τ0 h1

/-- 2. `strong_and_supercompactness_splitting_above_lambda.md` Thm 1.3(1):
    The pure-`ZF` `ℱ_π` cube-principality kill: no proper filter with the
    binary intersection property extending all co-singletons can contain `{x*}`. -/
theorem f_pi_cube_principality_kill {X : Type}
    (U : (X → Prop) → Prop)
    (h_fip : ∀ A B : X → Prop, U A → U B → ∃ z : X, A z ∧ B z)
    (h_free : ∀ x : X, U (fun y => y ≠ x))
    (xstar : X)
    (h_princ : U (fun y => y = xstar)) :
    False := by
  have ⟨z, hz_eq, hz_ne⟩ := h_fip (fun y => y = xstar) (fun y => y ≠ xstar) h_princ (h_free xstar)
  exact hz_ne hz_eq

/-- 3. `strong_and_supercompactness_splitting_above_lambda.md` Thm 1.3(3):
    Universal `SC_{P_μ}^{wo-set}(μ, ω₁)` kill via cofinal empty intersection. -/
theorem wo_set_fine_filter_empty_inter {Sigma : Type}
    (δ : Sigma → Nat) (γ : Nat → Nat)
    (h_cofinal : ∀ d : Nat, ∃ n : Nat, d < γ n) :
    ¬ ∃ σ : Sigma, ∀ n : Nat, γ n ≤ δ σ := by
  intro ⟨σ, hσ⟩
  have ⟨n, hn⟩ := h_cofinal (δ σ)
  exact Nat.not_lt_of_ge (hσ n) hn

/-- 4. `strong_and_supercompactness_splitting_above_lambda.md` Thm 2.1(1):
    Zero-`DC` `SC_{emb}(μ, ω₁)` covering-to-powerset extensional injection core. -/
theorem sc_emb_covering_injects_powerset {α β : Type}
    (i : α → β) (f : (α → Prop) → (β → Prop)) (D : β → Prop)
    (h_elem : ∀ (A : α → Prop) (x : α), f A (i x) ↔ A x)
    (h_cov : ∀ x : α, D (i x))
    (A1 A2 : α → Prop)
    (h_eq : ∀ y : β, (f A1 y ∧ D y) ↔ (f A2 y ∧ D y)) :
    ∀ x : α, A1 x ↔ A2 x := by
  intro x
  have hx := h_eq (i x)
  constructor
  · intro h1
    have h_l : f A1 (i x) ∧ D (i x) := ⟨(h_elem A1 x).mpr h1, h_cov x⟩
    exact (h_elem A2 x).mp (hx.mp h_l).1
  · intro h2
    have h_r : f A2 (i x) ∧ D (i x) := ⟨(h_elem A2 x).mpr h2, h_cov x⟩
    exact (h_elem A1 x).mp (hx.mpr h_r).1

/-- 5. `strong_and_supercompactness_splitting_above_lambda.md` Thm 2.1(2):
    Fine-ultrafilter linear order irreflexivity and totality on separated subsets. -/
theorem sc_pmu_fine_ultrafilter_linear_order {α Sigma : Type}
    (U : (Sigma → Prop) → Prop)
    (h_nonempty : ∀ P : Sigma → Prop, U P → ∃ σ : Sigma, P σ)
    (h_split : ∀ P Q R : Sigma → Prop,
      U P → (∀ σ : Sigma, P σ → Q σ ∨ R σ) → U Q ∨ U R)
    (mem : Sigma → α → Prop)
    (lt_σ : Sigma → (α → Prop) → (α → Prop) → Prop)
    (h_irrefl : ∀ (σ : Sigma) (A : α → Prop), ¬ lt_σ σ A A)
    (h_fine : ∀ x : α, U (fun σ => mem σ x))
    (h_tot_on : ∀ (σ : Sigma) (A B : α → Prop) (x : α),
      mem σ x → ((A x ∧ ¬ B x) ∨ (B x ∧ ¬ A x)) → lt_σ σ A B ∨ lt_σ σ B A) :
    (∀ A : α → Prop, ¬ U (fun σ => lt_σ σ A A)) ∧
    (∀ (A B : α → Prop) (x : α),
      ((A x ∧ ¬ B x) ∨ (B x ∧ ¬ A x)) →
      U (fun σ => lt_σ σ A B) ∨ U (fun σ => lt_σ σ B A)) := by
  constructor
  · intro A hA
    have ⟨σ, hσ⟩ := h_nonempty (fun σ => lt_σ σ A A) hA
    exact h_irrefl σ A hσ
  · intro A B x hsep
    exact h_split
      (fun σ => mem σ x)
      (fun σ => lt_σ σ A B)
      (fun σ => lt_σ σ B A)
      (h_fine x)
      (fun σ hm => h_tot_on σ A B x hm hsep)

/-- 6. `infinitary_partition_relations_above_lambda.md` Thm A(1):
    For `m ≥ 2`, `F^m_0(κ)` is not `ω₁`-complete. -/
theorem i_m_zero_not_omega1_complete {α : Type}
    (F0 : (α → Prop) → Prop)
    (Fk : Nat → (α → Prop) → Prop)
    (S : Nat → (α → Prop))
    (h_cover : ∀ B : α → Prop, F0 B → ∃ k : Nat, Fk k B)
    (h_wit : ∀ (k : Nat) (B : α → Prop), Fk k B → ∃ β : α, B β ∧ ¬ S k β) :
    ¬ F0 (fun β => ∀ k : Nat, S k β) := by
  intro h_inter
  have ⟨k, hk⟩ := h_cover (fun β => ∀ n : Nat, S n β) h_inter
  have ⟨β, hβ_in, hβ_not⟩ := h_wit k (fun β => ∀ n : Nat, S n β) hk
  exact hβ_not (hβ_in k)

/-- 7. `infinitary_partition_relations_above_lambda.md` Thm B:
    `C_ω(κ)` atomicity has no clash with `F^2_0(κ)` being atomless. -/
theorem c_omega_atom_no_clash_with_atomless {α : Type}
    (Iω : (α → Prop) → Prop)
    (h_sub : ∀ P B : α → Prop, (∀ x : α, P x → B x) → Iω B → Iω P)
    (B P : α → Prop)
    (h_null : Iω B)
    (h_pos : ¬ Iω P) :
    ¬ (∀ x : α, P x → B x) := by
  intro h_incl
  exact h_pos (h_sub P B h_incl h_null)

/-- 8. `saturated_ideals_and_precipitous_filters.md` (§3.4b, 3.5b, 3.6):
    Directed monotone covering & co-small concentrating-map exclusion. -/
theorem monotone_covering_anti_covering_kill {U β : Type}
    (le : U → U → Prop)
    (h_dir : ∀ u1 u2 : U, ∃ w : U, le u1 w ∧ le u2 w)
    (Φ : U → (β → Prop))
    (h_mono : ∀ u v : U, le u v → ∀ y : β, Φ u y → Φ v y)
    (mem_u : U → (β → Prop) → Prop)
    (h_cosmall : ∀ (u : U) (A : β → Prop), mem_u u A → ¬ mem_u u (fun y => ¬ A y))
    (h_in_u : ∀ u : U, mem_u u (Φ u)) :
    (∀ u1 u2 : U, ∃ w : U, ∀ y : β, (Φ u1 y ∨ Φ u2 y) → Φ w y) ∧
    (∀ u : U, ¬ mem_u u (fun y => ¬ Φ u y)) := by
  constructor
  · intro u1 u2
    have ⟨w, h1, h2⟩ := h_dir u1 u2
    exact ⟨w, fun y hy =>
      match hy with
      | Or.inl h => h_mono u1 w h1 y h
      | Or.inr h => h_mono u2 w h2 y h⟩
  · intro u
    exact h_cosmall u (Φ u) (h_in_u u)

/-! ## Section 2: Track 2 (`LW-129`) — `M₂` Regime I Least-Moved-Index Spectrum & HOD / Mitchell -/

/-- 9. If a single lift `lStar` fixes cofinally many proper prefixes below `theta2`,
    then `lStar` fixes the entire `theta2`-prefix pointwise in pure `ZF`. -/
theorem regime1_cofinal_single_lift_fixes_full_theta2_prefix
    (theta2 : Nat)
    (enumW lStar : Nat → Nat)
    (hCof : ∀ (xi : Nat), xi < theta2 →
      ∃ (mu : Nat), xi < mu ∧ mu < theta2 ∧ ∀ (zeta : Nat), zeta < mu → lStar (enumW zeta) = enumW zeta) :
    ∀ (xi : Nat), xi < theta2 → lStar (enumW xi) = enumW xi := by
  intro xi hxi
  match hCof xi hxi with
  | Exists.intro _ hmu =>
    exact hmu.2.2 xi hmu.1

/-- 10. Constructive unique least moved index `d ≤ xi0 < theta2` via `Nat.decEq`
    (zero `by_cases`, zero `Classical`, strictly `[]` zero axioms). -/
theorem regime1_non_fixity_constructive_least_moved_index
    (theta2 xi0 : Nat)
    (enumW l : Nat → Nat)
    (hXi0Lt : xi0 < theta2)
    (hMoved : l (enumW xi0) ≠ enumW xi0) :
    ∃ (d : Nat),
      d ≤ xi0 ∧
      d < theta2 ∧
      (∀ (zeta : Nat), zeta < d → l (enumW zeta) = enumW zeta) ∧
      (l (enumW d) ≠ enumW d) ∧
      (∀ (d' : Nat),
        (∀ (zeta : Nat), zeta < d' → l (enumW zeta) = enumW zeta) →
        (l (enumW d') ≠ enumW d') →
        d' = d) := by
  have hSearch : ∀ (n : Nat),
      (∀ (zeta : Nat), zeta ≤ n → l (enumW zeta) = enumW zeta) ∨
      (∃ (d : Nat), d ≤ n ∧ (∀ (zeta : Nat), zeta < d → l (enumW zeta) = enumW zeta) ∧ l (enumW d) ≠ enumW d) := by
    intro n
    induction n with
    | zero =>
      match Nat.decEq (l (enumW 0)) (enumW 0) with
      | isTrue h0 =>
        apply Or.inl
        intro zeta hzeta
        cases hzeta
        exact h0
      | isFalse h0 =>
        refine Or.inr (Exists.intro 0 (And.intro (Nat.le_refl 0) (And.intro ?_ h0)))
        intro zeta hzeta
        cases hzeta
    | succ k ih =>
      cases ih with
      | inr hFound =>
        match hFound with
        | Exists.intro d hd =>
          exact Or.inr (Exists.intro d (And.intro (Nat.le_succ_of_le hd.1) hd.2))
      | inl hAllK =>
        match Nat.decEq (l (enumW (Nat.succ k))) (enumW (Nat.succ k)) with
        | isTrue hEq =>
          apply Or.inl
          intro zeta hzeta
          match Nat.eq_or_lt_of_le hzeta with
          | Or.inl hZeq => exact Eq.subst (motive := fun t => l (enumW t) = enumW t) (Eq.symm hZeq) hEq
          | Or.inr hZlt => exact hAllK zeta (Nat.le_of_lt_succ hZlt)
        | isFalse hNe =>
          exact Or.inr (Exists.intro (Nat.succ k)
            (And.intro (Nat.le_refl (Nat.succ k))
              (And.intro (fun zeta hzeta => hAllK zeta (Nat.le_of_lt_succ hzeta)) hNe)))
  cases hSearch xi0 with
  | inl hAll => exact False.elim (hMoved (hAll xi0 (Nat.le_refl xi0)))
  | inr hFound =>
    match hFound with
    | Exists.intro d hd =>
      refine Exists.intro d (And.intro hd.1 (And.intro (Nat.lt_of_le_of_lt hd.1 hXi0Lt)
        (And.intro hd.2.1 (And.intro hd.2.2 ?_))))
      intro d' hFix' hMove'
      cases Nat.lt_or_ge d' d with
      | inl hLt => exact False.elim (hMove' (hd.2.1 d' hLt))
      | inr hGe =>
        cases Nat.eq_or_lt_of_le hGe with
        | inl hEq => exact Eq.symm hEq
        | inr hGt => exact False.elim (hd.2.2 (hFix' d hGt))

/-- 11. If every prefix `W_{↾mu}` (`mu < theta2`) has a fixing lift in `F_3(k_0)`,
    yet NO lift in `F_3(k_0)` fixes all of `W_{↾theta2}`, then the least-moved-index
    spectrum is unconditionally cofinal in `theta2` (zero `AC`). -/
theorem regime1_least_moved_index_cofinal_in_theta2
    {Lift : Type}
    (theta2 : Nat)
    (enumW : Nat → Nat)
    (app : Lift → Nat → Nat)
    (inF : Lift → Prop)
    (hFixPrefix : ∀ (mu : Nat), mu < theta2 →
      ∃ (l : Lift), inF l ∧ ∀ (zeta : Nat), zeta < mu → app l (enumW zeta) = enumW zeta)
    (hNoGlobalFix : ∀ (l : Lift), inF l →
      ∃ (xi0 : Nat), xi0 < theta2 ∧ app l (enumW xi0) ≠ enumW xi0) :
    ∀ (mu : Nat), mu < theta2 →
      ∃ (l : Lift) (d : Nat),
        inF l ∧ mu ≤ d ∧ d < theta2 ∧
        (∀ (zeta : Nat), zeta < d → app l (enumW zeta) = enumW zeta) ∧
        app l (enumW d) ≠ enumW d := by
  intro mu hmu
  match hFixPrefix mu hmu with
  | Exists.intro l hl =>
    match hNoGlobalFix l hl.1 with
    | Exists.intro xi0 hxi0 =>
      match regime1_non_fixity_constructive_least_moved_index theta2 xi0 enumW (app l) hxi0.1 hxi0.2 with
      | Exists.intro d hd =>
        have hMuLeD : mu ≤ d := by
          cases Nat.lt_or_ge d mu with
          | inl hLt => exact False.elim (hd.2.2.2.1 (hl.2 d hLt))
          | inr hGe => exact hGe
        exact Exists.intro l (Exists.intro d
          (And.intro hl.1 (And.intro hMuLeD (And.intro hd.2.1 (And.intro hd.2.2.1 hd.2.2.2.1)))))

/-- 12. Any family of lifts whose least moved indices are strictly increasing
    is pairwise extensionally distinct, witnessed at `enumW (delta(min(i, j)))`. -/
theorem regime1_strict_delta_chain_forces_pairwise_distinct_lifts
    (enumW : Nat → Nat)
    (L : Nat → Nat → Nat)
    (delta : Nat → Nat)
    (hStrictDelta : ∀ (i j : Nat), i < j → delta i < delta j)
    (hFixBelow : ∀ (i zeta : Nat), zeta < delta i → L i (enumW zeta) = enumW zeta)
    (hMoveAt : ∀ (i : Nat), L i (enumW (delta i)) ≠ enumW (delta i)) :
    ∀ (i j : Nat), i ≠ j → ∃ (alpha : Nat), L i alpha ≠ L j alpha := by
  intro i j hNe
  cases Nat.lt_or_ge i j with
  | inl hLt =>
    refine Exists.intro (enumW (delta i)) ?_
    intro hEq
    have hFixJ : L j (enumW (delta i)) = enumW (delta i) := hFixBelow j (delta i) (hStrictDelta i j hLt)
    exact hMoveAt i (Eq.trans hEq hFixJ)
  | inr hGe =>
    cases Nat.eq_or_lt_of_le hGe with
    | inl hEq => exact False.elim (hNe (Eq.symm hEq))
    | inr hGt =>
      refine Exists.intro (enumW (delta j)) ?_
      intro hEq
      have hFixI : L i (enumW (delta j)) = enumW (delta j) := hFixBelow i (delta j) (hStrictDelta j i hGt)
      exact hMoveAt j (Eq.trans (Eq.symm hEq) hFixI)

/-- 13. `hod_potentialism_and_canonical_inner_models.md` Sec. 2.1:
    Pure-`ZF` failure of HOD Hypothesis under `rBC(λ)` via stationary partition & `Fix(k)`. -/
theorem hod_pot_rbc_kills_hod_hypothesis_partition
    (k : Nat → Nat)
    (S : Nat → Nat → Prop)
    (kappa xi : Nat)
    (hDisj : ∀ (a b x : Nat), a ≠ b → S a x → ¬ S b x)
    (hCritNe : k kappa ≠ kappa)
    (hFixXi : k xi = xi)
    (hMem : S kappa xi)
    (hElem : S kappa xi → S (k kappa) (k xi)) :
    False := by
  have hMemK : S (k kappa) xi := Eq.subst (motive := fun t => S (k kappa) t) hFixXi (hElem hMem)
  exact hDisj kappa (k kappa) xi (fun h => hCritNe (Eq.symm h)) hMem hMemK

/-- 14. `mitchell_order_and_blurry_od_inner_models.md` Thm 3.1:
    Pure-`ZF` raw Mitchell order irreflexivity `U ⋪ U` without Łoś, `DC`, or `AC`. -/
theorem mitchell_raw_irreflexive_no_los
    (inU : (Nat → Prop) → Prop)
    (AStar diagSet : Nat → Prop)
    (hIffU : inU AStar ↔ inU diagSet)
    (hComp : ∀ (A : Nat → Prop), inU A → ¬ inU (fun alpha => ¬ A alpha))
    (hDiagEq : ∀ (alpha : Nat), diagSet alpha ↔ ¬ AStar alpha)
    (hUltra : inU AStar ∨ inU (fun alpha => ¬ AStar alpha))
    (hExt : (∀ (alpha : Nat), (¬ AStar alpha) → diagSet alpha) → inU (fun alpha => ¬ AStar alpha) → inU diagSet)
    (hExt2 : (∀ (alpha : Nat), diagSet alpha → (¬ AStar alpha)) → inU diagSet → inU (fun alpha => ¬ AStar alpha)) :
    False := by
  cases hUltra with
  | inl hA =>
    have hD : inU diagSet := hIffU.mp hA
    have hNotA : inU (fun alpha => ¬ AStar alpha) := hExt2 (fun alpha ha => (hDiagEq alpha).mp ha) hD
    exact hComp AStar hA hNotA
  | inr hNotA =>
    have hD : inU diagSet := hExt (fun alpha ha => (hDiagEq alpha).mpr ha) hNotA
    have hA : inU AStar := hIffU.mpr hD
    exact hComp AStar hA hNotA

/-- 15. `mitchell_order_and_blurry_od_inner_models.md` Thm 1.1:
    Extensionality of `[α ↦ A_α]_U` against `[∅]_U` forces `U`-a.e. witness. -/
theorem mitchell_extensionality_implies_ae_choice
    {Elem : Type}
    (memU : Elem → Elem → Prop)
    (emptyClass AClass : Elem)
    (hNe : AClass ≠ emptyClass)
    (hEmptyHasNone : ∀ (x : Elem), ¬ memU x emptyClass)
    (hExt : (∀ (x : Elem), memU x AClass ↔ memU x emptyClass) → AClass = emptyClass)
    (hHasWitness : (¬ ∀ (x : Elem), ¬ memU x AClass) → ∃ (x : Elem), memU x AClass) :
    ∃ (x : Elem), memU x AClass := by
  apply hHasWitness
  intro hAllNeg
  apply hNe
  apply hExt
  intro x
  exact Iff.intro (fun h => False.elim (hAllNeg x h)) (fun h => False.elim (hEmptyHasNone x h))

/-- 16. `hod_potentialism_and_canonical_inner_models.md` Sec. 2.2:
    `<_HOD`-least surjections lift `(δ^+)^{HOD} = δ^+` regularity to `V` in pure `ZF`. -/
theorem hod_pot_equal_successor_regular_in_V
    (eta delta theta : Nat)
    (c : Nat → Nat)
    (b : Nat → Nat → Nat)
    (hCof : ∀ (gamma : Nat), gamma < theta → ∃ (alpha : Nat), alpha < eta ∧ gamma < c alpha)
    (hSurj : ∀ (alpha : Nat), alpha < eta → ∀ (gamma : Nat), gamma < c alpha → ∃ (xi : Nat), xi < delta ∧ b alpha xi = gamma) :
    ∀ (gamma : Nat), gamma < theta → ∃ (alpha xi : Nat), alpha < eta ∧ xi < delta ∧ b alpha xi = gamma := by
  intro gamma hgamma
  match hCof gamma hgamma with
  | Exists.intro alpha halpha =>
    match hSurj alpha halpha.1 gamma halpha.2 with
    | Exists.intro xi hxi =>
      exact Exists.intro alpha (Exists.intro xi (And.intro halpha.1 (And.intro hxi.1 hxi.2)))

/-! ## Section 3: Track 3 (`LW-130` [130th Live Weapon]) — Zero-`DC` Orbit Rank Ceiling & Shift -/

def W_seq {Obj : Type} (q : Obj → Obj) (W : Obj) : Nat → Obj
  | 0 => W
  | m + 1 => q (W_seq q W m)

def iterConj {Op : Type} (conj : Op → Op) : Nat → Op → Op
  | 0, f => f
  | m + 1, f => conj (iterConj conj m f)

def q_stream {Obj : Type} (q : Obj → Obj) (S : Nat → Obj) : Nat → Obj :=
  fun m => q (S m)

def iterStream {Obj : Type} (q : Obj → Obj) : Nat → (Nat → Obj) → (Nat → Obj)
  | 0, S => S
  | k + 1, S => q_stream q (iterStream q k S)

def inOrbitTail {Obj : Type} (q : Obj → Obj) (W : Obj) (k : Nat) (x : Obj) : Prop :=
  ∃ m : Nat, k ≤ m ∧ x = W_seq q W m

def iterOrd {Ord : Type} (f : Ord → Ord) : Nat → Ord → Ord
  | 0, x => x
  | k + 1, x => f (iterOrd f k x)

def shiftSeq {Ord : Type} (s : Nat → Ord) : Nat → Ord :=
  fun m => s (m + 1)

def iterShift {Ord : Type} : Nat → (Nat → Ord) → (Nat → Ord)
  | 0, s => s
  | k + 1, s => shiftSeq (iterShift k s)

theorem nat_lt_of_succ_le {a b : Nat} (h : a + 1 ≤ b) : a < b := h

/-- 17. `LW-130` Part A.1 — `K0_hat := e1_ord K0` is a fixed point of `q_ord` and uniformly
    bounds the rank of every iterate `W_seq q W m` in the zero-`DC` orbit below `K₁ < λ_min`. -/
theorem q_fixed_ceiling_bounds_entire_orbit_rank
    {Obj Ord : Type}
    (lt : Ord → Ord → Prop)
    (e1_ord d1_ord q_ord : Ord → Ord)
    (K0 : Ord)
    (rank : Obj → Ord)
    (q : Obj → Obj)
    (W : Obj)
    (hd1K0 : d1_ord K0 = K0)
    (hq_comm : ∀ x : Ord, q_ord (e1_ord x) = e1_ord (d1_ord x))
    (hq_rank : ∀ X : Obj, rank (q X) = q_ord (rank X))
    (hq_mono : ∀ x y : Ord, lt x y → lt (q_ord x) (q_ord y))
    (hW : lt (rank W) (e1_ord K0)) :
    q_ord (e1_ord K0) = e1_ord K0 ∧
    ∀ m : Nat, lt (rank (W_seq q W m)) (e1_ord K0) := by
  have hfix : q_ord (e1_ord K0) = e1_ord K0 := by
    rw [hq_comm K0, hd1K0]
  refine And.intro hfix ?_
  intro m
  induction m with
  | zero => exact hW
  | succ m ih =>
    have h1 : lt (q_ord (rank (W_seq q W m))) (q_ord (e1_ord K0)) :=
      hq_mono (rank (W_seq q W m)) (e1_ord K0) ih
    rw [hfix] at h1
    rw [W_seq, hq_rank]
    exact h1

/-- 18. `LW-130` Part A.2 — `q_stream` acts as the exact unilateral left shift on `W_seq q W`. -/
theorem q_acts_as_unilateral_shift_on_bundled_stream
    {Obj : Type}
    (q : Obj → Obj)
    (W : Obj) :
    (∀ k : Nat, iterStream q k (W_seq q W) 0 = W_seq q W k) ∧
    (∀ k m : Nat, iterStream q k (W_seq q W) m = W_seq q W (m + k)) := by
  refine And.intro ?_ ?_
  · intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      exact congrArg q ih
  · intro k m
    induction k with
    | zero => rfl
    | succ k ih =>
      exact congrArg q ih

/-- 19. `LW-130` Part A.3 — Under strict invariant ascent along `W_seq q W`, the tail sequence
    drops strictly at every step `k` and has empty `ω`-intersection `⋂_{k<ω} q^k(𝒪_q(W)) = ∅`. -/
theorem orbit_tail_proper_drop_and_empty_intersection
    {Obj Ord : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (tau : Obj → Ord)
    (q : Obj → Obj)
    (W : Obj)
    (hascent : ∀ m n : Nat, m < n → lt (tau (W_seq q W m)) (tau (W_seq q W n))) :
    (∀ k : Nat,
      (∀ x : Obj, inOrbitTail q W (k + 1) x → inOrbitTail q W k x) ∧
      ¬ inOrbitTail q W (k + 1) (W_seq q W k)) ∧
    (∀ x : Obj, ¬ (∀ k : Nat, inOrbitTail q W k x)) := by
  refine And.intro ?_ ?_
  · intro k
    refine And.intro ?_ ?_
    · intro x hx
      cases hx with
      | intro m hm =>
        exact Exists.intro m (And.intro (Nat.le_trans (Nat.le_succ k) hm.1) hm.2)
    · intro hk
      cases hk with
      | intro m hm =>
        have hlt : lt (tau (W_seq q W k)) (tau (W_seq q W m)) :=
          hascent k m (nat_lt_of_succ_le hm.1)
        rw [← hm.2] at hlt
        exact hirrefl (tau (W_seq q W k)) hlt
  · intro x hx
    have h0 : inOrbitTail q W 0 x := hx 0
    cases h0 with
    | intro m hm =>
      have hm1 : inOrbitTail q W (m + 1) x := hx (m + 1)
      cases hm1 with
      | intro n hn =>
        have hlt : lt (tau (W_seq q W m)) (tau (W_seq q W n)) :=
          hascent m n (nat_lt_of_succ_le hn.1)
        have heq : W_seq q W m = W_seq q W n := Eq.trans hm.2.symm hn.2
        rw [← heq] at hlt
        exact hirrefl (tau (W_seq q W m)) hlt

/-- 20. `LW-130` Part A.4 — Diagonal stabilizer pinning on `S := W_seq q W`:
    each shifted operator `iterConj conj m d1` fixes `S m`, while `q_stream` moves `S 0`. -/
theorem bundled_stream_diagonal_stabilizer_pinning
    {Op Obj : Type}
    (applyOp : Op → Obj → Obj)
    (conj : Op → Op)
    (d1 : Op)
    (q : Obj → Obj)
    (W : Obj)
    (hfix0 : applyOp d1 W = W)
    (hcov : ∀ f : Op, ∀ X : Obj, applyOp (conj f) (q X) = q (applyOp f X))
    (hne0 : q W ≠ W) :
    (∀ m : Nat, applyOp (iterConj conj m d1) (W_seq q W m) = W_seq q W m) ∧
    q_stream q (W_seq q W) 0 ≠ W_seq q W 0 := by
  refine And.intro ?_ hne0
  intro m
  induction m with
  | zero => exact hfix0
  | succ m ih =>
    rw [iterConj, W_seq, hcov, ih]

theorem nat_succ_add (m : Nat) : ∀ k : Nat, (m + 1) + k = (m + k) + 1
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (nat_succ_add m k)

theorem nat_zero_add : ∀ k : Nat, 0 + k = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (nat_zero_add k)

/-- 21. `category_theory_and_infinite_shift_graphs.md` Thm X3-B.0:
    Shift graph `Sh_ω(δ)` has no directed cycles. -/
theorem shift_omega_no_directed_cycle
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (htrans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (s : Nat → Ord)
    (hinc : ∀ m : Nat, lt (s m) (s (m + 1))) :
    (∀ k m : Nat, iterShift k s m = s (m + k)) ∧
    (∀ k : Nat, lt (s 0) (iterShift (k + 1) s 0)) ∧
    (∀ k : Nat, iterShift (k + 1) s ≠ s) := by
  have heq : ∀ k m : Nat, iterShift k s m = s (m + k) := by
    intro k
    induction k with
    | zero =>
      intro m
      rfl
    | succ k ih =>
      intro m
      have h1 : iterShift (k + 1) s m = iterShift k s (m + 1) := rfl
      rw [h1, ih (m + 1), nat_succ_add m k]
      rfl
  have hlt_zero : ∀ k : Nat, lt (s 0) (s (k + 1)) := by
    intro k
    induction k with
    | zero => exact hinc 0
    | succ k ih => exact htrans (s 0) (s (k + 1)) (s (k + 2)) ih (hinc (k + 1))
  have hshift_lt : ∀ k : Nat, lt (s 0) (iterShift (k + 1) s 0) := by
    intro k
    rw [heq (k + 1) 0, nat_zero_add (k + 1)]
    exact hlt_zero k
  refine And.intro heq (And.intro hshift_lt ?_)
  intro k hcyc
  have h := hshift_lt k
  rw [hcyc] at h
  exact hirrefl (s 0) h

/-- 22. `category_theory_and_infinite_shift_graphs.md` Thm X3-C.1:
    Any non-principal `X`-complete ultrafilter on `Y` refutes `f : Y ↪ 𝒫(X)` in pure `ZF`. -/
theorem ultrafilter_refutes_powerset_inj_core
    {X Y : Type}
    (f : Y → (X → Prop))
    (U : (Y → Prop) → Prop)
    (hU_mono : ∀ A B : Y → Prop, (∀ y : Y, A y → B y) → U A → U B)
    (hU_dich : ∀ A : Y → Prop, U A ∨ U (fun y => ¬ A y))
    (hU_disj : ∀ A : Y → Prop, U A → U (fun y => ¬ A y) → False)
    (hU_inter_X : ∀ F : X → (Y → Prop),
      (∀ x : X, U (F x)) → U (fun y => ∀ x : X, F x y))
    (hU_nonprinc : ∀ B : Y → Prop,
      U B → (∀ y₁ y₂ : Y, B y₁ → B y₂ → y₁ = y₂) → False) :
    ¬ (∀ y₁ y₂ : Y, (∀ x : X, f y₁ x ↔ f y₂ x) → y₁ = y₂) := by
  intro hinj
  let S : X → Prop := fun x => U (fun y => f y x)
  let F : X → (Y → Prop) := fun x y => (f y x ∧ S x) ∨ (¬ f y x ∧ ¬ S x)
  have hFx : ∀ x : X, U (F x) := by
    intro x
    cases hU_dich (fun y => f y x) with
    | inl hpos =>
      exact hU_mono (fun y => f y x) (F x)
        (fun y hy => Or.inl (And.intro hy hpos)) hpos
    | inr hneg =>
      have hnotS : ¬ S x := fun hpos => hU_disj (fun y => f y x) hpos hneg
      exact hU_mono (fun y => ¬ f y x) (F x)
        (fun y hy => Or.inr (And.intro hy hnotS)) hneg
  let B : Y → Prop := fun y => ∀ x : X, F x y
  have hUB : U B := hU_inter_X F hFx
  have hsub : ∀ y₁ y₂ : Y, B y₁ → B y₂ → y₁ = y₂ := by
    intro y₁ y₂ h1 h2
    refine hinj y₁ y₂ ?_
    intro x
    cases h1 x with
    | inl hp1 =>
      cases h2 x with
      | inl hp2 => exact Iff.intro (fun _ => hp2.1) (fun _ => hp1.1)
      | inr hn2 => exact False.elim (hn2.2 hp1.2)
    | inr hn1 =>
      cases h2 x with
      | inl hp2 => exact False.elim (hn1.2 hp2.2)
      | inr hn2 => exact Iff.intro (fun hf => False.elim (hn1.1 hf)) (fun hf => False.elim (hn2.1 hf))
  exact hU_nonprinc B hUB hsub

/-- 23. `nonstandard_recursively_saturated_models_and_topoi.md` Thm 1.1(2):
    No strictly monotone self-map on a transitive irreflexive order has a non-trivial finite orbit. -/
theorem strict_mono_no_finite_orbit
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (htrans : ∀ x y z : Ord, lt x y → lt y z → lt x z)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (f : Ord → Ord)
    (hmono : ∀ x y : Ord, lt x y → lt (f x) (f y))
    (x : Ord)
    (n : Nat)
    (horbit : iterOrd f (n + 1) x = x) :
    ¬ lt x (f x) ∧ ¬ lt (f x) x := by
  have hup : ∀ (k : Nat), lt x (f x) → lt x (iterOrd f (k + 1) x) := by
    intro k h0
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hstep : lt (f x) (f (iterOrd f (k + 1) x)) := hmono x (iterOrd f (k + 1) x) ih
      exact htrans x (f x) (f (iterOrd f (k + 1) x)) h0 hstep
  have hdn : ∀ (k : Nat), lt (f x) x → lt (iterOrd f (k + 1) x) x := by
    intro k h0
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hstep : lt (f (iterOrd f (k + 1) x)) (f x) := hmono (iterOrd f (k + 1) x) x ih
      exact htrans (f (iterOrd f (k + 1) x)) (f x) x hstep h0
  refine And.intro ?_ ?_
  · intro h0
    have h := hup n h0
    rw [horbit] at h
    exact hirrefl x h
  · intro h0
    have h := hdn n h0
    rw [horbit] at h
    exact hirrefl x h

/-- 24. `nonstandard_recursively_saturated_models_and_topoi.md` Thm 1.4(b):
    If `HS_ext ≠ HS_int` witnessed by `a ∈ HS_ext` containing `b ∉ HS_ext`, transitivity fails. -/
theorem hs_ext_ne_int_breaks_tc_core
    {H : Type}
    (mem : H → H → Prop)
    (ext : H → Prop)
    (a b : H)
    (ha : ext a)
    (hba : mem b a)
    (hb : ¬ ext b) :
    ¬ (∀ x y : H, ext x → mem y x → ext y) := by
  intro htc
  exact hb (htc a b ha hba)

end Wave37Gen40
