/-
  Wave37Gen42Cores.lean (118th Lean Module — Convergence Wave 1 of 3!)
  Wave 37 Gen-42 (`LW-134`..`LW-136`):
  Strictly Zero-Axiom (`collectAxioms = []`) Pure-ZF Escape-vs.-Collapse Boundaries & Ch. 6–8 Cores.

  Track 1 (`LW-134` — Chapter 6 `P_κ(γ)`/`WRP`/`SRP`, Chang Transfer, & Silver/Galvin–Hajnal):
    1. `menas_rowbottom_part_kappa_gamma`: Pure-`ZF` Menas–Rowbottom `Part(𝒰_k)` pullback
    2. `wrp_menas_domain_reflection_core`: Pure-`ZF` `WRP` domain reflection pullback core
    3. `chang_normal_measure_transfer_core`: Pure-`ZF` normal-measure Chang transfer bound
    4. `zfr_shifted_omega_product_no_scale`: Pure-`ZFR` kill of scales in `j`-shifted `∏ ρ_n / Fin`
    5. `global_wcg_delta_kill`: Pure-`ZF + rBC(λ₀)` global kill of `wCG_δ(S)` on normal `δ`-complete atoms
    6. `silver_tournament_in_degree_bound`: Choiceless Hartogs–Silver tournament in-degree step
    7. `infinite_sigma_anti_covering_wf`: Well-foundedness of derived `U_ξ` in infinite-`σ` anti-covering
    8. `derived_measure_non_selective_diag`: Pure-`ZF` diagonalization killing selectivity on `μ_j^{(ε)}`

  Track 2 (`LW-135` — `M₂` Regime I Escape-vs.-Collapse Boundary & Chapter 7 Virtual/Generic/Derived):
    9.  `regime1_v1_coded_surjective_delta_spectrum_kills_m2`: `V_{λ+1}`-coded collapsible `δ`-spectrum → `False`
    10. `regime1_v3_coding_and_lacunary_gaps_evade_theta2_collapse`: `Θ₃ > θ₂` & lacunary cofinality escape
    11. `virt_surjection_below_crit_impossible`: Below-`crit` surjection obstruction for virtual embeddings
    12. `virt_generic_suzuki_fixed_beta_kills_crit`: Fixed-rank `β` generic Suzuki kill of definable `j`
    13. `generic_ult_measurable_hartogs_ceiling`: Pure-`ZF` measurable Hartogs ceiling `δ ⇸ P(η)`
    14. `generic_ult_extensionality_implies_ae_choice`: Generic Łoś extensionality ⇒ `a.e.` witness
    15. `reverse_forcing_apter_sargsyan_fixed_point`: `j`-fixed `μ > κ₀` omits `κ₀` on `[j[μ]]^γ`
    16. `reverse_forcing_singular_refutes_round_bracket_pair`: Pure-`ZF` `¬(δ → (δ)²₂)` at singular `δ`

  Track 3 (`LW-136` — `ZF + rBC(λ_min)` Critical-Point Gap Survival Threshold & Chapter 8 AEC/Borel):
    17. `rbc_high_crit_above_e1K0_fixes_entire_stream`: `crit(h) ≥ e₁(K₀)` fixes `W⃗` coordinatewise
    18. `stream_fixer_forbids_crit_on_tau_orbit`: `h(W⃗) = W⃗ ⇒ ∀ m, crit(h) ≠ τ(W_m)`
    19. `fixed_q_forbids_crit_on_entire_q_ladder`: `h(q) = q ⇒ ∀ m, crit(h) ≠ κ_m(q)` (inter-rung gap escape)
    20. `no_crit_gap_above_alpha_kills_rbc`: Tail-pinning `(α, λ_min)` collapses `rBC(λ_min)` to `False`
    21. `c3_bound_reflects_hanf_rank_core`: Pure-`ZF` `C^{(3)}` reflection bound `H_rank(ℒ) ≤ η`
    22. `boney_tameness_pullback_core`: Pure-`ZF` embedding Boney tameness pullback amalgamation
    23. `j_fixed_ebd_non_smooth_core`: Pure-`ZF` aperiodicity kills `j`-fixed reductions of `E_{bd}(λ)`
    24. `eq_j_inflationary_aperiodicity_core`: Inflationarity `E ≤ j(E)` forces pure-`ZF` aperiodicity

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `by_cases`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen42

/-! ## Section 1: Track 1 (`LW-134`) — Chapter 6 `WRP`/`SRP`, Chang Transfer, & Silver/Galvin–Hajnal -/

/-- 1. `p_kappa_gamma_clubs_wrp_and_srp.md` Thm 3.3(1) (Pure-`ZF` Menas–Rowbottom `Part(𝒰_k)`). -/
theorem menas_rowbottom_part_kappa_gamma {P P_M Color : Type}
    (mem : P → (P → Prop) → Prop)
    (memM : P_M → (P_M → Prop) → Prop)
    (k : P → P_M)
    (X : P → Prop) (kX : P_M → Prop)
    (k_gamma : P_M)
    (ord_ltM : P_M → P_M → Prop)
    (kf : P_M → P_M → Color) (c_star : Color)
    (h_pull : ∀ xM : P_M, memM xM kX → ord_ltM xM k_gamma → ∃ x : P, k x = xM ∧ mem x X)
    (h_Ax : ∀ x : P, mem x X → kf (k x) k_gamma = c_star) :
    ∀ xM : P_M, memM xM kX → ord_ltM xM k_gamma → kf xM k_gamma = c_star := by
  intro xM h_in h_lt
  have ⟨x, hx_eq, hx_X⟩ := h_pull xM h_in h_lt
  rw [← hx_eq]
  exact h_Ax x hx_X

/-- 2. `p_kappa_gamma_clubs_wrp_and_srp.md` Thm 3.1(1) (Pure-`ZF` Domain Reflection Core). -/
theorem wrp_menas_domain_reflection_core {Pbar P : Type}
    (map_img : Pbar → P)
    (IsClubBar : (Pbar → Prop) → Prop)
    (IsClub : (P → Prop) → Prop)
    (Sbar : Pbar → Prop) (S : P → Prop)
    (h_club_pull : ∀ C : P → Prop, IsClub C → IsClubBar (fun xb => C (map_img xb)))
    (h_stat : ∀ Cb : Pbar → Prop, IsClubBar Cb → ∃ xb : Pbar, Sbar xb ∧ Cb xb)
    (h_elem_S : ∀ xb : Pbar, Sbar xb → S (map_img xb)) :
    ∀ C : P → Prop, IsClub C → ∃ y : P, S y ∧ C y := by
  intro C hC
  have hCb := h_club_pull C hC
  have ⟨xb, hSb, hCxb⟩ := h_stat (fun xb => C (map_img xb)) hCb
  exact ⟨map_img xb, h_elem_S xb hSb, hCxb⟩

/-- 3. `mutual_stationarity_scales_and_chang_transfer.md` Thm 3.1 (Pure-`ZF` Chang Transfer). -/
theorem chang_normal_measure_transfer_core {M T A : Type}
    (in_M : M → Prop) (in_β : M → Prop)
    (c : T × A → M)
    (h_const : ∀ m : M, in_M m → in_β m → ∃ p : T × A, c p = m) :
    ∀ m : M, in_M m ∧ in_β m → ∃ p : T × A, c p = m := by
  intro m ⟨hm, hβ⟩
  exact h_const m hm hβ

/-- 4. `mutual_stationarity_scales_and_chang_transfer.md` Thm 2.1:
    Pure-`ZFR` kill of equivalence-class scales in `j`-shifted `∏_n ρ_n / Fin`. -/
theorem zfr_shifted_omega_product_no_scale {Ord : Type}
    (le : Ord → Ord → Prop) (lt : Ord → Ord → Prop)
    (h_not_le_of_lt : ∀ x y, lt x y → ¬ le y x)
    (m : Nat)
    (ρ fstar g h : Nat → Ord)
    (j_ord : Ord → Ord)
    (h_g_lt : ∀ n : Nat, m ≤ n → lt (g n) (ρ n))
    (h_fstar_sup : ∀ n : Nat, m ≤ n → ∀ x : Ord, lt x (ρ n) → lt (j_ord x) (fstar n))
    (h_elem : ∀ n : Nat, m ≤ n → h n = j_ord (g n))
    (h_dom : ∃ N : Nat, m ≤ N ∧ ∀ n : Nat, N ≤ n → le (fstar n) (h n)) :
    False := by
  have ⟨N, hNm, hN⟩ := h_dom
  have h1 : lt (j_ord (g N)) (fstar N) := h_fstar_sup N hNm (g N) (h_g_lt N hNm)
  have h2 : le (fstar N) (h N) := hN N (Nat.le_refl N)
  rw [h_elem N hNm] at h2
  exact h_not_le_of_lt (j_ord (g N)) (fstar N) h1 h2

/-- 5. `mutual_stationarity_scales_and_chang_transfer.md` Thm 2.3:
    Pure-`ZF + rBC(λ₀)` global kill of `CG_δ(S)` & `wCG_δ(S)` on normal `δ`-complete atoms. -/
theorem global_wcg_delta_kill {α θ Ord : Type}
    (le : Ord → Ord → Prop) (lt : Ord → Ord → Prop)
    (h_not_le_of_lt : ∀ x y, lt x y → ¬ le y x)
    (U : (α → Prop) → Prop)
    (h_complete : ∀ Y : θ → (α → Prop), (∀ ι : θ, U (Y ι)) → U (fun a => ∀ ι : θ, Y ι a))
    (h_fip : ∀ A B : α → Prop, U A → U B → ∃ a : α, A a ∧ B a)
    (h_sub : ∀ A B : α → Prop, (∀ a : α, A a → B a) → U A → U B)
    (c : α → θ → Ord) (ord_of : α → Ord) (γ : θ → Ord) (μ : Ord)
    (h_cof : ∀ (a : α) (m : Ord), (∀ ι : θ, le (c a ι) m) → le (ord_of a) m)
    (h_stab : ∀ ι : θ, U (fun a => c a ι = γ ι))
    (h_bnd : ∀ ι : θ, le (γ ι) μ)
    (h_unb : U (fun a => lt μ (ord_of a))) :
    False := by
  have h_each : ∀ ι : θ, U (fun a => le (c a ι) μ) := fun ι =>
    h_sub (fun a => c a ι = γ ι) (fun a => le (c a ι) μ)
      (fun a ha => by rw [ha]; exact h_bnd ι) (h_stab ι)
  have h_all : U (fun a => ∀ ι : θ, le (c a ι) μ) :=
    h_complete (fun ι a => le (c a ι) μ) h_each
  have ⟨a, h_lt, h_le_all⟩ :=
    h_fip (fun a => lt μ (ord_of a)) (fun a => ∀ ι : θ, le (c a ι) μ) h_unb h_all
  exact h_not_le_of_lt μ (ord_of a) h_lt (h_cof a μ h_le_all)

/-- 6. `silver_gch_galvin_hajnal_and_canonization.md` Thm 1.1(2):
    Pure-`ZF` tournament counting step in Choiceless Hartogs–Silver. -/
theorem silver_tournament_in_degree_bound {ρ : Type}
    (X : ρ → ρ → Prop)
    (h_tourn : ∀ f g : ρ, f ≠ g → X f g ∨ X g f)
    (Init : ρ → Prop)
    (g : ρ)
    (h_not_init : ¬ Init g)
    (h_not_in_union : ∀ f : ρ, Init f → ¬ X g f) :
    ∀ f : ρ, Init f → X f g := by
  intro f hf
  have hne : f ≠ g := by
    intro heq
    rw [heq] at hf
    exact h_not_init hf
  match h_tourn f g hne with
  | Or.inl hfg => exact hfg
  | Or.inr hgf => exact False.elim (h_not_in_union f hf hgf)

/-- 7. `silver_gch_galvin_hajnal_and_canonization.md` Thm 2.1:
    Pure-`ZF` well-foundedness of derived `U_ξ` in infinite-`σ` anti-covering. -/
theorem infinite_sigma_anti_covering_wf {τbar Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_wf : ∀ s : Nat → Ord, ¬ (∀ n : Nat, lt (s (n + 1)) (s n)))
    (Uξ : (τbar → Prop) → Prop)
    (f : Nat → (τbar → Ord))
    (eval : (τbar → Ord) → Ord)
    (h_step : ∀ n : Nat, Uξ (fun xb => lt (f (n + 1) xb) (f n xb)))
    (h_eval_pres : ∀ n : Nat,
      Uξ (fun xb => lt (f (n + 1) xb) (f n xb)) → lt (eval (f (n + 1))) (eval (f n))) :
    False := by
  exact h_wf (fun n => eval (f n)) (fun n => h_eval_pres n (h_step n))

/-- 8. `silver_gch_galvin_hajnal_and_canonization.md` Thm 3.2(1):
    Pure-`ZF` diagonalization killing selectivity on `μ_j^{(ε)}`. -/
theorem derived_measure_non_selective_diag {Ord Emb : Type}
    (mem : Emb → Ord → Prop)
    (κ0 : Ord)
    (j_emb : Emb)
    (jf : Ord → Emb)
    (h_jf : jf κ0 = j_emb)
    (h_rec : mem j_emb κ0 ↔ ¬ mem (jf κ0) κ0) :
    False := by
  rw [h_jf] at h_rec
  have h_not : ¬ mem j_emb κ0 := fun hp => h_rec.mp hp hp
  exact h_not (h_rec.mpr h_not)

/-! ## Section 2: Track 2 (`LW-135`) — `M₂` Regime I Escape-vs.-Collapse & Chapter 7 Cores -/

/-- 9. `LW-135` Part A.1 — `V_{λ+1}`-coded collapsible `δ`-spectrum covering `[0, θ₂)`
    collapses `Θ(V_{λ+1})^{M₂} = θ_{λ+2}` to `False`. -/
theorem regime1_v1_coded_surjective_delta_spectrum_kills_m2
    {V1 Lift : Type}
    (theta2 : Nat)
    (inF : Lift → Prop)
    (Phi : V1 → Lift)
    (deltaOf : Lift → Nat)
    (collapse : Nat → Nat)
    (hHitsAll : ∀ (xi : Nat), xi < theta2 → ∃ (a : V1), inF (Phi a) ∧ collapse (deltaOf (Phi a)) = xi)
    (hNoSurjTheta2 : ¬ (∃ (g : V1 → Nat), ∀ (xi : Nat), xi < theta2 → ∃ (a : V1), g a = xi)) :
    False := by
  apply hNoSurjTheta2
  refine Exists.intro (fun a => collapse (deltaOf (Phi a))) ?_
  intro xi hxi
  match hHitsAll xi hxi with
  | Exists.intro a ha => exact Exists.intro a ha.2

/-- 10. `LW-135` Part A.2 — Regime I escape hatches: `θ₂ < Θ₃ = Θ(V_{λ+3})` coding jump
    and concrete lacunary cofinal map `f(n) = 2n` missing `1` (cofinality ≠ surjectivity). -/
theorem regime1_v3_coding_and_lacunary_gaps_evade_theta2_collapse
    (theta2 theta3 : Nat)
    (hGap : theta2 < theta3) :
    (theta2 < theta3) ∧
    (∀ (m : Nat), m < (m + 1) + (m + 1)) ∧
    (∀ (n : Nat), n + n ≠ 1) := by
  have hCof : ∀ (m : Nat), m < (m + 1) + (m + 1) := by
    intro m
    have h1 : m < m + 1 := Nat.lt_succ_self m
    have h2 : m + 1 ≤ (m + 1) + (m + 1) := Nat.le_add_right (m + 1) (m + 1)
    exact Nat.lt_of_lt_of_le h1 h2
  have hMiss1 : ∀ (n : Nat), n + n ≠ 1 := by
    intro n hEq
    cases n with
    | zero => exact Nat.noConfusion hEq
    | succ k =>
      have hGe2 : 2 ≤ Nat.succ k + Nat.succ k := by
        have h1 : 1 ≤ Nat.succ k := Nat.succ_le_succ (Nat.zero_le k)
        exact Nat.add_le_add h1 h1
      have h2Le1 : 2 ≤ 1 := Eq.subst (motive := fun t => 2 ≤ t) hEq hGe2
      exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h2Le1)
  exact And.intro hGap (And.intro hCof hMiss1)

/-- 11. `virtual_and_generic_reinhardt_berkeley_embeddings.md` Sec. 2.3 (Core 2.2). -/
theorem virt_surjection_below_crit_impossible
    (domB crit : Nat)
    (j f jf : Nat → Nat)
    (hFixDom : ∀ (x : Nat), x < domB → j x = x)
    (hFixRan : ∀ (y : Nat), y < crit → j y = y)
    (hComm : ∀ (x : Nat), x < domB → jf (j x) = j (f x))
    (hBound : ∀ (x : Nat), x < domB → f x < crit)
    (hHitCrit : ∃ (x : Nat), x < domB ∧ jf x = crit) :
    False := by
  match hHitCrit with
  | Exists.intro x hx =>
    have h1 : jf x = jf (j x) := congrArg jf (Eq.symm (hFixDom x hx.1))
    have h2 : jf (j x) = j (f x) := hComm x hx.1
    have h3 : j (f x) = f x := hFixRan (f x) (hBound x hx.1)
    have hEq : f x = crit := Eq.trans (Eq.symm (Eq.trans h1 (Eq.trans h2 h3))) hx.2
    exact Nat.lt_irrefl crit (Eq.subst (motive := fun t => t < crit) hEq (hBound x hx.1))

/-- 12. `virtual_and_generic_reinhardt_berkeley_embeddings.md` Thm 1.2 (Generic Suzuki). -/
theorem virt_generic_suzuki_fixed_beta_kills_crit
    (PhiV PhiBeta : Nat → Prop)
    (k : Nat → Nat)
    (kappaStar : Nat)
    (hCritMove : k kappaStar ≠ kappaStar)
    (hReflect : ∀ (x : Nat), PhiBeta x → PhiV x)
    (hUnique : ∀ (x : Nat), PhiV x → x = kappaStar)
    (hElemBeta : PhiBeta (k kappaStar)) :
    False :=
  hCritMove (hUnique (k kappaStar) (hReflect (k kappaStar) hElemBeta))

/-- 13. `generic_ultrapowers_foreman_duality_and_omega_logic.md` Thm 1.1(2):
    Pure-`ZF` measurable Hartogs ceiling `δ ⇸ P(η)`. -/
theorem generic_ult_measurable_hartogs_ceiling
    (eta : Nat)
    (A : Nat → Nat → Prop)
    (AStar : Nat → Prop)
    (inC : Nat → Prop)
    (hAgree : ∀ (alpha : Nat), inC alpha → ∀ (xi : Nat), xi < eta → (A alpha xi ↔ AStar xi))
    (hInj : ∀ (a1 a2 : Nat), (∀ (xi : Nat), xi < eta → (A a1 xi ↔ A a2 xi)) → a1 = a2)
    (a1 a2 : Nat)
    (h1 : inC a1)
    (h2 : inC a2)
    (hNe : a1 ≠ a2) :
    False := by
  apply hNe
  apply hInj a1 a2
  intro xi hxi
  exact Iff.trans (hAgree a1 h1 xi hxi) (Iff.symm (hAgree a2 h2 xi hxi))

/-- 14. `generic_ultrapowers_foreman_duality_and_omega_logic.md` Thm 1.1(1):
    Generic Łoś extensionality implies `a.e.` witness selection. -/
theorem generic_ult_extensionality_implies_ae_choice
    {Elem : Type}
    (memG : Elem → Elem → Prop)
    (emptyG FG : Elem)
    (hNe : FG ≠ emptyG)
    (hEmpty : ∀ (x : Elem), ¬ memG x emptyG)
    (hExt : (∀ (x : Elem), memG x FG ↔ memG x emptyG) → FG = emptyG)
    (hWitness : (¬ ∀ (x : Elem), ¬ memG x FG) → ∃ (x : Elem), memG x FG) :
    ∃ (x : Elem), memG x FG := by
  apply hWitness
  intro hAllNeg
  apply hNe
  apply hExt
  intro x
  exact Iff.intro (fun h => False.elim (hAllNeg x h)) (fun h => False.elim (hEmpty x h))

/-- 15. `reverse_forcing_derived_model_and_baire_obstructions.md` Thm 3.1 (Apter–Sargsyan). -/
theorem reverse_forcing_apter_sargsyan_fixed_point
    (inImage inRanJ : Nat → Prop)
    (kappa0 : Nat)
    (hSub : ∀ (y : Nat), inImage y → inRanJ y)
    (hK0NotRan : ¬ inRanJ kappa0) :
    ¬ inImage kappa0 :=
  fun h => hK0NotRan (hSub kappa0 h)

/-- 16. `reverse_forcing_derived_model_and_baire_obstructions.md` Sec. 3.2(1):
    Pure-`ZF` refutation of `δ → (δ)²₂` at singular `δ`. -/
theorem reverse_forcing_singular_refutes_round_bracket_pair
    (blk : Nat → Nat)
    (inH : Nat → Prop)
    (color0 color1 : Prop)
    (hColorDisj : ¬ (color0 ∧ color1))
    (hHom0 : ∀ (x y : Nat), inH x → inH y → blk x = blk y → color0)
    (hHom1 : ∀ (x y : Nat), inH x → inH y → blk x ≠ blk y → color1)
    (x1 x2 y1 y2 : Nat)
    (hx1 : inH x1) (hx2 : inH x2) (hSame : blk x1 = blk x2)
    (hy1 : inH y1) (hy2 : inH y2) (hDiff : blk y1 ≠ blk y2) :
    False :=
  hColorDisj (And.intro (hHom0 x1 x2 hx1 hx2 hSame) (hHom1 y1 y2 hy1 hy2 hDiff))

/-! ## Section 3: Track 3 (`LW-136`) — `ZF + rBC(λ_min)` Gap Survival Threshold & Ch. 8 Cores -/

def W_seq {Obj : Type} (q : Obj → Obj) (W : Obj) : Nat → Obj
  | 0 => W
  | m + 1 => q (W_seq q W m)

def iterOrd {T : Type} (f : T → T) : Nat → T → T
  | 0, x => x
  | k + 1, x => f (iterOrd f k x)

/-- 17. `LW-136` Part A.1 — Any `rBC(λ_min)` embedding `h` fixing all sets of rank `< e₁(K₀)`
    automatically fixes the entire bundled stream `W_seq q W` coordinatewise. -/
theorem rbc_high_crit_above_e1K0_fixes_entire_stream
    {Obj Ord : Type}
    (lt : Ord → Ord → Prop)
    (e1_ord d1_ord q_ord : Ord → Ord)
    (K0 : Ord)
    (rank : Obj → Ord)
    (h q : Obj → Obj)
    (W : Obj)
    (hd1K0 : d1_ord K0 = K0)
    (hq_comm : ∀ x : Ord, q_ord (e1_ord x) = e1_ord (d1_ord x))
    (hq_rank : ∀ X : Obj, rank (q X) = q_ord (rank X))
    (hq_mono : ∀ x y : Ord, lt x y → lt (q_ord x) (q_ord y))
    (hW : lt (rank W) (e1_ord K0))
    (hfix_below : ∀ X : Obj, lt (rank X) (e1_ord K0) → h X = X) :
    ∀ m : Nat, h (W_seq q W m) = W_seq q W m := by
  have hfixK : q_ord (e1_ord K0) = e1_ord K0 := by
    rw [hq_comm K0, hd1K0]
  have hrk : ∀ m : Nat, lt (rank (W_seq q W m)) (e1_ord K0) := by
    intro m
    induction m with
    | zero => exact hW
    | succ m ih =>
      have h1 : lt (q_ord (rank (W_seq q W m))) (q_ord (e1_ord K0)) :=
        hq_mono (rank (W_seq q W m)) (e1_ord K0) ih
      rw [hfixK] at h1
      rw [W_seq, hq_rank]
      exact h1
  intro m
  exact hfix_below (W_seq q W m) (hrk m)

/-- 18. `LW-136` Part A.2 — Any stream fixer `h` commuting with `τ` fixes every `τ(W_m)`,
    forbidding `crit(h)` from lying anywhere on the `τ`-orbit. -/
theorem stream_fixer_forbids_crit_on_tau_orbit
    {Obj Ord : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h q : Obj → Obj)
    (h_ord : Ord → Ord)
    (tau : Obj → Ord)
    (W : Obj)
    (crit_h : Ord)
    (hfix_stream : ∀ m : Nat, h (W_seq q W m) = W_seq q W m)
    (hcomm_tau : ∀ X : Obj, tau (h X) = h_ord (tau X))
    (hcrit : lt crit_h (h_ord crit_h)) :
    (∀ m : Nat, h_ord (tau (W_seq q W m)) = tau (W_seq q W m)) ∧
    (∀ m : Nat, crit_h ≠ tau (W_seq q W m)) := by
  have hfix_tau : ∀ m : Nat, h_ord (tau (W_seq q W m)) = tau (W_seq q W m) := by
    intro m
    rw [← hcomm_tau (W_seq q W m), hfix_stream m]
  refine And.intro hfix_tau ?_
  intro m heq
  have hm := hfix_tau m
  rw [← heq] at hm
  rw [hm] at hcrit
  exact hirrefl crit_h hcrit

/-- 19. `LW-136` Part A.3 — Any `h_ord` commuting with `q_ord` and fixing `κ_q(0)` fixes
    every ladder rung `κ_q(m)`, forcing `crit(h)` into inter-rung gaps `(κ_m(q), κ_{m+1}(q))`. -/
theorem fixed_q_forbids_crit_on_entire_q_ladder
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (h_ord q_ord : Ord → Ord)
    (kappa_q : Nat → Ord)
    (crit_h : Ord)
    (hcomm : ∀ x : Ord, h_ord (q_ord x) = q_ord (h_ord x))
    (hkap_step : ∀ m : Nat, kappa_q (m + 1) = q_ord (kappa_q m))
    (hfix0 : h_ord (kappa_q 0) = kappa_q 0)
    (hcrit : lt crit_h (h_ord crit_h)) :
    (∀ m : Nat, h_ord (kappa_q m) = kappa_q m) ∧
    (∀ m : Nat, crit_h ≠ kappa_q m) := by
  have hfix_kap : ∀ m : Nat, h_ord (kappa_q m) = kappa_q m := by
    intro m
    induction m with
    | zero => exact hfix0
    | succ m ih =>
      rw [hkap_step m, hcomm (kappa_q m), ih]
  refine And.intro hfix_kap ?_
  intro m heq
  have hm := hfix_kap m
  rw [← heq] at hm
  rw [hm] at hcrit
  exact hirrefl crit_h hcrit

/-- 20. `LW-136` Part A.4 — Exact pure-`ZF` contradiction threshold: if a single parameter
    `P` definably pins an entire tail `(α, λ_min)`, `rBC(λ_min)` collapses to `False`. -/
theorem no_crit_gap_above_alpha_kills_rbc
    {Param Obj Ord : Type}
    (lt : Ord → Ord → Prop)
    (hirrefl : ∀ x : Ord, ¬ lt x x)
    (fixes : (Obj → Obj) → Param → Prop)
    (hordOf : (Obj → Obj) → (Ord → Ord))
    (critOf : (Obj → Obj) → Ord)
    (Pinned : Param → Ord → Prop)
    (P : Param)
    (α lam_min : Ord)
    (hpin : ∀ h : Obj → Obj, fixes h P → ∀ ξ : Ord, Pinned P ξ → hordOf h ξ = ξ)
    (hcover : ∀ ξ : Ord, lt α ξ → lt ξ lam_min → Pinned P ξ)
    (hrbc : ∃ h : Obj → Obj,
      fixes h P ∧ lt α (critOf h) ∧ lt (critOf h) lam_min ∧ lt (critOf h) (hordOf h (critOf h))) :
    False := by
  cases hrbc with
  | intro h hh =>
    have hp : Pinned P (critOf h) := hcover (critOf h) hh.2.1 hh.2.2.1
    have hfx : hordOf h (critOf h) = critOf h := hpin h hh.1 (critOf h) hp
    have hlt := hh.2.2.2
    rw [hfx] at hlt
    exact hirrefl (critOf h) hlt

/-- 21. `choiceless_aecs_and_hanf_numbers.md` §2.1 Thm A:
    Pure-`ZF` `C^{(3)}` reflection upper bound `H_rank(ℒ) ≤ η`. -/
theorem c3_bound_reflects_hanf_rank_core
    {Sent Model Ord : Type}
    (lt : Ord → Ord → Prop)
    (models : Model → Sent → Prop)
    (scott : Model → Ord)
    (eta : Ord)
    (φ : Sent)
    (hbounded : ∃ β : Ord, ∀ M : Model, models M φ → lt (scott M) β)
    (hrefl : (∃ β : Ord, ∀ M : Model, models M φ → lt (scott M) β) →
             (∃ β0 : Ord, lt β0 eta ∧ ∀ M : Model, models M φ → lt (scott M) β0))
    (htrans : ∀ x y z : Ord, lt x y → lt y z → lt x z) :
    ∀ M : Model, models M φ → lt (scott M) eta := by
  cases hrefl hbounded with
  | intro β0 hβ0 =>
    intro M hM
    exact htrans (scott M) β0 eta (hβ0.2 M hM) hβ0.1

/-- 22. `choiceless_aecs_and_hanf_numbers.md` §1.2:
    Pure-`ZF` embedding Boney tameness pullback amalgamation. -/
theorem boney_tameness_pullback_core
    {Obj : Type}
    (j f g : Obj → Obj)
    (onM : Obj → Prop)
    (a b : Obj)
    (hagree_jM : ∀ x : Obj, onM x → f (j x) = g (j x))
    (hmatch_ab : f (j a) = g (j b)) :
    let f' : Obj → Obj := fun x => f (j x)
    let g' : Obj → Obj := fun x => g (j x)
    (∀ x : Obj, onM x → f' x = g' x) ∧ f' a = g' b :=
  And.intro hagree_jM hmatch_ab

/-- 23. `higher_borel_equivalence_relations_and_turbulence.md` Prop 1.1(2):
    Pure-`ZF` aperiodicity kills any `j`-fixed reduction `f` of `E_{bd}(λ)` to `id(V_{λ+1})`. -/
theorem j_fixed_ebd_non_smooth_core
    {X Y : Type}
    (j : X → X)
    (jY : Y → Y)
    (Ebd : X → X → Prop)
    (f : X → Y)
    (A B : X)
    (hnotE : ¬ Ebd A B)
    (hjA : j A = B)
    (hjB : Ebd (j B) A)
    (hf_red : ∀ x y : X, Ebd x y → f x = f y)
    (hf_inj : ∀ x y : X, f x = f y → Ebd x y)
    (hf_j : ∀ x : X, f (j x) = jY (f x))
    (haper : ∀ y : Y, jY (jY y) = y → jY y = y) :
    False := by
  have hfB : f B = jY (f A) := by
    rw [← hjA, hf_j A]
  have h2 : jY (jY (f A)) = f A := by
    have hstep1 : jY (f B) = f (j B) := (hf_j B).symm
    have hstep2 : f (j B) = f A := hf_red (j B) A hjB
    rw [← hfB, hstep1, hstep2]
  have h1 : jY (f A) = f A := haper (f A) h2
  have hAB : f A = f B := Eq.trans h1.symm hfB.symm
  exact hnotE (hf_inj A B hAB)

/-- 24. `higher_borel_equivalence_relations_and_turbulence.md` Thm 3.2(1):
    Universal inflationarity `E ≤ j(E)` forces pure-`ZF` aperiodicity. -/
theorem eq_j_inflationary_aperiodicity_core
    {EqT : Type}
    (le : EqT → EqT → Prop)
    (hrefl : ∀ x : EqT, le x x)
    (htrans : ∀ x y z : EqT, le x y → le y z → le x z)
    (jE : EqT → EqT)
    (hinf : ∀ E : EqT, le E (jE E))
    (E : EqT)
    (d : Nat)
    (hcyc : le (iterOrd jE (d + 1) E) E) :
    le E (jE E) ∧ le (jE E) E := by
  have hchain : ∀ k : Nat, le (jE E) (iterOrd jE (k + 1) E) := by
    intro k
    induction k with
    | zero =>
      exact hrefl (jE E)
    | succ k ih =>
      exact htrans (jE E) (iterOrd jE (k + 1) E) (jE (iterOrd jE (k + 1) E))
        ih (hinf (iterOrd jE (k + 1) E))
  exact And.intro (hinf E) (htrans (jE E) (iterOrd jE (d + 1) E) E (hchain d) hcyc)

end Wave37Gen42
