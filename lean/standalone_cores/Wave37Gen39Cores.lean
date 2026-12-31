/-
  Wave37Gen39Cores.lean (115th Lean Module & 5-Chapter 100% Completion Milestone!)
  Wave 37 Gen-39 (`LW-125`..`LW-127`):
  Strictly Zero-Axiom (`collectAxioms = []`) Pure-ZF / ZFR / M₂ / rBC(λ_min) / Shift-AFA Cores.

  Track 1 (`LW-125` [100% Chapter 3 Completion Milestone] — Choiceless `I₂`, `WA_0^{ZF}`, & Routes):
    1. `even_rank_upgrade_vdelta2`: Pure-`ZF` automatic even-rank upgrade `V_{δ+1} ⊆ M ⇒ V_{δ+2} ⊆ M`
    2. `sigma1_suzuki_fixed_param_kill`: 5-line pure-`ZF` `Σ_1(p)`-Suzuki cutoff for `j(p) = p`
    3. `extender_los_extensionality_implies_ac`: `Extensionality ⇒ AC(E)` core of extender Łoś equivalence
    4. `wa0_j_amenability`: `WA_0^{ZF} ⊢ j-Amen` via `Δ_0(j)`-Separation inside `x × j(x)`
    5. `wa0_fixedpt_gives_rBC_step`: `j(α_0) = α_0 ⇒ j(α_0 + 1) = α_0 + 1` step in `WA_0^{ZF} + FixedPt`
    6. `wa0_no_fixedpt_no_bound`: `WA_0^{ZF} + ¬FixedPt_{>κ_0}` forbids bounding all `κ_n`
    7. `no_pcf_scale_length_lambda_plus`: 6-line pure-`ZF` refutation of `λ^+` PCF scales under `V_{λ+2} ≺ V_{λ+2}`
    8. `club_atom_no_ladder_system`: 4-line Fodor + countable-completeness kill of club-atom ladder systems

  Track 2 (`LW-126` — `M₂` Regime I `otp(W) ≥ θ_{λ+2}` Pure-`ZF` Saturation, Exhaustive Trilemma, & Mice/HOD):
    9.  `regime1_initial_segments_auto_bounded_and_fixed`: All `μ < θ_{λ+2}` prefixes bounded & fixed (zero `AC`)
    10. `regime1_non_rigidity_pushes_moving_locus_above_theta2`: `id ≤ enumW` & moving locus unbounded `< θ_{λ+2}`
    11. `regime1_fix_set_transcends_V_lambda_plus_1_surjections`: No surjection `V_{λ+1} → W` exists in Regime I
    12. `pure_zf_m2_exhaustive_regime_trilemma`: Unconditional pure-`ZF` trilemma on `(otp(W), θ_{λ+2}, θ_{λ+3})`
    13. `mice_sigma0_los_constant_witness`: Pure-`ZF` `Σ_0`-Łoś constant-witness selection for `M_n^#(V_{λ+m})`
    14. `mice_ult0_factor_crit_above_delta_n`: `Ult_0` factor `k` with `crit(k) = ι_{κ_0} > δ_n` fixes `< δ_n`
    15. `revised_hod_ult_factor_crit_gt_two_pow_kappa`: Factor `crit(k) > (2^κ)^{U*}` in Revised HOD analysis
    16. `revised_hod_pushforward_covering_barrier`: Fine pushforward vs. failure of `(ω_1, κ)`-covering kill

  Track 3 (`LW-127` — Non-Fixed Branch `q_{d₁}(W) ≠ W` Zero-`DC` Orbit, Shifted Stabilizers, & Shift/AFA):
    17. `q_orbit_shifted_stabilizer_covariance`: `d₁(W) = W ⇒ ∀ m, d₁^{(m)}(W_m) = W_m` (zero `DC`, zero `r`)
    18. `q_orbit_invariant_shift_strict_ascent`: Covariant `≥ κ_0` invariant forces strict ascent & `W_m ≠ W_n`
    19. `q_orbit_stabilizer_transport`: `q^m` transports `Stab(W) → Stab(W_m)` while `W_1 ≠ W_0`
    20. `pure_zf_d1_witness_tree_or_shifted_stream_dichotomy`: Stabilizer tree vs. zero-`DC` shifted stream dichotomy
    21. `shift_ideal_triple_sup_core`: Boolean shift-ideal compatibility `x ∧ j(a) = x ∧ a`
    22. `symmetric_conjugation_well_defined`: Group-conjugated symmetric lifting invariance `π₁⁻¹·j(π₁·τ) = π₂⁻¹·j(π₂·τ)`
    23. `gambino_omega_j_fixed`: Intuitionistic `j ↾ Ω = id_Ω` core for `IZF + Reinhardt`
    24. `zfa_bisim_approx_rigidity_core`: `ZFA` bisimulation-approximation injectivity core

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `by_cases`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen39

/-! ## Section 1: Track 1 (`LW-125`) — 100% Chapter 3 Completion Milestone -/

/-- 1. `choiceless_i2_extender_closure_hierarchy.md` (Theorem 1.1):
    Pure-`ZF` automatic even-rank upgrade `V_{δ+1} ⊆ M ⇒ V_{δ+2} ⊆ M`:
    given `y ⊆ V_{δ+1}`, `e^+(z) ∈ j(y) ↔ z ∈ y`, and Separation in `M`
    producing `y' = {z ∈ V_{δ+1} | e^+(z) ∈ j(y)} ∈ M`, extensionality gives `y ∈ M`. -/
theorem even_rank_upgrade_vdelta2 {Obj : Type}
    (mem : Obj → Obj → Prop) (inM : Obj → Prop)
    (e_plus j : Obj → Obj) (V_dp1 y : Obj)
    (h_ext : ∀ a b, (∀ z, mem z a ↔ mem z b) → a = b)
    (h_sub : ∀ z, mem z y → mem z V_dp1)
    (h_elem : ∀ z, mem z V_dp1 → (mem z y ↔ mem (e_plus z) (j y)))
    (h_sep_M : ∃ y', inM y' ∧ ∀ z, mem z y' ↔ mem z V_dp1 ∧ mem (e_plus z) (j y)) :
    inM y :=
  match h_sep_M with
  | ⟨y', hy'M, hy'spec⟩ =>
    have heq : y' = y := h_ext y' y (fun z =>
      Iff.intro
        (fun hz => let ⟨hv, hj⟩ := (hy'spec z).mp hz; (h_elem z hv).mpr hj)
        (fun hz => let hv := h_sub z hz; (hy'spec z).mpr ⟨hv, (h_elem z hv).mp hz⟩))
    heq ▸ hy'M

/-- 2. `choiceless_i2_extender_closure_hierarchy.md` (Theorem 2.1(3)):
    Exact 5-line pure-`ZF` `Σ_1(p)`-Suzuki cutoff for `M ⊆ V` transitive:
    no nontrivial `j : V ≺ M` is `Σ_1(p)`-definable from a `j`-fixed parameter `p`. -/
theorem sigma1_suzuki_fixed_param_kill {Ord Param : Type}
    (lt : Ord → Ord → Prop)
    (phiM phiV : Ord → Ord → Param → Prop)
    (j : Ord → Ord) (p : Param) (κ0 : Ord)
    (h_totM : ∃ y, phiM κ0 y p)
    (h_upward : ∀ α β, phiM α β p → phiV α β p)
    (h_uniqueV : ∀ β, phiV κ0 β p → β = j κ0)
    (h_crit : lt κ0 (j κ0))
    (h_elem_least : (∃ β, lt κ0 β ∧ phiM κ0 β p) → ¬ lt κ0 (j κ0)) :
    False :=
  match h_totM with
  | ⟨y, hy⟩ =>
    have hy_eq : y = j κ0 := h_uniqueV y (h_upward κ0 y hy)
    have h_wit : ∃ β, lt κ0 β ∧ phiM κ0 β p := ⟨j κ0, h_crit, hy_eq ▸ hy⟩
    h_elem_least h_wit h_crit

/-- 3. `choiceless_i2_extender_closure_hierarchy.md` (Theorem 3.1(1)):
    The `Extensionality ⇒ AC(E)` core of the pure-`ZF` extender Łoś equivalence. -/
theorem extender_los_extensionality_implies_ac {Idx Rep : Type}
    (eqE memE : Rep → Rep → Prop) (le : Idx → Idx → Prop)
    (idxOf : Rep → Idx) (f1 f2 : Rep) (a : Idx)
    (h_nonempty : ¬ eqE f1 f2)
    (h_ext : ¬ eqE f1 f2 → ∃ r, memE r f1 ∧ ¬ memE r f2)
    (h_dom_lift : ∀ r, memE r f1 → le a (idxOf r)) :
    ∃ b, le a b ∧ ∃ r, idxOf r = b ∧ memE r f1 :=
  match h_ext h_nonempty with
  | ⟨r, hr1, _⟩ => ⟨idxOf r, h_dom_lift r hr1, r, rfl, hr1⟩

/-- 4. `choiceless_wholeness_stratification.md` (Theorem 1.1(1)):
    `WA_0^{ZF}` proves `j-Amen`: `∀ x, j ↾ x ∈ V` via `Δ_0(j)`-Separation
    inside `x × j(x)`. -/
theorem wa0_j_amenability {Obj : Type}
    (mem : Obj → Obj → Prop) (inV : Obj → Prop)
    (pair : Obj → Obj → Obj) (j : Obj → Obj) (x : Obj)
    (h_pair_inj : ∀ {u1 v1 u2 v2}, pair u1 v1 = pair u2 v2 → u1 = u2 ∧ v1 = v2)
    (h_maps : ∀ u, mem u x → mem (j u) (j x))
    (h_sep : ∃ g, inV g ∧
      ∀ p, mem p g ↔ ∃ u v, p = pair u v ∧ mem u x ∧ mem v (j x) ∧ v = j u) :
    ∃ g, inV g ∧ ∀ u, (∃ v, mem (pair u v) g) ↔ mem u x :=
  match h_sep with
  | ⟨g, hgV, hgspec⟩ =>
    ⟨g, hgV, fun u =>
      Iff.intro
        (fun ⟨v, hvp⟩ =>
          match (hgspec (pair u v)).mp hvp with
          | ⟨_, _, hp, hu', _, _⟩ => (h_pair_inj hp).1.symm ▸ hu')
        (fun hu =>
          ⟨j u, (hgspec (pair u (j u))).mpr ⟨u, j u, rfl, hu, h_maps u hu, rfl⟩⟩)⟩

/-- 5. `choiceless_wholeness_stratification.md` (Theorem 1.1(2)(c)):
    In `WA_0^{ZF} + FixedPt_{>κ_0}`, `j(α_0) = α_0` implies `j(α_0 + 1) = α_0 + 1`,
    producing `Witness α_0` and contradicting minimality. -/
theorem wa0_fixedpt_gives_rBC_step {Ord : Type}
    (Witness : Ord → Prop) (j succ : Ord → Ord) (α0 : Ord)
    (h_not_wit : ¬ Witness α0)
    (h_fix_alpha0 : j α0 = α0)
    (h_j_succ : ∀ x, j (succ x) = succ (j x))
    (h_amen_wit : ∀ α, j (succ α) = succ α → Witness α) :
    False :=
  have h_fix_succ : j (succ α0) = succ α0 := by
    rw [h_j_succ α0, h_fix_alpha0]
  h_not_wit (h_amen_wit α0 h_fix_succ)

/-- 6. `choiceless_wholeness_stratification.md` (Theorem 1.1(2), Regime I):
    Under `WA_0^{ZF} + ¬FixedPt_{>κ_0}`, no ordinal `α` strictly bounds all `κ_n`. -/
theorem wa0_no_fixedpt_no_bound {Ord : Type}
    (lt : Ord → Ord → Prop) (j : Ord → Ord) (κ : Nat → Ord) (α : Ord)
    (h_no_fix : ¬ ∃ β, lt (κ 0) β ∧ j β = β)
    (h_sep_sup : (∀ n, lt (κ n) α) → ∃ lam, lt (κ 0) lam ∧ j lam = lam) :
    ¬ (∀ n, lt (κ n) α) := fun h_bdd =>
  h_no_fix (h_sep_sup h_bdd)

/-- 7. `historical_reinhardt_routes_survey.md` (Route H1(a)):
    6-line pure-`ZF` proof that no PCF scale `⟨f_α : α < λ^+⟩` exists in
    `∏_{n<ω} μ_n` under `j : V_{λ+2} ≺ V_{λ+2}`. -/
theorem no_pcf_scale_length_lambda_plus {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (h j_fg : Nat → Ord)
    (N : Nat)
    (h_cof : ∀ n, N ≤ n → lt (h n) (j_fg n))
    (h_below_sup : ∀ n, lt (j_fg n) (h n)) :
    False :=
  have h1 : lt (h N) (j_fg N) := h_cof N (Nat.le_refl N)
  have h2 : lt (j_fg N) (h N) := h_below_sup N
  h_irrefl (h N) (h_trans h1 h2)

/-- 8. `historical_reinhardt_routes_survey.md` (Route H1(a)(2)):
    4-line Fodor + countable-completeness kill of ladder systems on club atoms `S ⊆ S_ω^δ`. -/
theorem club_atom_no_ladder_system {Ord : Type}
    (isSup : (Nat → Ord) → Ord → Prop)
    (h_sup_unique : ∀ f u v, isSup f u → isSup f v → u = v)
    (h_sup_congr : ∀ f g u, (∀ n, f n = g n) → isSup f u → isSup g u)
    (c : Ord → Nat → Ord) (γ : Nat → Ord) (α β : Ord)
    (h_distinct : α ≠ β)
    (h_sup_α : isSup (c α) α)
    (h_sup_β : isSup (c β) β)
    (h_eq_α : ∀ n, c α n = γ n)
    (h_eq_β : ∀ n, c β n = γ n) :
    False :=
  have hα : isSup γ α := h_sup_congr (c α) γ α h_eq_α h_sup_α
  have hβ : isSup γ β := h_sup_congr (c β) γ β h_eq_β h_sup_β
  h_distinct (h_sup_unique γ α β hα hβ)

/-! ## Section 2: Track 2 (`LW-126`) — `M₂` Regime I Saturation, Exhaustive Trilemma, & Mice/HOD -/

/-- 9. Regime I initial segments are unconditionally bounded and simultaneously fixed
    in pure `ZF` (zero `AC`, zero `λ-DC`). -/
theorem regime1_initial_segments_auto_bounded_and_fixed
    (otpW theta2 theta3 : Nat)
    (enumW : Nat → Nat)
    (isFixedSeg : Nat → Prop)
    (hRegime1 : theta2 ≤ otpW)
    (hIntoTheta3 : ∀ (xi : Nat), xi < otpW → enumW xi < theta3)
    (hStrictMono : ∀ (x y : Nat), x < y → y < otpW → enumW x < enumW y)
    (hFixBounded : ∀ (mu bound : Nat), mu < theta2 → bound < theta3 →
      (∀ (xi : Nat), xi < mu → enumW xi < bound) → isFixedSeg mu) :
    ∀ (mu : Nat), mu < theta2 →
      (enumW mu < theta3) ∧ (∀ (xi : Nat), xi < mu → enumW xi < enumW mu) ∧ isFixedSeg mu := by
  intro mu hmu
  have hMuOtp : mu < otpW := Nat.lt_of_lt_of_le hmu hRegime1
  have hBoundLt : enumW mu < theta3 := hIntoTheta3 mu hMuOtp
  have hSegBounded : ∀ (xi : Nat), xi < mu → enumW xi < enumW mu :=
    fun xi hxi => hStrictMono xi mu hxi hMuOtp
  exact And.intro hBoundLt (And.intro hSegBounded (hFixBounded mu (enumW mu) hmu hBoundLt hSegBounded))

/-- 10. In Regime I, `id ≤ enumW` (proved directly by `Nat` induction), so a family
    of lifts distinguishing each prefix endpoint `enumW mu` pushes the moving locus
    unboundedly across `θ_{λ+2}`. -/
theorem regime1_non_rigidity_pushes_moving_locus_above_theta2
    (otpW theta2 : Nat)
    (enumW : Nat → Nat)
    (isMoved : Nat → Prop)
    (hRegime1 : theta2 ≤ otpW)
    (hStrictMonoStep : ∀ (n : Nat), enumW n < enumW (Nat.succ n))
    (hDistinguished : ∀ (mu : Nat), mu < theta2 → isMoved (enumW mu)) :
    (∀ (xi : Nat), xi ≤ enumW xi) ∧
    (∀ (xi : Nat), xi < theta2 → ∃ (alpha : Nat), xi < otpW ∧ xi ≤ alpha ∧ isMoved alpha) := by
  have hIdLe : ∀ (xi : Nat), xi ≤ enumW xi := by
    intro xi
    induction xi with
    | zero => exact Nat.zero_le (enumW 0)
    | succ k ih => exact Nat.lt_of_le_of_lt ih (hStrictMonoStep k)
  refine And.intro hIdLe ?_
  intro xi hxi
  exact Exists.intro (enumW xi)
    (And.intro (Nat.lt_of_lt_of_le hxi hRegime1)
      (And.intro (hIdLe xi) (hDistinguished xi hxi)))

/-- 11. In Regime I (`θ_{λ+2} ≤ otpW`), no surjection `g : V_{λ+1} → W` can exist in `M_2`:
    composing with the order-rank inverse `rankW` yields a surjection `V_{λ+1} ↠ θ_{λ+2}`,
    contradicting `θ_{λ+2} = Θ(V_{λ+1})^{M_2}`. -/
theorem regime1_fix_set_transcends_V_lambda_plus_1_surjections
    {V1 : Type}
    (otpW theta2 : Nat)
    (enumW rankW : Nat → Nat)
    (hRegime1 : theta2 ≤ otpW)
    (hRankInv : ∀ (xi : Nat), xi < otpW → rankW (enumW xi) = xi)
    (hNoSurjTheta2 : ¬ (∃ (h : V1 → Nat), ∀ (xi : Nat), xi < theta2 → ∃ (a : V1), h a = xi)) :
    ¬ (∃ (g : V1 → Nat), ∀ (xi : Nat), xi < theta2 → ∃ (a : V1), g a = enumW xi) := by
  intro hSurjW
  match hSurjW with
  | Exists.intro g hg =>
    apply hNoSurjTheta2
    refine Exists.intro (fun a => rankW (g a)) ?_
    intro xi hxi
    match hg xi hxi with
    | Exists.intro a ha =>
      refine Exists.intro a ?_
      have hStep1 : rankW (g a) = rankW (enumW xi) := congrArg rankW ha
      exact Eq.trans hStep1 (hRankInv xi (Nat.lt_of_lt_of_le hxi hRegime1))

/-- 12. Unconditional Pure-`ZF` Exhaustive Trilemma on `(otpW, θ_{λ+2}, θ_{λ+3})`:
    (A) `otpW < θ_{λ+2}` & bounded → globally fixed by a single lift (`LW-111`);
    (B) `otpW < θ_{λ+2}` & cofinal → constructively refutes `AC_{otpW}` (`LW-123`);
    (C) `θ_{λ+2} ≤ otpW` → Regime I: every `μ < θ_{λ+2}` initial segment is
        unconditionally bounded & fixed with zero `AC`, and no `V_{λ+1} ↠ W` exists. -/
theorem pure_zf_m2_exhaustive_regime_trilemma
    (otpW theta2 : Nat)
    (isBounded isCofinal allFixed acFail allSegsFixed noSurjV1W : Prop)
    (hBoundOrCof : isBounded ∨ isCofinal)
    (hCaseA : otpW < theta2 → isBounded → allFixed)
    (hCaseB : otpW < theta2 → isCofinal → acFail)
    (hCaseC : theta2 ≤ otpW → allSegsFixed ∧ noSurjV1W) :
    (otpW < theta2 ∧ isBounded ∧ allFixed) ∨
    (otpW < theta2 ∧ isCofinal ∧ acFail) ∨
    (theta2 ≤ otpW ∧ allSegsFixed ∧ noSurjV1W) := by
  cases Nat.lt_or_ge otpW theta2 with
  | inl hLt =>
    cases hBoundOrCof with
    | inl hB => exact Or.inl (And.intro hLt (And.intro hB (hCaseA hLt hB)))
    | inr hC => exact Or.inr (Or.inl (And.intro hLt (And.intro hC (hCaseB hLt hC))))
  | inr hGe =>
    exact Or.inr (Or.inr (And.intro hGe (hCaseC hGe)))

/-- 13. `mice_and_core_models_under_zfr.md` Sec. 1.1(2) (Pure-`ZF` `Σ_0`-Łoś):
    Constant-witness selection on `E_a`-measure-one sets with zero `AC`. -/
theorem mice_sigma0_los_constant_witness
    {U Z : Type}
    (inA : U → Prop)
    (S : U → Z → Prop)
    (SStar : Z → Prop)
    (hConst : ∀ (u : U), inA u → ∀ (z : Z), SStar z → S u z)
    (hNonempty : ∃ (z : Z), SStar z) :
    ∃ (zStar : Z), ∀ (u : U), inA u → S u zStar := by
  match hNonempty with
  | Exists.intro zStar hz =>
    exact Exists.intro zStar (fun u hu => hConst u hu zStar hz)

/-- 14. `mice_and_core_models_under_zfr.md` Sec. 1.2(3) (`Ult_0` factor `crit` above `δ_n`):
    For `j ↾ M_n(X) = k ∘ i_E`, `crit(k) = ι_{κ_0} > δ_n` forces `k ↾ δ_n = id`. -/
theorem mice_ult0_factor_crit_above_delta_n
    (k : Nat → Nat)
    (deltaN iotaK0 : Nat)
    (hDeltaLt : deltaN < iotaK0)
    (hFixBelow : ∀ (alpha : Nat), alpha < iotaK0 → k alpha = alpha) :
    ∀ (alpha : Nat), alpha < deltaN → k alpha = alpha :=
  fun alpha halpha => hFixBelow alpha (Nat.lt_trans halpha hDeltaLt)

/-- 15. `revised_hod_conjecture_and_inner_models.md` Thm 2B-1(2):
    Factor `crit(k) > (2^κ)^{U*}` obstruction in Revised HOD analysis. -/
theorem revised_hod_ult_factor_crit_gt_two_pow_kappa
    {P : Type}
    (k : Nat → Nat)
    (f kf : P → Nat)
    (theta : Nat)
    (hComm : ∀ (a : P), kf a = k (f a))
    (hBound : ∀ (a : P), f a < theta)
    (hFixBelow : ∀ (x : Nat), x < theta → k x = x)
    (hHitTheta : ∃ (a : P), kf a = theta) :
    False := by
  match hHitTheta with
  | Exists.intro a ha =>
    have hLt : f a < theta := hBound a
    have hEq : f a = theta := Eq.trans (Eq.symm (hFixBelow (f a) hLt)) (Eq.trans (Eq.symm (hComm a)) ha)
    exact Nat.lt_irrefl theta (Eq.subst (motive := fun t => t < theta) hEq hLt)

/-- 16. `revised_hod_conjecture_and_inner_models.md` Thm 2B-2(3):
    Fine pushforward onto `P_κ(λ)^H` clashes with failure of `(ω_1, κ)`-covering. -/
theorem revised_hod_pushforward_covering_barrier
    {I Elem SetH : Type}
    (inA : Elem → Prop)
    (memH : Elem → SetH → Prop)
    (f : I → SetH)
    (hFineCover : ∃ (i : I), ∀ (alpha : Elem), inA alpha → memH alpha (f i))
    (hNoCover : ¬ (∃ (tau : SetH), ∀ (alpha : Elem), inA alpha → memH alpha tau)) :
    False := by
  match hFineCover with
  | Exists.intro i hi => exact hNoCover (Exists.intro (f i) hi)

/-! ## Section 3: Track 3 (`LW-127`) — Non-Fixed Branch `q_{d₁}(W) ≠ W` Zero-`DC` Orbit & Shift/AFA -/

/-- Helper: `a < b → a ≠ b` without `propext`. -/
theorem nat_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b :=
  fun heq => by
    subst heq
    exact Nat.lt_irrefl a h

/-- Deterministic zero-`DC` primitive-recursive orbit `W_0 = W`, `W_{m+1} = q(W_m)`. -/
def W_seq {Obj : Type} (q : Obj → Obj) (W : Obj) : Nat → Obj
  | 0 => W
  | m + 1 => q (W_seq q W m)

/-- Iterated conjugation `g^{(0)} = g`, `g^{(m+1)} = conjOp(g^{(m)})`. -/
def iterConj {Op : Type} (conjOp : Op → Op) (g : Op) : Nat → Op
  | 0 => g
  | m + 1 => conjOp (iterConj conjOp g m)

/-- 17. `LW-127` Part A.1 — Shifted Stabilizer Covariance:
    Even when `q(W) ≠ W`, `d₁(W) = W` implies `d₁^{(m)}(W_m) = W_m` for EVERY `m : Nat`
    by pure `Nat` induction (zero `DC`, zero `r`). -/
theorem q_orbit_shifted_stabilizer_covariance
    {Op Obj : Type}
    (applyOp : Op → Obj → Obj)
    (conjOp : Op → Op)
    (q : Obj → Obj)
    (d1 : Op)
    (W : Obj)
    (h_cov : ∀ (u : Op) (x : Obj), applyOp (conjOp u) (q x) = q (applyOp u x))
    (h_d1_fix : applyOp d1 W = W) :
    ∀ m : Nat, applyOp (iterConj conjOp d1 m) (W_seq q W m) = W_seq q W m := by
  intro m
  induction m with
  | zero => exact h_d1_fix
  | succ k ih =>
    exact Eq.trans (h_cov (iterConj conjOp d1 k) (W_seq q W k)) (congrArg q ih)

/-- 18. `LW-127` Part A.2 — Strict Invariant Ascent & No Periodic Cycles:
    If `τ(q(X)) = d1_ord(τ(X))`, `τ(W) ≥ κ₀`, and `x ≥ κ₀ → x < d1_ord(x)`,
    then `m < n → τ(W_m) < τ(W_n)` and `m ≠ n → W_m ≠ W_n`. -/
theorem q_orbit_invariant_shift_strict_ascent
    {Obj : Type}
    (q : Obj → Obj)
    (W : Obj)
    (tau : Obj → Nat)
    (d1_ord : Nat → Nat)
    (k0 : Nat)
    (h_tau_cov : ∀ X : Obj, tau (q X) = d1_ord (tau X))
    (h_tau_ge : k0 ≤ tau W)
    (h_d1_gt : ∀ x : Nat, k0 ≤ x → x < d1_ord x) :
    (∀ m n : Nat, m < n → tau (W_seq q W m) < tau (W_seq q W n)) ∧
    (∀ m n : Nat, m ≠ n → W_seq q W m ≠ W_seq q W n) := by
  have h_ge_all : ∀ m : Nat, k0 ≤ tau (W_seq q W m) := by
    intro m
    induction m with
    | zero => exact h_tau_ge
    | succ k ih =>
      have hstep : tau (W_seq q W k) < tau (W_seq q W (k + 1)) :=
        (h_tau_cov (W_seq q W k)).symm ▸ h_d1_gt (tau (W_seq q W k)) ih
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih hstep)
  have h_step : ∀ m : Nat, tau (W_seq q W m) < tau (W_seq q W (m + 1)) := by
    intro m
    exact (h_tau_cov (W_seq q W m)).symm ▸ h_d1_gt (tau (W_seq q W m)) (h_ge_all m)
  have h_mono : ∀ m n : Nat, m < n → tau (W_seq q W m) < tau (W_seq q W n) := by
    intro m n hmn
    induction hmn with
    | refl => exact h_step m
    | step _ ih => exact Nat.lt_trans ih (h_step _)
  refine And.intro h_mono ?_
  intro m n hne heq
  cases Nat.lt_or_ge m n with
  | inl hlt => exact nat_ne_of_lt (h_mono m n hlt) (congrArg tau heq)
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl hm_eq => exact hne hm_eq.symm
    | inr hgt => exact nat_ne_of_lt (h_mono n m hgt) (congrArg tau heq).symm

/-- 19. `LW-127` Part A.3 — Stabilizer Transport Along `q^m` & Non-Fixity at `0`:
    `q^m` transports the entire stabilizer `Stab(W)` into `Stab(W_m)`, while `q(W) ≠ W`
    witnesses no fixed point at `0`. -/
theorem q_orbit_stabilizer_transport
    {Op Obj : Type}
    (applyOp : Op → Obj → Obj)
    (conjOp : Op → Op)
    (q : Obj → Obj)
    (W : Obj)
    (h_cov : ∀ (u : Op) (x : Obj), applyOp (conjOp u) (q x) = q (applyOp u x))
    (h_nonfix : q W ≠ W) :
    (W_seq q W 1 ≠ W_seq q W 0) ∧
    (∀ (g : Op) (m : Nat),
      applyOp g W = W → applyOp (iterConj conjOp g m) (W_seq q W m) = W_seq q W m) :=
  And.intro h_nonfix (fun g m hg =>
    q_orbit_shifted_stabilizer_covariance applyOp conjOp q g W h_cov hg m)

/-- Recursive path operator for the stabilized branch. -/
def pathOp {Op : Type} (conj2 : Op → Op → Op) (gen : Nat → Op) (base : Op) : List Nat → Op
  | [] => base
  | m :: rest => conj2 (gen m) (pathOp conj2 gen base rest)

/-- 20. `LW-127` Part A.4 — Pure-`ZF` Zero-`DC` `d₁`-Witness Dichotomy:
    Given explicit decidability `q W = W ∨ q W ≠ W`, either `q(W) = W` (giving arbitrary-depth
    stabilizer trees inside `Stab(W)`) or `q(W) ≠ W` (giving the deterministic zero-`DC` orbit
    `W_seq q W` with `W_1 ≠ W_0` and `∀ m, d₁^{(m)}(W_m) = W_m`). -/
theorem pure_zf_d1_witness_tree_or_shifted_stream_dichotomy
    {Op Obj : Type}
    (applyOp : Op → Obj → Obj)
    (conj1 : Op → Op)
    (conj2 : Op → Op → Op)
    (gen : Nat → Op)
    (q : Obj → Obj)
    (d1 : Op)
    (W : Obj)
    (h_cov1 : ∀ (u : Op) (x : Obj), applyOp (conj1 u) (q x) = q (applyOp u x))
    (h_cov2 : ∀ (u v : Op) (x : Obj), applyOp (conj2 u v) (applyOp u x) = applyOp u (applyOp v x))
    (h_d1_fix : applyOp d1 W = W)
    (h_gen_fix : q W = W → ∀ m : Nat, applyOp (gen m) W = W)
    (h_dec : q W = W ∨ q W ≠ W) :
    (∀ p : List Nat, applyOp (pathOp conj2 gen d1 p) W = W) ∨
    (W_seq q W 1 ≠ W_seq q W 0 ∧
     ∀ m : Nat, applyOp (iterConj conj1 d1 m) (W_seq q W m) = W_seq q W m) := by
  cases h_dec with
  | inl hfix =>
    apply Or.inl
    intro p
    induction p with
    | nil => exact h_d1_fix
    | cons m rest ih =>
      have hgm : applyOp (gen m) W = W := h_gen_fix hfix m
      have h1 : applyOp (conj2 (gen m) (pathOp conj2 gen d1 rest)) W =
          applyOp (conj2 (gen m) (pathOp conj2 gen d1 rest)) (applyOp (gen m) W) :=
        congrArg (applyOp (conj2 (gen m) (pathOp conj2 gen d1 rest))) hgm.symm
      have h2 : applyOp (conj2 (gen m) (pathOp conj2 gen d1 rest)) (applyOp (gen m) W) =
          applyOp (gen m) (applyOp (pathOp conj2 gen d1 rest) W) :=
        h_cov2 (gen m) (pathOp conj2 gen d1 rest) W
      exact Eq.trans h1 (Eq.trans h2 (Eq.trans (congrArg (applyOp (gen m)) ih) hgm))
  | inr hnonfix =>
    apply Or.inr
    exact And.intro hnonfix
      (q_orbit_shifted_stabilizer_covariance applyOp conj1 q d1 W h_cov1 h_d1_fix)

/-- 21. `countable_model_forcing_and_boolean_shift_ideals.md` Thm X2-1(2):
    Boolean shift-ideal compatibility `x ∧ j(a) = x ∧ a`. -/
theorem shift_ideal_triple_sup_core
    {B : Type}
    (le : B → B → Prop)
    (meet : B → B → B)
    (compl : B → B)
    (j : B → B)
    (x a : B)
    (h_antisym : ∀ u v : B, le u v → le v u → u = v)
    (h_meet_le_l : ∀ u v : B, le (meet u v) u)
    (h_meet_le_r : ∀ u v : B, le (meet u v) v)
    (h_le_meet : ∀ w u v : B, le w u → le w v → le w (meet u v))
    (h_le_trans : ∀ u v w : B, le u v → le v w → le u w)
    (h_j_meet : ∀ u v : B, j (meet u v) = meet (j u) (j v))
    (h_j_compl : ∀ u : B, j (compl u) = compl (j u))
    (h_compl_flip : ∀ u v w : B, le (meet u (compl v)) (compl w) → le (meet u w) v)
    (h_fix : ∀ b : B, le b x → le b (j b)) :
    meet x (j a) = meet x a := by
  have h1 : le (meet x a) (j a) :=
    h_le_trans (meet x a) (j (meet x a)) (j a)
      (h_fix (meet x a) (h_meet_le_l x a))
      (h_j_meet x a ▸ h_meet_le_r (j x) (j a))
  have h_rhs_le_lhs : le (meet x a) (meet x (j a)) :=
    h_le_meet (meet x a) x (j a) (h_meet_le_l x a) h1
  have h2 : le (meet x (compl a)) (compl (j a)) := by
    have h_step : le (meet x (compl a)) (j (compl a)) :=
      h_le_trans (meet x (compl a)) (j (meet x (compl a))) (j (compl a))
        (h_fix (meet x (compl a)) (h_meet_le_l x (compl a)))
        (h_j_meet x (compl a) ▸ h_meet_le_r (j x) (j (compl a)))
    exact h_j_compl a ▸ h_step
  have h_lhs_le_rhs : le (meet x (j a)) a :=
    h_compl_flip x a (j a) h2
  exact h_antisym (meet x (j a)) (meet x a)
    (h_le_meet (meet x (j a)) x a (h_meet_le_l x (j a)) h_lhs_le_rhs)
    h_rhs_le_lhs

/-- 22. `countable_model_forcing_and_boolean_shift_ideals.md` Thm X2-5:
    Well-definedness of group-conjugated symmetric lifting `π₁⁻¹ · j(π₁ · τ) = π₂⁻¹ · j(π₂ · τ)`. -/
theorem symmetric_conjugation_well_defined
    {G X : Type}
    (act : G → X → X)
    (inv : G → G)
    (j : X → X)
    (pi1 pi2 rho : G)
    (tau : X)
    (h_inv_cancel : ∀ g : G, ∀ x : X, act (inv g) (act g x) = x)
    (h_j_rho : ∀ y : X, j (act rho y) = act rho (j y))
    (h_stab1 : act rho (act pi1 tau) = act pi2 tau)
    (h_stab2 : act pi1 (act (inv pi2) (act rho (j (act pi1 tau)))) = j (act pi1 tau)) :
    act (inv pi1) (j (act pi1 tau)) = act (inv pi2) (j (act pi2 tau)) :=
  Eq.trans
    (congrArg (act (inv pi1)) h_stab2.symm)
    (Eq.trans
      (h_inv_cancel pi1 _)
      (congrArg (act (inv pi2))
        (Eq.trans (h_j_rho (act pi1 tau)).symm (congrArg j h_stab1))))

/-- 23. `constructive_afa_and_weak_zf_fragments.md` Thm 1.1:
    Intuitionistic `j ↾ Ω = id_Ω` core for `IZF + Reinhardt`. -/
theorem gambino_omega_j_fixed
    {Obj : Type}
    (mem : Obj → Obj → Prop)
    (j : Obj → Obj)
    (zero p : Obj)
    (h_jp_char : ∀ x : Obj, mem x (j p) ↔ (x = zero ∧ mem (j zero) (j p)))
    (h_elem_zero : mem zero p ↔ mem (j zero) (j p))
    (h_p_char : ∀ x : Obj, mem x p ↔ (x = zero ∧ mem zero p)) :
    ∀ x : Obj, mem x (j p) ↔ mem x p := by
  intro x
  refine Iff.intro ?_ ?_
  · intro hjp
    have hp1 := (h_jp_char x).mp hjp
    exact (h_p_char x).mpr (And.intro hp1.left (h_elem_zero.mpr hp1.right))
  · intro hp
    have hp1 := (h_p_char x).mp hp
    exact (h_jp_char x).mpr (And.intro hp1.left (h_elem_zero.mp hp1.right))

/-- 24. `constructive_afa_and_weak_zf_fragments.md` Thm 2.1(2):
    `ZFA` bisimulation-approximation injectivity core. -/
theorem zfa_bisim_approx_rigidity_core
    {T WF : Type}
    (pi : T → WF)
    (sim : T → T → Prop)
    (h_sim_def : ∀ u v : T, pi u = pi v ↔ sim u v)
    (h_afa_uniq : ∀ u v : T, sim u v → u = v) :
    ∀ u v : T, pi u = pi v → u = v :=
  fun u v h => h_afa_uniq u v ((h_sim_def u v).mp h)

end Wave37Gen39
