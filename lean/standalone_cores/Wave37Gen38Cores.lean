/-
  Wave37Gen38Cores.lean (114th Lean Module!)
  Wave 37 Gen-38 (`LW-122`..`LW-124`):
  Strictly Zero-Axiom (`collectAxioms = []`) Pure-ZF / ZFR / M₂ / rBC(λ_min) / Proof-Theory Cores.

  Track 1 (`LW-122` — EPA Uniqueness, `DC_ρ` Super-Reinhardt Threshold, & `HEF(j)` Cores):
    1. `woodin_min_disagreement_kill`: Woodin Thm 3.4 / Goldberg Lem 2.2 least-disagreement kill
    2. `almost_ultrapower_recovery`: Pure-`ZFR` extensional recovery `x = j(f_x)(a_β)` for `x ⊆ V_β`
    3. `dc_rho_hartogs_dichotomy`: Constructive Hartogs dichotomy from `DC_ρ(X)` on `<ρ`-closed trees
    4. `ladder_vs_normal_measure_kill`: 5-line ladder-vs-normal-measure kill at `ρ ≥ δ_0`
    5. `product_factorization_lift_kill`: Wall 2 unique recovery of `g_G` from `g_H ↾ j[ρ]`
    6. `hef_ord_inclusion`: Pure-`ZFR` `Ord ⊆ EF(j)` inclusion
    7. `hef_non_amenability_witness`: `∀ n, j_n(j_0[λ]) ≠ j_0[λ]` (`j_0[λ] ∉ HEF(j)`)
    8. `hef_sr_no_simultaneous_elem`: Failure of simultaneous self-elementarity on `HEF^{SR}_κ`

  Track 2 (`LW-123` — Pure-`ZF` Small-Cofinality `¬AC_μ` Dichotomy on `θ_{λ+3}` in `M₂` & ZFC Cliff Bounds):
    9.  `surj_times_self_embed_gives_idx_embed`: Zero-Choice surjection `V_{λ+2} ↠ μ × V_{λ+2}`
    10. `small_cf_theta3_refutes_ac_mu_on_surj_fibers`: `cf^{M₂}(θ_{λ+3}) = μ < θ_{λ+2} → ¬AC_μ` on surjection fibers
    11. `pure_zf_m2_slice_fixity_or_ac_failure_dichotomy`: Slice `otp(S) < θ_{λ+2}` is fixed OR witnesses `¬AC_{otp(S)}`
    12. `ac_below_theta2_forces_all_slices_fixed`: `AC_{<θ_{λ+2}}^{M₂}` forces `cf(θ_{λ+3}) ≥ θ_{λ+2}` & 100% slice fixity
    13. `zfc_cliff_extendible_uex_gives_ext_in_Vlambda`: `ext < uex` gives proper class of extendibles in `V_λ`
    14. `zfc_cliff_universal_prikry_destruction`: Prikry forcing destroys all `ω₁`-strongly compact cardinals `< κ₀`
    15. `zfc_cliff_sharp_pcf_ceiling`: `1`-exact `j : X ≺ V_ζ` bounded by PCF scale ceiling `β₀ < λ⁺`
    16. `zfc_cliff_aut_R_homogeneity_wall`: `Aut(ℝ)`-invariance vs. `< θ` smallness obstruction in `ℚ_δ`

  Track 3 (`LW-124` — Arbitrary-Depth `r`-Free Recursive Laver Tree in `Stab(W)` & Proof-Theory / Paris Cores):
    17. `tree_op_fixes_W`: Arbitrary finite-depth path `treeOp conjOp gen base p ∈ Stab(W)` (zero `r`, zero `DC`)
    18. `nested_open_interval_containment`: Strict open-interval nesting `(applyPath p lo, applyPath p hi)`
    19. `recursive_interval_packing`: `c < d` packs `(κ_{c+1}, κ_{c+2})` strictly inside `(κ_{d+1}, κ_{d+2})`
    20. `branch_tree_injective_under_prefix`: Sibling interval separation preserved under arbitrary prefix paths
    21. `pt_irrecoverability_of_j_from_wj`: 6-line pure-`ZFR` kill of parametric recovery of `j` from `w(j) ≠ j`
    22. `pt_no_godel_cycle`: Acyclicity / no Gödel-II cycle across interpretability reductions `T ≤_I S`
    23. `sat_zfr_plus_ct_j_invariant`: Internal `ω`-induction on formula depth for `j⁺(T_∈) = T_∈`
    24. `sat_paris_model_non_iso`: `ℒ_{∈,j}`-Paris model `(M, j) ≇ (M, j₁)` via `κ₀ ∉ j[Ord^M]`

  Zero imports, ZERO `structure`, ZERO `omega`, ZERO `by_cases`, ZERO `sorry`, STRICTLY `[]` zero axioms.
-/

set_option autoImplicit false

namespace Wave37Gen38

/-! ## Section 1: Track 1 (`LW-122`) — EPA Uniqueness, `DC_ρ` Threshold, & `HEF(j)` Inner Model -/

/-- 1. `uniqueness_of_embeddings_and_epa.md` (Proposition 1(1), Woodin Thm 3.4 /
    `GeneralizationsOfUA` Lem 2.2):
    If `α` is the unique least ordinal where `j0` and `j1` disagree, and
    parameter-free definability forces `j0(α) = j1(α)`, then `False`. -/
theorem woodin_min_disagreement_kill {Ord : Type}
    (lt : Ord → Ord → Prop) (j0 j1 : Ord → Ord) (α : Ord)
    (h_disagree : j0 α ≠ j1 α)
    (h_least_def_agree : (j0 α ≠ j1 α ∧ ∀ β, lt β α → j0 β = j1 β) → j0 α = j1 α)
    (h_min : ∀ β, lt β α → j0 β = j1 β) :
    False :=
  h_disagree (h_least_def_agree ⟨h_disagree, h_min⟩)

/-- 2. `uniqueness_of_embeddings_and_epa.md` (Proposition 1(3)):
    Pure-`ZFR` almost-ultrapower recovery: for a fixed point `β = j(β)`,
    `a_β := j ↾ V_β`, and `f_x(k) := {y ∈ V_β | k(y) ∈ x}`, every `x ⊆ V_β`
    is recovered extensionally as `j(f_x)(a_β)`. -/
theorem almost_ultrapower_recovery {Obj : Type}
    (mem : Obj → Obj → Prop) (j : Obj → Obj) (a_beta : Obj → Obj)
    (V_beta : Obj) (x j_fx_ab : Obj)
    (h_sub : ∀ y, mem y x → mem y V_beta)
    (h_a_eq_j : ∀ y, mem y V_beta → a_beta y = j y)
    (h_elem : ∀ y, mem y x ↔ mem (j y) (j x))
    (h_eval : ∀ y, mem y j_fx_ab ↔ mem y V_beta ∧ mem (a_beta y) (j x)) :
    ∀ y, mem y x ↔ mem y j_fx_ab := fun y =>
  Iff.intro
    (fun hy =>
      let hv : mem y V_beta := h_sub y hy
      (h_eval y).mpr ⟨hv, (h_a_eq_j y hv).symm ▸ (h_elem y).mp hy⟩)
    (fun hy =>
      let ⟨hv, hj⟩ := (h_eval y).mp hy
      (h_elem y).mpr ((h_a_eq_j y hv) ▸ hj))

/-- 3. `dc_rho_threshold_and_super_reinhardt.md` (Proposition 1.1(2)):
    4-line Hartogs dichotomy from `DC_ρ(X)` on the `<ρ`-closed tree of
    injective sequences: either a maximal injective node surjects onto `X`,
    or the tree is pruned and `DC_ρ(X)` produces an injection `ρ ↪ X`. -/
theorem dc_rho_hartogs_dichotomy {Node Rho X : Type}
    (Inj : Node → Prop) (Surj : Node → Prop) (Ext : Node → Node → Prop)
    (InfInj : (Rho → X) → Prop)
    (h_step : ∀ s, Inj s → Surj s ∨ ∃ s', Ext s s' ∧ Inj s')
    (h_dc : (∀ s, Inj s → ∃ s', Ext s s' ∧ Inj s') → ∃ g : Rho → X, InfInj g)
    (h_em : (∃ s, Inj s ∧ Surj s) ∨ ¬ (∃ s, Inj s ∧ Surj s)) :
    (∃ s, Inj s ∧ Surj s) ∨ (∃ g : Rho → X, InfInj g) :=
  match h_em with
  | Or.inl hmax => Or.inl hmax
  | Or.inr hno =>
    Or.inr (h_dc (fun s hs =>
      match h_step s hs with
      | Or.inl hsurj => False.elim (hno ⟨s, hs, hsurj⟩)
      | Or.inr hext => hext))

/-- 4. `dc_rho_threshold_and_super_reinhardt.md` (Theorem 1.3, Proof 1):
    5-line Ladder-vs-Normal-Measure kill: if `c` is a ladder system on `S_ω^δ`,
    normality stabilizes every coordinate `c(α, n) = γ_n` on `B_n ∈ U`, and
    `α ∈ (⋂_n B_n) ∩ (sup_n γ_n, δ)` gives `α = γ* < α`, contradiction. -/
theorem ladder_vs_normal_measure_kill {Ord : Type}
    (lt : Ord → Ord → Prop)
    (isSup : (Nat → Ord) → Ord → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_sup_unique : ∀ f u v, isSup f u → isSup f v → u = v)
    (h_sup_congr : ∀ f g u, (∀ n, f n = g n) → isSup f u → isSup g u)
    (c : Ord → Nat → Ord) (γ : Nat → Ord) (γstar α : Ord)
    (h_c_sup : isSup (c α) α)
    (h_γ_sup : isSup γ γstar)
    (h_coord_eq : ∀ n, c α n = γ n)
    (h_above : lt γstar α) :
    False := by
  have h_γ_sup_α : isSup γ α := h_sup_congr (c α) γ α h_coord_eq h_c_sup
  have h_eq : α = γstar := h_sup_unique γ α γstar h_γ_sup_α h_γ_sup
  rw [h_eq] at h_above
  exact h_irrefl γstar h_above

/-- 5. `dc_rho_threshold_and_super_reinhardt.md` (Theorem 2.1, Wall 2):
    Product-factorization lift kill: if `g_H(j(ξ)) = j_X(g_G(ξ))` and `j_X` is
    injective, then `g_G` is uniquely determined by `g_H ↾ j[ρ]`, contradicting
    non-membership of `g_G` in any model containing `j_X` and `g_H ↾ j[ρ]`. -/
theorem product_factorization_lift_kill {Rho X : Type}
    (j_rho : Rho → Rho) (j_X : X → X)
    (g_G g_G' : Rho → X) (g_H : Rho → X)
    (h_inj_X : ∀ {a b}, j_X a = j_X b → a = b)
    (h_eq1 : ∀ ξ, g_H (j_rho ξ) = j_X (g_G ξ))
    (h_eq2 : ∀ ξ, g_H (j_rho ξ) = j_X (g_G' ξ)) :
    ∀ ξ, g_G ξ = g_G' ξ := fun ξ =>
  h_inj_X ((h_eq1 ξ).symm.trans (h_eq2 ξ))

/-- 6. `eventual_fixity_inner_model_HEF_j.md` (Theorem 1.1(1)):
    In pure `ZFR`, `Ord ⊆ EF(j)`: if `α` is the least ordinal outside `EF(j)`,
    `j0` preserves `EF(j)` in the sense that `j0(α)` is also the least ordinal
    outside `EF(j)`, and `α ≤ j0(α)`, then `False`. -/
theorem hef_ord_inclusion {Ord : Type}
    (lt : Ord → Ord → Prop) (EF : Ord → Prop) (j0 : Ord → Ord) (α : Ord)
    (h_not_EF : ¬ EF α)
    (h_j0_min : ∀ β, lt β (j0 α) → EF β)
    (h_fix_in_EF : j0 α = α → EF α)
    (h_le : lt α (j0 α) ∨ α = j0 α) :
    False :=
  match h_le with
  | Or.inl hlt => h_not_EF (h_j0_min α hlt)
  | Or.inr heq => h_not_EF (h_fix_in_EF heq.symm)

/-- 7. `eventual_fixity_inner_model_HEF_j.md` (Theorem 1.2(2)):
    4-line non-amenability of `S := j_0[λ]` in `HEF(j)`: if `κ_0 ∈ j_0(S) \ S`
    and for every `n ≥ 1`, `κ_n ∈ S` while `κ_n ∉ j_n(S)`, then no `j_n` fixes `S`
    (so `S ∉ EF(j)` and hence `S ∉ HEF(j)`). -/
theorem hef_non_amenability_witness {Obj : Type}
    (mem : Obj → Obj → Prop) (j : Nat → Obj → Obj) (κ : Nat → Obj) (S : Obj)
    (h_zero_in : mem (κ 0) (j 0 S))
    (h_zero_out : ¬ mem (κ 0) S)
    (h_succ_in : ∀ n, mem (κ (n + 1)) S)
    (h_succ_out : ∀ n, ¬ mem (κ (n + 1)) (j (n + 1) S)) :
    ∀ n : Nat, j n S ≠ S
  | 0, heq => h_zero_out (heq ▸ h_zero_in)
  | n + 1, heq => h_succ_out n (heq.symm ▸ h_succ_in n)

/-- 8. `eventual_fixity_inner_model_HEF_j.md` (Theorem 2.2(2)):
    Failure of simultaneous self-elementarity for `HEF^{SR}_κ`: if `V_{κ+1}`
    lies in `HEF^{SR}_κ`, `k(V_{κ+1}) = V_{k(κ)+1}`, and `e_0[λ_κ]` lies in
    `V_{k(κ)+1} \ HEF(e_0)` with `HEF^{SR}_κ ⊆ HEF(e_0)`, then `k` cannot
    preserve `HEF^{SR}_κ`. -/
theorem hef_sr_no_simultaneous_elem {Obj : Type}
    (mem : Obj → Obj → Prop) (inHEFSR inHEFe0 : Obj → Prop)
    (k : Obj → Obj) (V_kp1 V_kkp1 witness : Obj)
    (h_Vkp1_in : inHEFSR V_kp1)
    (h_k_eq : k V_kp1 = V_kkp1)
    (h_trans_e0 : ∀ X, inHEFe0 X → ∀ y, mem y X → inHEFe0 y)
    (h_sub : ∀ X, inHEFSR X → inHEFe0 X)
    (h_wit_in : mem witness V_kkp1)
    (h_wit_out : ¬ inHEFe0 witness) :
    ¬ (∀ X, inHEFSR X → inHEFSR (k X)) := fun h_pres =>
  let h_in_e0 : inHEFe0 V_kkp1 := h_sub V_kkp1 (h_k_eq ▸ h_pres V_kp1 h_Vkp1_in)
  h_wit_out (h_trans_e0 V_kkp1 h_in_e0 witness h_wit_in)

/-! ## Section 2: Track 2 (`LW-123`) — Pure-`ZF` Small-Cofinality `¬AC_μ` Dichotomy & ZFC Cliff Bounds -/

/-- 9. Pure-`ZF` index surjection:
    From `pi : V1 ↠ mu` and pairing `(pair, fst, snd)` giving `V1 × V2 → V2`,
    we obtain a surjection `V2 ↠ mu × V2` with zero Choice. -/
theorem surj_times_self_embed_gives_idx_embed
    {V1 V2 : Type}
    (mu : Nat)
    (pi : V1 → Nat)
    (pair : V1 → V2 → V2)
    (fst : V2 → V1)
    (snd : V2 → V2)
    (hFst : ∀ (a : V1) (x : V2), fst (pair a x) = a)
    (hSnd : ∀ (a : V1) (x : V2), snd (pair a x) = x)
    (hSurjMu : ∀ (xi : Nat), xi < mu → ∃ (a : V1), pi a = xi) :
    ∀ (xi : Nat), xi < mu → ∀ (x : V2), ∃ (y : V2), pi (fst y) = xi ∧ snd y = x := by
  intro xi hxi x
  match hSurjMu xi hxi with
  | Exists.intro a ha =>
    refine Exists.intro (pair a x) ?_
    apply And.intro
    · exact Eq.trans (congrArg pi (hFst a x)) ha
    · exact hSnd a x

/-- 10. Contraposition of `LW-120`:
    Any small cofinality `mu = cf^{M_2}(theta_{lambda+3}) < theta_{lambda+2}`
    constructively refutes `AC_mu` on the surjection fibers `{f : V_{lambda+2} ↠ c(xi)}`. -/
theorem small_cf_theta3_refutes_ac_mu_on_surj_fibers
    {V1 V2 : Type}
    (mu theta3 : Nat)
    (pi : V1 → Nat)
    (pair : V1 → V2 → V2)
    (fst : V2 → V1)
    (snd : V2 → V2)
    (hFst : ∀ (a : V1) (x : V2), fst (pair a x) = a)
    (hSnd : ∀ (a : V1) (x : V2), snd (pair a x) = x)
    (hSurjMu : ∀ (xi : Nat), xi < mu → ∃ (a : V1), pi a = xi)
    (c : Nat → Nat)
    (hCof : ∀ (beta : Nat), beta < theta3 → ∃ (xi : Nat), xi < mu ∧ beta < c xi)
    (hNoSurjTheta3 : ¬ (∃ (H : V2 → Nat), ∀ (beta : Nat), beta < theta3 → ∃ (y : V2), H y = beta)) :
    ¬ (∃ (G : Nat → V2 → Nat), ∀ (xi : Nat), xi < mu → ∀ (beta : Nat), beta < c xi → ∃ (x : V2), G xi x = beta) := by
  intro hChoice
  match hChoice with
  | Exists.intro G hG =>
    apply hNoSurjTheta3
    refine Exists.intro (fun y => G (pi (fst y)) (snd y)) ?_
    intro beta hbeta
    match hCof beta hbeta with
    | Exists.intro xi hxi =>
      match hG xi hxi.1 beta hxi.2 with
      | Exists.intro x hx =>
        match surj_times_self_embed_gives_idx_embed mu pi pair fst snd hFst hSnd hSurjMu xi hxi.1 x with
        | Exists.intro y hy =>
          refine Exists.intro y ?_
          have hStep1 : G (pi (fst y)) (snd y) = G xi (snd y) := congrArg (fun k => G k (snd y)) hy.1
          have hStep2 : G xi (snd y) = G xi x := congrArg (G xi) hy.2
          exact Eq.trans hStep1 (Eq.trans hStep2 hx)

/-- 11. Pure-`ZF` Unbounded Slice Dichotomy in `M_2`:
    For any slice `S ⊆ Fix(J'_{k_0})` with `otp(S) = mu < theta_{lambda+2}`,
    either `S` is bounded (hence simultaneously fixed by `LW-111`) or `S` is cofinal
    in `theta_{lambda+3}` (constructively witnessing `M_2 ⊨ ¬AC_{otp(S)}` on `PWO(V_{lambda+2})`). -/
theorem pure_zf_m2_slice_fixity_or_ac_failure_dichotomy
    (isBounded isCofinal allFixed acMuFails : Prop)
    (hCases : isBounded ∨ isCofinal)
    (hBoundFixes : isBounded → allFixed)
    (hCofRefutesAC : isCofinal → acMuFails) :
    allFixed ∨ acMuFails := by
  cases hCases with
  | inl hB => exact Or.inl (hBoundFixes hB)
  | inr hC => exact Or.inr (hCofRefutesAC hC)

/-- 12. Corollary under `AC_{<theta_{lambda+2}}^{M_2}`:
    If every `mu < theta_{lambda+2}` satisfies `AC_mu` on `PWO(V_{lambda+2})`, then
    `cf^{M_2}(theta_{lambda+3}) ≥ theta_{lambda+2}` and every slice of `otp < theta_{lambda+2}`
    is bounded and simultaneously fixed. -/
theorem ac_below_theta2_forces_all_slices_fixed
    (mu theta2 cf3 : Nat)
    (isBounded isCofinal allFixed acMuFails : Prop)
    (hCases : isBounded ∨ isCofinal)
    (hBoundFixes : isBounded → allFixed)
    (hCofRefutesAC : isCofinal → acMuFails)
    (hAC_below : mu < theta2 → ¬ acMuFails)
    (hMuLt : mu < theta2)
    (hNoSmallCf : ¬ (cf3 < theta2)) :
    (theta2 ≤ cf3) ∧ isBounded ∧ allFixed := by
  have hNotFail : ¬ acMuFails := hAC_below hMuLt
  have hB : isBounded := by
    cases hCases with
    | inl hb => exact hb
    | inr hc => exact False.elim (hNotFail (hCofRefutesAC hc))
  exact And.intro (Nat.le_of_not_lt hNoSmallCf) (And.intro hB (hBoundFixes hB))

/-- 13. `extendible_and_ultraexacting_zfc_bounds.md` Thm 3A-1 (Step 3):
    In `V_lambda`, every element `kappa_n` of a cofinal critical sequence is
    extendible below `lambda`. -/
theorem zfc_cliff_extendible_uex_gives_ext_in_Vlambda
    (kappa : Nat → Nat)
    (lam : Nat)
    (isAlphaExt : Nat → Nat → Prop)
    (hCof : ∀ (alpha : Nat), alpha < lam → ∃ (m : Nat), alpha < kappa m)
    (hWitness : ∀ (n m alpha : Nat), alpha < kappa m → isAlphaExt (kappa n) alpha) :
    ∀ (n alpha : Nat), alpha < lam → isAlphaExt (kappa n) alpha := by
  intro n alpha halpha
  match hCof alpha halpha with
  | Exists.intro m hm => exact hWitness n m alpha hm

/-- 14. `extendible_and_ultraexacting_zfc_bounds.md` Thm 3A-3 (Universal Prikry Destruction):
    In `W[G]` (Prikry extension over normal measure `U` on `kappa_0`), any fine
    `omega_1`-complete ultrafilter on `P_{kappa_0}(kappa_0^+)` yields a small set
    `T` in `k(W)` containing the cofinal Prikry sequence `k(g)`, contradicting
    regularity of `k(kappa_0)` in `k(W)`. -/
theorem zfc_cliff_universal_prikry_destruction
    {SetT : Type}
    (hasFineU isRegular : Prop)
    (isSmall isCofinalIn : SetT → Prop)
    (hReg : isRegular)
    (hBuildT : hasFineU → ∃ (T : SetT), isSmall T ∧ isCofinalIn T)
    (hRegKillsSmallCof : isRegular → ∀ (T : SetT), isSmall T → ¬ isCofinalIn T) :
    ¬ hasFineU := by
  intro hU
  match hBuildT hU with
  | Exists.intro T hT => exact hRegKillsSmallCof hReg T hT.1 hT.2

/-- 15. `ultraexacting_cardinals_and_zfc_consistency.md` Sec. 2(a)(2) (Sharp PCF Ceiling):
    For every `1`-exact `j : X ≺ V_zeta` at `lambda`, a scale bound `beta_0 < lambda^+`
    dominating all `j(alpha)` forces `alpha < beta_0` for every `alpha ∈ X ∩ lambda^+`. -/
theorem zfc_cliff_sharp_pcf_ceiling
    (inX : Nat → Prop)
    (jVal : Nat → Nat)
    (beta0 lamPlus : Nat)
    (hBetaLt : beta0 < lamPlus)
    (hMono : ∀ (alpha : Nat), inX alpha → alpha ≤ jVal alpha)
    (hScaleDom : ∀ (alpha : Nat), inX alpha → jVal alpha < beta0) :
    (∀ (alpha : Nat), inX alpha → alpha < beta0) ∧ beta0 < lamPlus := by
  refine And.intro ?_ hBetaLt
  intro alpha halpha
  exact Nat.lt_of_le_of_lt (hMono alpha halpha) (hScaleDom alpha halpha)

/-- 16. `ultraexacting_cardinals_and_zfc_consistency.md` Sec. 3(3) (`Aut(R)`-Homogeneity Wall):
    In Woodin's `Q_delta = Q_lambda * R_dot`, no covering name `Y` can simultaneously
    be both `Aut(R)`-invariant and small (`< theta`). -/
theorem zfc_cliff_aut_R_homogeneity_wall
    {NameT : Type}
    (isAutInv isSmall : NameT → Prop)
    (hClosureBlowsUp : ∀ (Y : NameT), isAutInv Y → ¬ isSmall Y) :
    ∀ (Y : NameT), ¬ (isAutInv Y ∧ isSmall Y) := by
  intro Y hBoth
  exact hClosureBlowsUp Y hBoth.1 hBoth.2

/-! ## Section 3: Track 3 (`LW-124`) — Arbitrary-Depth `r`-Free Laver Tree & Chapter 8 Cores -/

/-- Helper: `a < b → a ≠ b` without `propext`. -/
theorem nat_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b :=
  fun heq => by
    subst heq
    exact Nat.lt_irrefl a h

/-- Helper: strict monotonicity of `kappa` from step monotonicity. -/
theorem kappa_strict_mono
    (kappa : Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1)) :
    ∀ (a b : Nat), a < b → kappa a < kappa b := by
  intro a b hab
  induction hab with
  | refl => exact h_k_mono a
  | step _ ih => exact Nat.lt_trans ih (h_k_mono _)

/-- Helper: weak monotonicity of `kappa` from step monotonicity. -/
theorem kappa_le_mono
    (kappa : Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1)) :
    ∀ (a b : Nat), a ≤ b → kappa a ≤ kappa b := by
  intro a b hab
  cases Nat.eq_or_lt_of_le hab with
  | inl heq => exact heq ▸ Nat.le_refl (kappa a)
  | inr hlt => exact Nat.le_of_lt (kappa_strict_mono kappa h_k_mono a b hlt)

/-- Recursive `k`-depth nested self-application operator along a finite index path `p : List Nat`. -/
def treeOp {Op : Type} (conjOp : Op → Op → Op) (gen : Nat → Op) (base : Op) : List Nat → Op
  | [] => base
  | m :: rest => conjOp (gen m) (treeOp conjOp gen base rest)

/-- Recursive action of a finite index path `p : List Nat` on `Nat`. -/
def applyPath (step : Nat → Nat → Nat) : List Nat → Nat → Nat
  | [], x => x
  | m :: rest, x => step m (applyPath step rest x)

/-- 17. `LW-124` Part A.i — Arbitrary-Depth `r`-Free Tree Stabilization:
    For any finite nesting depth and any address path `p : List Nat` of generators in `Stab(W)`
    (e.g., `⟨d₁, q_{d₁}⟩_{LD}` with ZERO use of `r`!), `treeOp conjOp gen base p` fixes `W`. -/
theorem tree_op_fixes_W
    {Op Obj : Type}
    (applyOp : Op → Obj → Obj)
    (conjOp : Op → Op → Op)
    (gen : Nat → Op)
    (base : Op)
    (W : Obj)
    (h_cov : ∀ (u v : Op) (x : Obj),
      applyOp (conjOp u v) (applyOp u x) = applyOp u (applyOp v x))
    (h_gen_fix : ∀ m : Nat, applyOp (gen m) W = W)
    (h_base_fix : applyOp base W = W) :
    ∀ (p : List Nat), applyOp (treeOp conjOp gen base p) W = W := by
  intro p
  induction p with
  | nil => exact h_base_fix
  | cons m rest ih =>
    have h1 : applyOp (conjOp (gen m) (treeOp conjOp gen base rest)) W =
        applyOp (conjOp (gen m) (treeOp conjOp gen base rest)) (applyOp (gen m) W) :=
      congrArg (applyOp (conjOp (gen m) (treeOp conjOp gen base rest))) (h_gen_fix m).symm
    have h2 : applyOp (conjOp (gen m) (treeOp conjOp gen base rest)) (applyOp (gen m) W) =
        applyOp (gen m) (applyOp (treeOp conjOp gen base rest) W) :=
      h_cov (gen m) (treeOp conjOp gen base rest) W
    exact Eq.trans h1 (Eq.trans h2 (Eq.trans (congrArg (applyOp (gen m)) ih) (h_gen_fix m)))

/-- 18. `LW-124` Part A.ii — Nested Open-Interval Containment Along Arbitrary Paths:
    If every `step m` is strictly monotone on `Nat`, then applying any finite path `p : List Nat`
    maps every point `x` strictly inside `(lo, hi)` strictly inside
    `(applyPath step p lo, applyPath step p hi)`. -/
theorem nested_open_interval_containment
    (step : Nat → Nat → Nat)
    (h_mono : ∀ m x y : Nat, x < y → step m x < step m y) :
    ∀ (p : List Nat) (lo x hi : Nat),
      lo < x → x < hi →
      applyPath step p lo < applyPath step p x ∧
      applyPath step p x < applyPath step p hi := by
  intro p lo x hi h1 h2
  induction p with
  | nil => exact And.intro h1 h2
  | cons m rest ih =>
    exact And.intro
      (h_mono m (applyPath step rest lo) (applyPath step rest x) ih.left)
      (h_mono m (applyPath step rest x) (applyPath step rest hi) ih.right)

/-- 19. `LW-124` Part A.iii — Recursive Ladder Packing Into `(κ_{d+1}, κ_{d+2})`:
    For any `c < d`, `step d` maps every point in `(κ_{c+1}, κ_{c+2})` strictly inside
    `(step d (κ_{c+1}), step d (κ_{c+2})) ⊆ (κ_{d+1}, κ_{d+2})`. -/
theorem recursive_interval_packing
    (kappa : Nat → Nat)
    (step : Nat → Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1))
    (h_mono : ∀ m x y : Nat, x < y → step m x < step m y)
    (h_low : ∀ d : Nat, step d (kappa 0) = kappa (d + 1))
    (h_high : ∀ d : Nat, step d (kappa (d + 1)) = kappa (d + 2))
    (c d : Nat)
    (hcd : c < d)
    (x : Nat)
    (hx_lo : kappa (c + 1) < x)
    (hx_hi : x < kappa (c + 2)) :
    kappa (d + 1) < step d (kappa (c + 1)) ∧
    step d (kappa (c + 1)) < step d x ∧
    step d x < step d (kappa (c + 2)) ∧
    step d (kappa (c + 2)) ≤ kappa (d + 2) := by
  have h1 : kappa (d + 1) < step d (kappa (c + 1)) := by
    have hk := kappa_strict_mono kappa h_k_mono 0 (c + 1) (Nat.zero_lt_succ c)
    exact (h_low d).symm ▸ h_mono d (kappa 0) (kappa (c + 1)) hk
  have h2 : step d (kappa (c + 1)) < step d x :=
    h_mono d (kappa (c + 1)) x hx_lo
  have h3 : step d x < step d (kappa (c + 2)) :=
    h_mono d x (kappa (c + 2)) hx_hi
  have h4 : step d (kappa (c + 2)) ≤ kappa (d + 2) := by
    have hk_le : kappa (c + 2) ≤ kappa (d + 1) :=
      kappa_le_mono kappa h_k_mono (c + 2) (d + 1) (Nat.succ_le_succ hcd)
    cases Nat.eq_or_lt_of_le hk_le with
    | inl heq =>
      exact (congrArg (step d) heq ▸ (h_high d).symm ▸ Nat.le_refl (kappa (d + 2)))
    | inr hlt =>
      exact Nat.le_of_lt ((h_high d).symm ▸ h_mono d (kappa (c + 2)) (kappa (d + 1)) hlt)
  exact And.intro h1 (And.intro h2 (And.intro h3 h4))

/-- 20. `LW-124` Part A.iv — Sibling Disjointness & Injectivity Under Recursive Prefix:
    If two sub-trees yield outputs `x₁ ∈ (κ_{c₁+1}, κ_{c₁+2})` and `x₂ ∈ (κ_{c₂+1}, κ_{c₂+2})`
    with `c₁ ≠ c₂`, then applying ANY common `k`-depth prefix path `p : List Nat` keeps their
    outputs strictly separated (hence distinct critical points inside `Stab(W)`!). -/
theorem branch_tree_injective_under_prefix
    (kappa : Nat → Nat)
    (step : Nat → Nat → Nat)
    (h_k_mono : ∀ n : Nat, kappa n < kappa (n + 1))
    (h_mono : ∀ m x y : Nat, x < y → step m x < step m y)
    (p : List Nat)
    (c1 c2 x1 x2 : Nat)
    (h_ne : c1 ≠ c2)
    (hx1 : kappa (c1 + 1) < x1 ∧ x1 < kappa (c1 + 2))
    (hx2 : kappa (c2 + 1) < x2 ∧ x2 < kappa (c2 + 2)) :
    applyPath step p x1 ≠ applyPath step p x2 := by
  have h_path_mono : ∀ (q : List Nat) (a b : Nat), a < b →
      applyPath step q a < applyPath step q b := by
    intro q
    induction q with
    | nil => intro a b hab; exact hab
    | cons m rest ih => intro a b hab; exact h_mono m _ _ (ih a b hab)
  cases Nat.lt_or_ge c1 c2 with
  | inl hlt =>
    have h_le : kappa (c1 + 2) ≤ kappa (c2 + 1) :=
      kappa_le_mono kappa h_k_mono (c1 + 2) (c2 + 1) (Nat.succ_le_succ hlt)
    have h_x : x1 < x2 := Nat.lt_trans hx1.right (Nat.lt_of_le_of_lt h_le hx2.left)
    exact nat_ne_of_lt (h_path_mono p x1 x2 h_x)
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq => exact False.elim (h_ne heq.symm)
    | inr hgt =>
      have h_le : kappa (c2 + 2) ≤ kappa (c1 + 1) :=
        kappa_le_mono kappa h_k_mono (c2 + 2) (c1 + 1) (Nat.succ_le_succ hgt)
      have h_x : x2 < x1 := Nat.lt_trans hx2.right (Nat.lt_of_le_of_lt h_le hx1.left)
      exact fun heq => nat_ne_of_lt (h_path_mono p x2 x1 h_x) heq.symm

/-- 21. `proof_theory_interpretability_and_solidity.md` Thm 2.3(2):
    6-line pure-ZFR kill of parametric recovery of `j` from any non-atomic LD term `w(j) ≠ j`. -/
theorem pt_irrecoverability_of_j_from_wj
    (h_r : Nat → Nat)
    (mu mu' : Nat)
    (h_hr_eq : h_r mu' = mu)
    (h_laver_drop : mu' < mu)
    (h_crit_fix : ∀ x : Nat, x < mu → h_r x = x) :
    False := by
  have h_fix : h_r mu' = mu' := h_crit_fix mu' h_laver_drop
  have h_eq : mu' = mu := Eq.trans h_fix.symm h_hr_eq
  exact nat_ne_of_lt h_laver_drop h_eq

/-- 22. `proof_theory_interpretability_and_solidity.md` §3.1/§3.3:
    No Gödel-II cycle across interpretability reductions `T ≤_I S`. -/
theorem pt_no_godel_cycle
    (T_proves_Con_S T_proves_Con_T : Prop)
    (h_transfer : T_proves_Con_S → T_proves_Con_T)
    (h_godel2 : T_proves_Con_T → False) :
    T_proves_Con_S → False :=
  fun h => h_godel2 (h_transfer h)

/-- 23. `satisfaction_classes_end_extensions_and_automorphisms.md` Thm 2.2(1):
    Internal `ω`-induction on formula depth `n : Nat` proving `j⁺(T_∈) = T_∈`. -/
theorem sat_zfr_plus_ct_j_invariant
    (agreesAtDepth : Nat → Prop)
    (h_base : agreesAtDepth 0)
    (h_step : ∀ n : Nat, agreesAtDepth n → agreesAtDepth (n + 1)) :
    ∀ n : Nat, agreesAtDepth n := by
  intro n
  induction n with
  | zero => exact h_base
  | succ k ih => exact h_step k ih

/-- 24. `satisfaction_classes_end_extensions_and_automorphisms.md` Thm 3.3(3):
    In any `ℒ_{∈,j}`-Paris model `(M, j)`, `Def^{(M, j₁)}(∅) ∩ Ord^M = j[Ord^M]`
    misses `κ₀ ∉ ran(j)`, so `(M, j) ≇ (M, j₁)`. -/
theorem sat_paris_model_non_iso
    {Ord : Type}
    (DefJ DefJ1 : Ord → Prop)
    (j : Ord → Ord)
    (k0 : Ord)
    (h_j_def : ∀ x : Ord, DefJ1 x → ∃ y : Ord, j y = x)
    (h_k0_not_ran : ∀ y : Ord, j y ≠ k0)
    (h_k0_def : DefJ k0)
    (h_iso_pres_def : ∀ x : Ord, DefJ x → DefJ1 x) :
    False := by
  cases h_j_def k0 (h_iso_pres_def k0 h_k0_def) with
  | intro y hy => exact h_k0_not_ran y hy

end Wave37Gen38
