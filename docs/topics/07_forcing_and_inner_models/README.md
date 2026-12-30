# Chapter 7 — Forcing Obstructions, Inner Models, & Definability

Surveys forcing and inner-model approaches to both consistency and inconsistency: canonical models (`N`, `N_ν`), stationary tower absoluteness, `AD^+`/`LSA`/Nairian models, ultraexacting cardinals and the `HOD` conjecture, `HOD_{V_α}` filtrations, mice and core models, reverse forcing and derived models, virtual and generic Reinhardt/Berkeley embeddings (including the positive lifting of `ZFR (+ λ-DC)` via $\mathrm{Add}(\omega,\kappa_0) \hookrightarrow \mathrm{Add}(\omega,\kappa_1)$), rank-$(\lambda+2)$ forcing classification, and `E`-recursion/higher sharps.

## Related Lean 4.33.1 Modules

- [`ConsistencyWindowCores.lean`](../../../lean/standalone_cores/ConsistencyWindowCores.lean)
- [`DeltaApproxCores.lean`](../../../lean/standalone_cores/DeltaApproxCores.lean)
- [`DeterminacyHODCores.lean`](../../../lean/standalone_cores/DeterminacyHODCores.lean)
- [`AlmostExtendibleCores.lean`](../../../lean/standalone_cores/AlmostExtendibleCores.lean)
- [`ReverseForcingBaireCores.lean`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean)
- [`ForcingLiftingCores.lean`](../../../lean/standalone_cores/ForcingLiftingCores.lean)

## Research Notes (23)

- [`ad_plus_lsa_and_nairian_consistency_analysis.md`](ad_plus_lsa_and_nairian_consistency_analysis.md) — Team 8-B Report: Pure `ZFR` Consistency Assault — Make-or-Break Attack on the `AD^+` / `LSA` / Nairian Routes to `ZF + Rank-Berkeley (rBC)`
- [`alpha_recursion_otm_and_higher_sharps.md`](alpha_recursion_otm_and_higher_sharps.md) — Wave 30 Probe 2: Choiceless `α`-Recursion, `OTM`/`SRM`, Higher Constructibility/`HOD`-Degrees, Cones, & Sharps Above `λ`
- [`canonical_model_and_tower_sealing.md`](canonical_model_and_tower_sealing.md) — Wave 4A Innovator Technical Report: Relativizing Goldberg–Poveda's `CanonicalModel` + Tower Sealing to `V_{\lambda+1}`, and Pure-ZF Attacks on `\Sigma_1`-`V_{\lambda+3}` / `ZFR` via `\mathrm{HOD}(V_{\lambda+2})` and `L(\mathrm{Ord}^\omega)`
- [`collapsing_forcing_and_zfc_shadows.md`](collapsing_forcing_and_zfc_shadows.md) — 1. Setup Verification & Rank-Precision
- [`cramer_inverse_limits_and_psp.md`](cramer_inverse_limits_and_psp.md) — 0. Base-Theory Lemma (Pure `ZF`)
- [`determinacy_beyond_continuum_and_taranovsky.md`](determinacy_beyond_continuum_and_taranovsky.md) — 1. Primary-Source Audit (`/tmp/reinhardt_lab/wave20/`)
- [`e_recursion_kp_and_zf_minus.md`](e_recursion_kp_and_zf_minus.md) — Wave 21 Probe 3: Choiceless `E`-Recursion, `IND`/`KP`, & `ZF^-`/`H(γ)` in `ZFR`
- [`extendible_and_ultraexacting_zfc_bounds.md`](extendible_and_ultraexacting_zfc_bounds.md) — Route 3 Attacker Report: Unconditional ZFC Attacks on `Extendible < Ultraexacting` and `Extendible < Weakly γ-Cover Exacting`, and Their Exact Metamathematical Connection to `ZFR`
- [`generic_ultrapowers_foreman_duality_and_omega_logic.md`](generic_ultrapowers_foreman_duality_and_omega_logic.md) — Wave 27 Probe 2: Choiceless Generic Ultrapowers, Foreman Duality, `Ω`-Logic/`UB`, Resurrection Axioms, & Arbitrary-Size Forcing Axioms Above `λ`
- [`hod_j_and_zfc_inner_model_shadow.md`](hod_j_and_zfc_inner_model_shadow.md) — 1. Exact Pure-`ZFR` Setup & Structural Facts
- [`hod_potentialism_and_canonical_inner_models.md`](hod_potentialism_and_canonical_inner_models.md) — 1. Primary-Source Inventory (`/tmp/reinhardt_lab/wave21/`)
- [`hod_valpha_and_svc_filtrations.md`](hod_valpha_and_svc_filtrations.md) — 0. Baseline Pure-`ZF` / `ZFR` Verification of `M_α := HOD_{V_α}^V`
- [`mice_and_core_models_under_zfr.md`](mice_and_core_models_under_zfr.md) — 1. Audit of `2402.04065` for Non-Well-Orderable `X = V_{λ+1}, V_{λ+2}, V_{λ+3}`
- [`mitchell_order_and_blurry_od_inner_models.md`](mitchell_order_and_blurry_od_inner_models.md) — 1. Exact Choiceless Łoś & `Ult(V, U)` Audit Above `λ`
- [`non_homogeneous_coding_and_consistency_windows.md`](non_homogeneous_coding_and_consistency_windows.md) — Wave 6B Technical Report: `ABL24` Conjecture 6.9, Non-Homogeneous Coding Over `ZFC + extendible < ultraexacting`, and the $\Sigma_0\text{-}V_{\lambda+3} \to \Sigma_1\text{-}V_{\lambda+3}$ Internalization Wall
- [`post_i0_lsa_and_almost_extendible_dichotomy.md`](post_i0_lsa_and_almost_extendible_dichotomy.md) — Team 9-C Technical Report: Pure `ZFR` Consistency-Frontier Assault — Post-$I_0$ `LSA` Fodor Press-Down (Front 3B) & Wall-Evading Outer / Class-Symmetric Models (Front 3A)
- [`rank_lambda_plus_2_forcing_classification.md`](rank_lambda_plus_2_forcing_classification.md) — Wave 33 Core Probe 2: Rank-`(λ+2)` Forcing Classification Over `ZFR + λ-DC` & `V_{λ+3} ≺ V_{λ+3}` (`CU(S)`, `Add`/`Col` at `λ`, Choiceless Namba, & Higher `ℙ_{max}(λ)`)
- [`reverse_forcing_derived_model_and_baire_obstructions.md`](reverse_forcing_derived_model_and_baire_obstructions.md) — Team 10-B Report: Reverse Forcing Out of `ZFR` (Schlutzenberg Problem 19 & Derived Model $D(V, \lambda)$) + Apter–Sargsyan Partition & Long-Game Determinacy Obstructions
- [`revised_hod_conjecture_and_inner_models.md`](revised_hod_conjecture_and_inner_models.md) — Route 2 Attack Report: Woodin's Revised HOD Conjecture, $\mathrm{HOD}^{\mathcal{N}} / \mathrm{HOD}^N / \mathrm{HOD}^W$ of Goldberg's Canonical Model, and Links to `ZFR`
- [`set_theoretic_geology_and_non_wo_forcing.md`](set_theoretic_geology_and_non_wo_forcing.md) — Wave 18 Probe 3: Choiceless Geology, Non-Well-Orderable Forcing, Q(15)–Q(16), & Cutolo–Hamkins Potentialism
- [`stationary_tower_and_canonical_model_N.md`](stationary_tower_and_canonical_model_N.md) — Wave 17 Surgical Probe 1: Choiceless Stationary Towers, Poveda Forcing, and Goldberg's Canonical Model `N`
- [`ultraexacting_cardinals_and_zfc_consistency.md`](ultraexacting_cardinals_and_zfc_consistency.md) — Wave 19 Probe 1: Full-`ZFC` Backdoor Assault on Ultraexacting Cardinals
- [`virtual_and_generic_reinhardt_berkeley_embeddings.md`](virtual_and_generic_reinhardt_berkeley_embeddings.md) — Wave 36 Core Probe 1: Generic & Virtual Choiceless Large Cardinals Above `λ`

## Adversarial Verification & Audit Dossiers (5)

- [`audits/ad_plus_lsa_nairian_audit.md`](audits/ad_plus_lsa_nairian_audit.md) — Wave 8 Ruthless Adversarial Audit Report — Team 8-B
- [`audits/almost_extendible_lsa_audit.md`](audits/almost_extendible_lsa_audit.md) — Wave 9 Ruthless Adversarial Audit Report — Team 9-C
- [`audits/forcing_and_consistency_windows_audit.md`](audits/forcing_and_consistency_windows_audit.md) — Final Ruthless Adversarial Audit Report: Waves 4A, 4B, 5A, 5B, 5C, and 6B
- [`audits/hod_and_ultraexacting_audit.md`](audits/hod_and_ultraexacting_audit.md) — Round 3 Adversarial Auditor B — Forensic Audit Report (Route 2 & Route 3)
- [`audits/reverse_forcing_audit.md`](audits/reverse_forcing_audit.md) — Wave 10 Ruthless Adversarial Audit Report — Team 10-B
