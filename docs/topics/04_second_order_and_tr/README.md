# Chapter 4 — Second-Order Theories (`ZF_2`/`KM`), Super & Totally Reinhardt Cardinals

Analyzes second-order choiceless axioms—Super Reinhardt (`SR`), Totally Reinhardt (`TR`), `Club-TR`, and 1-extendible Totally Reinhardt (`1-ext(κ) + TR(κ)`). Proves sharp pure-`ZF` refutations of `1-ext(κ) + TR(κ) + (V = HOD_{V_{κ+1}})` (including `V = L(V_{κ+1})`), `1-ext(κ) + TR_2(κ)`, `1-ext(κ) + TR(κ+1)`, and `1-ext(κ) + TR(κ) + AC_{λ^+}`, maps the strict height sandwich $\Theta(V_\kappa) < K_H \le \sup_n \beta_n < \Theta(V_{\kappa+1})$ under `DC_ω`, proves global Case-(R) forced enumeration collapse, and documents exact obstructions preserving `KM + TR` and `1-ext(κ) + TR(κ)`.

## Related Lean 4.33.1 Modules

- [`CountableOrdBCP.lean`](../../../lean/proto_berkeley_cliff/CountableOrdBCP.lean)
- [`OneExtendibleCliff.lean`](../../../lean/extendible_cliff/OneExtendibleCliff.lean)
- [`ChoicelessAlgebraicCores.lean`](../../../lean/standalone_cores/ChoicelessAlgebraicCores.lean)

## Research Notes (11)

- [`class_forcing_and_km_class_dc_over_zfr_sr.md`](class_forcing_and_km_class_dc_over_zfr_sr.md) — Wave 30 Probe 1: Proper-Class Forcing, `CFT`/`ETR`, & Second-Order Class Axioms Over `ZFR`, `KM + R`, `ZF_2 + SR`, and `ZF_2 + TR`
- [`fsr_and_supremum_jchain_analysis.md`](fsr_and_supremum_jchain_analysis.md) — Wave 37 Gen-3 Inventor C (Track C / Crack 3): $\mathfrak{F}^{\mathrm{SR}^+}$ Anti-Singleton Core, Regime II Seed-Hull Separation, Exact $n_j$-Clock & Shell Escalation, Critical-Sequence Ketonen Replicas, and `+3`-Reflection `HEF(j)`-Escape in Pure `ZF_2 + TR`
- [`global_chain_enum_collapse_and_case_R.md`](global_chain_enum_collapse_and_case_R.md) — Wave 37 Gen-5 Inventor C (Track C / Crack 3): Exact Enumeration Collapse & Global Case-(R) Extinction, Amenable `HEF(j)`-Shadows, Exact $\lambda$-Bounded Exhaustion $M_A^{<\delta}(\theta) = \Sigma_A^{<\delta}(\theta)$, and Two-Cardinal $\mathcal{F}$-Phase Transition in Pure `ZF_2 + TR`
- [`global_post_M2_tr_chain_analysis.md`](global_post_M2_tr_chain_analysis.md) — Wave 37 Gen-1 Inventor C (Crack 3): The Transfinite Class-Ketonen Ceiling & $V$-Complete Filter Engine in Pure `ZF_2 + TR`
- [`km_tr_cliff_and_countable_ord_bcp.md`](km_tr_cliff_and_countable_ord_bcp.md) — Route T1: Pushing `No-Berkeley` Downward Against `KM + TR` & Mapping the Sharp Inconsistency Cliff
- [`km_tr_set_exhaustion_and_stage0_fixity.md`](km_tr_set_exhaustion_and_stage0_fixity.md) — Route T2: Binary Kill-Shot of the Gen-5 Track C `M^{set} = M` / `ℱ`-Orbit / Stage-0 Fixity / Shadow Engine
- [`one_extendible_totally_reinhardt_boundaries.md`](one_extendible_totally_reinhardt_boundaries.md) — Crack 1 Deep Attack: `1-Extendible Totally Reinhardt` (`1-ext(κ) + TR(κ)`) and Its Immediate Strengthenings
- [`second_order_tr_class_structure.md`](second_order_tr_class_structure.md) — Front 1: `ZF_2 + TR` / `ZF_2 + SR` Class-Fixing Diagonalization & $E(k)$ Hierarchy
- [`single_theta_fiber_tr_analysis.md`](single_theta_fiber_tr_analysis.md) — Wave 37 Gen-2 Inventor C (Track C / Crack 3): Single-$\theta$ Fixed-Rank Fiber & Derived-Measure Engine $\times$ Class-Augmented `LW-13` $V_L$-Compression in Pure `ZF_2 + TR`
- [`super_reinhardt_dc_phase_transition.md`](super_reinhardt_dc_phase_transition.md) — Wave 31 Probe 3: `ZF_2 + SR/TR (+ DC_ω / κ-DC)` via `No-Berkeley` Ketonen Port, `DC_γ`-Forcing Overshoot, & `SR` Embedding Towers
- [`two_embedding_tower_gap_nesting.md`](two_embedding_tower_gap_nesting.md) — Wave 37 Gen-4 Inventor C (Track C / Crack 3): Universal $j$-Shifted Reflection Towers, Bilateral Gap-Lock & $\omega^2$-Ketonen Grids, Local-vs-Global Critical-Movement Gap, and Set-Exhaustion Collapse $M^{\mathrm{set}}(\theta) = M(\theta) = \Sigma_\emptyset(\theta)$ in Pure `ZF_2 + TR`

## Adversarial Verification & Audit Dossiers (10)

- [`audits/fsr_jchain_audit.md`](audits/fsr_jchain_audit.md) — Wave 37 Gen-3 ZFC Prosecutor C (Role B) Forensic Audit
- [`audits/fsr_jchain_ruling.md`](audits/fsr_jchain_ruling.md) — Wave 37 Gen-3 Referee & Patcher C (Role C) Official Ruling
- [`audits/gap_nesting_audit.md`](audits/gap_nesting_audit.md) — Wave 37 Gen-4 ZFC Prosecutor C (Role B) Forensic Audit
- [`audits/gap_nesting_ruling.md`](audits/gap_nesting_ruling.md) — Wave 37 Gen-4 Referee & Patcher C (Role C) Official Ruling
- [`audits/global_chain_setband_audit.md`](audits/global_chain_setband_audit.md) — Wave 37 Gen-5 Prosecutor C (Role B) Forensic Audit Report
- [`audits/global_chain_setband_ruling.md`](audits/global_chain_setband_ruling.md) — Wave 37 Gen-5 Referee & Patcher C (Role C) Official Ruling
- [`audits/post_M2_tr_chain_audit.md`](audits/post_M2_tr_chain_audit.md) — Wave 37 Gen-1 Prosecutor C (Role B) Forensic Audit of Inventor C
- [`audits/post_M2_tr_chain_ruling.md`](audits/post_M2_tr_chain_ruling.md) — Wave 37 Gen-1 Referee & Patcher C (Role C) Official Ruling
- [`audits/single_theta_tr_audit.md`](audits/single_theta_tr_audit.md) — Wave 37 Gen-2 ZFC Prosecutor C (Role B) Forensic Audit
- [`audits/single_theta_tr_ruling.md`](audits/single_theta_tr_ruling.md) — Wave 37 Gen-2 Referee & Patcher C (Role C) Official Ruling
