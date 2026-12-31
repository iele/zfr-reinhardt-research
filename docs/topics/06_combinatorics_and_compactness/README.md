# Chapter 6 — Infinitary Combinatorics, Compactness, & Games Above $\lambda$

Maps infinitary combinatorics and compactness phenomena above $\lambda$ without Choice: mutual stationarity, PCF scales and anti-covering bounds, Chang's conjecture transfer, the 8-way splitting of strong compactness and supercompactness in `ZF`, $P_\kappa(\gamma)$ clubs and `WRP`/`SRP`, approachability/`◇`/`SSR`/`FRP`, Galvin set mappings, Silver `GCH`/canonization, Tukey order, and open/Foreman/Ehrenfeucht–Fraïssé games.

## Related Lean 4.33.1 Modules

- [`GamesDeterminacyCores.lean`](../../../lean/standalone_cores/GamesDeterminacyCores.lean)

## Research Notes (17)

- [`approachability_ssr_diamond_and_frp.md`](approachability_ssr_diamond_and_frp.md) — 0. Black Boxes & Pure-`ZF` Preliminaries
- [`baire_category_and_non_stationary_ideals.md`](baire_category_and_non_stationary_ideals.md) — 1. Question 1(a): Pure-`ZF + rBC` Tryba Non-Reflection & Goldberg Problem 9(b)
- [`beta_pcf_and_anti_covering.md`](beta_pcf_and_anti_covering.md) — Setup (Pure `ZF + rBC(λ₀)`)
- [`galvin_set_mappings_and_hypergraphs.md`](galvin_set_mappings_and_hypergraphs.md) — Wave 23 Probe 3: Galvin Property, Set-Mappings, Δ-Systems, & Hypergraph Colorings Above λ
- [`games_open_determinacy_and_karp_ranks.md`](games_open_determinacy_and_karp_ranks.md) — Wave 5A Technical Report — Game-Theoretic & Open-Determinacy Attacks on `ZF + Rank Berkeley`, `ZF + DC + Rank Berkeley`, and `ZFR`
- [`higher_partitions_and_small_sets.md`](higher_partitions_and_small_sets.md) — Wave 17 Probe 3: Higher Partitions & Pure-`ZF` `(j, δ)`-Small Sets Strictly Above `λ`
- [`infinitary_partition_relations_above_lambda.md`](infinitary_partition_relations_above_lambda.md) — Surgical Probe 1: Higher-Order $\Pi^m_n$-Indescribable Ideals ($m \ge 2$) Under Pure `ZF + rBC(λ)`
- [`logic_compactness_and_rank_berkeley.md`](logic_compactness_and_rank_berkeley.md) — 1. Pure-`ZF` Audit of Osinski `arXiv:2609.25291v2` (§§3, 4, 6)
- [`magidor_radin_laver_combinatorics_above_lambda.md`](magidor_radin_laver_combinatorics_above_lambda.md) — Wave 22 Probe 1: Magidor, Radin, Magidor-Product, Supercompact Prikry & Laver Preparation Above `λ`
- [`mutual_stationarity_scales_and_chang_transfer.md`](mutual_stationarity_scales_and_chang_transfer.md) — Wave 36 Core Probe 2: Choiceless Mutual Stationarity, Unbounded-Product Scales & Club-Guessing, and Higher Chang Transfer At & Above `λ`
- [`open_combinatorial_questions_above_lambda.md`](open_combinatorial_questions_above_lambda.md) — Wave 23 Surgical Probe 1: CHEESE Q(11), Q(12), Q(13), Q(21), Q(8d)–(8e)
- [`p_kappa_gamma_clubs_wrp_and_srp.md`](p_kappa_gamma_clubs_wrp_and_srp.md) — Wave 29 Surgical Probe 1: Choiceless `P_κ(γ)` Club/Stationary Ideals, Menas, Matsubara, `WRP`/`SRP`, and `Part(κ, γ)` Above `λ`
- [`saturated_ideals_and_precipitous_filters.md`](saturated_ideals_and_precipitous_filters.md) — 1. Exact Solver Output Table (`probe_rbc.py`, pure-Python CDCL + MUS, 17.92s total)
- [`silver_gch_galvin_hajnal_and_canonization.md`](silver_gch_galvin_hajnal_and_canonization.md) — Front 1: Choiceless Silver's `GCH` Theorem & Unbounded Galvin–Hajnal Norms (`cf(η) = δ > ω`) — **DEAD**
- [`strong_and_supercompactness_splitting_above_lambda.md`](strong_and_supercompactness_splitting_above_lambda.md) — Core Wave 36 Probe 3: Pure-`ZF` Splitting of Strong Compactness, Supercompactness, & Filter Extension Across `< κ_0`, `= κ_0`, `λ`, and `> λ`
- [`tukey_order_and_cardinal_characteristics.md`](tukey_order_and_cardinal_characteristics.md) — Wave 24 Probe 3: Pure-`ZF` Tukey Order & Higher Cardinal Characteristics Above `λ`
- [`uncountable_games_foreman_and_ef.md`](uncountable_games_foreman_and_ef.md) — Wave 25 Probe 3: Uncountable Games, Foreman/Welch Filter Games, & Long `EF_δ`/`I_δ` Above `λ`
- [`Gen33_fsr_post_M2_chains_and_logic_compactness.md`](Gen33_fsr_post_M2_chains_and_logic_compactness.md) — Wave 37 Gen-33 (Track 1 / `LW-107`): `FSR` Supremum `j`-Chains, Global Post-`M_2` `TR` Chains, & Stone-Space `[\mu, \mu]`-Compactness Under `rBC(\lambda)`
- [`Gen40_supercompact_splitting_partitions_and_ideals.md`](Gen40_supercompact_splitting_partitions_and_ideals.md) — Wave 37 Gen-40 (Track 1 / `LW-128`): Supercompactness Splitting, Infinitary Partition Relations, & Saturated / Precipitous Ideals Above `\lambda`
- [`Gen41_beta_pcf_approachability_and_radin_laver.md`](Gen41_beta_pcf_approachability_and_radin_laver.md) — Wave 37 Gen-41 (Track 1 / `LW-131`): `\beta`-PCF Anti-Covering, Approachability / `SSR` / `FRP`, & Magidor–Radin–Laver Combinatorics Above `\lambda`
- [`Gen42_wrp_chang_transfer_and_silver_canonization.md`](Gen42_wrp_chang_transfer_and_silver_canonization.md) — Wave 37 Gen-42 (Track 1 / `LW-134`): `P_\kappa(\gamma)` Clubs / `WRP` / `SRP`, Mutual Stationarity & Chang Transfer, and Silver `GCH` / Galvin–Hajnal Canonization
- [`Gen43_backward_bcp_collision_baire_galvin_partitions.md`](Gen43_backward_bcp_collision_baire_galvin_partitions.md) — Wave 37 Gen-43 (Track 1 / `LW-137`): Backward Collision Against `T_3 = \neg\mathsf{BCP}_{\mathrm{rank}}([\mathrm{Ord}]^\omega)` & Baire Category / Galvin Set Mappings / Higher Partitions
- [`Gen44_karp_rank_collision_games_and_tukey.md`](Gen44_karp_rank_collision_games_and_tukey.md) — Wave 37 Gen-44 (Track 1 / `LW-140`): Backward Collision Against `T_5` (Open-Game Karp-Rank Well-Foundedness) & Uncountable Games / Tukey Characteristics
- [`Gen44_all_8_chapters_100pct_milestone_ld_hartogs_rigidity.md`](Gen44_all_8_chapters_100pct_milestone_ld_hartogs_rigidity.md) — Wave 37 Gen-44 (Track 3 / `LW-142` [120th Lean Module & 100% All-8-Chapters Milestone]): Free Two-Generator LD Algebra vs. `T_6 = \mathrm{Hartogs}(\omega)` & `T_7 = \text{Surjective Monotone Rigidity}`
- [`Gen94_290th_lemma_zero_dc_fodor_pressing_down_anti_solovay_partition_collapse_and_predecessor_map_expulsion.md`](Gen94_290th_lemma_zero_dc_fodor_pressing_down_anti_solovay_partition_collapse_and_predecessor_map_expulsion.md) — Wave 37 Gen-94 (Track 1 / `LW-290` [290th Structural Lemma Milestone!]): 4-Line Zero-`DC` Fodor Pressing-Down Theorem on `\mathcal{B}_\lambda`, Anti-Solovay Regressive Partition Collapse, and Expulsion of the Critical Predecessor Map `f_{\mathrm{step}}(\kappa_{d+1}) = \kappa_d` from `\mathrm{OD}(V_\lambda)`
- [`Gen95_v190_grand_jubilee_infinite_exponent_cofinite_puncture_ramsey_monochromaticity_vs_parity_cocycle_splitting.md`](Gen95_v190_grand_jubilee_infinite_exponent_cofinite_puncture_ramsey_monochromaticity_vs_parity_cocycle_splitting.md) — Wave 37 Gen-95 (Track 1 / `LW-293` [95th Gen & `v1.90.0` Grand Jubilee!]): Zero-`DC` Infinite-Exponent Cofinite-Puncture Ramsey Monochromaticity `[K_{d_0}]_{\mathrm{cofin}} \to 1` for Every `V_\lambda`-Definable `< \lambda`-Coloring `c : [\lambda]^\omega \to \theta` vs. Full-`V` Signed-Parity Cocycle Splitting
