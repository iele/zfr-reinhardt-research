# 92nd Structural Audit Report (`LW-486` — Wave 51 Gen-159, Role B): `otp(κ^κ / E)` Well-Foundedness Clarification in Baseline Line 35 (`KW κ κ` vs. Bare `Ultra κ`) & Exact `AC_ω(V_{κ+1})` vs. `AC_ω(V_{κ+2})` Split in Theorem 3B

- **Release:** `v2.54.0-gen159` (92nd Structural Audit Report)
- **Zero-Axiom Core Namespace:** `Wave51Gen159T2` in [`Wave51Gen159Cores.lean`](../../../../lean/standalone_cores/Wave51Gen159Cores.lean) (`[]` axioms across `map₁` & `map₂`, `leanchecker` PASS)
- **Companion First-Order `ZF` Module:** [`OneExtendibleKHThetaVkPlusOneGapCliff.lean`](../../../../lean/extendible_cliff/OneExtendibleKHThetaVkPlusOneGapCliff.lean) (64-module `leanchecker --fresh` PASS)

## Audit 1 — `otp(κ^κ / E)` Well-Foundedness Clarification (`one_extendible_totally_reinhardt_boundaries.md` Line 35 vs. `Ketonen.lean` / `Thin.lean`)

- **Finding:** Line 35 of `one_extendible_totally_reinhardt_boundaries.md` refers to `r_E(D) < otp(κ^κ / E)` over representations `w` of `D` below `E`. In pure choiceless `ZF` (without `DC_ω`), a bare `κ`-complete ultrafilter `E` (`Ultra κ E`) does **not** automatically guarantee `WFOn (funcs κ κ) (fRel κ E)`; any descending `ω`-chain destroys minimization and admits no strictly monotone ordinal/Nat measure (`Wave51Gen159T2.descending_chain_no_min`, `Wave51Gen159T2.invLt_no_measure`).
- **Upstream `Ketonen.lean` & `OneExtendibleKHThetaVkPlusOneGapCliff.lean` Resolution:**
  1. `Ketonen.lean` (`lines 25–27, 64–65, 81–108, 326–335`) explicitly builds `WFOn (funcs a h) (fRel a D)` into `KW h a` (`fWF`), verified for every `D_β = trace(p, κ, β)` via the definable ordinal measure `f ↦ app (app p f) β` (`trace_mem_KW`, modeled in `Wave51Gen159T2.no_descending_chain_of_measure`) and preserved by `kSum_mem_KW`.
  2. Even cleaner, `OneExtendibleKHThetaVkPlusOneGapCliff.lean` (`KRel_trans`, `kSum_trimmed_witness_exact`, `kRank_succ_onto_from_vRankSucc`) bypasses `otp(κ^κ / E)` altogether: transitivity of `KRel κ κ` (`kCompose_valid` + `kSum_compose`) and domain-trimming `w' := graph (kValid κ κ w) (app w) ∈ V_{κ+1}` directly map an explicit subset `W_E ⊆ V_{κ+1}` onto `succ (app (kRank κ κ) E)` in 100% pure choiceless `ZF` (`zero AC`, `zero DC`).

## Audit 2 — Sharp `AC_ω(V_{κ+1})` vs. `AC_ω(V_{κ+2})` Choice-Level Split in Theorem 3B (Lines 63–66, 72)

- **Flat-coding rank verification:** Coding `(A, B) ∈ V_{κ+1} × V_{κ+1}` via `flatPair A B := ({∅} × A) ∪ ({succ ∅} × B) ∈ V_{κ+1}` places every flat-coded prewellorder `P ⊆ V_{κ+1}` in `P(V_{κ+1}) = V_{κ+2}` (`Wave51Gen159T2.flat_code_rank_gt_vk1`, `Bk.flatPWOCode_decode`).
- **Exact split verified end-to-end:**
  1. **`K_H ≤ sup_{i ∈ ω^V} (succ b_i)`** (`no_1extendible_trAmenable_acOmegaVk1_OD_surjection_covers_seeds`) chooses one preimage `X_i ∈ V_{κ+1}` per `i ∈ ω^V` for one fixed `OD^{< H}(V_{κ+1})` functional relation, requiring **only `AC_ω(V_{κ+1})`**.
  2. **`sup_{i ∈ ω^V} (succ b_i) < Θ(V_{κ+1})`** (`oneExtendible_acOmegaVk2_seed_sup_lt_theta_vRank_succ`) chooses one flat-coded prewellorder `P_i ∈ V_{κ+2}` per `i ∈ ω^V`, requiring **`AC_ω(V_{κ+2})`**.
  3. **`DC_ω → AC_ω(V_{κ+2}) → AC_ω(V_{κ+1})`** (`dcOmega_imp_countableChoiceOn`, `countableChoiceOn_mono`, `Wave51Gen159T2.ac_omega_downward`), combining both halves into the strict gap `K_H ≤ seedSup κ p < Θ(V_{κ+1})` (`Wave51Gen159T2.thm3B_strict_gap_split`).
