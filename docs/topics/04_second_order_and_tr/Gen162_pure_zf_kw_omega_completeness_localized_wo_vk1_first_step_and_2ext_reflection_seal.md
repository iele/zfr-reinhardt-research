# Wave 52 Gen-162 (Role A / `LW-494`, Campaign 2 Phase 3 SEAL): Pure-`ZF` `KW` Countable Completeness & `ClosedRank` Absoluteness, Localized `WO(V_{κ+1})` First-Step Ketonen Lower Bound (`β₁ = ρ_κ(D₀) ≥ Θ(V_κ)`), and `2-ext(κ)` Flat-Coded Downward Reflection

- **Module:** [`lean/extendible_cliff/OneExtendibleZFCFirstStepAndReflectionCalibration.lean`](../../../lean/extendible_cliff/OneExtendibleZFCFirstStepAndReflectionCalibration.lean) (`2,459` lines, **20th `extendible_cliff/` End-to-End First-Order `ZF` Module**, **67-module `leanchecker --fresh` PASS**, `42/42` public targets clean) + [`lean/standalone_cores/Wave52Gen162Cores.lean`](../../../lean/standalone_cores/Wave52Gen162Cores.lean) (`Wave52Gen162T1`, strictly zero axioms `[]`, `leanchecker` PASS)
- **Campaign Status:** **OFFICIALLY SEALS CAMPAIGN 2 PHASE 3 (`Gen-154`–`162`)** — 100% of the refutation cliffs, Ketonen height bounds, and survival calibrations in [`one_extendible_totally_reinhardt_boundaries.md`](one_extendible_totally_reinhardt_boundaries.md) are now machine-verified end-to-end across all first-order models `m : Bk.ModelsZFAxioms V` of `ZF`, with all five proof gaps uncovered during formalization repaired and audited (`LW-483`, `LW-486`, `LW-489`, `LW-492`, `LW-495`).

## 1. Pure-`ZF` Countable Completeness & `ClosedRank` Absoluteness of `KW` (Zero Choice)

In [`Ketonen.lean`](../../../lean/upstream_berkeley_base/Ketonen.lean), `u ∈ KW h a` is defined by `Ultra a u ∧ WFOn (funcs a a) (fRel a u)`. Without invoking any Choice axiom:

1. **`kw_omega_complete` (`ModelsZFAxioms.kw_omega_complete`, Pure `ZF`):**
   For every ordinal `a ⊆ h` and every `u ∈ KW h a`, `OmegaComplete a u` holds: for every `F : ω^V → pow a` with `∀ n ∈ ω^V, F(n) ∈ u`, the countable intersection `⋂_{n ∈ ω^V} F(n)` lies in `u`.
   - *Mechanism:* Assuming `⋂_{n ∈ ω^V} F(n) ∉ u`, its complement `U := a \ ⋂_n F(n) ∈ u` partitions into first-exit strata `x ↦ n_0(x) ∈ ω^V` (`x ∉ F(n_0(x))`). Defining `g_k ∈ funcs a a` on `x ∈ U` with `n_0(x) > k` by `g_k(x) := n_0(x) - (k + 1) ∈ ω^V ⊆ a` (via `omega` predecessor recursion, zero subtraction library needed, and `∅` elsewhere) forces `fRel a u g_{k+1} g_k` along `U ∩ ⋂_{j ≤ k} F(j) ∈ u` for all `k ∈ ω^V`, whose range `S = {g_k : k ∈ ω^V} ⊆ funcs a a` has no `fRel a u`-minimal element, contradicting `WFOn (funcs a a) (fRel a u)`.
2. **`isKWM_iff` & `oneExtendible_target_kw_absolute` (`ModelsZFAxioms.oneExtendible_target_kw_absolute`, Pure `ZF`):**
   Any `TransSet M` containing `a`, `pow a`, and `pow (funcs a a)` (in particular `vRank H` for any `ClosedRank H` with `κ ∈ H`, where `pow (funcs κ κ) ∈ V_{κ+4} ⊆ V_H`) computes `KW a a` 100% absolutely in pure `ZF` (`zero AC`, `zero DC`).

## 2. Exact `ω`-Complete Characterization of `KW` & Localized `WO(V_{κ+1})` Theorem 1(2) (`β₁ ≥ Θ(V_κ)`)

Baseline line 39 stated Theorem 1(2) (`β₁ = ρ_κ(D₀) ≥ Θ(V_κ)`) under global `ZFC` while conflating ambient ceilings (`KW κ i` vs. `KW H κ` vs. `KW i i`). `OneExtendibleZFCFirstStepAndReflectionCalibration.lean` resolves the ceiling dependence and localizes the Choice hypothesis sharply to **`WellOrderable (vRank (succ κ))` (`WO(V_{κ+1})`)**:

1. **Exact `ω`-Complete `KW` Equivalence:**
   - Under `OneExtendible κ H p` + `WellOrderable (vRank κ)`, for every `i ∈ κ`:
     $$u \in \mathrm{KW}(\kappa, i) \;\Longleftrightarrow\; \mathrm{Ultra}(i, u) \land \mathrm{OmegaComplete}(i, u) \qquad (\texttt{mem\_KW\_lower\_iff\_ultra\_omegaComplete}).$$
   - Under `ClosedRank κ` + `WellOrderable (vRank (succ κ))`:
     $$u \in \mathrm{KW}(\kappa, \kappa) \;\Longleftrightarrow\; \mathrm{Ultra}(\kappa, u) \land \mathrm{OmegaComplete}(\kappa, u) \qquad (\texttt{mem\_KW\_diag\_iff\_ultra\_omegaComplete}).$$
2. **Pure-`ZF` Cut-Rank Certificate Trace Pullback (`oneExtendible_cutRank_cert_trace_mem`, Zero Choice):**
   In pure choiceless `ZF`, for every `Z₀ ⊆ vRank κ`, `Ord γ`, and `Onto f₀ Z₀ γ`, `OneExtendibleKetonenThetaVkLowerBound` (`LW-488`) supplies `u_top ∈ KW κ κ` (`ketonenSup κ > γ`) together with an explicit finite-step rank-certificate triple `(W₀, C, π)` over `ω`-complete ultrafilters inside `(V_{H+1}, ∈)` witnessing `ρ_κ(u_top) ≥ p(f_cut)(κ) = γ`. Pulling `HasOmegaKRankCertIn` back along `p : V_{κ+1} ≺ V_{H+1}` proves in pure `ZF` that the certificate locus `B_cut ⊆ κ` lies in `D₀ = trace p κ κ`!
3. **Localized `WO(V_{κ+1})` Assembly (`oneExtendible_wo_vRankSucc_first_step_ge_theta_vRank` & `zfc_oneExtendible_first_step_ge_theta_vRank`):**
   Given `WellOrderable (vRank (succ κ))` (which restricts to `WellOrderable (vRank κ)`), least-index selection on `vRank κ` chooses canonical `u_i ∈ KW κ i` with `(kRank κ i)(u_i) ≥ f_cut(i)` for every `i ∈ B_cut` (and `prin i ∅` off `B_cut`). Assembling `w := graph κ (i ↦ u_i) ∈ V_{κ+1}` gives `E := kSum κ D₀ w = app (app p w) κ ⊲_κ D₀` with `(kRank κ κ)(E) ≥ γ`, whence:
   $$\gamma \;\in\; \mathrm{app}(\mathrm{kRank}(\kappa, \kappa),\, \mathrm{trace}(p, \kappa, \kappa)) \;=\; \mathrm{app}(\mathrm{oneExtSeed}(\kappa, p),\, \mathrm{succ}\,\emptyset) \qquad (\beta_1 \ge \Theta(V_\kappa)).$$

## 3. Pure-`ZF` `2-ext(κ)` Restriction & Flat-Coded Downward Reflection (`twoExtendible_reflects_oneExtendible_measure_one`)

For `TwoExtendible κ H p` (`p : V_{κ+2} ≺ V_{H+2}`, `CriticalAt p κ`, `p(κ) = H`):
- `twoExtendible_restr_oneExtendible` proves `p₀ := graph (vRank (succ κ)) (app p)` witnesses `OneExtendible κ H p₀` with identical normal trace `trace p κ κ = trace p₀ κ κ`.
- Because Kuratowski ordered pairs shift rank by `+2` (`p₀ ∈ V_{H+4} ∉ V_{H+2}`), `HasFlatOneExtTargetM` encodes `p₀` via flat tagged subsets `(0, x) ∪ (1, y) ⊆ V_{H+1}` into `p0_flat ∈ V_{H+2}`, reflects `ReflectedOneExtFor φ κ i` (existence of an internal target `h₀ ∈ κ` and genuine Kuratowski map `q ∈ vRank κ` satisfying `φ`-elementarity `V_{i+1} →_{φ} V_{h₀+1}` with `CriticalAt q i` and `q(i) = h₀`) down to a `D₀`-measure-1 set of `i ∈ κ` for every 4-variable formula `φ : Formula Var4` in pure `ZF` (`zero AC`, `zero DC`).
