# Wave 37 Gen-29 (Track 3 / `LW-97`): Unified 3-Way Master Classification for `r`-Fixed Uniform Ultrafilters, Subcase B2 Compression, & Frozen-Support Ascending Ketonen Chains

## 1. Clock Non-Converse Calibration & Unified 3-Way Master Classification

Unifying `LW-64`/`LW-67` with the 2-step $d_1$-catapult (`LW-82`), $n_g = 0$ high-branch annihilation (`LW-85`), and sliced sub-$\kappa_0(d_1)$ spectrum (`LW-94`) in plain `ZF + rBC(λ_min)`:

1. **Exact Clock Calibration (`clock_zero_not_implies_fixed`, `moved_uf_clock_strictly_pos_after_step`):**
   While $g(W) = W \implies n_g(W) = 0$, the converse does **not** hold ($n_{d_1}(U_{e_1}) = 0$ while $d_1(U_{e_1}) \neq U_{e_1}$ and $n_{d_1}(d_1(U_{e_1})) = 1$); the exact characterization of movement is $g(W) \neq W \iff n_g(g(W)) = n_g(W) + 1 \ge 1$.
2. **Complete 3-Way Classification for Every $r$-Fixed Uniform $W \in \mathcal{W}_{\Gamma_1}^{(K_1)}$ (`subcaseB2_step1_forces_theta_top_lt_cStar`, `subcaseB2_step2_forces_theta_top_lt_kappa0`, `master_classification_r_fixed`):**
   - **(i) Fixed / Subcase B1 ($d_1(W) = W$):** $n_{d_1}(W) = n_r(W) = 0$, $\theta_{\mathrm{top}}(W) < \kappa_0(d_1)$, and $\forall \alpha < \kappa_0(d_1),\, \alpha < \theta_{\mathrm{top}}^{f_{1, >\alpha}}(W) < \kappa_0(d_1)$.
   - **(ii) 1-Step Moving Branch 1 / Subcase B2 ($d_1(W) \neq W \land r(d_1(W)) = d_1(W)$):** $n_r(W) = n_r(d_1(W)) = 0$, $n_{d_1}(d_1(W)) \ge 1$, and **$\theta_{\mathrm{top}}(W) < c^*_1$ unconditionally** (wiping out $[c^*_1, \lambda]$ in 1 step); if $r(d_1^2(W)) = d_1^2(W)$ as well (2-step Subcase B2), **$\theta_{\mathrm{top}}(W) < \kappa_0(d_1)$** and the full sliced sub-$\kappa_0(d_1)$ spectrum holds.
   - **(iii) 1-Step Branch 2 / Subcase A ($d_1(W) \neq W \land r(d_1(W)) \neq d_1(W)$):** $n_r(W) = 0$, $n_r(d_1(W)) \ge 1$, $n_{d_1}(d_1(W)) \ge 1$, and $\theta_{\mathrm{top}}(W) < \operatorname{crit}(r)$.

## 2. Frozen-Support Ascending Ketonen Chains (`frozen_theta_top_under_d1_iter`, `frozen_singleton_fiber_under_d1_iter`, `frozen_chain_distinct_via_clock`)

Whenever $d_1(W) \neq W$ and $\theta_{\mathrm{top}}(W) < \kappa_0(d_1)$ (as in 2-step Subcase B2), the iterates $\langle d_1^k(W) : k < \omega \rangle$ are pairwise distinct ($n_{d_1}(d_1^k(W)) = n_{d_1}(W) + k$) and strictly ascending in Ketonen rank, **yet have frozen top support $\theta_{\mathrm{top}}(d_1^k(W)) = \theta_{\mathrm{top}}(W) < \kappa_0(d_1)$** for all $k < \omega$ — and when $\theta_{\mathrm{top}}(W) = \xi_* + 1$, every $d_1^k(W)$ concentrates on the exact same singleton fiber $f_1^{-1}[\{\xi_*\}]$, in sharp contrast to $U_{e_1}$'s disjoint band ascent $[\kappa_{k-1}(d_1), \kappa_k(d_1))$.

## 3. Lean 4 Kernel Verification

All 8 theorems in `Wave37Gen29.Track3` ([`Wave37Gen29Cores.lean`](../../../lean/standalone_cores/Wave37Gen29Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
