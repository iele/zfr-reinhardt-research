# Wave 37 Gen-17 (Re-Targeted Track 3 / `LW-61`): Zero-Choice Rank Initial-Segment Surjectivity, Nonempty `r`-Fixed Ultrafilter Fiber `\mathcal{F}_{\gamma_\infty}`, & 2D Limit Tower Band-Collapse / Jump Law

## 1. Scope & Provenance
- **Target Theory:** Strictly plain $\mathrm{ZF} + \mathrm{rBC}(\lambda_{\min})$ (zero `AC`, `DC`, `SR`, `TR`, `ZFR`), attacking the open-band interior regime $\gamma_\infty \in (d_1^{k_0}(\alpha_1^*), d_1^{k_0+1}(\alpha_1^*))$ ($k_0 \ge 1$) and the top limit regime $\gamma_\infty = \alpha_1^{(\infty)}$ for the sole surviving Case-(c) root on Wall 1.
- **Lean 4 Verification:** All 7 theorems (`rank_surjective_below`, `rank_fiber_pointwise_not_moved`, `rank_fiber_witness_exists_and_fixed`, `fixed_uf_pushes_to_fixed_proj`, `tower_row_monotone`, `tower_sup_eq_alpha1_inf`, `band_collapse_and_jump`) verified with **strictly zero axioms** (`axioms = []`) in [`Wave37Gen17Cores.lean`](../../../lean/standalone_cores/Wave37Gen17Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` **PASS**).

## 2. Theorem 17.3A — Zero-Choice Rank Initial-Segment Surjectivity Forces a Nonempty `r`-Fixed Ultrafilter Fiber `\mathcal{F}_{\gamma_\infty}`

1. **Exact `crit(r)` Bracket Audit (`LW-24`(2)(c)):**
   Since $\mu_\lambda^{(1)}(\Gamma_1) < c^*_1 = \operatorname{crit}(s) < d_1(\kappa_1) = \kappa_1(d_1) < \lambda_{\min} < \nu$ and $d_1 \upharpoonright V_\nu = e_1 \upharpoonright V_\nu$, $r := e_1(s \upharpoonright V_{K_1}) \upharpoonright V_{K_1} : V_{K_1} \prec V_{K_1}$ satisfies
   $$\kappa_1(d_1) \;<\; d_1(c^*_1) \;=\; e_1(c^*_1) \;=\; \operatorname{crit}(r) \;<\; d_1^2(\kappa_1) \;=\; \kappa_2(d_1),$$
   confirming that $r$ fixes $\kappa_1, \kappa_1(d_1), f_1, U_{e_1}, \alpha_1^*, \Gamma_1, K_1$ while moving $\kappa_k(d_1)$ for every $k \ge 2$.
2. **Zero-Choice Rank Surjectivity & Nonempty `r`-Fixed Fiber (`rank_surjective_below`, `rank_fiber_pointwise_not_moved`, `rank_fiber_witness_exists_and_fixed`, `fixed_uf_pushes_to_fixed_proj`):**
   - By pure `Acc` well-founded recursion on $(\mathcal{W}_{\Gamma_1}^{(K_1)}, \lhd_{\Gamma_1}^{(K_1)})$ (zero `AC`/`DC`), for every $x_0 \in \mathcal{W}_{\Gamma_1}^{(K_1)}$ and every $\beta < \rho_{\Gamma_1}^{(K_1)}(x_0)$, there exists $y \in \mathcal{W}_{\Gamma_1}^{(K_1)}$ ($y \lhd_{\Gamma_1}^{(K_1)} x_0$) with $\rho_{\Gamma_1}^{(K_1)}(y) = \beta$.
   - Consequently, in Subcase A ($\gamma_\infty < \alpha_1^{(\infty)}$), since $\gamma_\infty < d_1^{k_0+1}(\alpha_1^*) = \rho_{\Gamma_1}^{(K_1)}(d_1^{k_0+1}(U_{e_1}))$, the rank fiber $\mathcal{F}_{\gamma_\infty} := \{W \in \mathcal{W}_{\Gamma_1}^{(K_1)} : \rho_{\Gamma_1}^{(K_1)}(W) = \gamma_\infty\}$ is **nonempty** and — because $r(\gamma_\infty) = \gamma_\infty$ (`LW-55`) — **pointwise fixed by $r$** ($\forall W_* \in \mathcal{F}_{\gamma_\infty},\, r(W_*) = W_*$) by `LW-17` Lem 0(c)(i)!
   - Every such $W_* \in \mathcal{F}_{\gamma_\infty}$ carries $\operatorname{Fix}_{\Gamma_1}(r) \in W_*$ (`Proof.md` Lem 10) and an $r$-fixed normal pushforward $r((f_1)_*(W_*)) = (f_1)_*(W_*)$ concentrating on $\operatorname{Fix}_{\lambda_{\min}}(r)$.

## 3. Theorem 17.3B — 2D `r`-Fixed Limit Tower & Band-Collapse / Jump Law

**Theorem 17.3B (`tower_row_monotone`, `tower_sup_eq_alpha1_inf`, `band_collapse_and_jump`, Plain `ZF + rBC(λ_min)`, 0 axioms).**
For every $k \ge 1$, $\gamma_{k, m} := r^m(d_1^k(\alpha_1^*))$ strictly increases in $m$ to an $r$-fixed limit $\gamma_{k, \infty} \le \alpha_1^{(\infty)}$ satisfying $\gamma_{k, \infty} \le \gamma_{k+1, \infty}$ and $\sup_{k \ge 1} \gamma_{k, \infty} = \alpha_1^{(\infty)}$. Whenever $\gamma_{1, \infty} \in (d_1^{k_0}(\alpha_1^*), d_1^{k_0+1}(\alpha_1^*))$ ($k_0 \ge 1$), **all first $k_0$ rows collapse identically** ($\gamma_{j, \infty} = \gamma_{1, \infty}$ for all $1 \le j \le k_0$), while row $k_0 + 1$ jumps strictly past the ceiling: $\gamma_{1, \infty} < d_1^{k_0+1}(\alpha_1^*) < \gamma_{k_0+1, \infty}$.
