# Wave 37 Gen-16 (Re-Targeted Track 3 / `LW-58`): Zero-Fixity on `[\alpha_1^*, \alpha_1^{(\infty)})` & Unconditional Elimination of Every Band Ceiling `\gamma_\infty = d_1^k(\alpha_1^*)` Across All `k \ge 1`

## 1. Scope & Provenance
- **Target Theory:** Strictly plain $\mathrm{ZF} + \mathrm{rBC}(\lambda_{\min})$ (zero `AC`, `DC`, `SR`, `TR`, `ZFR`), dissecting the trapped $r$-fixed Ketonen rank limit $\gamma_\infty := \sup_{m < \omega} r^m(d_1(\alpha_1^*)) \in (d_1(\alpha_1^*), \alpha_1^{(\infty)}]$ ($r := e_1(s \upharpoonright V_{K_1}) \upharpoonright V_{K_1}$) for the sole surviving Case-(c) root on Wall 1.
- **Lean 4 Verification:** All 6 theorems (`no_d1_fix_below_alpha1_inf`, `band_pinning_preserved_by_r_iterates`, `equality_at_band_ceiling_not_moved`, `disjoint_band_forces_uf_moved`, `kill_gamma_inf_eq_d1k_ceiling`, `strict_interior_band_pinning`) verified with **strictly zero axioms** (`axioms = []`) in [`Wave37Gen16Cores.lean`](../../../lean/standalone_cores/Wave37Gen16Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` **PASS**).

## 2. Theorem 16.3A-1 — Zero-Fixity Gap on `[\alpha_1^*, \alpha_1^{(\infty)})` & `r^m`-Preserved Band Pinning

1. **Zero-Fixity Across All $d_1^{(m)} := r^m(d_1)$ (`no_d1_fix_below_alpha1_inf`):**
   Every $\xi \in [\alpha_1^*, \alpha_1^{(\infty)})$ ($\alpha_1^{(\infty)} := \sup_{k < \omega} d_1^k(\alpha_1^*)$) lies in a unique bracket $d_1^k(\alpha_1^*) \le \xi < d_1^{k+1}(\alpha_1^*)$, so order-preservation of $d_1$ yields $\xi < d_1^{k+1}(\alpha_1^*) \le d_1(\xi)$. Hence $\operatorname{Fix}(d_1) \cap [\alpha_1^*, \alpha_1^{(\infty)}) = \emptyset$, and by elementarity of $r$ fixing $\alpha_1^*$ and $\alpha_1^{(\infty)}$, every $d_1^{(m)} := r^m(d_1)$ shares the exact same $\omega$-orbit supremum $\alpha_1^{(\infty)}$ from $\alpha_1^*$ and satisfies $\operatorname{Fix}(d_1^{(m)}) \cap [\alpha_1^*, \alpha_1^{(\infty)}) = \emptyset$.
2. **`r^m`-Preserved Band Pinning (`band_pinning_preserved_by_r_iterates`):**
   Whenever $\gamma_\infty < \alpha_1^{(\infty)}$, at the unique index $k_0 \ge 1$ with $d_1^{k_0}(\alpha_1^*) < \gamma_\infty \le d_1^{k_0+1}(\alpha_1^*)$, applying $r^m$ (fixing $\alpha_1^*$ and $\gamma_\infty$) preserves $(d_1^{(m)})^{k_0}(\alpha_1^*) < \gamma_\infty \le (d_1^{(m)})^{k_0+1}(\alpha_1^*)$ across all $m < \omega$.

## 3. Theorem 16.3A-2 — Unconditional Elimination of Every Band Ceiling `\gamma_\infty = d_1^k(\alpha_1^*)` (`k \ge 1`)

**Theorem 16.3A-2 (`equality_at_band_ceiling_not_moved`, `disjoint_band_forces_uf_moved`, `kill_gamma_inf_eq_d1k_ceiling`, `strict_interior_band_pinning`, Plain `ZF + rBC(λ_min)`, 0 axioms).**
1. At $k = 1$, $\gamma_\infty > d_1(\alpha_1^*)$ holds strictly by `LW-55` (`gamma_inf_bounded_and_fixed`).
2. For **every $k \ge 2$**, since $k - 1 \ge 1$, `LW-24`(2)(c) gives $s(\kappa_{k-1}(d_1)) > \kappa_{k-1}(d_1)$ (whereas at $k = 1$, $s$ fixes $\kappa_0(d_1) = \kappa_1$), and since $\kappa_k(d_1) = d_1(\kappa_{k-1}(d_1)) = e_1(\kappa_{k-1}(d_1))$, we obtain
   $$r\big(\kappa_k(d_1)\big) \;=\; e_1\big(s(\kappa_{k-1}(d_1))\big) \;>\; e_1\big(\kappa_{k-1}(d_1)\big) \;=\; \kappa_k(d_1).$$
3. Applying $r$ (fixing $f_1$) to $\forall \alpha < \kappa_k(d_1),\, S^{(1)}_{[\alpha, \kappa_k(d_1))} \in d_1^k(U_{e_1})$ (`LW-20` Thm 1(2)(b)) at $\alpha = \kappa_k(d_1)$ places $S^{(1)}_{[\kappa_k(d_1), r(\kappa_k(d_1)))} \in r(d_1^k(U_{e_1}))$, disjoint from $S^{(1)}_{<\kappa_k(d_1)} \in d_1^k(U_{e_1})$, proving **$r(d_1^k(U_{e_1})) \neq d_1^k(U_{e_1})$** (`disjoint_band_forces_uf_moved`) and hence $d_1^k(\alpha_1^*) < r(d_1^k(\alpha_1^*))$ for all $k \ge 2$!
4. Since $r(\gamma_\infty) = \gamma_\infty$, **$\gamma_\infty \neq d_1^k(\alpha_1^*)$ holds unconditionally across all $k \ge 1$** (`kill_gamma_inf_eq_d1k_ceiling`), so whenever $\gamma_\infty < \alpha_1^{(\infty)}$, $\gamma_\infty$ is trapped strictly inside an open band (`strict_interior_band_pinning`):
   $$\forall m < \omega,\qquad \big(d_1^{(m)}\big)^{k_0}(\alpha_1^*) \;<\; \gamma_\infty \;<\; \big(d_1^{(m)}\big)^{k_0+1}(\alpha_1^*).$$
