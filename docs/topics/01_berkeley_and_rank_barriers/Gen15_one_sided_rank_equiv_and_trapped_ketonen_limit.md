# Wave 37 Gen-15 (Re-Targeted Track 3 / `LW-55`): One-Sided `LW-17` Movement Equivalence, Trapped `e_1(s)`-Fixed Ketonen Limit `\gamma_\infty \le \alpha_1^{(\infty)}`, Case-(c) Root Equation, & `\beta^*_{k_*, \infty} \le \Theta_3` Ceiling

## 1. Scope & Provenance
- **Target Theory:** Strictly plain $\mathrm{ZF} + \mathrm{rBC}(\lambda_{\min})$ (zero `AC`, `DC`, `SR`, `TR`, `ZFR`), attacking the sole surviving Wall 1 configuration at $\beta = 1$ (unique Case-(c) root $\alpha_{1,\mathrm{root}} \in (\Gamma_1, \alpha_1^*] \setminus d_1[K_1]$ with $\alpha_1^* = d_1^{n_0}(\alpha_{1,\mathrm{root}})$, $n_0 < \omega$) and pinning the $\omega$-supremum ceiling of $d_1^m(\beta^*_{k_*})$ inside $V_{K^*}$.
- **Lean 4 Verification:** All 7 theorems (`e1s_move_iff_rank_lt`, `dtilde_rank_not_lt_d1`, `trapped_ketonen_ascent_below_alpha1_inf`, `gamma_inf_bounded_and_fixed`, `e1s_root_equation`, `case_c_preserved_by_e1s`, `beta_star_inf_fixed_ceiling`) verified with **strictly zero axioms** (`axioms = []`) in [`Wave37Gen15Cores.lean`](../../../lean/standalone_cores/Wave37Gen15Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` **PASS**).

## 2. Theorem 15.3A — Exact Domain Audit of `e_1(s)`, One-Sided Movement Equivalence, Trapped Ketonen Ascent `\gamma_\infty \le \alpha_1^{(\infty)}`, & Case-(c) Root Equation

1. **Exact Domain & Fixed Parameters of $r := e_1(s \upharpoonright V_{K_1}) \upharpoonright V_{K_1}$:**
   By `LW-24`(2)(c), $s : V_{M_{\lambda(d_1)}} \prec_{\Sigma_{20}} V_{M_{\lambda(d_1)}}$ fixes $(\lambda_{\min}, h, \nu, 1, \Gamma_1, K_1)$ and $s(U_{e_1}) = U_{e_1}$. Hence by `LW-17` Lem 0(c), Thm 2(1) and `LW-20`(2)(d), $q_s := e_1(s \upharpoonright V_{K_1}) : V_{K_1'} \prec_{\Sigma_{20}} V_{K_1'}$ restricts to a **fully elementary** embedding $r := q_s \upharpoonright V_{K_1} : V_{K_1} \prec V_{K_1}$ fixing $\Gamma_1, K_1, \rho_{\Gamma_1}^{(K_1)}, U_{e_1}, \alpha_1^*$, and $\alpha_1^{(\infty)} := \sup_{k < \omega} d_1^k(\alpha_1^*)$.
2. **One-Sided Movement Equivalence & Trapped Ketonen Limit (`e1s_move_iff_rank_lt`, `dtilde_rank_not_lt_d1`, `trapped_ketonen_ascent_below_alpha1_inf`, `gamma_inf_bounded_and_fixed`):**
   Applying `LW-17` Lem 0(c)(i) (`No-Berkeley.md` Lem 3) to $r$ and $D := d_1(U_{e_1}) \in \mathcal{W}_{\Gamma_1}^{(K_1)}$ ($\tilde{d}_1 := r(d_1)$, $r(\rho_{\Gamma_1}^{(K_1)}(D)) = \tilde{d}_1(\alpha_1^*)$):
   - $r(d_1(U_{e_1})) \neq d_1(U_{e_1}) \iff d_1(\alpha_1^*) < \tilde{d}_1(\alpha_1^*)$, while $\tilde{d}_1(\alpha_1^*) < d_1(\alpha_1^*)$ is unconditionally impossible;
   - Under movement $d_1(\alpha_1^*) < \tilde{d}_1(\alpha_1^*)$, the iterates $\gamma_m := r^m(d_1(\alpha_1^*))$ satisfy $\gamma_m < \gamma_{m+1} < \alpha_1^{(\infty)}$ for all $m < \omega$, and their supremum $\gamma_\infty := \sup_{m < \omega} \gamma_m$ satisfies
     $$d_1(\alpha_1^*) \;<\; \gamma_\infty \;\le\; \alpha_1^{(\infty)} \qquad\text{and}\qquad r(\gamma_\infty) = \gamma_\infty$$
     (by $\omega$-continuity of $r$, since $\operatorname{cf}(\gamma_\infty) = \omega < \operatorname{crit}(r)$).
3. **Case-(c) Root Equation & Pure Case-(c) Preservation (`e1s_root_equation`, `case_c_preserved_by_e1s`):**
   Applying $r$ to $\alpha_1^* = d_1^{n_0}(\alpha_{1,\mathrm{root}})$ (`LW-52`) gives $\tilde{d}_1^{n_0}(r(\alpha_{1,\mathrm{root}})) = d_1^{n_0}(\alpha_{1,\mathrm{root}}) = \alpha_1^*$, and in pure Case (c) ($n_0 = 0$, $\alpha_1^* \notin d_1[K_1]$), elementarity of $r$ preserves $\alpha_1^* \notin \tilde{d}_1[K_1]$.

## 3. Theorem 15.3B — `\omega`-Supremum Fixed-Point Ceiling `\beta^*_{k_*, \infty} \le \Theta_3` Inside `V_{K^*}`

**Theorem 15.3B (`beta_star_inf_fixed_ceiling`, Plain `ZF + rBC(λ_min)`, 0 axioms).**
Inside $V_{K^*}$ ($K^* < K_1$, where $d_1$ fixes $\Gamma^*_{1,0}, K^*$, and $\Theta_3^* := \Theta(V_{\Gamma^*_{1,0}+3}) < K^*$), since $\beta^*_{k_*} < d_1(\beta^*_{k_*})$ (`LW-52`) and $\beta^*_{k_*} < \Theta_3^*$, every iterate satisfies $d_1^m(\beta^*_{k_*}) < \Theta_3^*$, and $\beta^*_{k_*, \infty} := \sup_{m < \omega} d_1^m(\beta^*_{k_*}) \le \Theta_3^* < K^*$ is a $d_1$-fixed ordinal ($d_1(\beta^*_{k_*, \infty}) = \beta^*_{k_*, \infty}$).
