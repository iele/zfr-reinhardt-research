# Wave 37 Gen-18 (Track 3 / `LW-64`): Zero-Cardinality-Bound Pointwise Fixing of $\mathcal{F}_{\gamma_\infty}$, $d_1$/$\tilde{d}_1$ Pushforward Dichotomy, & Subcase B1 Triple-Fixed Fiber

## 1. Self-Audit Resolution on $\operatorname{crit}(r) < \Gamma_1$ vs. Pointwise Fixing of $\mathcal{F}_{\gamma_\infty}$

At $\beta = 1$ in plain $\mathrm{ZF} + \mathrm{rBC}(\lambda_{\min})$, the verified ordinal hierarchy (`LW-20`, `LW-24`(2)(b)–(c)) is
$$\kappa_0(d_1) < \mu_\lambda^{(1)}(\Gamma_1) < c^*_1 = \operatorname{crit}(s) < \kappa_1(d_1) < d_1(c^*_1) = e_1(c^*_1) = \operatorname{crit}(r) < \kappa_2(d_1) < \lambda(d_1) \le \lambda_{\min} \le \lambda < \nu < \Gamma_1 < K_1.$$
Even though $\operatorname{crit}(r) < \Gamma_1$ (and $r(d_1(U_{e_1})) \neq d_1(U_{e_1})$ in Case 2), **every element $W \in \mathcal{F}_{\gamma_\infty}$ is unconditionally fixed by $r$ with ZERO cardinality bound $|\mathcal{F}_{\gamma_\infty}| < \operatorname{crit}(r)$** (`rank_fiber_pointwise_fixed_without_card_bound`): by `LW-17` Lem 0(c)(i), $r(W) \neq W \implies \rho_{\Gamma_1}^{(K_1)}(W) < r(\rho_{\Gamma_1}^{(K_1)}(W))$, which directly contradicts $r(\gamma_\infty) = \gamma_\infty$.

## 2. $d_1$ vs. $\tilde{d}_1 = r(d_1)$ Pushforward Dichotomy & Subcase A/B1 Narrowing (`Wave37Gen18Cores.lean` Section 3, 9 Theorems `[]`)

1. **Pushforward & Dichotomy (`pushforward_fiber_inclusion`, `d1_le_dtilde_at_r_fixed`, `d1_fiber_pushforward_dichotomy`):** For every $W \in \mathcal{F}_\gamma$ with $r(\gamma) = \gamma$ and $r(W) = W$, $\rho(d_1(W)) = d_1(\gamma)$, $\rho(\tilde{d}_1(W)) = \tilde{d}_1(\gamma) = r(d_1(\gamma))$, $r(d_1(W)) = \tilde{d}_1(W)$, and $d_1(\gamma) \le \tilde{d}_1(\gamma)$, splitting cleanly into:
   - $r(d_1(\gamma)) = d_1(\gamma)$ and $\tilde{d}_1(W) = d_1(W)$, or
   - $d_1(\gamma) < \tilde{d}_1(\gamma)$ and $d_1(W) \lhd_{\Gamma_1}^{(K_1)} \tilde{d}_1(W)$.
2. **Subcase A ($\gamma_\infty \in (d_1^{k_0}(\alpha_1^*), d_1^{k_0+1}(\alpha_1^*))$, `subcaseA_d1_orbit_band_shift`, `subcaseA_d1_r_bracket`):** $d_1^{k_0+j}(\alpha_1^*) < d_1^j(\gamma_\infty) < d_1^{k_0+j+1}(\alpha_1^*)$ for all $j < \omega$, forcing $d_1(W) \neq W$ for every $W \in \mathcal{F}_{\gamma_\infty}$ and bracketing $\tilde{d}_1(\gamma_\infty) \in (r(d_1^{k_0+1}(\alpha_1^*)), r(d_1^{k_0+2}(\alpha_1^*))) \subseteq (d_1^{k_0+1}(\alpha_1^*), \alpha_1^{(\infty)})$.
3. **Subcase B ($\gamma_\infty = \alpha_1^{(\infty)}$) Split (`subcaseB1_triple_fixed_fiber`):**
   - **Subcase B1 ($\exists W_0 \in \mathcal{W}_{\Gamma_1}^{(K_1)},\, \alpha_1^{(\infty)} < \rho_{\Gamma_1}^{(K_1)}(W_0)$):** Since $d_1, r, \tilde{d}_1$ all fix $\alpha_1^{(\infty)}$, zero-choice rank surjectivity + `LW-17` Lem 0(c)(i) produces $W \in \mathcal{F}_{\alpha_1^{(\infty)}}$ **simultaneously fixed by all three embeddings** ($d_1(W) = r(W) = \tilde{d}_1(W) = W$).
   - **Subcase B2 ($\alpha_1^{(\infty)} = \sup \rho_{\Gamma_1}^{(K_1)}[\mathcal{W}_{\Gamma_1}^{(K_1)}]$):** Forces the entire Ketonen poset $\mathcal{W}_{\Gamma_1}^{(K_1)}$ to have cofinality-$\omega$ height $\alpha_1^{(\infty)}$ with $\{d_1^k(U_{e_1}) : k < \omega\}$ cofinal.
