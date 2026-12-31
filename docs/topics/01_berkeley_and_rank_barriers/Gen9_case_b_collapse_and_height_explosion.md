# Wave 37 Gen-9 (Track 3): Complete Elimination of Case (b) `\lambda_{\min} < \alpha_1^* < \Gamma_1`, 5-Ultrafilter Invariant Table for `d_1^*(U_{e_0})`, & Post-P4 `Crack B6-3` Height Explosion

## 1. Scope & Provenance
- **Target Theory:** Strictly **plain `ZF + rBC(\lambda_{\min})`** (zero `AC`, zero `DC`, zero `SR`/`TR`/`ZFR`), resolving Case (b) of `LW-31` / `LW-34` and executing `Crack B6-2(b)` and `Crack B6-3` (`cross_height_semigroup_ruling.md` L124–134).
- **Lean 4 Verification:** All 7 algebraic cores (`case_b_forces_fixed`, `move_excludes_case_b`, `move_iff_dtilde_eq_d1`, `d1star_eq_d0sq_implies_rank`, `case_b_rank_eq_iff_comm`, `branch1_dstar_moves_kappa1`, `branch2_height_explosion`) verified with **strictly zero axioms** (`axioms = []`) in [`Wave37Gen9Cores.lean`](../../../lean/standalone_cores/Wave37Gen9Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` **PASS**).

---

## 2. Theorem G9-3A — Complete Resolution of Case (b) `\lambda_{\min} < \alpha_1^* < \Gamma_1` & Unified `\tilde{d}_1`-Criterion

**Theorem G9-3A (Plain `ZF + rBC(\lambda_{\min})`, `h > \max(\beta^*_{\min}, \lambda_{\min})`, `\beta = 1`).**
*Recall $\alpha_1^* := \rho_{\Gamma_1}^{(K_1)}(U_{e_1}) > \lambda_{\min}$ (`LW-34` Thm G8-3B) and $s(U_{e_1}) = U_{e_1}$ (`LW-24`(2)(c)). Let $W_1 := d_1(U_{e_1})$ and $\tilde{d}_1 := e_1(s)(d_1)$.*
1. *(Unconditional Fixed-Point Collapse in Case (b)):* If $\lambda_{\min} < \alpha_1^* < \Gamma_1$, then `LW-17` Thm 2 ($d_1 \upharpoonright \Gamma_1 = e_1 \upharpoonright \Gamma_1$) gives $d_1(\alpha_1^*) = e_1(\alpha_1^*)$ and $e_1(s)(d_1(\alpha_1^*)) = e_1(s(\alpha_1^*)) = e_1(\alpha_1^*) = d_1(\alpha_1^*)$, forcing
   $$\forall m < \omega,\qquad e_1(s)^m\big(d_1(U_{e_1})\big) = d_1(U_{e_1}) \qquad (\text{`Wave37Gen9Cores.case_b_forces_fixed`}),$$
   even though the embeddings $e_1(s)^m(d_1) \in \mathcal{R}_{K_1}^{(1), \min}$ are all pairwise distinct!
2. *(Exclusion of Case (b) for Single-Band Ketonen Chains):* Contrapositively,
   $$e_1(s)\big(d_1(U_{e_1})\big) \neq d_1(U_{e_1}) \;\Longrightarrow\; \alpha_1^* > \Gamma_1 \quad\text{(Case (a) or Case (c), `move_excludes_case_b`)}.$$
3. *(Unified $\tilde{d}_1$-Criterion Across All Regimes):* Since $e_1(s) \upharpoonright V_{K_1+1} \in \mathcal{R}_{K_1+1}^{(1)}(\Gamma_1)$ fixes $\mathcal{X}_{\mathrm{abs}}^{(1)}(\Gamma_1)$ pointwise by `LW-20`(2)(d), $e_1(s)(U_{e_1}) = U_{e_1}$ and $e_1(s)(\alpha_1^*) = \alpha_1^*$ unconditionally across all regimes (`LW-40`), so
   $$e_1(s)\big(d_1(U_{e_1})\big) = d_1(U_{e_1}) \;\Longleftrightarrow\; \tilde{d}_1(\alpha_1^*) = d_1(\alpha_1^*) \qquad (\text{`move_iff_dtilde_eq_d1`}).$$

---

## 3. Theorem G9-3B — Exact 5-Ultrafilter Invariant Comparison for `d_1^*(U_{e_0})` (`Crack B6-2(b)`)

**Theorem G9-3B (Plain `ZF + rBC(\lambda)`).**
*Inside $V_{K'}$ with $d_1^* := q_{d_0}(d_0) \in \mathcal{R}_K^{\min}$ ($\kappa_j := d_0^j(\kappa_0)$, $U_\kappa := U_{d_0, \kappa_0}$):*
1. $d_1^*(U_{e_0}) = q_{d_0}(d_0(U_{e_0}))$ is **unconditionally distinct** from $U_{e_0}$, $d_0(U_{e_0})$, and $p_{d_0}(U_{e_0})$ (separated by $(m_0^{(n)})_*$-pushforward $d_0^2(U_\kappa)$, $S$-band $S_{[\kappa_1, \kappa_2)}$, and clocks $n_{d_0} = 2, n_{q_{d_0}} = 1$).
2. $d_1^*(U_{e_0})$ and $d_0^2(U_{e_0}) = p_{d_0}(d_0(U_{e_0}))$ share all four coarse invariants ($d_0^2(U_\kappa)$, $S_{[\kappa_1, \kappa_2)}$, $n_{d_0} = 2$, $n_{q_{d_0}} = 1$). Equality $d_1^*(U_{e_0}) = d_0^2(U_{e_0})$ forces $q_{d_0}(d_0(\alpha^*)) = d_0^2(\alpha^*)$ (`d1star_eq_d0sq_implies_rank`), which when $\alpha^* < \Gamma$ is equivalent to $e_0^2(\alpha^*) = d_0(e_0(\alpha^*))$ (`case_b_rank_eq_iff_comm`).

---

## 4. Theorem G9-3C — Post-P4 `Crack B6-3` Dichotomy (`L_0^{(n)} = L^*_{1,0}` vs. `\tau_0 \ge K_1`)

**Theorem G9-3C (Plain `ZF + rBC(\lambda_{\min})`, `h > \max(\beta^*_{\min}, \lambda_{\min})`).**
1. **Branch 1 ($L_0^{(n)} = L^*_{1,0}$):** The internal minimal $(1_{n,0})$-witness $(d^*, e^*, \Gamma^*_{1,0}, L_0^{(n)})$ inside $V_{K_1}$ satisfies $\lambda(d^*) = \lambda(d_1) = \lambda_{\min}$, $d_1(U_{e^*}) = U_{e^*}$, and $\kappa^*_{1,0} < \mu_{\lambda_{\min}}^* < \kappa_1 < \lambda_{\min}$; Theorem P4(a) applied to $d^*$ forces **$d^*(\kappa_1) > \kappa_1$** (`branch1_dstar_moves_kappa1`) and $\sup_{k < \omega} (d^*)^k(\kappa_1) = \lambda_{\min}$.
2. **Branch 2 ($L_0^{(n)} < L^*_{1,0}$):** Every global minimal $(1_{n,0})$-witness $(d_0, e_0, \Gamma_0, L_0^{(n)})$ on $(V_{\sigma_0}, V_{\tau_0})$ satisfies $\sigma_0 < M_0 < K_1$ and **global witness height explosion $\tau_0 \ge K_1 = G_1^{(n)}(\Gamma_1) \gg G_0^{(n)}(L_0^{(n)}) = K_0'$** (`branch2_height_explosion`), so $e_0 \upharpoonright V_{K_1}$ acts directly on the $V_{K_1}$ witness space.
