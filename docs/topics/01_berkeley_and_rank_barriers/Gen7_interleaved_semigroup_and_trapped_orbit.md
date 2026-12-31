# Wave 37 Gen-7 (Track 3): Uniform Rank-Ultrafilter Fixity `m_{\mathrm{stab}}`, Non-Closed-`\Gamma` Trapped Orbit, & Single-Band Interleaved Semigroup at `\lambda = \lambda_{\min}`

## 1. Scope & Provenance
- **Target Theory:** Strictly **plain `ZF + rBC(\lambda)`** (zero `AC`, zero `DC`, zero `SR`/`TR`/`ZFR`), advancing `LW-24`(3)(b)–(d), `LW-28` (`Theorem G6-3B`), and `cross_height_semigroup_ruling.md` §4 (`Crack B6-1` and `Crack B6-2(a)`).
- **Lean 4 Verification:** All 9 transfinite-`Ord` abstract cores (`ne_uf_imp_ne_rank`, `fix_rank_iff_fix_uf`, `fix_uf_forward`, `trapped_orbit_fix_iff`, `trapped_orbit_le_ord`, `omega_sup_fixed_below_crit`, `es_raises_second_image_ord`, `es_preserves_band`, `single_band_ketonen_chain`) verified in [`Wave37Gen7Cores.lean`](../../../lean/standalone_cores/Wave37Gen7Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` exit `0`; 8/9 strictly zero axioms, `fix_rank_iff_fix_uf` uses classical contrapositive).

---

## 2. Theorem G7-3A — Uniform Rank-Ultrafilter Fixity Equivalence & Stabilization Invariant `m_{\mathrm{stab}}`

**Theorem G7-3A (Plain `ZF + rBC(\lambda)`).**
*For every $r \in \mathcal{R}_K$ (in particular every iterate $d_{(m)} : V_K \prec_{\Sigma_{20}} V_K$ for $m \ge 0$) and every $D \in \mathcal{W}_\Gamma^{(K)}$:*
1. *(Exact Rank-vs.-Ultrafilter Fixity Equivalence):*
   $$r\big(\rho_\Gamma^{(K)}(D)\big) = \rho_\Gamma^{(K)}(D) \;\Longleftrightarrow\; r(D) = D \qquad (\text{`Wave37Gen7Cores.fix_rank_iff_fix_uf`}).$$
   In particular, for every $m \ge 1$, **$d_{(m)}(\alpha^*) = \alpha^* \iff d_{(m)}(U_{e_0}) = U_{e_0}$**.
2. *(Upward Closure & Stabilization Invariant):* Whenever $d_{(m_0)}(U_{e_0}) = U_{e_0}$, taking $t := d_{(m_0)} \upharpoonright V_{\Gamma+3} \in V_K$ yields $d_{(m)}(U_{e_0}) = U_{e_0}$ and $d_{(m)}(\alpha^*) = \alpha^*$ for **all** $m \ge m_0$ (`Wave37Gen7Cores.fix_uf_forward`). Thus
   $$m_{\mathrm{stab}} := \min\{m \ge 1 : d_{(m)}(\alpha^*) = \alpha^*\} \in \{1, 2, \dots\} \cup \{\omega\}$$
   is a well-defined invariant (bounded at $\gamma_0 = \alpha^*$ by $\min\{m \ge 1 : \operatorname{cf}(\alpha^*) < \kappa_m\}$ via `LW-28` Theorem G6-3B).
3. *(Non-Collapse Obstruction):* `LW-24`(3)(b)'s 2D grid $\{d_0^j(p_{d_0}^k(U_{e_0})) : j, k < \omega\}$ and clocks ($n_{d_0}, n_{p_{d_0}}$) do **not** collapse $m_{\mathrm{stab}} \ge 2$ to $m_{\mathrm{stab}} = 1$: at $m = 2$, $d_{(2)} = (p_{d_0})_{(1)}$ gives $d_{(2)}(p_{d_0}(U_{e_0})) = p_{d_0}^2(U_{e_0})$, which is consistent with $d_{(2)}(U_{e_0}) = U_{e_0}$ and $p_{d_0}(\alpha^*) > \alpha^*$.

*Proof.* (1) Since $r$ fixes $\Gamma$, `LW-17` Lemma 0(c) ensures $r$ fixes $\rho_\Gamma^{(K)}$, giving $r(D) = D \implies r(\rho_\Gamma^{(K)}(D)) = \rho_\Gamma^{(K)}(r(D)) = \rho_\Gamma^{(K)}(D)$. Conversely, if $r(D) \neq D$, `No-Berkeley.md` Lemma 3 gives $\rho_\Gamma^{(K)}(D) < \rho_\Gamma^{(K)}(r(D)) = r(\rho_\Gamma^{(K)}(D))$ (`ne_uf_imp_ne_rank`). (2) Because $U_{e_0} \in V_{\Gamma+2} \subset V_{\Gamma+3} \subset V_K$, $t := d_{(m)} \upharpoonright V_{\Gamma+3} \in V_K$ satisfies $d_{(m+1)}(U_{e_0}) = d_{(m)}(t)(d_{(m)}(U_{e_0})) = d_{(m)}(t(U_{e_0})) = d_{(m)}(U_{e_0}) = U_{e_0}$. $\blacksquare$

---

## 3. Theorem G7-3B — Non-Closed-`\Gamma` Trapped Orbit Equivalence (`Crack B6-2(a)`)

**Theorem G7-3B (Plain `ZF + rBC(\lambda)`).**
*In the non-closed-$\Gamma$ branch where $\xi_0 := \min\{\xi \le \Gamma : \Theta(V_\xi) \ge \Gamma\} < \Gamma$:*
1. *(Zero-$\nu$ Fixity of $\xi_0$ & $\Theta(V_{\xi_0})$):* Since $\xi_0$ is $\Delta_2$-definable from $\Gamma$ in $(V_K, \in)$, $d_0(\xi_0) = \xi_0$; since $\xi_0 < \Gamma$ and $d_0 \upharpoonright \Gamma = e_0 \upharpoonright \Gamma$ (`LW-17` Thm 2), **$e_0(\xi_0) = d_0(\xi_0) = \xi_0$** (no $\xi_0 \le \nu$ hypothesis needed) and $d_0(\Theta(V_{\xi_0})) = e_0(\Theta(V_{\xi_0})) = \Theta(V_{\xi_0}) < K$.
2. *(Trapped $\omega$-Orbits & Cofinality-$\omega$ Fixed Limits):* Both $\Gamma < L = e_0(\Gamma) < e_0^2(\Gamma) < \cdots < \eta_\infty := \sup_{m < \omega} e_0^m(\Gamma) \le \Theta(V_{\xi_0}) < K$ (`trapped_orbit_le_ord`) and $d_0^k(L) < \eta_\infty^{d_0}(L) := \sup_{k < \omega} d_0^k(L) \le \Theta(V_{\xi_0}) < K$ lie strictly inside $\operatorname{dom}(d_0) = V_K$, with **$e_0(\eta_\infty) = \eta_\infty$** and **$d_0(\eta_\infty^{d_0}(L)) = \eta_\infty^{d_0}(L)$** since $\operatorname{cf} = \omega < \kappa_0$ (`omega_sup_fixed_below_crit`).
3. *(Exact $q_r$ Action on the Trapped Orbit):* For every $r \in \mathcal{R}_K$ ($q_r := e_0(r)$), $q_r(L) = L$, and for every $m \ge 1$:
   $$q_r\big(e_0^m(\Gamma)\big) = e_0^m(\Gamma) \;\Longleftrightarrow\; r\big(e_0^{m-1}(\Gamma)\big) = e_0^{m-1}(\Gamma) \qquad (\text{`trapped_orbit_fix_iff`}).$$
   *(See [`Gen8_empty_preimage_core_and_first_order_zf.md`](Gen8_empty_preimage_core_and_first_order_zf.md) Theorem G8-3C for the full iterate conjugacy $q_{d_0}^k(e_0^m(\Gamma)) = e_0(d_0^k(e_0^{m-1}(\Gamma)))$ and first-move index $m_{\mathrm{tr}}$.)*

---

## 4. Theorem G7-3C — Single-Band Interleaved `\{d_1, s, q_{d_1}, e_1(s)\}` Semigroup at `\lambda = \lambda_{\min}` (`Crack B6-1`)

**Theorem G7-3C (Plain `ZF + rBC(\lambda_{\min})`, `h > \max(\beta^*_{\min}, \lambda_{\min})`, `\beta = 1`).**
*Inside $V_{K_1'}$ with $\kappa_1 = \operatorname{crit}(d_1) < \mu_{\lambda_{\min}}^{(1)}(\Gamma_1) < c_1^* = \operatorname{crit}(s) < d_1(\kappa_1) = \operatorname{crit}(q_{d_1}) < d_1(c_1^*) = \operatorname{crit}(e_1(s)) < d_1^2(\kappa_1) < \lambda_{\min}$, define $\tilde{d}_1 := e_1(s)(d_1) \in \mathcal{R}_{K_1}^{(1), \min}$ and $\tilde{W}_1 := \tilde{d}_1(U_{e_1}) = e_1(s)(d_1(U_{e_1}))$ vs. $W_1 := d_1(U_{e_1})$. Then:*
1. *(Shared First Image & Cofinal Higher-Iterate Separation):* For every $m < \omega$, $e_1(s)^m(d_1) \in \mathcal{R}_{K_1}^{(1), \min}$ has $\operatorname{crit}(e_1(s)^m(d_1)) = \kappa_1$ and first image $e_1(s)^m(d_1)(\kappa_1) = d_1(\kappa_1)$, whereas for **every $k \ge 2$**, Theorem P4(a) forces $m \mapsto e_1(s)^m(d_1)(d_1^{k-1}(\kappa_1)) = e_1(s)^m(d_1^k(\kappa_1))$ to increase strictly and cofinally in $\lambda_{\min}$ (`es_raises_second_image_ord`). In particular $\tilde{d}_1(d_1(\kappa_1)) > d_1^2(\kappa_1)$, so $\tilde{d}_1 \upharpoonright (\Gamma_1 + 1) \neq d_1 \upharpoonright (\Gamma_1 + 1)$.
2. *(Single-Band Trap & Clocks):* Every $e_1(s)^m(d_1(U_{e_1}))$ ($m < \omega$) satisfies $S_{[\kappa_1, d_1(\kappa_1))}^{(1)} \in e_1(s)^m(d_1(U_{e_1}))$ (`es_preserves_band`), with clock $\operatorname{Fix}_{\Gamma_1}(e_1(s)^m(d_1)) \in e_1(s)^m(d_1(U_{e_1}))$.
3. *(Single-Band Infinite Ketonen Chain Criterion):* $e_1(s)(W_1) = W_1 \iff e_1(s)(d_1(\alpha_1^*)) = d_1(\alpha_1^*)$ (by Theorem G7-3A(1), where $\alpha_1^* > \lambda_{\min}$ unconditionally by `LW-20`(1) Thm 1(4); see [`Gen8_empty_preimage_core_and_first_order_zf.md`](Gen8_empty_preimage_core_and_first_order_zf.md) Theorem G8-3B). Whenever $e_1(s)(d_1(\alpha_1^*)) \neq d_1(\alpha_1^*)$ — in particular whenever any ordinal $\theta \in [d_1(c_1^*), \lambda_{\min})$ is definable in $(V_{K_1'}, \in)$ from $\{d_1(U_{e_1})\} \cup \vec{p}$ — $\{e_1(s)^m(d_1(U_{e_1})) : m < \omega\}$ is an infinite strictly ascending $\lhd_{\Gamma_1}^{(K_1)}$-chain trapped inside the single band $S_{[\kappa_1, d_1(\kappa_1))}^{(1)}$ (`single_band_ketonen_chain`).
