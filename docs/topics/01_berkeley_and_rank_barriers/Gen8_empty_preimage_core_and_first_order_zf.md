# Wave 37 Gen-8 (Track 3): Unconditional Preimage-Core Emptiness `Y_\infty = \emptyset`, End-to-End First-Order `ZF` Verification, Vacuity of `\alpha_1^* < \lambda_{\min}`, & Trapped-Orbit Conjugacy Lattice

## 1. Scope & Provenance
- **Target Theory:** Strictly **plain `ZF + rBC(\lambda_{\min})`** (zero `AC`, zero `DC`, zero `SR`/`TR`/`ZFR`), upgrading `LW-28` (`Theorem G6-3A`) and `LW-31` (`Theorem G7-3B`, `G7-3C`).
- **Two-Tier Lean 4 Verification:**
  1. **End-to-End First-Order `ZF` (`Bk.ModelsZFAxioms V`):** [`LeastRankBerkeleyPostP4.lean`](../../../lean/first_order_zf/LeastRankBerkeleyPostP4.lean) (388 lines, `import LeastRankBerkeley`, 18 declarations audited, `-DwarningAsError=true`, full 47-module DAG `leanchecker --fresh` **PASS**) machine-verifies `ModelsZFAxioms.least_rBC_no_set_fixed_emb_family` and `ModelsZFAxioms.least_rBC_tail_preimage_core_empty` across **every first-order model of `ZF`** (including externally nonstandard models with nonstandard $\omega^V$).
  2. **Zero-Axiom Standalone Cores:** [`Wave37Gen8Cores.lean`](../../../lean/standalone_cores/Wave37Gen8Cores.lean) verifies all 6 Track 3 algebraic cores (`preimage_core_empty`, `chain_strictly_decreasing` [`propext` only], `def_ordinal_forces_move`, `q_iterate_conj`, `trapped_q_orbit_strict_bounded`, `first_move_transfer` — 5/6 strictly `axioms = []`, `leanchecker --fresh` **PASS**).

---

## 2. Theorem G8-3A — Unconditional Emptiness `Y_\infty = \emptyset` & Strict Infinite Descent `Y_{m+1} \subsetneq Y_m`

**Theorem G8-3A (Plain `ZF + rBC(\lambda_{\min})`, anchor `h > \max(\beta^*_{\min}, \lambda_{\min})`).**
*At `LW-20`(4)'s Locked Patch-2 minimal witness $(d_0, e_0, \Gamma, L)$ ($\kappa_0 := m^0(\Gamma) = \operatorname{crit}(d_0) < \lambda_{\min}$):*
1. *(Zero Below-$\kappa_0$ Slice):* Every $t = q \upharpoonright V_h \in Z_{\mathrm{ext}}^+(\Gamma)$ arises from $q : V_{F^+(\Gamma)} \prec_{\Sigma_{20}} V_{F^+(\Gamma)}$ fixing $(\lambda_{\min}, h)$, which by `LW-20`(2)(d) (`cross_height_rank_hull_analysis.md:46, 61`) fixes $(K, \Gamma)$, restricts into $\mathcal{R}_{K+1}^0(\Gamma)$, fixes $\kappa_0 = m^0(\Gamma)$, and competes in $m^0(\Gamma)$, forcing $\operatorname{crit}(t) = \operatorname{crit}(q) > \kappa_0$. Hence
   $$Z_{\le \kappa_0} := \big\{t \in Z_{\mathrm{ext}}^+(\Gamma) : \operatorname{crit}(t) \le \kappa_0\big\} = \emptyset, \qquad \kappa_0 < \mu_1^0(\Gamma) := \min\operatorname{crit}[Z_{\mathrm{ext}}^+(\Gamma)].$$
2. *(Unconditional Emptiness of $Y_\infty$):* Combining (1) with `LW-28` Theorem G6-3A(2) ($Y_\infty \subseteq Z_{<\kappa_0}$) — or directly via $\operatorname{crit}(d_0^m(t')) = d_0^m(\operatorname{crit}(t')) > d_0^m(\kappa_0) \uparrow \lambda_{\min}$ (`Wave37Gen8Cores.preimage_core_empty` & `Bk.ModelsZFAxioms.least_rBC_tail_preimage_core_empty`) — yields unconditionally in pure `ZF`:
   $$Y_\infty := \bigcap_{m < \omega} d_0^m\big[Z_{\mathrm{ext}}^+(\Gamma)\big] = \emptyset.$$
3. *(Strict Infinite Pointwise-Image Descent):* For $Y_0 := Z_{\mathrm{ext}}^+(\Gamma) \neq \emptyset$ and $Y_{m+1} := d_0[Y_m]$, **$Y_{m+1} \subsetneq Y_m$ strictly for every $m < \omega$** (`chain_strictly_decreasing` & `ModelsZFAxioms.least_rBC_tail_preimage_core_empty`), with $\min\operatorname{crit}[Y_m] = d_0^m(\mu_1^0(\Gamma)) > d_0^m(\kappa_0)$ strictly increasing and cofinal in $\lambda_{\min}$.

---

## 3. Theorem G8-3B — Vacuity of `\alpha_1^* < \lambda_{\min}` & Exact P4(a) Definability Criterion

**Theorem G8-3B (Plain `ZF + rBC(\lambda_{\min})`, `h > \max(\beta^*_{\min}, \lambda_{\min})`, `\beta = 1`).**
1. *(Unconditional Floor $\alpha_1^* > \lambda_{\min}$):* By `LW-20`(1) Theorem 1(4) (`cross_height_rank_hull_analysis.md:34–35`) at height $\beta = 1$,
   $$\lambda_{\min} \;\le\; \sup\rho_{\lambda_{\min}}^{(K_1)}\big[\mathcal{W}_{\lambda_{\min}}^{(K_1)}\big] \;\le\; \eta_{0,1} \;<\; \alpha_1^* := \rho_{\Gamma_1}^{(K_1)}(U_{e_1}) \;<\; \Theta(V_{\Gamma_1+3}) \;<\; K_1.$$
   Hence $d_1(\alpha_1^*) > \alpha_1^* > \lambda_{\min}$ unconditionally, retiring the subcase $\alpha_1^* \in [c_1^*, \lambda_{\min})$ of `LW-31` Theorem G7-3C as vacuous.
2. *(Exact P4(a) Definability Criterion):* Let $\vec{p} := (\lambda_{\min}, h, \nu, 1, \Gamma_1, c_1^*, d_1(\kappa_1))$ (all fixed by $e_1(s)$). Because $e_1(s)$ fixes $d_1(\kappa_1) < d_1(c_1^*) = \operatorname{crit}(e_1(s))$, it fixes both $(f_1)_*(d_1(U_{e_1}))$ and $S_{[\kappa_1, d_1(\kappa_1))}^{(1)}$. However, by Theorem P4(a), $\operatorname{Fix}_{\mathrm{Ord}}(e_1(s)) \cap [d_1(c_1^*), \lambda_{\min}) = \emptyset$ (in particular $e_1(s)(d_1^2(\kappa_1)) > d_1^2(\kappa_1)$); thus
   $$\Big(\exists \theta \in [d_1(c_1^*), \lambda_{\min})\;\theta \in \mathrm{Def}^{(V_{K_1'}, \in)}\big(\{d_1(U_{e_1})\} \cup \vec{p}\big)\Big) \;\Longrightarrow\; e_1(s)\big(d_1(U_{e_1})\big) \neq d_1(U_{e_1}) \qquad (\text{`def_ordinal_forces_move`}),$$
   triggering the infinite single-band $\lhd_{\Gamma_1}^{(K_1)}$-chain of `LW-31` Theorem G7-3C.

---

## 4. Theorem G8-3C — Trapped-Orbit Conjugacy & First-Move Index `m_{\mathrm{tr}}`

**Theorem G8-3C (Plain `ZF + rBC(\lambda)`).**
*In the non-closed-$\Gamma$ branch ($\xi_0 < \Gamma$, where $L < e_0^2(\Gamma) < \cdots < \eta_\infty \le \Theta(V_{\xi_0}) < K$ and $d_0(\Theta(V_{\xi_0})) = e_0(\Theta(V_{\xi_0})) = \Theta(V_{\xi_0})$):*
1. *(Exact Iterate Conjugacy):* For every $m \ge 1$ and every $k < \omega$,
   $$q_{d_0}^k\big(e_0^m(\Gamma)\big) \;=\; e_0\Big(d_0^k\big(e_0^{m-1}(\Gamma)\big)\Big) \qquad (\text{`Wave37Gen8Cores.q_iterate_conj`}).$$
2. *(First-Move Index & Trapped $q_{d_0}$-Orbit):* Let $m_{\mathrm{tr}} := \min\{m \ge 1 : d_0(e_0^m(\Gamma)) > e_0^m(\Gamma)\} \in \{1, 2, \dots\} \cup \{\omega\}$. Then $q_{d_0}(e_0^m(\Gamma)) = e_0^m(\Gamma)$ for all $1 \le m \le m_{\mathrm{tr}}$; if $m_{\mathrm{tr}} < \omega$ (in particular if $m_{\mathrm{tr}} = 1$, i.e. $d_0(L) > L$), then $\{q_{d_0}^k(e_0^{m_{\mathrm{tr}}+1}(\Gamma)) : k < \omega\}$ is strictly increasing and trapped strictly below $\Theta(V_{\xi_0}) < K$ (`trapped_q_orbit_strict_bounded`, `first_move_transfer`), with its $\omega$-limit $e_0(\sup_k d_0^k(e_0^{m_{\mathrm{tr}}}(\Gamma))) \le \Theta(V_{\xi_0})$ fixed by both $e_0$ and $q_{d_0}$; if $m_{\mathrm{tr}} = \omega$, then $q_{d_0}$ fixes $e_0^m(\Gamma)$ for all $m < \omega$ and fixes $\eta_\infty$.
