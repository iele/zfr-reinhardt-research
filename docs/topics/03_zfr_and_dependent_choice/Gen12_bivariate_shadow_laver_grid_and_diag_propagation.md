# Wave 37 Gen-12 (Track 1 / `LW-44`): Bivariate Shadow Laver Grid Injection `\omega \times \omega \hookrightarrow \mathrm{End}_\prec(\mathrm{HEF}(j))`, 4-Parameter Application Law, & `D(k)` Diagonal Propagation in Pure `ZFR`

## 1. Scope & Provenance
- **Target Theory:** Pure first-order `ZFR` (`ZF(j)` with nontrivial $j : V \prec V$, critical sequence $\kappa_n(j)$, supremum $\lambda(j)$, eventual-fixity inner model $\mathrm{HEF}(j) = N_\omega(j)$; zero `AC`, zero `DC_\omega`, zero `CC`).
- **Lean 4 Verification:** All 7 algebraic cores (`bivariate_shadow_grid_injective`, `bivariate_app_ge`, `bivariate_app_lt`, `laver_tower_non_fixing`, `diag_locus_fixes_tower`, `diag_locus_laver_tower_invariant`, `diag_locus_composition_law`) verified with **strictly zero axioms** (`axioms = []`) in [`Wave37Gen12Cores.lean`](../../../lean/standalone_cores/Wave37Gen12Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` **PASS**).

## 2. Theorem 12.1A-1 — Bivariate Shadow Laver Grid Injection `\omega \times \omega \hookrightarrow \mathrm{End}_\prec(\mathrm{HEF}(j))`

Let $k : V \prec V$ satisfy $k^+(j) = j$ ($\operatorname{crit}(k) = \kappa_0(k) > \lambda(j)$, $q^* := f_j(\lambda(k)) \le r^* := f_j(\kappa_0(k)) < \omega$), let $k_{(0)} := k$, $k_{(m+1)} := k^+(k_{(m)})$ be its global Laver power tower ($\operatorname{crit}(k_{(m)}) = \kappa_m(k)$ strictly increasing, $k_{(m)}^+(j) = j$, and $f_j(\kappa_m(k)) = r^*$ constant by `LW-35`), and define the bivariate amenable shadow grid inside $\mathrm{HEF}(j)$:
$$\widetilde{(k_{(m)})}_s \;:=\; j_{s,\omega}^+(k_{(m)}) \;\in\; \mathrm{End}_\prec(\mathrm{HEF}(j)) \qquad (m, s < \omega).$$

**Theorem 12.1A-1 (`bivariate_shadow_grid_injective`, Pure `ZFR`, 0 axioms).**
*For all $m, s, n, t < \omega$, $\widetilde{(k_{(m)})}_s = \widetilde{(k_{(n)})}_t \iff (m = n \land s = t)$. Hence $(m, s) \mapsto \widetilde{(k_{(m)})}_s$ is an explicit choice-free injection $\omega \times \omega \hookrightarrow \mathrm{End}_\prec(\mathrm{HEF}(j))$.*

*Proof.*
1. **Same stratum ($s = t$):** Injectivity of $j_{s,\omega}^+$ gives $k_{(m)} = k_{(n)}$, and $\kappa_m(k) < \kappa_n(k)$ ($m < n$) forces $m = n$.
2. **Low-stratum split ($u := \min(s, t) < r^*$, $u < v := \max(s, t)$):** Lifting $\widetilde{(k_{(p)})}_u = \widetilde{(k_{(q)})}_v$ along $j_{v,\omega}^+$ yields $j_{u,v}^+(k_{(p)}) = k_{(q)}$. Taking critical points and applying `LW-38` (`fj_shift_iter`) to $u < r^* = f_j(\kappa_p(k))$ gives $f_j(\operatorname{crit}(j_{u,v}^+(k_{(p)}))) = r^* + (v - u) > r^* = f_j(\kappa_q(k))$, contradiction.
3. **High-stratum cross-tower split ($r^* \le u < v$, $p \neq q$):** Since $u, v \ge r^* = f_j(\kappa_m(k))$, $\operatorname{crit}(\widetilde{(k_{(p)})}_u) = \kappa_p(k) \neq \kappa_q(k) = \operatorname{crit}(\widetilde{(k_{(q)})}_v)$.
4. **High-stratum same-tower split ($r^* \le u < v$, $p = q$):** Since $\operatorname{crit}(j_{u,v}) = \kappa_u(j) < \lambda(j) < \kappa_p(k)$, `BANNED-75` Theorem 1.1(2) separates $\widetilde{(k_{(p)})}_u \upharpoonright V_{\kappa_p(k)+1}^{\mathrm{HEF}(j)} \neq \widetilde{(k_{(p)})}_v \upharpoonright V_{\kappa_p(k)+1}^{\mathrm{HEF}(j)}$. $\square$

## 3. Theorems 12.1B-1 & 12.1B-2 — 4-Parameter Mutual-Application Law, Laver-Tower Non-Fixing, & `D(k)` Diagonal Propagation

**Theorem 12.1B-1 (`bivariate_app_ge`, `bivariate_app_lt`, `laver_tower_non_fixing`, Pure `ZFR`, 0 axioms).**
1. *(4-Parameter Closed Form):* For all $m, n, r, s < \omega$:
   $$\widetilde{(k_{(m)})}_r^+\big(\widetilde{(k_{(n)})}_s\big) = \begin{cases} \widetilde{\big(k_{(m)}^+(k_{(n)})\big)}_s & \text{if } r \ge s, \\[4pt] \widetilde{\big((j_{r,s}^+(k_{(m)}))^+(k_{(n)})\big)}_s & \text{if } r < s. \end{cases}$$
2. *(Universal Laver-Tower Non-Fixing):* Across **all** $m, n < \omega$, $k_{(m)}^+(k_{(n)}) \neq k_{(n)}$ — separated at $\kappa_0(k_{(m)}^+(k_{(n)})) = k_{(m)}(\kappa_n(k)) > \kappa_n(k)$ when $m \le n$, and at $\kappa_{m-n}(k_{(m)}^+(k_{(n)})) = k_{(m)}(\kappa_m(k)) = \kappa_{m+1}(k) > \kappa_m(k)$ when $m > n$. Consequently, for all $r \ge s$ and $m, n, t < \omega$, $\widetilde{(k_{(m)})}_r^+(\widetilde{(k_{(n)})}_s) \neq \widetilde{(k_{(n)})}_t$.

**Theorem 12.1B-2 (`diag_locus_fixes_tower`, `diag_locus_laver_tower_invariant`, `diag_locus_composition_law`, Pure `ZFR`, 0 axioms).**
*For the surviving 2D diagonal collision locus $D(k) := \{(r, s) \in \omega^2 : r < q^* \land r < s \land (j_{r,s}^+(k))^+(k) = k\}$ of `LW-41`:*
1. *(Tower Fixity Propagation):* $(r, s) \in D(k) \implies \forall n < \omega,\, (j_{r,s}^+(k))^+(k_{(n)}) = k_{(n)}$, i.e., $\widetilde{k}_r^+(\widetilde{(k_{(n)})}_s) = \widetilde{(k_{(n)})}_s$ across the entire Laver power tower.
2. *(Laver-Tower Invariance):* By elementarity of $k^+$ fixing $j_{r,s}$, $(r, s) \in D(k) \iff (r, s) \in D(k_{(n)})$ for every $n < \omega$.
3. *(3-Stratum Left-Absorption Lattice Law):* If $u < r < s$ with $(u, r) \in D(k)$ and $(r, s) \in D(k)$, let $e_1 := j_{r,s}^+(k)$ and $e_2 := j_{u,s}^+(k) = j_{r,s}^+(j_{u,r}^+(k))$. Lifting $(u, r) \in D(k)$ along $j_{r,s}^+$ gives $e_2^+(e_1) = e_1$, and left-distributivity with $e_1^+(k) = k$ forces **$e_1^+(e_2^+(k)) = e_2^+(k)$** (a mutual fixed-point pair when $(u, s) \in D(k)$ as well).
