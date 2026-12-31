# Wave 37 Gen-9 (Track 1 / `LW-25` `Crack C6-1`): Exact 2-Parameter `HEF(j)`-Shadow Mutual-Application Algebra & Stage-0 Fixity Laver-Tower Constancy

## 1. Scope & Provenance
- **Target Theory:** Pure `ZFR` / `ZF_2` (zero `AC`, zero `DC`, zero `CC`), executing the unexecuted Gen-6 directive **`Crack C6-1`** from `LW-25` (`structural_lemmas.md` L253) inside the eventual-fixity inner model $\mathrm{HEF}(j) = N_\omega(j) \models \mathrm{ZF} + \neg\mathrm{AC}$.
- **Lean 4 Verification:** All 5 algebraic cores (`shadow_app_ge`, `shadow_app_lt`, `shadow_app_ge_ne_shadow`, `fix_iff_of_commuting_inj`, `rstar_and_m0_const_on_laver_tower`) verified with **strictly zero axioms** (`axioms = []`) in [`Wave37Gen9Cores.lean`](../../../lean/standalone_cores/Wave37Gen9Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` **PASS**).

---

## 2. Theorem 9.1A — Exact 2-Parameter Mutual-Application Algebra `\tilde{k}_r^+(\tilde{k}_s)` in `\mathrm{HEF}(j)`

**Theorem 9.1A-1 & 9.1A-2 (Pure `ZFR` / `ZF_2`).**
*Let $j, k : V \prec V$ satisfy $k^+(j) = j$ ($\operatorname{crit}(k) = \kappa_0(k) > \lambda(j)$, $r^* := f_j(\kappa_0(k)) < \omega$, $q^* := f_j(\lambda(k)) \le r^*$), and let $\tilde{k}_r := j_{r, \omega}^+(k) : \mathrm{HEF}(j) \prec \mathrm{HEF}(j)$ ($r < \omega$) be the amenable shadows of $k$. Since each $\tilde{k}_s$ is amenable to $\mathrm{HEF}(j)$, $\tilde{k}_r^+(\tilde{k}_s) := \bigcup_{\alpha \in \mathrm{Ord}} \tilde{k}_r(\tilde{k}_s \upharpoonright V_\alpha^{\mathrm{HEF}(j)}) : \mathrm{HEF}(j) \prec \mathrm{HEF}(j)$ is a well-defined amenable self-embedding for every $(r, s) \in \omega \times \omega$, satisfying:*
1. *(Master 2-Parameter Closed Form):*
   $$\tilde{k}_r^+(\tilde{k}_s) \;=\; \begin{cases} \widetilde{\big(k^+(k)\big)}_s & \text{if } r \ge s \quad (\text{completely independent of } r,\text{ `shadow_app_ge`}), \\[4pt] \widetilde{\big((j_{r, s}^+(k))^+(k)\big)}_s & \text{if } r < s \quad (\text{`shadow_app_lt`}). \end{cases}$$
2. *(Strict Escape from the 1-Parameter Shadow Family):* For **all** $r, s, t < \omega$ with $r \ge s$,
   $$\tilde{k}_r^+(\tilde{k}_s) \;\neq\; \tilde{k}_t \qquad (\text{`Wave37Gen9Cores.shadow_app_ge_ne_shadow`}).$$
3. *(2-Parameter Critical-Point Spectrum):*
   - For $r \ge s$: $\operatorname{crit}(\tilde{k}_r^+(\tilde{k}_s)) = j_{s, \omega}(\kappa_1(k)) = \kappa_1(\tilde{k}_s) > \operatorname{crit}(\tilde{k}_s)$ and $\lambda(\tilde{k}_r^+(\tilde{k}_s)) = \lambda(\tilde{k}_s)$.
   - For $r < s$: $\operatorname{crit}(\tilde{k}_r^+(\tilde{k}_s)) = \tilde{k}_r(\operatorname{crit}(\tilde{k}_s))$; in particular, whenever $r < r^* \le s$, $\operatorname{crit}(\tilde{k}_r^+(\tilde{k}_s)) = \kappa_0(k) = \operatorname{crit}(\tilde{k}_s)$.

*Proof.* Along the cofinal class $j_{s, \omega}[\mathrm{Ord}] \subseteq \mathrm{Ord}$, $y_{\alpha_0} := \tilde{k}_s \upharpoonright V_{j_{s,\omega}(\alpha_0)}^{\mathrm{HEF}(j)} = j_{s,\omega}(k \upharpoonright V_{\alpha_0}) \in \operatorname{ran}(j_{s,\omega})$ has $f_j(y_{\alpha_0}) \le s$. When $r \ge s$, `LW-25`(2)(c) gives $\tilde{k}_r(y_{\alpha_0}) = k(y_{\alpha_0}) = k(j_{s,\omega}(k \upharpoonright V_{\alpha_0})) = j_{s,\omega}(k^+(k) \upharpoonright V_{k(\alpha_0)})$ (since $k \circ j_{s,\omega} = j_{s,\omega} \circ k$), yielding $\widetilde{(k^+(k))}_s$. When $r < s$, $\tilde{k}_r = j_{s,\omega}^+(j_{r,s}^+(k))$ (`Theorem T2-5(2)(a)`) yields $\widetilde{((j_{r,s}^+(k))^+(k))}_s$. If $\widetilde{(k^+(k))}_s = \tilde{k}_t$, lifting to $b = \max(s, t)$ gives $j_{s,b}^+(k^+(k)) = j_{t,b}^+(k)$: $t = s$ contradicts $\kappa_1(k) > \kappa_0(k)$; $t > s$ contradicts $j_{s,t}(\kappa_1(k)) \ge \kappa_1(k) > \kappa_0(k)$; $t < s$ forces $\kappa_1(k) = j_{t,s}(\kappa_0(k))$, which either equals $\kappa_0(k)$ (if fixed by $j_t$) or has $f_j > r^* = f_j(\kappa_1(k))$ (`Bonus R-1(1)`), contradiction. $\blacksquare$

---

## 3. Theorem 9.1B — Stage-0 Fixity Constancy Across Global 3-Chains & Laver Power Towers

**Theorem 9.1B-1 (Pure `ZFR` / `ZF_2 + TR`).**
*Under `LW-25`(2)(b) Stage-0 Fixity ($\forall W \in T_0,\, j_0(W) = W$, forcing $d_j = f_j$ on $T_\infty$ and $m_0(e) = r^*(e)$) and a global 3-chain $i^+(j) = j, i^+(k) = k, k^+(j) = j$ fixing $\Gamma'$:*
1. $f_j(i(x)) = f_j(x)$ for every $x \in \mathrm{HEF}(j)$ (`fix_iff_of_commuting_inj`).
2. Across the entire Laver power tower $k_{(n)} := (k^+)^n(k)$ ($n < \omega$),
   $$r^*(k_{(n)}) = r^*(k), \qquad q^*(k_{(n)}) = q^*(k), \qquad m_0(k_{(n)}) = m_0(k) \qquad (\text{`rstar_and_m0_const_on_laver_tower`}),$$
   and $\tilde{k}_r^+(\widetilde{(k_{(n)})}_s) = \widetilde{(k_{(n+1)})}_s$ for all $r \ge s$ and all $n < \omega$.
