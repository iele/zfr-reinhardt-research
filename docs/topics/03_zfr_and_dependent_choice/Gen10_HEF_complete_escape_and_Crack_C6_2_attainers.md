# Wave 37 Gen-10 (Track 1 / `LW-38`): Complete `r < s` Classification of the 2-Parameter `HEF(j)`-Shadow Algebra & Pure `ZF_2 + TR` `Crack C6-2` Shifted Attainer Closure

## 1. Scope & Provenance
- **Target Theory:** Pure `ZFR` / `ZF_2 + TR` (zero `AC`, zero `DC`, zero `CC`), closing the open $r < s$ escape gap of `LW-35` inside $\mathrm{HEF}(j) = N_\omega(j) \models \mathrm{ZF} + \neg\mathrm{AC}$ and executing `LW-25` **`Crack C6-2`** (`structural_lemmas.md` L253) on mutual application of $\Phi_\kappa$-attainers.
- **Lean 4 Verification:** All 9 theorems (`fj_shift_iter`, `shadow_app_regimeA_ne_shadow`, `shadow_app_regimeB_ne_shadow`, `shadow_app_regimeC_offdiag_ne_shadow`, `shadow_app_complete_escape_locus`, `attainer_mutual_app`, `attainer_rank_dichotomy`, `attainer_disjoint_fix_transfer`, `attainer_moves_shifted_measure`) verified with **strictly zero axioms** (`axioms = []`) in [`Wave37Gen10Cores.lean`](../../../lean/standalone_cores/Wave37Gen10Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` **PASS**).

## 2. Theorem 10.1A — Multi-Step `f_j`-Shift Law & Complete `(r, s, t) ∈ ω³` Escape / Collision Classification

**Lemma 10.1A-0 (`fj_shift_iter`, 0 axioms).**
*Iterating `Bonus R-1(1)` along $j_{u, u+d} = j_{u+d-1} \circ \cdots \circ j_u$ yields for all $u, d < \omega$ and $x \in \mathrm{HEF}(j)$:*
$$f_j\big(j_{u, u+d}(x)\big) \;=\; \begin{cases} f_j(x) & \text{if } u \ge f_j(x), \\ f_j(x) + d & \text{if } u < f_j(x). \end{cases}$$

**Theorem 10.1A-1 & 10.1A-2 (Pure `ZFR` / `ZF_2`, 0 axioms).**
*Let $j, k : V \prec V$ satisfy $k^+(j) = j$ ($r^* := f_j(\kappa_0(k)) < \omega$, $q^* := f_j(\lambda(k)) \le r^*$) with amenable shadows $\tilde{k}_r := j_{r,\omega}^+(k) : \mathrm{HEF}(j) \prec \mathrm{HEF}(j)$ ($r < \omega$). Writing $E_{r,s} := (j_{r,s}^+(k))^+(k)$ for $r < s$:*
1. *(Unconditional Escape in Regimes A, B, & Off-Diagonal C):* $\tilde{k}_r^+(\tilde{k}_s) \neq \tilde{k}_t$ holds unconditionally whenever:
   - **Regime $r \ge s$ (all $t < \omega$):** $\tilde{k}_r^+(\tilde{k}_s) = \widetilde{(k^+(k))}_s \neq \tilde{k}_t$ (`LW-35`);
   - **Regime A ($r^* \le r < s$, all $t < \omega$):** $\operatorname{crit}(E_{r,s}) = j_{r,s}(\kappa_1(k)) = \kappa_1(k) > \kappa_0(k)$ with $f_j(\operatorname{crit}(E_{r,s})) = r^*$, blocking $t \ge r^*$ via $\kappa_1 > \kappa_0$ and $t < r^*$ via $r^* + (s - t) > r^*$ (`shadow_app_regimeA_ne_shadow`);
   - **Regime B ($q^* \le r < r^*$, $r < s$, all $t < \omega$):** $\kappa_0(k) < j_{r,s}(\kappa_0(k)) < j_{r,s}(\lambda(k)) = \lambda(k)$ forces $\operatorname{crit}(E_{r,s}) = \kappa_0(k)$ while $m := \min\{n < \omega : \kappa_n(k) \ge j_{r,s}(\kappa_0(k))\} \ge 1$ satisfies $\kappa_m(E_{r,s}) = (j_{r,s}^+(k))(\kappa_m(k)) > \kappa_m(k)$, blocking all $t < \omega$ (`shadow_app_regimeB_ne_shadow`);
   - **Regime C Off-Diagonal ($r < q^*$, $r < s$, $\min(s, t) < r^*$, $t \neq s$):** $f_j$-shift $r^* + |s - t| > r^*$ blocks collision (`shadow_app_regimeC_offdiag_ne_shadow`).
2. *(Exact Surviving Collision Locus in $\omega^3$):* Consequently (`shadow_app_complete_escape_locus`),
   $$\tilde{k}_r^+(\tilde{k}_s) = \tilde{k}_t \;\Longrightarrow\; r < q^* \;\land\; r < s \;\land\; \Big((t = s < r^*) \;\lor\; (r^* \le s \land r^* \le t)\Big),$$
   equivalent at $b = \max(s, t)$ to the `higher-fixes-lower` global equation $(j_{r,b}^+(k))^+(j_{s,b}^+(k)) = j_{t,b}^+(k)$ (escaping `BANNED-75` because $\operatorname{crit}(j_{r,s}^+(k)) = j_{r,s}(\kappa_0(k)) > \lambda(k)$).

## 3. Theorem 10.1B — Shifted Mutual-Application Closure of `\Phi_\kappa`-Attainers (`Crack C6-2`, Pure `ZF_2 + TR`)

**Theorem 10.1B-1 & 10.1B-2 (Pure `ZF_2 + TR`, 0 axioms).**
*For any $\Phi_\kappa(\alpha)$-attainer $e'_1$ and $\Phi_\kappa(\beta)$-attainer $e'_2$ fixing $\mathcal{F}_{<\kappa}$ and $\kappa$ ($\operatorname{crit}(e'_1) = \alpha$, $\operatorname{crit}(e'_2) = \beta$, $\rho_\alpha(U_{e'_1}) = \Phi_\kappa(\alpha)$, $\rho_\beta(U_{e'_2}) = \Phi_\kappa(\beta)$):*
1. *(Shifted Attainer Closure):* $(e'_1)^+(e'_2)$ fixes $\mathcal{F}_{<\kappa}$ and $\kappa$, has $\operatorname{crit}((e'_1)^+(e'_2)) = e'_1(\beta)$, and satisfies $\rho_{e'_1(\beta)}(U_{(e'_1)^+(e'_2)}) = e'_1(\Phi_\kappa(\beta)) = \Phi_\kappa(e'_1(\beta))$, making $(e'_1)^+(e'_2)$ a **$\Phi_\kappa(e'_1(\beta))$-attainer** (`attainer_mutual_app` — never a $\Phi_\kappa(\theta)$-attainer when $\alpha = \beta = \theta$, since $e'_1(\theta) > \theta$).
2. *(Exact Rank Dichotomy):* $\Phi_\kappa(\beta) < \alpha \implies \Phi_\kappa(e'_1(\beta)) = \Phi_\kappa(\beta)$, whereas $\alpha \le \Phi_\kappa(\beta) < \lambda(e'_1) \implies \Phi_\kappa(e'_1(\beta)) > \Phi_\kappa(\beta)$ (`attainer_rank_dichotomy`).
3. *(Disjointness & Orbit Transfer):* $P_{\Phi_\kappa(\theta)} \cap \mathrm{Fix}_\kappa(e'_2) = \emptyset \implies e'_1(P_{\Phi_\kappa(\theta)}) \cap \mathrm{Fix}_\kappa((e'_1)^+(e'_2)) = \emptyset$ (`attainer_disjoint_fix_transfer`), and $e'_2(U) \neq U \implies ((e'_1)^+(e'_2))(e'_1(U)) \neq e'_1(U)$ (`attainer_moves_shifted_measure`); along the Laver power tower $e'_{(n)} = ((e')^+)^n(e')$, each $e'_{(n)}$ is a $\Phi_\kappa(\kappa_n(e'))$-attainer pushing $(e')^n(U)$ strictly up $\triangleleft_\kappa$ inside $\mathcal{U}_\emptyset(\kappa)$.
