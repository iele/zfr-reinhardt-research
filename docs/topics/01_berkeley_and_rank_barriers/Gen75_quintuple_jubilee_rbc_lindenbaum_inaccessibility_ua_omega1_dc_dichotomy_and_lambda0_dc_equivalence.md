# Research Note 385 (`LW-235`) — Wave 37 Gen-75 Track 3

**Version / Milestone:** `v1.70.0` · 75th Generation · 235th Structural Lemma (`LW-235`) · 385th Research Note  
**Artifact:** `Gen75Track3Cores.lean` (`namespace Wave37Gen75`, standalone, zero imports, `620` lines)  
**Verification (Lean `v4.36.0`):**
- `lean -DwarningAsError=true Gen75Track3Cores.lean` → exit `0` (zero warnings, zero errors)
- `Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂` → `total=109, bad=0` (`[]` axioms on every declaration)
- `leanchecker Gen75Track3Cores` → exit `0`

---

## 1. Zero-`DC` Cofinal Lindenbaum-Inaccessibility of $\lambda_0$ in $\mathrm{ZF} + \mathrm{rBC}(\lambda_0)$

**Formalized as:** `t3_zero_dc_fiber_injection_and_cofinal_lindenbaum_inaccessibility` (with helpers `t3_fiber_injection_from_surjection`, `t3_has_inj_of_surj_with_fiber_map`, and `T3PowerSetModel`).

- **Constructive Fiber Injection (`Θ(X) ≤ ℵ(P(X))`):** Given an extensional power-set model `T3PowerSetModel X` (`ext` + `comp`, zero `funext` and zero `propext`), any surjection $f : X \twoheadrightarrow \gamma$ with fiber assignment $F : \gamma \to \mathcal{P}(X)$ satisfying $x \in F(y) \iff f(x) = y$ is injective: if $F(y_1) = F(y_2)$, pick $x \in X$ with $f(x) = y_1$; then $x \in F(y_1) = F(y_2)$, so $f(x) = y_2$ and hence $y_1 = y_2$.
- **Cofinal Bound Below $\lambda_0$:** Applying `LW-232` ($\forall \alpha < \lambda_0,\, \exists \delta \in (\alpha, \lambda_0),\, \aleph(V_\alpha) < \delta < \lambda_0$) at $\alpha = \beta + 1 < \lambda_0$ (using limitness of $\lambda_0$) gives, with **zero `DC`**:
  $$\forall \beta < \lambda_0,\; \exists \delta \in (\beta + 1, \lambda_0),\quad \aleph(V_\beta) \le \Theta(V_\beta) \le \aleph(V_{\beta+1}) < \delta < \lambda_0.$$
- **Backward Contradiction:** If $V_\beta \twoheadrightarrow \lambda_0$, then $\lambda_0 < \Theta(V_\beta) < \lambda_0$, contradicting irreflexivity of $<$. Thus:
  $$\mathrm{ZF} + \mathrm{rBC}(\lambda_0) \vdash \forall \beta < \lambda_0,\; \neg(V_\beta \twoheadrightarrow \lambda_0).$$

---

## 2. Lévy Regularity, Regular $\mu_{\mathrm{DC}}$ Localization, and the Sharp $\omega_1\text{-DC}$ Dichotomy

**Formalized as:**
- `t3_levy_singular_dc_regularity_theorem`
- `t3_first_dc_failure_cardinal_regular_and_fixed_under_rbc_ua`
- `t3_sharp_omega1_dc_dichotomy_under_rbc_ua`

1. **Lévy's Singular-`DC` Regularity Theorem:** If $\mathrm{cf}(\mu) = \gamma < \mu$ (with cofinal bound sequence below $\mu$) and $\forall \nu < \mu,\, \nu\text{-DC}$, then $\gamma\text{-DC}$ together with $c(i)\text{-DC}$ at each stage assembles a $\mu$-chain, yielding $\mu\text{-DC}$.
2. **Regular First `DC`-Failure Cardinal $\mu_{\mathrm{DC}}$ Under $\mathrm{ZF} + \mathrm{DC} + \mathrm{rBC}(\lambda_0) + \mathrm{UA}$:**
   - By `LW-232`, $\aleph(V_{\omega+1})\text{-DC} \vdash \bot$, so the least `DC`-failure cardinal $\mu_{\mathrm{DC}}$ exists and satisfies $\omega_1 \le \mu_{\mathrm{DC}} \le \aleph(V_{\omega+1}) < \delta_0 < \lambda_0$.
   - If $\mathrm{cf}(\mu_{\mathrm{DC}}) < \mu_{\mathrm{DC}}$, Lévy's Regularity Theorem upgrades $\forall \nu < \mu_{\mathrm{DC}},\, \nu\text{-DC}$ to $\mu_{\mathrm{DC}}\text{-DC}$, contradiction. Hence $\mu_{\mathrm{DC}} = \mathrm{cf}(\mu_{\mathrm{DC}})$ is an **uncountable regular cardinal**.
   - Since $\mu_{\mathrm{DC}}$ is $0$-definable, every high $\mathrm{rBC}$ embedding $h$ ($\eta \ge \lambda_0 + 4$) satisfies $h(\mu_{\mathrm{DC}}) = \mu_{\mathrm{DC}}$.
3. **Sharp $\omega_1\text{-DC}$ vs. $(\omega_1 \hookrightarrow V_{\omega+1})$ Dichotomy:**
   Combining `LW-223` ($\neg\mathrm{WO}(V_{\omega+1})$) with Jech–Lévy at $\mu = \omega_1$ ($\omega_1\text{-DC} \vdash \mathrm{WO}(V_{\omega+1}) \lor (\omega_1 \hookrightarrow V_{\omega+1})$):
   - **(a)** If $\neg(\omega_1 \hookrightarrow V_{\omega+1})$ (Solovay/$\mathrm{AD}$-like regime, $\aleph(V_{\omega+1}) = \omega_1$), then $\neg\omega_1\text{-DC}$ and $\mu_{\mathrm{DC}} = \omega_1$.
   - **(b)** If $\omega_1\text{-DC}$ holds, then $\omega_1 \hookrightarrow V_{\omega+1}$ and $\omega_2 \le \aleph(V_{\omega+1}) < \delta_0$.

---

## 3. Automatic Upgrade $(< \lambda_0)\text{-DC} \iff \lambda_0\text{-DC}$, $|V_{\lambda_0}| = \lambda_0$, and $\aleph(\mathcal{P}(\lambda_0))\text{-DC}$ Refutation

**Formalized as:**
- `t3_automatic_lambda0_dc_upgrade_from_below_lambda0_dc`
- `t3_rank_stratified_bijection_and_v_lambda0_cardinality_boost`
- `t3_hartogs_powerset_lambda0_dc_refutation`
- `t3_lw235_master_synthesis_zero_dc_ua_and_lambda0_boost`

- **Exact Equivalence $(< \lambda_0)\text{-DC} \iff \lambda_0\text{-DC}$:** In Branch A ($\mathrm{cf}(\lambda_0) = \omega < \lambda_0$), applying Lévy's Singular-`DC` Regularity Theorem at $\mu = \lambda_0$ upgrades $(< \lambda_0)\text{-DC}$ directly to $\lambda_0\text{-DC}$ (and downward monotonicity gives the converse).
- **Rank-Stratified Cardinality Boost:** Given $\mathrm{WO}(V_{\lambda_0})$, $\forall \beta < \lambda_0,\, \aleph(V_\beta) < \lambda_0$, and the rank-stratified well-ordering $\prec_{\mathrm{rk}}$, antisymmetry yields $\mathrm{otp}(V_{\lambda_0}, \prec_{\mathrm{rk}}) = \lambda_0$ ($V_{\lambda_0} \cong \lambda_0$), $\aleph(V_{\lambda_0}) = \Theta(V_{\lambda_0}) = \lambda_0^+$, and $V_{\lambda_0+1} \cong \mathcal{P}(\lambda_0)$.
- **$\aleph(\mathcal{P}(\lambda_0))\text{-DC}$ Refutation:** Since $V_{\lambda_0+1} \cong \mathcal{P}(\lambda_0)$ identifies $\aleph(V_{\lambda_0+1}) = \aleph(\mathcal{P}(\lambda_0))$, transport along equality carries the `LW-232` refutation $\aleph(V_{\lambda_0+1})\text{-DC} \to \bot$ directly to $\mathrm{ZF} + \aleph(\mathcal{P}(\lambda_0))\text{-DC} + \mathrm{rBC}(\lambda_0) \vdash \bot$.
