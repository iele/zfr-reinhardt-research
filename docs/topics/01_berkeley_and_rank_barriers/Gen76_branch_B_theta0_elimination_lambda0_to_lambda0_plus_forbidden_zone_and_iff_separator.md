# Research Note (`LW-238`) — Wave 37 Gen-76 Track 3 (`v1.71.0-gen76`)

**Artifact:** `Gen76Track3Cores.lean` (`namespace Wave37Gen76`, standalone, zero imports, `518` lines)  
**Verification (Lean `v4.36.0`):**
- `lean -DwarningAsError=true Gen76Track3Cores.lean` → exit `0` (zero warnings, zero errors)
- `Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂` → `total=64, bad=0` (`[]` axioms on every declaration)
- `leanchecker Gen76Track3Cores` → exit `0`

---

## 1. Constructive Annulus-Patching, Elimination of $\alpha_{\mathrm{WO}} = \theta_0$, and Universal $\mu_{\mathrm{DC}} < \lambda_0$ in Trapped Branch B

**Formalized as:**
- `t3_acc_rec_annulus_patching_well_foundedness`
- `t3_limit_alpha_wo_refutes_cf_dc_and_eliminates_theta0`
- `t3_trapped_branch_b_universal_mu_dc_below_lambda0`

1. **`Acc.rec` Well-Foundedness on Ordinal-Indexed Disjoint Entry Annuli:** Using nested `Acc.rec` induction on `T3AnnulusEntry A` under the lexicographic order `T3AnnulusLt R_idx R_fib`, every annulus entry is accessible whenever the index order `R_idx` and each fiber order `R_fib i` are well-founded.
2. **Elimination of $\alpha_{\mathrm{WO}} = \theta_0$:** If $\alpha_{\mathrm{WO}}$ is a limit ordinal, transfinite annulus-patching gives $\neg\mathrm{cf}(\alpha_{\mathrm{WO}})\text{-DC}$, hence $\mu_{\mathrm{DC}} \le \mathrm{cf}(\alpha_{\mathrm{WO}}) \le \alpha_{\mathrm{WO}}$. Under $\mathrm{ZF} + \mathrm{DC} + \mathrm{rBC}(\lambda_0)$, $\omega_1 \le \mu_{\mathrm{DC}}$, which forces $\mathrm{cf}(\alpha_{\mathrm{WO}}) \neq \omega$ and eliminates $\alpha_{\mathrm{WO}} = \theta_0$ (since $\mathrm{cf}(\theta_0) = \omega$). Combined with $h_0(\alpha_{\mathrm{WO}}) = \alpha_{\mathrm{WO}}$ (excluding $[\delta_0, \theta_0)$) and `LW-229` ($\alpha_{\mathrm{WO}} \le \theta_0 + 1$), the entire interval $[\delta_0, \theta_0]$ is closed:
   $$\alpha_{\mathrm{WO}} < \delta_0 \;\lor\; \alpha_{\mathrm{WO}} = \theta_0 + 1.$$
3. **Universal $\mu_{\mathrm{DC}} < \lambda_0$ in Trapped Branch B:** Across all three remaining cases (`T3BranchBCase`: $\alpha_{\mathrm{WO}}$ limit $< \delta_0$; $\alpha_{\mathrm{WO}} = \beta + 1 < \delta_0$; or $\alpha_{\mathrm{WO}} = \theta_0 + 1 < \delta_1 < \lambda_0$ via a second $\mathrm{rBC}$ critical point $\delta_1$ and `LW-232`), together with Lévy regularity:
   $$\omega_1 \le \mu_{\mathrm{DC}} = \mathrm{cf}(\mu_{\mathrm{DC}}) < \lambda_0.$$

---

## 2. Singular-Cardinal Boost, the $[\lambda_0, \lambda_0^+)$ Forbidden Zone, and Exact `iff` Criterion

**Formalized as:**
- `t3_singular_cardinal_boost_below_lambda0_to_below_lambda0_plus`
- `t3_lambda0_to_lambda0_plus_forbidden_zone_for_mu_dc`
- `t3_exact_iff_regime_i_separator_mu_dc_gt_lambda0`

- **Transfinite Lévy Induction (`Acc.rec`):** Under Branch A ($\mathrm{cf}(\lambda_0) = \omega < \lambda_0$), every $\gamma \in [\lambda_0, \lambda_0^+)$ satisfies $\mathrm{cf}(\gamma) < \lambda_0$. `Acc.rec` induction on `<` upgrades $(< \lambda_0)\text{-DC}$ through $\lambda_0\text{-DC}$ to $(< \lambda_0^+)\text{-DC}$:
  $$(< \lambda_0)\text{-DC} \iff \lambda_0\text{-DC} \iff (< \lambda_0^+)\text{-DC}.$$
- **Forbidden Zone:** By minimality of $\mu_{\mathrm{DC}}$, $\mu_{\mathrm{DC}} \notin [\lambda_0, \lambda_0^+)$.
- **Exact Regime-I Separator:**
  $$\mu_{\mathrm{DC}} > \lambda_0 \iff \mu_{\mathrm{DC}} \ge \lambda_0^+ \iff (< \lambda_0)\text{-DC} \iff (< \lambda_0^+)\text{-DC},$$
  and $\mu_{\mathrm{DC}} > \lambda_0 \implies \neg(\mu_{\mathrm{DC}} < \lambda_0)$, killing Trapped Branch B.

---

## 3. Sharp $\lambda_0^+\text{-DC}$ vs. $(\lambda_0^+ \hookrightarrow \mathcal{P}(\lambda_0))$ Dichotomy in Regime I

**Formalized as:**
- `t3_sharp_lambda0_plus_dc_dichotomy_in_regime_i`
- `t3_lw238_master_synthesis_branch_b_forbidden_zone_and_dichotomy`

Combining $\neg\mathrm{WO}(\mathcal{P}(\lambda_0))$ (from $V_{\lambda_0+1} \cong \mathcal{P}(\lambda_0)$) with Jech–Lévy at $\mu = \lambda_0^+$ gives $\lambda_0^+ \le \mu_{\mathrm{DC}} = \mathrm{cf}(\mu_{\mathrm{DC}}) \le \aleph(\mathcal{P}(\lambda_0))$ and:
- **(a)** $\neg(\lambda_0^+ \hookrightarrow \mathcal{P}(\lambda_0)) \implies \neg\lambda_0^+\text{-DC} \land \mu_{\mathrm{DC}} = \lambda_0^+$.
- **(b)** $\lambda_0^+\text{-DC} \implies (\lambda_0^+ \hookrightarrow \mathcal{P}(\lambda_0)) \land \lambda_0^{++} \le \aleph(\mathcal{P}(\lambda_0))$.
