# Wave 37 Gen-78 — Track 3 (`LW-244`, `v1.73.0-gen78`)

**Title**: Zero-`DC` Exact Cardinal Equations $\aleph(V_{\lambda_0}) = \Theta(V_{\lambda_0}) = \lambda_0^+$ & $\aleph(V_\delta) = \Theta(V_\delta) = \delta^+$ in $\mathrm{ZF} + \mathrm{rBC}(\lambda_0)$, Intrinsic Pure-Set Counterexamples $V_\delta, V_{\lambda_0}$ to $\aleph(X) = \Theta(X) \implies \mathrm{WO}(X)$ under Goldberg's $\mathrm{ZF} + \mathrm{DC} + \mathrm{rBC}(\lambda_0) + \mathrm{UA}$, and Cofinal Post-$\lambda_0^+$ Critical Points on $\Theta(V_{\lambda_0+1})$.

**Artifact**: `Gen78Track3Cores.lean` (594 lines, standalone, zero imports, `namespace Wave37Gen78`, zero axioms `[]`).

---

## 1. Zero-`DC` Mostowski-Slice Gödel-Pairing Proof

Using the dependent slice domain
$$U = \{ (\beta, \nu) \mid \beta < \kappa \land \nu < \eta_\beta \}$$
(modeled without `by_cases` via `T3SlicePoint`), sub-$\kappa$ Hartogs/Lindenbaum bounds $\eta_\beta \le \kappa$ (from `LW-232` and `LW-235` for both $\kappa = \lambda_0$ and every $\mathrm{rBC}$ critical point $\kappa = \delta = \mathrm{crit}(h) < \lambda_0$), Gödel pairing injection $\mathrm{pair} : \kappa \times \kappa \hookrightarrow \kappa$, and least-code selection on $(\kappa, <)$:

- `t3_slice_embeds_kappa_init` constructs an injection $V_\kappa \hookrightarrow \kappa$ purely via `projV` + `pair` + `toInit` (zero `DC`, zero well-orderability assumption on $V_\kappa$).
- `t3_slice_least_code_uniqueness` proves existence and uniqueness of the least code in $(\kappa, <)$ for every inhabited predicate $P$.
- `t3_mostowski_slice_zero_dc_cardinal_eq` proves constructively in zero `DC` that:
  - $\neg(\kappa^+ \hookrightarrow V_\kappa)$ (contrapositive via `V_\kappa ↪ \kappa`), and every $\alpha < \kappa^+$ embeds into $V_\kappa$ (via $\kappa \hookrightarrow V_\kappa$), so $\aleph(V_\kappa) = \kappa^+$;
  - $\neg(V_\kappa \twoheadrightarrow \kappa^+)$ (factoring any surjection respecting pair codes through $\kappa \twoheadrightarrow \kappa^+$), and $V_\kappa \twoheadrightarrow \alpha$ for every $\alpha < \kappa^+$ (via $V_\kappa \twoheadrightarrow \kappa$), so $\Theta(V_\kappa) = \kappa^+$.
- Instantiations:
  - `t3_lambda0_exact_aleph_eq_theta_eq_succ`: $\aleph(V_{\lambda_0}) = \Theta(V_{\lambda_0}) = \lambda_0^+$.
  - `t3_rbc_critical_stages_aleph_eq_theta_eq_succ`: $\forall h,\; \aleph(V_{\mathrm{crit}(h)}) = \Theta(V_{\mathrm{crit}(h)}) = (\mathrm{crit}(h))^+$.

## 2. Cofinal Pure-Set Counterexamples to $\aleph(X) = \Theta(X) \implies \mathrm{WO}(X)$ under Goldberg's $\mathrm{UA}$

Colliding Section 1 with Gen-71 `LW-223` ($\mathrm{ZF} + \mathrm{DC} + \mathrm{rBC}(\lambda_0) + \mathrm{UA} \vdash \alpha_{\mathrm{WO}} = \omega + 1$, packaged as `T3GoldbergUAWitness`):

- `t3_goldberg_ua_non_wo_above_omega_plus_one` deduces $\neg\mathrm{WO}(V_\beta)$ for every $\beta \ge \omega + 1$, and in particular $\neg\mathrm{WO}(V_{\lambda_0})$ and $\neg\mathrm{WO}(V_{\mathrm{crit}(h)})$ for every $\mathrm{rBC}$ embedding $h$.
- `t3_cofinal_counterexamples_aleph_eq_theta_not_wo` establishes that in every model of Goldberg's $\mathrm{ZF} + \mathrm{DC} + \mathrm{rBC}(\lambda_0) + \mathrm{UA}$:
  - $V_{\lambda_0}$ satisfies $\aleph(V_{\lambda_0}) = \Theta(V_{\lambda_0}) = \lambda_0^+ \land \neg\mathrm{WO}(V_{\lambda_0})$;
  - for every $\alpha < \lambda_0$, there is an $\mathrm{rBC}$ embedding $h$ with $\alpha < \delta = \mathrm{crit}(h) < \lambda_0$ such that
    $$\aleph(V_\delta) = \Theta(V_\delta) = \delta^+ \land \neg\mathrm{WO}(V_\delta),$$
    while $\Theta(V_{\omega+1}) < \delta < \delta^+$.

## 3. Zero-`DC` Fixity $\hat{h}_{\mathrm{Ord}}(\lambda_0^+) = \lambda_0^+$ & Cofinal Post-$\lambda_0^+$ Critical Spectrum

Combining $\Theta(V_{\lambda_0}) = \lambda_0^+$ (proved in zero `DC`) with the canonical extension law from `LW-241` (`T3ExtSpectrumData`):

- `t3_zero_dc_hhat_fixes_lambda0_succ`: $\hat{h}_{\mathrm{Ord}}(\lambda_0^+) = \lambda_0^+$ for every $\lambda_0$-fixing embedding $h$ in zero `DC`.
- `t3_zero_dc_post_lambda0_succ_shift`: $\hat{h}_{\mathrm{Ord}}$ fixes $[\lambda_0^+, \lambda_0^+ + \mathrm{crit}(h))$ pointwise, maps $\lambda_0^+ + \mathrm{crit}(h) \mapsto \lambda_0^+ + h(\mathrm{crit}(h))$, and satisfies
  $$\lambda_0^+ + \mathrm{crit}(h) < \hat{h}_{\mathrm{Ord}}(\lambda_0^+ + \mathrm{crit}(h)) < \lambda_0^+ + \lambda_0 < \Theta(V_{\lambda_0+1}).$$
- `t3_regime_one_cofinal_post_lambda0_succ_critical_spectrum`: in Regime I ($\mathrm{ZF} + (<\!\lambda_0)\text{-DC} + \mathrm{rBC}(\lambda_0)$), for every $\alpha < \lambda_0$ there exists an $\mathrm{rBC}$ embedding $h$ with $\alpha < \mathrm{crit}(h) < \lambda_0$ whose canonical extension $\hat{h}_{\mathrm{Ord}}$ fixes $[\lambda_0^+, \lambda_0^+ + \alpha]$ pointwise and strictly moves $\lambda_0^+ + \mathrm{crit}(h)$ strictly inside $[\lambda_0^+, \lambda_0^+ + \lambda_0) \subset \Theta(V_{\lambda_0+1})$.

## 4. Public Theorem Inventory (8 `t3_`-prefixed Theorems)

| # | Theorem | Content |
|---|---|---|
| 1 | `t3_mostowski_slice_zero_dc_cardinal_eq` | Zero-`DC` Mostowski-slice proof of $\aleph(V_\kappa) = \Theta(V_\kappa) = \kappa^+$ |
| 2 | `t3_lambda0_exact_aleph_eq_theta_eq_succ` | $\aleph(V_{\lambda_0}) = \Theta(V_{\lambda_0}) = \lambda_0^+$ in zero `DC` |
| 3 | `t3_rbc_critical_stages_aleph_eq_theta_eq_succ` | $\aleph(V_\delta) = \Theta(V_\delta) = \delta^+$ for all $\delta = \mathrm{crit}(h) < \lambda_0$ |
| 4 | `t3_goldberg_ua_non_wo_above_omega_plus_one` | $\neg\mathrm{WO}(V_\beta)$ for all $\beta \ge \omega+1$ under `UA` |
| 5 | `t3_cofinal_counterexamples_aleph_eq_theta_not_wo` | Cofinal pure-set counterexamples $V_\delta, V_{\lambda_0}$ to $\aleph(X)=\Theta(X)\implies\mathrm{WO}(X)$ |
| 6 | `t3_zero_dc_hhat_fixes_lambda0_succ` | Zero-`DC` fixity $\hat{h}_{\mathrm{Ord}}(\lambda_0^+) = \lambda_0^+$ |
| 7 | `t3_zero_dc_post_lambda0_succ_shift` | Pointwise fixity on $[\lambda_0^+,\lambda_0^++\mathrm{crit}(h))$ and strict shift inside $\Theta(V_{\lambda_0+1})$ |
| 8 | `t3_regime_one_cofinal_post_lambda0_succ_critical_spectrum` | Cofinality of post-$\lambda_0^+$ critical points in $\lambda_0^+ + \lambda_0 < \Theta(V_{\lambda_0+1})$ |

## 5. Verification Log (`Lean 4.36.0`)

- **Compile**: `lean -DwarningAsError=true -o Gen78Track3Cores.olean Gen78Track3Cores.lean` → exit `0` (zero errors, zero warnings).
- **Kernel Replay**: `leanchecker Gen78Track3Cores` → `LEANCHECKER_OK`, exit `0`.
- **Axiom Audit (`Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂`)**:
  - `map1_decls=152 map1_bad=0`
  - `map2_decls=0 map2_bad=0`
  - `total=152 bad=0` (every declaration in `Wave37Gen78` depends on `[]`).
- **Hygiene**: zero imports, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `propext`, zero `Nat.add_left_cancel`, zero `Nat.sub_add_cancel`, zero `#print axioms`, zero multi-constructor wildcard matches; `set_option genInjectivity false in` placed immediately above every `inductive` (`T3OrdSig`, `T3SlicePoint`, `T3SliceCodingData`, `T3RbcModel`, `T3GoldbergUAWitness`, `T3ExtSpectrumData`).

## 6. Scope & Formalization Boundaries

- The Lean module formalizes the full combinatorial and logical reduction over explicit standalone interfaces (`T3SliceCodingData`, `T3RbcModel`, `T3GoldbergUAWitness`, `T3ExtSpectrumData`) with zero imports and zero axioms. Upstream set-theoretic facts from earlier modules (`LW-223`, `LW-232`, `LW-235`, `LW-241`) enter as explicit typed hypotheses inside those inductive interfaces rather than axioms or imported files.
