# Wave 37 Gen-45 (`LW-143`): Backward Contradiction Attack on Goldberg's Weak-Choice Frontiers `KWP₁` & `OP` vs. `T₈` (Ultrafilter Non-Injection) & `T₉` (Linear-Order Orbit Rigidity)

**Module:** [`Wave37Gen45Cores.lean`](../../../lean/standalone_cores/Wave37Gen45Cores.lean) (Section 1, Theorems 1–8)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Backward Collision Results Against `KWP₁` ($Y \hookrightarrow \mathcal{P}(\gamma_0)$)

1. **Complete Elimination Below $\lambda$ (`kwp1_below_lambda_killed_by_rbc_derived_ultrafilter`):** Under `rBC(λ)`, derived $\kappa$-complete non-principal ultrafilters ($\gamma_0 < \kappa < \lambda$) collide head-on with `T₈` to kill every injection $Y \hookrightarrow \mathcal{P}(\gamma_0)$ for $\gamma_0 < \lambda$.
2. **Above-`crit` Intersection Recovery & Rank Lower Bound (`fixed_kwp1_injection_below_crit_forces_pointwise_fixity`, `crit_above_gamma0_recovers_fy_by_intersection`, `cantor_blocks_V_gamma_plus_2_into_P_gamma`, `kwp1_fixed_below_crit_kills_two_cycle`):** When $\operatorname{crit}(j) > \gamma_0$, $j(\xi) = \xi$ for all $\xi < \gamma_0$ forces $j(f)(j(y)) \cap \gamma_0 = f(y)$ even when $j(f) \neq f$ and $j(\gamma_0) > \gamma_0$ (and forces $j \upharpoonright Y = \mathrm{id}_Y$ whenever $j(f) = f$), while Cantor diagonalization blocks $V_{\gamma_0+2} \hookrightarrow \mathcal{P}(\gamma_0)$ ($\gamma_0(Y) \ge \operatorname{rank}(Y)$).

## 2. Backward Collision Results Against `OP` (Ordering Principle)

In any $j$-invariant strict total order $(Y, <_Y)$, every moved point $x \neq j(x)$ generates a strictly monotone ascending or descending $\omega$-orbit (`fixed_linear_order_monotone_orbit_ascent_or_descent`), eliminating all finite periodic cycles (`fixed_linear_order_forbids_orbit_reversal`) and forbidding $j(x) <_Y x$ on well-ordered subsets (`fixed_linear_order_descending_orbit_kills_wo`).
