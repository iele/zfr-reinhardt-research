# Wave 44 Gen-127 (`LW-391`, `v2.22.0-gen127`) — Choice-Free Global-Well-Order Full-`V` Ultrapower Factor Kernel, `cf = κ_0` Strict Shift & `U_ω`-vs.-`U_{κ_0}` Ultrapower Bifurcation

**Role**: C — Zero-Wrapper Constructive Kernel Verifier on Top-Ceiling B (`ZFR + λ-DC`)
**Kernel**: `lean/standalone_cores/Wave44Gen127Cores.lean` (`namespace Wave44Gen127`, zero imports, strictly `[]` axioms, zero toy wrappers)

## 1. Choice-Free Global-Well-Order Skolem Łoś & Factor Embedding

- **`t3_choice_free_skolem_witness`**: Given a global least-witness selector `least_N : (N → Prop) → N` and an upward-closed filter `U`, any `U`-large existential `U (fun i => ∃ y, φ i y)` yields the explicit choice-free witness `fun i => least_N (fun y => φ i y)` satisfying `U (fun i => φ i (g i))`.
- **`t3_factor_order_embedding`**: Using `t3_lt_Ult` and `t3_eq_Ult`, trace collapse between `U` and `W` on `inN_fn` yields a strict-order and equality-preserving embedding from `(inN_fn, W)` into `(Idx → Ord, U)`.
- **`t3_internal_fn_dominated_on_F_kappa`**: Every internal function `g ∈ inN_fn` represented stagewise below $\kappa(\eta+1)$ on a tail of $F_\kappa$ satisfies $[g]_U < [\eta \mapsto \kappa(\eta+1)]_U$ for every $F_\kappa$-tail-extending upward-closed filter $U$.

## 2. Constructive `cf = κ_0` Strict Shift & Normal-Enumeration Jump

- **`t3_crit_cofinality_strictly_moved`**: From $\alpha = \sup_{\zeta < \kappa_0} c(\zeta)$, elementarity $c_{\mathrm{img}}(\zeta) = j_0(c(\zeta))$ below $\kappa_0 = \operatorname{crit}(j_0)$, inflation $c(\zeta) \le j_0(c(\zeta))$, monotonicity $c_{\mathrm{img}}(\zeta) \le c_{\mathrm{img}}(\kappa_0)$, and $c_{\mathrm{img}}(\kappa_0) < j_0(\alpha)$, we obtain $\alpha < j_0(\alpha)$ and hence $j_0(\alpha) \neq \alpha$.
- **`t3_normal_enum_fixed_club_jump`**: For $\eta \in E \cap S_{\kappa_0}^\delta$ ($\eta_{\mathrm{enum}}(\eta) = \eta$ and $\eta < j_0(\eta)$):
  $$\kappa(\eta+1) < \kappa(\eta_{\mathrm{enum}}(\eta+1)) = \eta_{\mathrm{enum}}(\eta+1) \le \eta_{\mathrm{enum}}(j_0(\eta)) = j_0(\eta_{\mathrm{enum}}(\eta)) = j_0(\eta).$$

## 3. Master Ultrapower Bifurcation (`t3_ultrapower_bifurcation_U_omega_vs_U_kappa0`)

Combining Parts I and II establishes simultaneously:
1. **Under $U_\omega$** (concentrating on $C_0 = \{\eta < \delta : j_0(\eta) = \eta\}$):
   $$[j_0]_{U_\omega} = [\mathrm{id}]_{U_\omega} < [\eta \mapsto \kappa(\eta+1)]_{U_\omega}.$$
2. **Under $U_{\kappa_0}$** (concentrating on $E \cap S_{\kappa_0}^\delta$): for every internal $g \in \mathrm{inN\_fn}$,
   $$[g]_{U_{\kappa_0}} < [\eta \mapsto \kappa(\eta+1)]_{U_{\kappa_0}} < [j_0]_{U_{\kappa_0}}.$$

## 4. Verification Summary

- Toolchain: Lean 4 `v4.36.0` (`-DwarningAsError=true`), `leanchecker`, and `MetaM` `Lean.collectAxioms` across `env.constants.map₁` & `map₂`.
- Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrappers.
