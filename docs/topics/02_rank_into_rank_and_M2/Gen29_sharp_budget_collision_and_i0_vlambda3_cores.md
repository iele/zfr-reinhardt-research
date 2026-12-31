# Wave 37 Gen-29 (Track 2 / `LW-96`): Bonus R-2 Sharp-Budget Collision `\Theta_B < \theta_{\lambda+2} < \theta_{\lambda+3}`, Choiceless Non-WO Ulam Matrix, & `I_0 \to V_{\lambda+3}` Boundary Hierarchy Cores

## 1. Bonus R-2 Sharp-Budget Collision & Uniform Selector Injectivity

1. **Stone-Density Budget Shortfall Below `\theta_{\lambda+3}` (`theta_budget_strictly_below_theta3`):**
   Every $B \in V_{\lambda+2}$ satisfies $\Theta_B < \theta_{\lambda+2} < \Theta_2^{(\emptyset)} < \theta_{\lambda+3}$, whereas $\mathrm{Fix}(J'_{k_0}) \cap \theta_{\lambda+3}$ is unconditionally cofinal in $\theta_{\lambda+3}$ (zero `AC_ω`, `LW-23` Bonus R-2(a)). Hence no single $\Theta_B$ Stone-density budget covers $\mathrm{Fix}(J'_{k_0}) \cap \theta_{\lambda+3}$.
2. **Selector Injectivity (`selector_R_alpha_is_injective`):**
   Any assignment $R : S \to \mathrm{PWO}(V_{\lambda+2}) \subseteq V_{\lambda+3}$ with $\operatorname{otp}(R_\alpha) = \alpha$ is strictly injective, isolating the absence of canonical choice across infinite $S$ in pure-`ZF` $M_2$ (and framing the `M_2 + λ-DC` $\mathsf{AC}_\lambda$ slice test for $\operatorname{otp}(S) \le \lambda$).

## 2. Local `V_{\lambda+3}` Kunen-Substitute Obstructions & `I_0 \to V_{\lambda+3}` Boundary Cores

Auditing [`local_Vlambda3_kunen_substitute_obstructions.md`](local_Vlambda3_kunen_substitute_obstructions.md) and [`i0_to_vlambda3_boundary_hierarchy.md`](i0_to_vlambda3_boundary_hierarchy.md):

- **Choiceless Non-WO Ulam Matrix & Witness Escape (`ulam_matrix_no_unbounded_complete_uf`, `derived_uf_witness_escape_kills_completeness`):**
  Rules out any $Y$-complete $\Theta(Y)$-unbounded ultrafilter via Ulam disjointness without Choice, and proves any witness escaping $j[Y]$ destroys $Y$-completeness of derived ultrafilters.
- **No Singularization Without Collapse, Measurable-Successor Injection Block, & Odd-Rank Periodicity Crash (`no_singularization_without_collapse`, `measurable_succ_blocks_powerset_inj`, `odd_rank_definability_blocks_preservation`):**
  Verifies that singularizing $(\lambda^+)^M$ without collapsing $\nu$ yields $\lambda \times \lambda \twoheadrightarrow \nu$, any $\lambda^+$-complete nonprincipal ultrafilter on $\nu$ blocks $\nu \hookrightarrow \mathcal{P}(\lambda)$, and parameter-definability of $k : V_{\lambda+3}^M \prec V_{\lambda+3}^M$ crashes against $L(V_{\lambda+2}^W) \models \neg\exists k : V_{\lambda+3}^W \prec_{\Sigma_1} V_{\lambda+3}^W$.

## 3. Lean 4 Kernel Verification

All 7 theorems in `Wave37Gen29.Track2` ([`Wave37Gen29Cores.lean`](../../../lean/standalone_cores/Wave37Gen29Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
