# Wave 37 Gen-42 (`LW-135`): Exact `M₂` Regime I Escape-vs.-Collapse Boundary & Virtual / Generic Ultrapower / Reverse-Forcing Cores

**Module:** [`Wave37Gen42Cores.lean`](../../../lean/standalone_cores/Wave37Gen42Cores.lean) (Section 2, Theorems 9–16)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Mainline $M_2 = \mathcal{L}_3[i \upharpoonright V_{\lambda+4}]$ Escape-vs.-Collapse Boundary

Following `LW-129` and `LW-132` (zero-`DC` disjoint non-empty subfibers $\langle F_n : n < \omega \rangle \subseteq \mathcal{F}_3(k_0)$ with cofinal least-moved-index spectrum $\delta[\mathcal{F}_3(k_0)] \subseteq \theta_{\lambda+2}$), we establish the exact necessary-and-sufficient threshold separating Hartogs/$\Theta(V_{\lambda+1})$ collapse from $M_2$'s structural survival:

1. **Collapse Threshold (`regime1_v1_coded_surjective_delta_spectrum_kills_m2`):** If a $V_{\lambda+1}$-indexed subfamily $\Phi : V_{\lambda+1} \to \mathcal{F}_3(k_0)$ achieved a rank-collapsible $\delta$-spectrum covering $[0, \theta_{\lambda+2})$, then $\mathrm{collapse} \circ \delta \circ \Phi : V_{\lambda+1} \twoheadrightarrow \theta_{\lambda+2}$ contradicts $\Theta(V_{\lambda+1})^{M_2} = \theta_{\lambda+2}$ in 4 lines of pure `ZF`.
2. **Dual Escape Hatches (`regime1_v3_coding_and_lacunary_gaps_evade_theta2_collapse`):** Regime I evades that contradiction via two independent mechanisms: (a) $\mathcal{F}_3(k_0) \subseteq \mathcal{E}(V_{\lambda+3})$ is surjected from $V_{\lambda+3}$ ($\Theta_3 > \theta_{\lambda+2}$) rather than $V_{\lambda+1}$, and (b) cofinality in $\theta_{\lambda+2}$ does not imply order-type $\theta_{\lambda+2}$ when the spectrum is lacunary ($\operatorname{cf}^{M_2}(\theta_{\lambda+2}) < \theta_{\lambda+2}$).

## 2. Chapter 7 Convergence Audit (17 of 23 Original Notes Audited, Only 6 Left!)

We audited [`virtual_and_generic_reinhardt_berkeley_embeddings.md`](virtual_and_generic_reinhardt_berkeley_embeddings.md), [`generic_ultrapowers_foreman_duality_and_omega_logic.md`](generic_ultrapowers_foreman_duality_and_omega_logic.md), and [`reverse_forcing_derived_model_and_baire_obstructions.md`](reverse_forcing_derived_model_and_baire_obstructions.md) in full, formalizing `virt_surjection_below_crit_impossible`, `virt_generic_suzuki_fixed_beta_kills_crit`, `generic_ult_measurable_hartogs_ceiling`, `generic_ult_extensionality_implies_ae_choice`, `reverse_forcing_apter_sargsyan_fixed_point`, and `reverse_forcing_singular_refutes_round_bracket_pair`.
