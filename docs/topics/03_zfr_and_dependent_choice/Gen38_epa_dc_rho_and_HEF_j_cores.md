# Wave 37 Gen-38 (`LW-122`): Embedding Uniqueness / EPA, `DC_ρ` Super-Reinhardt Threshold, & `HEF(j)` Eventual-Fixity Inner Model Cores

**Module:** [`Wave37Gen38Cores.lean`](../../../lean/standalone_cores/Wave37Gen38Cores.lean) (Section 1, Theorems 1–8)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Scope & Chapter 3 Audit Results (3 of Final 6 Notes Audited; Only 3 Left!)

This note completes the full choiceless/Łoś-free audit and zero-axiom formalization of three Chapter 3 main notes:

1. [`uniqueness_of_embeddings_and_epa.md`](uniqueness_of_embeddings_and_epa.md):
   - **Verdict:** `CLEANLY DEAD` as a pure-`ZFR` inconsistency route.
   - **Verified Theorems:** Woodin Thm 3.4 / Goldberg `GeneralizationsOfUA` Lem 2.2 least-disagreement kill (`woodin_min_disagreement_kill`) and pure-`ZFR` extensional almost-ultrapower recovery $x = j(f_x)(a_\beta)$ for $x \subseteq V_\beta$ at any fixed point $j(\beta) = \beta$ (`almost_ultrapower_recovery`).
   - **Scope Boundary:** Choiceless substitutes for $\lambda_j(a)$ hit the Continuity-vs-Powerset Dichotomy; `GeneralizationsOfUA` Thm 2.3 refutes `EPA` (already refuted under `ZFR + λ-DC`).
2. [`dc_rho_threshold_and_super_reinhardt.md`](dc_rho_threshold_and_super_reinhardt.md):
   - **Verdict:** `CLEANLY DEAD` below the known `λ^+-DC` cliff.
   - **Verified Theorems:** Constructive `DC_ρ(X)` Hartogs dichotomy (`dc_rho_hartogs_dichotomy`), 5-line ladder-vs-normal-measure kill at $\rho \ge \delta_0$ via `isSup` congruence and uniqueness (`ladder_vs_normal_measure_kill`), and Wall 2 product-factorization recovery of $g_G$ from $g_H \upharpoonright j[\rho]$ (`product_factorization_lift_kill`).
   - **Scope Boundary:** $\mathsf{DC}_\rho({}^\omega\rho) \nRightarrow \mathsf{AC}_\rho(\mathcal{P}(\rho))$ (Prop 1.1(4)); pushing $\rho$ down to $\lambda^+$ in Thm 1.4 uses $\mathsf{AC}_{<\kappa_0}$ to exclude $\omega < \operatorname{cf}(\lambda^+) < \kappa_0$.
3. [`eventual_fixity_inner_model_HEF_j.md`](eventual_fixity_inner_model_HEF_j.md):
   - **Verdict:** `CLEANLY DEAD` (calibrates cleanly inside $L(V_{\lambda+1})$ and $M_2$).
   - **Verified Theorems:** Pure-`ZFR` ordinal inclusion $\mathrm{Ord} \subseteq \mathrm{EF}(j)$ (`hef_ord_inclusion`), non-amenability witness $\forall n \in \omega,\, j_n(j_0[\lambda]) \neq j_0[\lambda]$ showing $j_0[\lambda] \notin \mathrm{HEF}(j)$ (`hef_non_amenability_witness`), and failure of simultaneous self-elementarity on $\mathrm{HEF}^{\mathrm{SR}}_\kappa$ via $V_{\kappa+1}$ and $e_0[\lambda_\kappa]$ (`hef_sr_no_simultaneous_elem`).
