# Wave 37 Gen-50 — Track 3 (`LW-160`, 50th Gen & 160th Live Weapon Jubilee!) Research Note

**Scope:** Strictly plain `ZF + rBC(λ₀)` (zero `AC`, `DC`, `SR`, `TR`, `ZFR`).
**Lean Module:** `Gen50Track3Cores.lean` (`namespace Wave37Gen50`, Lean `v4.36.0`, zero imports, zero `structure`, zero `inductive`, zero `omega`, zero `by_cases`, zero `Classical`, zero `Nat.add_left_cancel`, zero `sorry`).
**Literature Calibration:** `ZF + DC + rBC(λ)` and `ZFR + λ-DC` remain **OPEN** in the literature.

## Summary of Verified Theorems (8/8 Pure `ZF`, Zero Axioms)

1. **`supercompact_derived_measure_is_boolean_ultrafilter_on_P_X_zero_dc`**
   For any set $X \in V$, $\mathcal{U}_{h,X}(\mathcal{A}) :\iff h[X] \in h(\mathcal{A})$ is a proper, upward-closed, intersection-closed Boolean ultrafilter on $\mathcal{P}(X)$.
2. **`supercompact_derived_measure_is_fine_on_X_zero_dc`**
   For every $x \in X$, $h(x) \in h[X]$ yields $\{P \subseteq X : x \in P\} \in \mathcal{U}_{h,X}$ (**fineness**).
3. **`supercompact_derived_measure_is_true_V_kappa_complete_zero_dc`**
   True $V$-$\kappa$-completeness over arbitrarily large $X$ for every $\gamma' < \kappa = \operatorname{crit}(h)$ and $\mathcal{Z} : \gamma' \to \mathcal{P}(\mathcal{P}(X))$ in $V$.
4. **`supercompact_derived_measure_is_X_normal_under_diagonal_intersection_zero_dc`**
   True $X$-diagonal normality: $\Delta_X(\mathcal{A}) := \{P \subseteq X : \forall x \in P,\, P \in \mathcal{A}(x)\} \in \mathcal{U}_{h,X}$ whenever $\forall x \in X,\, \mathcal{A}(x) \in \mathcal{U}_{h,X}$ (zero `DC`, zero `AC`).
5. **`choiceless_fodor_regressive_map_on_P_X_stabilizes_on_measure_one_zero_dc`**
   Choiceless Fodor's Lemma on $\mathcal{P}(X)$: any regressive map $f : \mathcal{P}(X) \to X$ on a measure-one set stabilizes to a constant value $x_0 \in X$ on a measure-one fiber $\{P \subseteq X : f(P) = x_0\} \in \mathcal{U}_{h,X}$ (unique up to non-inequality constructively).
6. **`supercompact_pointwise_image_omits_crit_forcing_proper_subsets_measure_one_zero_dc`**
   When $X = \theta$ is an $h$-fixed ordinal above $\kappa$, $\kappa \notin h[\theta]$, forcing $h[\theta] \subsetneq \theta$ and $\{P \subseteq \theta : \exists \nu < \theta,\, \nu \notin P\} \in \mathcal{U}_{h,\theta}$.
7. **`well_ordered_domain_choice_function_fodor_pins_global_minimum_zero_dc`**
   Pairing Choiceless Fodor's constant value $x_0$ with fineness pins $x_0$ as the unique global $\triangleleft$-minimum of $X$.
8. **`rbc_stage_is_limit_of_choiceless_supercompact_cardinals_for_all_sets_zero_dc`**
   Synthesizes (1)–(4): in plain `ZF + rBC(λ₀)` (zero `DC`), $\lambda_0$ is unconditionally a limit of full choiceless supercompact cardinals carrying fine, true $V$-$\kappa$-complete, $X$-normal ultrafilters on $\mathcal{P}(X)$ for every set $X \in V$.
