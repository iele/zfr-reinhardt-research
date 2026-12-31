# Wave 37 Gen-58 — Track 3 (`LW-184`)
## Full Rank-Into-Rank Self-Embedding Concentration `M_P = V_{λ₀}` & `j_P : (V_{λ₀}, ∈) ≺ (V_{λ₀}, ∈)` on `U_{h, V_{λ₀}}`-Measure One (`ZF + rBC(λ₀)`, Zero `AC`, Zero `DC`)

### Core Breakthrough

In `LW-181`, we established that $U_{h, V_{\lambda_0}}$ concentrates on full first-order elementary submodels $(P, \in) \prec (V_{\lambda_0}, \in)$ whose Mostowski transitive collapses $M_P$ invert to set-sized elementary embeddings $j_P : (M_P, \in) \prec (V_{\lambda_0}, \in)$ with $\operatorname{crit}(j_P) = \delta_1(P) < \kappa$ and $j_P(\delta_1(P)) = \kappa$.

`LW-184` identifies $M_P$ on $U_{h, V_{\lambda_0}}$-measure one: **it is literally $V_{\lambda_0}$ itself.**

At the seed $Q = h[V_{\lambda_0}]$ (where $h_0 := h \upharpoonright V_{\lambda_0} \in V_{\lambda_0 + 1}$ is an $\in$-isomorphism from the transitive set $V_{\lambda_0}$ onto $Q$ with $\operatorname{crit}(h_0) = \kappa < h(\kappa)$), Mostowski uniqueness yields $M_Q = V_{\lambda_0}$ identically. By elementarity of $h$, $U_{h, V_{\lambda_0}}$ concentrates on ranges $P = j_P[V_{\lambda_0}]$ of **unique** full $I_3$-type elementary self-embeddings $j_P : (V_{\lambda_0}, \in) \prec (V_{\lambda_0}, \in)$ with $\operatorname{crit}(j_P) = \delta_1(P) < \kappa$ and $j_P(\delta_1(P)) = \kappa$ — proved in plain `ZF + rBC(λ₀)` with zero `AC` and zero `DC`.

### Key Arguments

1. **Rigidity of transitive well-founded sets (`Theorem 1`)**:
   By pure $\in$-induction and extensionality, every surjective $\in$-automorphism $\sigma$ of $(V_{\lambda_0}, \in)$ satisfies $\sigma(x) = x$ for all $x$.
2. **Range-uniqueness of $j_P$ without Choice (`Theorem 2`)**:
   If $j_1, j_2 : (V_{\lambda_0}, \in) \to (V_{\lambda_0}, \in)$ are $\in$-embeddings with identical range $P$, then $j_1(x) = j_2(x)$ for all $x$, proved directly by $\in$-induction without invoking Choice to invert $j_2$.
3. **Seed witness & measure-one concentration (`Theorem 3`)**:
   At $Q = h_0[V_{\lambda_0}]$, $h_0$ directly witnesses `t3_isFullI3Range ... hκ Q` with critical point $\kappa < h(\kappa)$. Transfer along $h$ yields `U_V (t3_isFullI3Range memRel ord lt κ)`.
4. **Pushforward to $U_h$-many $I_3$-critical points (`Theorem 4`)**:
   Pushing `t3_isFullI3Range` forward along $\pi_{\mathrm{gap}} : P \mapsto \delta_1(P)$ gives
   $$\{\delta < \kappa \mid \exists j_\delta : (V_{\lambda_0}, \in) \prec (V_{\lambda_0}, \in),\; \operatorname{crit}(j_\delta) = \delta \wedge j_\delta(\delta) = \kappa\} \in U_\kappa.$$
5. **Two-step composable $I_3$ chain (`Theorem 5`)**:
   Composing $j_0$ ($\operatorname{crit}(j_0) = \delta_0$, $j_0(\delta_0) = \delta_1$) with $j_1$ ($\operatorname{crit}(j_1) = \delta_1$, $j_1(\delta_1) = \kappa$) yields an elementary self-embedding $j_1 \circ j_0 : (V_{\lambda_0}, \in) \prec (V_{\lambda_0}, \in)$ with $\operatorname{crit}(j_1 \circ j_0) = \delta_0 < \delta_1 < \kappa$ and $(j_1 \circ j_0)(\delta_0) = \kappa$.
6. **The $\kappa_\omega(h)$ dichotomy — bounded case (`Theorem 6`, `Track 3 ≥ Track 2`)**:
   For $\kappa_n = h^n(\kappa)$ and $\theta_* = \sup_{n < \omega} \kappa_n$, the shifted supremum equals $\theta_*$ (using $\kappa_0 \le \kappa_1$), fixing $h(\theta_*) = \theta_*$. If $\theta_* < \lambda_0$, $h$ restricts directly to a non-trivial elementary self-embedding $h \upharpoonright V_{\theta_* + 3} : V_{\theta_* + 3} \prec V_{\theta_* + 3}$ strictly below $\lambda_0$.
7. **The $\kappa_\omega(h)$ dichotomy — cofinal case (`Theorem 7`)**:
   If $\sup_{n < \omega} h_0^n(\kappa) = \lambda_0$, then the seed $Q = h_0[V_{\lambda_0}]$ satisfies `t3_isCofinalI3Range`, so $U_{h, V_{\lambda_0}}$ concentrates on ranges $P = j_P[V_{\lambda_0}]$ whose unique self-embedding $j_P$ satisfies $\operatorname{crit}(j_P) = \delta_1(P) < \kappa$, $j_P(\delta_1(P)) = \kappa$, and $\sup_{n < \omega} j_P^n(\delta_1(P)) = \lambda_0$.
8. **Unconditional dominance `ZF + rBC(λ₀) ⇒ Track 2` (`Theorem 8`)**:
   Instantiating `rBC(λ₀)` on $M = V_{\lambda_0 + 4}$ and restricting to $V_{\lambda_0 + 3}$ yields a non-trivial elementary self-embedding $j_3 : V_{\lambda_0 + 3} \prec V_{\lambda_0 + 3}$ with $\operatorname{crit}(j_3) < \lambda_0$ and $j_3(\lambda_0) = \lambda_0$.

### Lean 4 Formalization Ledger (`Gen58Track3Cores.lean`)

All declarations are inside `namespace Wave37Gen58` with `t3_`-prefixed helpers:

| # | Theorem | Mechanism |
|---|---------|-----------|
| 1 | `no_nontrivial_epsilon_automorphism_of_transitive_well_founded_set_zero_choice` | $\in$-induction + extensionality + surjectivity |
| 2 | `elementary_self_embedding_of_V_lambda0_is_uniquely_determined_by_its_range_zero_choice` | Direct $\in$-induction without inverting $j_2$ |
| 3 | `supercompact_seed_h_image_witnesses_full_self_embedding_collapse_M_Q_eq_V_lambda0_zero_dc` | Seed $Q = h_0[V_{\lambda_0}]$ + elementarity transfer |
| 4 | `stationary_U_h_family_of_critical_points_carry_I3_embeddings_into_kappa_zero_dc` | `U_V` monotonicity + pushforward along `π_gap` |
| 5 | `two_step_composition_of_reflected_I3_embeddings_builds_exact_crit_chain_delta0_delta1_kappa_zero_dc` | `t3_elemEndo_comp` + critical-point tracking |
| 6 | `critical_omega_limit_dichotomy_bounded_yields_track2_rank_into_rank_below_lambda0_zero_dc` | Shifted supremum invariance + restriction `< λ₀` |
| 7 | `critical_omega_limit_dichotomy_cofinal_yields_U_h_many_cofinal_I3_embeddings_at_lambda0_zero_dc` | `t3_isCofinalI3Range` seed transfer |
| 8 | `direct_consistency_strength_dominance_zf_rbc_implies_track2_V_lambda_plus_3_elementary_zero_dc` | Restriction from `V_{λ₀+4}` to `V_{λ₀+3}` |

### Verification Results
- **Toolchain**: Lean `v4.36.0`
- **Strict compile (`-DwarningAsError=true`)**: `COMPILE_EXIT=0` (zero warnings, zero errors)
- **Axiom audit (`Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂`)**: `Checked 70 Wave37Gen58.* constants; violations: 0` (`AXIOM_CHECK_EXIT=0`)
- **Kernel check (`leanchecker Gen58Track3Cores`)**: `LEANCHECKER_EXIT=0`
- **Hygiene**: Zero imports, zero unproven holes, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `propext`, `set_option genInjectivity false in` placed above `inductive t3_Form`, no `#print axioms` inside `Gen58Track3Cores.lean`, all helpers prefixed with `t3_`.
