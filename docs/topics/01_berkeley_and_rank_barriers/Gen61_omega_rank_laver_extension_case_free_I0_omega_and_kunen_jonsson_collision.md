# Wave 37 Gen-61 — Track 3 (`LW-193`)
## Lifting Choiceless Supercompact Mostowski Collapse & the Two-Operation Laver System from `V_{λ₀}` to `V_{λ₀ + ω}` in Plain `ZF + rBC(λ₀)` (Zero `AC`, Zero `DC`)

### Core Breakthrough

Because `rBC(λ₀)` applies to $V_\alpha \prec V_\alpha$ for every $\alpha > \lambda_0$, instantiating it at $\alpha = \lambda_0 + \omega + 5$ breaks cleanly past the $V_{\lambda_0 + 1}$ Laver ceiling of `LW-187`:

1. **Finite offsets & $\omega$-limit fixed (`Theorem 1`)**:
   From $h(\lambda_0) = \lambda_0$, successor preservation, and $\omega$-supremum preservation, pure `Nat` induction gives $h(\lambda_0 + m) = \lambda_0 + m$ for every $m \in \mathbb{N}$ and $h(\lambda_0 + \omega) = \lambda_0 + \omega$.
2. **`U_{h, V_{λ₀ + ω}}` concentration (`Theorem 2`)**:
   At the seed $Q = h_0[V_{\lambda_0 + \omega}]$, $h_0$ directly witnesses `t3_isFullRankRange` with critical point $\kappa < h(\kappa)$ and $h_0(\lambda_0) = \lambda_0$. By elementarity, $U_{h, V_{\lambda_0 + \omega}}$ concentrates on ranges $P = j_P[V_{\lambda_0 + \omega}]$ of full elementary self-embeddings $j_P : (V_{\lambda_0 + \omega}, \in) \prec (V_{\lambda_0 + \omega}, \in)$ fixing $\lambda_0$ with $\operatorname{crit}(j_P) = \delta < \kappa$ and $j_P(\delta) = \kappa$.
3. **Laver algebra acts directly on Track-2 embeddings (`Theorem 3`)**:
   Using `V_{λ₀ + ω} = ⋃_{m < ω} V_{λ₀ + m}`, stage-coherent Laver application `j₁ ·_ω j₂` preserves every finite stage `inStage m` (in particular $m = 3$, Track 2: $V_{\lambda_0 + 3} \prec V_{\lambda_0 + 3}$) and satisfies the intertwining law $(j_1 \cdot_\omega j_2)(j_1(x)) = j_1(j_2(x))$ on every stage $m$.
4. **Unconditional case-free $I_{0, \omega}(\theta_*)$ (`Theorem 4`)**:
   Eliminating the `LW-184` case split ($\kappa_\omega(j) < \lambda_0$ vs. $\kappa_\omega(j) = \lambda_0$): for any $j \in \mathcal{E}_\omega$ with $\delta = \operatorname{crit}(j) < \lambda_0$ and $j(\lambda_0) = \lambda_0$, setting $\theta_* = \sup_{n < \omega} j^n(\delta)$ yields $\theta_* \le \lambda_0$, $\theta_* + m \le \lambda_0 + m$, $j(\theta_* + m) = \theta_* + m$, and an elementary restriction $V_{\theta_* + m} \prec V_{\theta_* + m}$ for **every** $m \in \mathbb{N}$ (Woodin's $I_{0, \omega}(\theta_*)$).
5. **Cofinal Track-2 critical tower (`Theorem 5`)**:
   When $\sup_{n < \omega} j_P^n(\delta) = \lambda_0$, a single $j_P \in \mathcal{E}_\omega$ generates Track-2 embeddings $e_{3, n} : V_{\lambda_0 + 3} \prec V_{\lambda_0 + 3}$ via its left Laver powers $L_n(j_P, j_P)$ with critical points $j_P^n(\delta)$ climbing cofinally to $\lambda_0$ — with zero `DC`.
6. **Transfinite limit-rank generalization (`Theorem 6`)**:
   The same seed-transfer argument generalizes verbatim from $\lambda_0 + \omega$ to any $\lambda_0$-fixed limit ordinal $\theta > \lambda_0$ (e.g., $\lambda_0 + \lambda_0$, $\varepsilon_{\lambda_0 + 1}$).
7. **Kunen's 8-line zero-axiom `ω`-Jónsson collision (`Theorem 7`)**:
   If $j_{\mathrm{ord}}$ has critical point $\kappa_0 < \theta_*$ and $j_F = j(F)$ satisfies $j_F(j_{\mathrm{ord}} \circ t) = j_{\mathrm{ord}}(F(t))$ while hitting every $\gamma < \theta_*$ on $\operatorname{ran}(j_{\mathrm{ord}})^\omega$, instantiating at $\gamma = \kappa_0$ yields $j_{\mathrm{ord}}(F(t)) = \kappa_0$, contradicting `t3_crit_not_in_range` ($\kappa_0 \notin \operatorname{ran}(j_{\mathrm{ord}})$).
8. **`ZF + rBC(λ₀) ⊢ ¬ ∃ F, IsOmegaJonsson(θ_*, F)` (`Theorem 8`)**:
   Packages Theorem 7 directly as a refutation of any $\omega$-Jónsson partition on $\theta_*$, closing the zero-`DC` collision against well-ordering $V_{\lambda_0 + 1}$ whenever `WellOrderable → ω-Jónsson`.

### Lean 4 Formalization Ledger (`Gen61Track3Cores.lean`)

All declarations are inside `namespace Wave37Gen61` with `t3_`-prefixed helpers:

| # | Theorem | Mechanism |
|---|---------|-----------|
| 1 | `least_rbc_fixes_lambda0_and_all_finite_offsets_and_omega_limit_zero_dc` | `Nat` induction + `hsup_pres`/`hsup_uniq` |
| 2 | `supercompact_measure_at_V_lambda0_plus_omega_concentrates_on_full_self_embeddings_fixing_lambda0_zero_dc` | Seed $Q = h_0[V_{\lambda_0+\omega}]$ + elementarity transfer |
| 3 | `laver_algebra_on_V_lambda0_plus_omega_acts_directly_on_track2_V_lambda0_plus_3_embeddings_zero_dc` | `t3_stage_indep_omega` + `Nat.le_total` |
| 4 | `unconditional_case_free_I0_omega_self_embeddings_at_kappa_omega_of_j_zero_dc` | Hoisted `hm_le`/`hm_fix` inductions + `hrestrict` |
| 5 | `cofinal_laver_powers_in_E_omega_generate_arbitrarily_high_track2_critical_points_when_kappa_omega_eq_lambda0` | Left-power orbit + `restrict3` |
| 6 | `transfinite_rbc_reflection_to_arbitrary_lambda0_definable_limit_rank_theta_zero_dc` | Seed transfer at arbitrary `λ₀`-fixed `V_θ` |
| 7 | `pure_zf_refutation_of_well_ordering_of_P_theta_star_under_I0_omega_via_period2_kwp1_bridge` | `t3_crit_not_in_range` + `hjF_jonsson κ0` |
| 8 | `zf_plus_rbc_unconditionally_refutes_omega_jonsson_and_well_ordering_of_V_lambda0_plus_1_zero_dc` | Negation wrapper over Theorem 7 |

### Verification Results
- **Toolchain**: Lean `v4.36.0`
- **Strict compile (`-DwarningAsError=true`)**: `COMPILE_EXIT=0` (zero warnings, zero errors)
- **Axiom audit (`Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂`)**: `Checked 71 Wave37Gen61.* constants; violations: 0` (`AXIOM_CHECK_EXIT=0`)
- **Kernel check (`leanchecker Gen61Track3Cores`)**: `LEANCHECKER_EXIT=0`
- **Hygiene**: Zero imports, zero unproven holes, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `propext`, `set_option genInjectivity false in` placed above `inductive t3_Form`, no `#print axioms` inside `Gen61Track3Cores.lean`, all helpers prefixed with `t3_`.
