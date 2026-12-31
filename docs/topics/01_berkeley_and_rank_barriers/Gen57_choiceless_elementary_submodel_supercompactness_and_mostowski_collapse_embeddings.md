# Wave 37 Gen-57 — Track 3 (`LW-181`)
## Choiceless Tarski–Vaught Elementary-Submodel Supercompactness & Mostowski Collapse Embeddings in `ZF + rBC(λ₀)` (Zero `AC`, Zero `DC`)

### Core Breakthrough

In `ZFC`, showing that a supercompact measure on $\mathcal{P}_\kappa(V_\eta)$ concentrates on elementary submodels $(P, \in) \prec (V_\eta, \in)$ routinely invokes a complete system of Skolem functions — a move that requires the Axiom of Choice (`AC`). In plain `ZF + rBC(λ₀)` (with **zero** Skolem functions, **zero** `AC`, **zero** `DC`, and even **zero** Countable Choice), the elementary embedding $h : V_{\lambda_0 + 4} \to V_{\lambda_0 + 4}$ replaces Skolem hulls entirely:

1. **Direct isomorphism + elementarity without Skolem functions (`Theorem 1`)**:
   The pointwise image $h[V_{\lambda_0}]$ is automatically isomorphic to $(V_{\lambda_0}, \in)$ via $h$ itself, and combining that isomorphism with the ambient elementarity of $h$ gives
   $$(h[V_{\lambda_0}], \in) \prec (V_{\lambda_0}, \in)$$
   by pure structural induction on first-order $\in$-formulas `t3_Form`.
   To eliminate even the shadow of Countable Choice when passing from preimage-indexed tuples to arbitrary $P$-valued environments, we define a zero-axiom free-variable upper bound `t3_fvBound` (using a custom recursive `t3_max` to avoid `propext` from `Nat.le_max_*`) and prove finite-tuple pullback `t3_pullback_fin` by plain induction on $n \in \mathbb{N}$. Thus `t3_isElemSubFin memRel (t3_img hM)` holds constructively in pure `ZF`.

2. **Supercompact measure concentration on elementary submodels (`Theorem 2`)**:
   Pairing Theorem 1 with `LW-166` ($h[V_{\lambda_0}] \cap h(\kappa) = \kappa$ and $h(\kappa) \in h[V_{\lambda_0}]$), the seed property $h[V_{\lambda_0}] \in h(E_{\mathrm{elem}})$ transfers to
   $$E_{\mathrm{elem}} = \bigl\{\, P \subseteq V_{\lambda_0} \;\big|\; (P, \in) \prec (V_{\lambda_0}, \in) \;\wedge\; \exists \delta < \kappa\,(P \cap \kappa = \delta \wedge \kappa \in P) \,\bigr\} \in U_{h, V_{\lambda_0}}.$$

3. **Automatic extensionality (`Theorem 3`)**:
   Because $(V_{\lambda_0}, \in)$ satisfies Extensionality and $(P, \in) \prec_1 (V_{\lambda_0}, \in)$ reflects existential symmetric-difference witnesses, any two $a, b \in P$ sharing all $P$-elements are equal. In the Lean formalization, `t3_ext_not_ne` derives `¬ (a ≠ b)` with zero extra assumptions, and `elementary_submodel_of_extensional_universe_is_automatically_extensional_zero_dc` closes `a = b` from equality stability (`¬ (a ≠ b) → a = b`), keeping `Classical` out of the kernel entirely.

4. **Mostowski collapse sends $\kappa$ to the first gap $\delta_1(P)$ (`Theorem 4`)**:
   For $P \in E_{\mathrm{elem}}$ with $P \cap \kappa = \delta < \kappa$ and $\kappa \in P$, the Mostowski transitive collapse $\pi_P : (P, \in) \simeq (M_P, \in)$ fixes every ordinal $\xi < \delta$ and satisfies
   $$\pi_P(\kappa) = \delta.$$
   Every $w \in \pi_P(\kappa)$ has the form $\pi_P(\xi) = \xi$ for some $\xi \in P \cap \kappa = \delta$; conversely every $\xi < \delta$ lies in $P \cap \kappa$ and satisfies $\xi = \pi_P(\xi) \in \pi_P(\kappa)$.

5. **Set-sized elementary embeddings with $\operatorname{crit}(j_P) = \delta_1(P)$ and $j_P(\delta_1(P)) = \kappa$ (`Theorem 5`)**:
   Inverting $\pi_P$ to $j_P = \pi_P^{-1} : (M_P, \in) \simeq (P, \in)$ and composing with $(P, \in) \prec (V_{\lambda_0}, \in)$ yields a genuine set-sized elementary embedding
   $$j_P : (M_P, \in) \prec (V_{\lambda_0}, \in)$$
   such that $j_P(\xi) = \xi$ for all $\xi < \delta_1(P)$ and $j_P(\delta_1(P)) = \kappa$.

6. **Measure-one stationary reflection below $\kappa$ (`Theorem 6`)**:
   Pushing $E_{\mathrm{elem}} \in U_{h, V_{\lambda_0}}$ forward along $\pi_{\mathrm{gap}} : P \mapsto \delta_1(P) = P \cap \kappa$ places the set of ordinals $\delta < \kappa$ occurring as critical points of such set-sized embeddings $j_P : (M_P, \in) \prec (V_{\lambda_0}, \in)$ with $j_P(\delta) = \kappa$ in the normal measure $U_\kappa$ on $\kappa$.

7. **Parameter-free undefinability in $[\delta_1(P), \kappa)$ (`Theorem 7`)**:
   For every $P \in E_{\mathrm{elem}}$, any $c \in V_{\lambda_0}$ uniquely definable without parameters (`t3_fvBound ψ ≤ 1`) automatically satisfies $c \in P$. If $c = \alpha < \kappa$, then $\alpha \in P \cap \kappa = \delta_1(P)$, so no ordinal in $[\delta_1(P), \kappa)$ is parameter-free definable in $(V_{\lambda_0}, \in)$.

8. **Backward collision against definability from below $\delta_1(P)$ (`Theorem 8`)**:
   Strengthening Theorem 7 to formulas with arbitrary ordinal parameters $\alpha_i < \delta_1(P)$: since every ordinal below $\delta_1(P)$ already belongs to $P$, any $x \in V_{\lambda_0}$ uniquely definable in $(V_{\lambda_0}, \in)$ from parameters $< \delta_1(P)$ must lie in $P$. Therefore any ordinal $\beta < \kappa$ so definable satisfies $\beta < \delta_1(P)$ — colliding (`False`) against any claim that $\kappa$ or any ordinal in $[\delta_1(P), \kappa)$ is uniquely definable in $(V_{\lambda_0}, \in)$ from ordinals below $\delta_1(P)$.

### Lean 4 Formalization Ledger (`Gen57Track3Cores.lean`)

All 8 target theorems and `t3_`-prefixed helpers live inside `namespace Wave37Gen57`:

| # | Theorem | Key Mechanism |
|---|---------|---------------|
| 1 | `elementary_endomap_image_is_full_first_order_elementary_submodel_zero_choice` | `t3_iso_sat` + `t3_isElemEndo` |
| 2 | `supercompact_measure_on_V_lambda0_concentrates_on_elementary_submodels_zero_dc` | `t3_elemSubFin_of_elemEndo` + `t3_pullback_fin` + `LW-166` |
| 3 | `elementary_submodel_of_extensional_universe_is_automatically_extensional_zero_dc` | `t3_ext_not_ne` + equality stability |
| 4 | `mostowski_collapse_fixes_initial_ordinal_segment_and_collapses_crit_to_first_gap_zero_dc` | Bidirectional membership + extensionality |
| 5 | `inverse_mostowski_collapse_yields_set_elementary_embedding_with_crit_delta_mapping_to_kappa_zero_dc` | `t3_iso_sat` composed with `t3_isElemSubFin` |
| 6 | `stationary_measure_one_reflection_of_extendible_like_set_embeddings_below_crit_zero_dc` | `U_V` monotonicity + pushforward along `π_gap` |
| 7 | `every_parameter_free_definable_element_of_V_lambda0_belongs_to_P_and_is_fixed_under_collapse_when_below_delta` | `t3_sat_congr_bound` + `t3_Form.ex` transfer |
| 8 | `backward_collision_no_ordinal_between_first_gap_and_crit_is_definable_from_below_first_gap_zero_dc` | Parameter transfer `< δ` + gap collision |

### Verification Results

- **Toolchain**: Lean `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`)
- **Strict compile (`-DwarningAsError=true`)**: exit code `0`, zero warnings, zero errors.
- **Axiom audit (`Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂`)**: `Checked 95 Wave37Gen57.* constants; violations: 0` (exit code `0`).
- **Kernel verification (`leanchecker Gen57Track3Cores`)**: exit code `0`.
- **Hygiene**: Zero imports, zero `sorry`/holes, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `propext`, `set_option genInjectivity false in` placed above `inductive t3_Form`, no `#print axioms` inside `Gen57Track3Cores.lean`, all helpers prefixed with `t3_`.
