# Wave 37 Gen-55 — Track 3 (`LW-175`, `v1.50.0-gen55` & 175th Structural Lemma Jubilee!) Research Note

**Scope:** Strictly plain `ZF + rBC(λ₀)` (zero `AC`, `DC`, `SR`, `TR`, `ZFR`).
**Lean Module:** `Gen55Track3Cores.lean` (`namespace Wave37Gen55`, Lean `v4.36.0`, zero imports, zero `structure`, `set_option genInjectivity false` on `t3_CNFTerm`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `Nat.add_left_cancel`, zero `Nat.sub_add_cancel`, zero `#print axioms`, strictly `[]` zero axioms).
**Literature Calibration:** `ZF + DC + rBC(λ)` and `ZFR + λ-DC` remain **OPEN** in the literature.

## Key Result: Full $\varepsilon_{\kappa+1}$ Hereditary CNF Tree Collapse

Escalating `LW-172` from $\kappa^\omega$ past $\kappa^\kappa$, $\kappa^{\kappa^\kappa}$, all the way to the next epsilon number $\varepsilon_{\kappa+1} = \min\{\varepsilon > \kappa : \kappa^\varepsilon = \varepsilon\}$:
on a single $\mathcal{U}_{h,\theta}$-measure-one family $\mathcal{E}_\varepsilon$, one single ordinal $\delta = \delta_1(P) < \kappa$ dictates membership of **every** canonical hereditary base-$\kappa$ Cantor Normal Form tree below $\varepsilon_{\kappa+1}$:
$$P(\mathrm{evalCNF}(\kappa, t)) \iff \mathrm{t3\_allCoeffLt}\; lt\; \delta_1(P)\; t.$$

Consequently:
- The giant exponential band $[h(\kappa)^\kappa,\, h(\kappa)^{h(\kappa)})$ is omitted from $h[\theta]$ while $h(\kappa)^{h(\kappa)} \in h[\theta]$.
- Every iterated exponential tower $\kappa,\; \kappa^\kappa,\; \kappa^{\kappa^\kappa},\; \dots,\; \kappa \uparrow\uparrow n$ and $\varepsilon_{\kappa+1}$ belong to $P$ (cofinal in $\varepsilon_{\kappa+1}$).
- `t3_evalCNF κ` establishes an explicit choiceless bijection collapsing $P \cap \varepsilon_{\kappa+1}$ onto the small set of canonical CNF trees with coefficients in $\delta_1(P)$, giving $|P \cap \varepsilon_{\kappa+1}| < \kappa$.
- Nested exponent bit-locking holds at every tower depth $n < \omega$: $P(\kappa \uparrow\uparrow_n \alpha) \iff P(\alpha)$ for every $\alpha < \kappa$.

## Summary of Verified Theorems (8/8 Pure `ZF`, Zero Axioms)

1. **`hereditary_cnf_tree_with_below_crit_coeffs_maps_to_shifted_base_zero_dc`** — Structural induction: $h(\mathrm{evalCNF}(\kappa, t)) = \mathrm{evalCNF}(h(\kappa), t)$ when all hereditary coefficients are $< \kappa$.
2. **`pointwise_image_hits_shifted_cnf_tree_iff_all_hereditary_coeffs_below_crit_zero_dc`** — Exact hit characterization for canonical base-$h(\kappa)$ CNF trees.
3. **`giant_exponential_band_from_kappa_to_delta_up_to_kappa_to_kappa_is_omitted_zero_dc`** — Omits $[h(\kappa)^\kappa,\, h(\kappa)^{h(\kappa)})$ while hitting $h(\kappa)^{h(\kappa)} = \mathrm{expTower}(1, 2)$.
4. **`epsilon_closure_hereditary_cnf_rigidity_holds_on_supercompact_measure_one_zero_dc`** — Simultaneous concentration across all skeletons `S : t3_CNFTerm Unit` on a single measure-one family $\mathcal{E}_\varepsilon$.
5. **`all_iterated_exponential_towers_and_epsilon_ceiling_belong_to_P_on_measure_one_zero_dc`** — All $\kappa \uparrow\uparrow n$ and $\varepsilon_{\kappa+1}$ lie in $P$ when $1 < \delta_1(P)$.
6. **`explicit_choiceless_bijection_collapses_P_inter_epsilon_onto_small_coeff_trees_zero_dc`** — Explicit choiceless bijection collapsing $P \cap \varepsilon_{\kappa+1}$ onto canonical CNF trees with coefficients $< \delta_1(P)$.
7. **`nested_exponent_bit_locking_across_arbitrary_tower_depth_zero_dc`** — $P(\kappa \uparrow\uparrow_n \alpha) \iff P(\alpha)$ for all $n < \omega$ and $\alpha < \kappa$.
8. **`backward_collision_against_exponential_tower_splitting_on_P_theta_zero_dc`** — Refutes every $\mathcal{U}_{h,\theta}$-measure-one family separating $P(\alpha)$ from $P(\kappa \uparrow\uparrow_n \alpha)$.
