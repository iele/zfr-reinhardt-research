# Wave 37 Gen-54 — Track 3 (`LW-172`) Research Note

**Scope:** Strictly plain `ZF + rBC(λ₀)` (zero `AC`, `DC`, `SR`, `TR`, `ZFR`).
**Lean Module:** `Gen54Track3Cores.lean` (`namespace Wave37Gen54`, Lean `v4.36.0`, zero imports, zero `structure`, zero `inductive`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `Nat.add_left_cancel`, zero `Nat.sub_add_cancel`, zero `#print axioms`, strictly `[]` zero axioms).
**Literature Calibration:** `ZF + DC + rBC(λ)` and `ZFR + λ-DC` remain **OPEN** in the literature.

## Key Result: $\kappa^\omega$ Cantor Base-$\kappa$ Hypercube Truncation Law

Escalating `LW-169` from $\kappa^2$ to all finite dimensions $\kappa^m$ and $\kappa^\omega$:
on a single $\mathcal{U}_{h,\theta}$-measure-one family $\mathcal{H}_\omega$, one single ordinal $\delta = \delta_1(P) < \kappa$ simultaneously dictates membership of every finite-length base-$\kappa$ expansion:
$$\forall ds : \mathrm{List\,Ord},\quad \mathrm{t3\_allLt}\; lt\; \kappa\; ds \implies \Bigl(P(\mathrm{t3\_evalBase}\; \kappa\; ds) \iff \mathrm{t3\_allLt}\; lt\; \delta_1(P)\; ds\Bigr),$$
i.e. **$P \cap \kappa^\omega = \delta_1(P)^\omega$**!

## Summary of Verified Theorems (8/8 Pure `ZF`, Zero Axioms)

1. **`base_eval_below_crit_digits_maps_to_shifted_base_eval_zero_dc`** — Structural induction on digit lists with digits $< \kappa$: $h(\mathrm{evalBase}(\kappa, ds)) = \mathrm{evalBase}(h(\kappa), ds)$.
2. **`pointwise_image_hits_shifted_base_polynomial_iff_all_digits_below_crit_zero_dc`** — For all $ds$ with digits $< h(\kappa)$, $\mathrm{evalBase}(h(\kappa), ds) \in h[\theta] \iff \forall d \in ds,\, d < \kappa$.
3. **`entire_high_block_band_from_crit_times_delta_to_kappa_squared_is_omitted_zero_dc`** — $h[\theta]$ omits the entire band $[h(\kappa)\cdot\kappa,\, h(\kappa)^2)$ while hitting $h(\kappa)^2 \in h[\theta]$.
4. **`hypercube_digit_rigidity_on_kappa_to_the_m_holds_on_measure_one_zero_dc`** — $\mathcal{H}_L \in \mathcal{U}_{h,\theta}$ for every finite dimension `L : List Unit`.
5. **`simultaneous_omega_dimensional_cantor_base_kappa_rigidity_on_measure_one_zero_dc`** — Countable/$\kappa$-completeness yields a single measure-one family $\mathcal{H}_\omega$ where $P \cap \kappa^\omega = \delta_1(P)^\omega$.
6. **`unbounded_powers_kappa_to_the_m_belong_to_P_despite_bounded_digit_support_zero_dc`** — Whenever $1 < \delta_1(P)$, every power $\kappa^m = \mathrm{evalBase}(\kappa, z \mathbin{+\!\!+} [1])$ lies in $P$, so $P \cap \kappa^\omega$ is cofinal in $\kappa^\omega$.
7. **`explicit_choiceless_bijection_collapses_P_inter_kappa_to_the_m_onto_small_cube_delta_m_zero_dc`** — Constructive bijection between $\{ds : \mathrm{sameLen}\;ds\;L \land \mathrm{allLt}\;\delta\;ds\}$ ($\delta^m$) and $P \cap \kappa^m$, collapsing $|P \cap \kappa^m| = |\delta^m| < \kappa$ with zero `AC`/`DC`.
8. **`backward_collision_one_bit_determines_all_powers_refuting_independent_exponent_coding_zero_dc`** — On $\mathcal{H}_\omega$ with $0 < \delta_1(P)$, $P(\kappa\cdot\alpha) \iff P(\alpha)$ for every $\alpha < \kappa$, refuting any $\mathcal{U}_{h,\theta}$-measure-one independent exponent coding family.
