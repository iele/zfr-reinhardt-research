# Wave 37 Gen-41 (`LW-132`): Eliminating the `ω-DC` Gap from `LW-129` in Pure-`ZF` `M₂` via Canonical Ordinal-Minimum Jumps & Collapsing / Geology Cores

**Module:** [`Wave37Gen41Cores.lean`](../../../lean/standalone_cores/Wave37Gen41Cores.lean) (Section 2, Theorems 9–16)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Mainline $M_2 = \mathcal{L}_3[i \upharpoonright V_{\lambda+4}]$ Breakthrough: Eliminating `ω-DC` Completely from `LW-129`

In `LW-129`, we proved that if no single lift in $\mathcal{F}_3(k_0)$ fixes all of $W_{\upharpoonright\theta_{\lambda+2}}$ in Regime I, then the least-moved-index spectrum $\{\delta(\ell) : \ell \in \mathcal{F}_3(k_0)\}$ is cofinal in $\theta_{\lambda+2}$, leaving only an $\omega\text{-}\mathsf{DC}$ step if one tried to choose lifts $\ell_n \in \mathcal{F}_3(k_0)$ sequentially. Here we **eliminate $\omega\text{-}\mathsf{DC}$ completely** by jumping on **ordinals** rather than lifts:

1. **Pure-`ZF` Successor Closure of $\Theta(X)$ (`pure_zf_theta_limit_succ_closed`):** Any domain $X$ admitting a single-point split extends any surjection $f : X \twoheadrightarrow \alpha$ to $f' : X \twoheadrightarrow \alpha + 1$ with zero `AC`, proving $\alpha < \Theta(X) \implies \alpha + 1 < \Theta(X)$ unconditionally.
2. **Unique Minimum Attainable Index & Deterministic Zero-`DC` Jump Sequence (`regime1_canonical_min_attainable_delta`, `regime1_zero_dc_strict_delta_jump_sequence`):** Because ordinals $< \theta_{\lambda+2}$ are well-ordered in pure `ZF`, $d^*(\mu) := \min\{\delta(\ell) : \ell \in \mathcal{F}_3(k_0) \text{ fixes } W_{\upharpoonright\mu}\} \in [\mu, \theta_{\lambda+2})$ is a canonical function; deterministic recursion $\mu_0 = 0$, $\mu_{n+1} = d^*(\mu_n) + 1$, $d_n = d^*(\mu_n)$ constructs a strictly increasing sequence $d_0 < d_1 < d_2 < \cdots < \theta_{\lambda+2}$ with **zero `ω-DC` and zero `AC`**.
3. **Zero-`DC` Disjoint Non-Empty Subfibers (`regime1_zero_dc_disjoint_nonempty_subfibers_of_F3`):** The canonical subfibers $F_n := \{\ell \in \mathcal{F}_3(k_0) : \delta(\ell) = d_n\}$ ($n < \omega$) are everywhere non-empty, pairwise disjoint, and cross-separated at $\mathrm{enumW}(d_n)$ for all $\ell_1 \in F_n$, $\ell_2 \in F_m$ ($n < m$).

## 2. Chapter 7 Audit: Collapsing Forcing & Set-Theoretic Geology

We audited [`collapsing_forcing_and_zfc_shadows.md`](collapsing_forcing_and_zfc_shadows.md) and [`set_theoretic_geology_and_non_wo_forcing.md`](set_theoretic_geology_and_non_wo_forcing.md), formalizing `collapsing_non_smallness_mu_j`, `collapsing_kunen_evasion_j_lambda_notin_Yj`, `geology_finite_antichain_bound`, and `geology_no_measurable_injects_into_powerset`.
