# Wave 37 Gen-39 (`LW-127`): Non-Fixed Branch `q_{d₁}(W) ≠ W` Deterministic Zero-`DC` Orbit, Shifted Stabilizers, & Boolean Shift / Constructive `AFA` Cores

**Module:** [`Wave37Gen39Cores.lean`](../../../lean/standalone_cores/Wave37Gen39Cores.lean) (Section 3, Theorems 17–24)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Mainline `ZF + rBC(λ_min)` Breakthrough: Non-Fixed Branch `q_{d₁}(W) ≠ W` Without `DC`

Pivoting onto Gap ② (the non-stabilized branch $d_1(W) = W \land q_{d_1}(W) \neq W$ in pure `ZF + rBC(λ_min)` with zero `DC`, zero `AC_ω`, and zero $r$): because $q_{d_1} := e_1(d_1) \upharpoonright V_{K_1}$ is a single concrete set function, deterministic primitive recursion produces the entire sequence $W_m := q_{d_1}^m(W)$ ($m < \omega$) in pure `ZF` without `DC`:

1. **Shifted Stabilizer Covariance (`q_orbit_shifted_stabilizer_covariance`):** Even when $q_{d_1}(W) \neq W$, $d_1(W) = W$ forces $d_1^{(m)}(W_m) = W_m$ for **every** $m \in \omega$ via $q(u)(q(x)) = q(u(x))$ (where $\operatorname{crit}(d_1^{(m)}) \equiv \kappa_0(d_1)$ and $d_1^{(m)}(\kappa_0) = \kappa_{m+1}(d_1)$).
2. **Strict Invariant Ascent & Cycle Prohibition (`q_orbit_invariant_shift_strict_ascent`):** Any ordinal invariant $\tau(X) \ge \kappa_0(d_1)$ transforming covariantly via $\tau(q_{d_1}(X)) = d_1(\tau(X))$ satisfies $m < n \implies \tau(W_m) < \tau(W_n)$ and $m \neq n \implies W_m \neq W_n$ (zero periodic cycles).
3. **Full Stabilizer Transport & Pure-`ZF` Zero-`DC` Dichotomy (`q_orbit_stabilizer_transport`, `pure_zf_d1_witness_tree_or_shifted_stream_dichotomy`):** $q_{d_1}^m$ transports every $g \in \mathrm{Stab}(W)$ into $\mathrm{Stab}(W_m)$, yielding an unconditional zero-`DC`, zero-$r$ dichotomy for every $d_1$-fixed witness $W$: **either** $q_{d_1}(W) = W$ (triggering the full $\omega^{<\omega}$ off-ladder stabilizer tree inside $\mathrm{Stab}(W)$), **or** $q_{d_1}(W) \neq W$ (generating a deterministic `DC`-free stream $\langle W_m : m < \omega \rangle$ with $W_1 \neq W_0$ and $d_1^{(m)}(W_m) = W_m$).

## 2. Chapter 8 Audit: Boolean Shift Ideals & Constructive `IZF` / `ZFA` Fragments

We audited [`countable_model_forcing_and_boolean_shift_ideals.md`](countable_model_forcing_and_boolean_shift_ideals.md) and [`constructive_afa_and_weak_zf_fragments.md`](constructive_afa_and_weak_zf_fragments.md), formalizing `shift_ideal_triple_sup_core`, `symmetric_conjugation_well_defined`, `gambino_omega_j_fixed`, and `zfa_bisim_approx_rigidity_core`.
