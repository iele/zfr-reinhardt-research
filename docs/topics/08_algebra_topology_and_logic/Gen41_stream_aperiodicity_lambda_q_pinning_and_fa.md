# Wave 37 Gen-41 (`LW-133`): Feeding the Bounded-Rank Stream `W⃗ ∈ V_{λ_min}` Back Into `rBC(λ_min)` — Full-Iterate Aperiodicity, Cofinal Squeezing `sup_m τ(W_m) = λ(q_{d₁})`, & Dowker / Functional-Analysis Cores

**Module:** [`Wave37Gen41Cores.lean`](../../../lean/standalone_cores/Wave37Gen41Cores.lean) (Section 3, Theorems 17–24)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Mainline `ZF + rBC(λ_min)` Breakthrough: Feeding `W⃗ ∈ V_{λ_min}` Back Into `rBC(λ_min)`

Because `LW-130` proved $\operatorname{rank}(W_m) < e_1(K_0) < K_1 < \lambda_{\min}$ across the entire zero-`DC` orbit, the bundled stream $\vec{W} = \langle W_m : m < \omega \rangle$ is an element of $V_{\lambda_{\min}}$ that can be fed directly back into `rBC(λ_min)` witness embeddings $h$:

1. **Full-Iterate Aperiodicity (`bundled_stream_aperiodic_under_all_positive_iterates_of_q`):** Upgrading `LW-130` to all positive powers $k + 1 \ge 1$, strict invariant ascent forces $q_{d_1}^{k+1}(\vec{W}) \neq \vec{W}$, $W_k \notin q_{d_1}^{k+1}(\mathcal{O}_q(W))$, and $W_0 \notin q_{d_1}^{k+1}(\mathcal{O}_q(W))$ for **every** $k \in \omega$.
2. **Head-Equivalence Under $q$-Fixing Embeddings (`fixed_q_embedding_on_stream_determined_by_head`):** Any embedding $h$ commuting with $q_{d_1}$ satisfies $h(W_m) = q_{d_1}^m(h(W))$, so $h$ fixes $\vec{W}$ coordinatewise **if and only if** $h(W) = W$.
3. **Zero-`DC` Cofinal Squeezing & $\lambda(q_{d_1})$-Pinning (`orbit_invariant_squeezed_cofinal_in_lambda_q`, `stream_fixer_pins_lambda_q_via_cofinal_tau`):** Whenever $\kappa_0(q_{d_1}) \le \tau(W) < \lambda(q_{d_1})$ with $\tau(q_{d_1}(X)) = q_{d_1}(\tau(X))$, pure `Nat` induction traps $\kappa_m(q_{d_1}) \le \tau(W_m) < \lambda(q_{d_1})$ for all $m < \omega$—proving $\sup_{m < \omega} \tau(W_m) = \lambda(q_{d_1})$ inside $V_{K_1}$ with zero `DC`, and forcing every stream-fixing embedding $h$ to satisfy $h(\lambda(q_{d_1})) = \lambda(q_{d_1})$.

## 2. Chapter 8 Audit: General Topology (Dowker / `CWH`) & Choiceless Functional Analysis

We audited [`general_topology_dowker_and_cwh.md`](general_topology_dowker_and_cwh.md) and [`choiceless_functional_analysis_above_lambda.md`](choiceless_functional_analysis_above_lambda.md) in full (leaving only **4 untouched notes left in Chapter 8**!), formalizing `normal_separation_bing_core`, `weak_fodor_refutes_point_finite_core`, `m_flip_no_invariant_omega1_ultrafilter_core`, and `sign_flip_basis_no_double_flip_core`.
