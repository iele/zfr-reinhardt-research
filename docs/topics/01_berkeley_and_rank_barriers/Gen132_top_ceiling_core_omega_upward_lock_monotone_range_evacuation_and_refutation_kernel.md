# Wave 46 Gen-132 (`LW-406`, `v2.27.0-gen132`) — `Core_ω` Monogenic-Tower Lock, Monotone Range Evacuation & Downward `rBC(λ_min)` Refutation Cliffs

**Role**: C — Zero-Wrapper Constructive Kernel Verifier on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`)
**Kernel**: `lean/standalone_cores/Wave46Gen132Cores.lean` (`namespace Wave46Gen132`, zero imports, strictly `[]` axioms, zero toy wrappers)

## 1. Infinite-Generator Monogenic-Tower Composition-Semigroup Lock & Range Evacuation

- **`t3_compTower`**: Evaluates arbitrary words `List Nat` over the indexed monogenic Laver tower `L : Nat → α → α`.
- **`t3_core_omega_step_strictly_moved`**: For any $x \in \operatorname{Core}_\omega(q_0)$ with $x < q_0(x)$, strict monotonicity of $q_0$, trichotomy of $<$, and $r$-step conjugation yield $x < L_r(x)$ for every $r : \mathbb{N}$.
- **`t3_core_omega_hit_locks_entire_tower_semigroup`**: With inflation $z = L_r(z) \lor z < L_r(z)$, every nonempty word `r :: rs` strictly moves $\gamma_{k^*}$ upward (`t3_compTower L (r :: rs) (γ k_star) ≠ γ k_star`).
- **`t3_stage_escape_from_tower_fix`**: $L_r(y) = y \land q_0(y) \ne y \implies \forall x,\ q_0^r(x) \ne y$.
- **`t3_range_evacuation_monotone`**: $r \le s \land (\forall x,\ q_0^r(x) \ne y) \implies (\forall x,\ q_0^s(x) \ne y)$.
- **`t3_unbounded_tower_evacuates_core_omega`**: Pointwise eventual stabilization of moved tail elements $\gamma_k$ ($k \ge N_0$) yields an explicit stage witness $r_{\mathrm{esc}}$ after which $\gamma_k$ never re-enters $\operatorname{ran}(q_0^s)$ for any $s \ge r_{\mathrm{esc}}$, and hence $\gamma_k \notin \operatorname{Core}_\omega(q_0)$.

## 2. Downward Pure-`ZF` Refutation Cliffs Toward `rBC(λ_min)`

- **`t3_uniform_subcrit_support_refutation`**: Cofinal critical points below $\lambda_{\min}$, parameter-support fixity, and the finite-horizon barrier $\forall r,\ \exists k,\ L_r(\gamma_k) \ne \gamma_k$ refute $\exists \eta^* < \lambda_{\min},\ \forall k,\ \operatorname{Support}(\gamma_k, \eta^*)$.
- **`t3_eventual_stabilization_plus_tail_core_hit_refutation`**: Pointwise eventual stabilization $\forall k,\ \exists r,\ L_r(\gamma_k) = \gamma_k$ refutes even a single moved $\operatorname{Core}_\omega(q_0)$ hit.

## 3. Master Synthesis Kernel (`t3_lw406_gen132_master_kernel`)

Packages all four results (`compTower` strict upward lock, monotone range-evacuation persistence, uniform sub-$\lambda_{\min}$ support refutation, and pointwise stabilization + $\operatorname{Core}_\omega(q_0)$ hit refutation) in one standalone zero-axiom theorem.

## 4. Verification Summary

- Toolchain: Lean 4 `v4.36.0` (`-DwarningAsError=true`), `leanchecker`, and `MetaM` `Lean.collectAxioms` across `env.constants.map₁` & `map₂`.
- Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrappers.
