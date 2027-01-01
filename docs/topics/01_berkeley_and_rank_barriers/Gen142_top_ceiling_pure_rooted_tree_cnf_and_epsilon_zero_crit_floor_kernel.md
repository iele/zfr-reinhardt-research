# Wave 47 Gen-142 — Role C (`LW-436`, `v2.37.0-gen142`) — 185k+ Lines Milestone

## Scope
Standalone, zero-import, zero-axiom (`[]`) constructive Lean 4 kernel (`lean/standalone_cores/Wave47Gen142Cores.lean`, `namespace Wave47Gen142T3`, `t3_*` declarations) on Top-Ceiling C (`ZF + rBC(δ) + UA_wf`) proving:
1. Concrete rooted CNF tree calculus below `ε_0` (`t3_Tree`, mutual `t3_treeLtB` / `t3_listTreeLtB`) with constructive irreflexivity, antisymmetry of both-false, and transitivity.
2. `t3_head_child_lt_parent` and `t3_tree_lt_omegaExp` (`t < ω^t` for EVERY `t3_Tree`, even without `NonInc`!), yielding `t3_no_epsilon_fixed_point_below_eps0` (`ω^t ≠ t`) and strict monotonicity of `t3_expTower`.
3. Extended domain `t3_EpsOrd := Nat × t3_Tree` below `ε_0 · ω` with `ω^{ε_0} = ε_0`, `t3_all_exp_towers_below_crit_and_eps0_floor` (`∀ n, expTower n < κ`, `κ < ε_0 → False`), and polymorphic `t3_fixed_rank_tarski_hull_below_crit`.

## Verification
- Toolchain: Lean `v4.36.0` (`-DwarningAsError=true`).
- Kernel checks: `leanchecker Gen142RoleCCores`, `Lean.collectAxioms` across both `env.constants.map₁` and `env.constants.map₂` (`bad=0`).
- Temporary `.olean` and `_audit_gen142.lean` cleaned up post-verification.
