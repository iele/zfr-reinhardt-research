# Wave 46 Gen-133 — Role C (`LW-409`, `v2.28.0-gen133`)

## Scope
Standalone, zero-import, zero-axiom (`[]`) constructive Lean 4 kernel (`lean/standalone_cores/Wave46Gen133Cores.lean`, `namespace Wave46Gen133`, `t3_*` declarations) on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`) unifying:
1. Pure intuitionistic `Acc`-induction collapse `Core_ω(q_0) = Fix(q_0)` on any well-founded strict linear order.
2. Exact partial-depth monogenic Laver conjugation `L (m + d) (q_0^d u) = q_0^d (L m u)`, constant `q_0` action below depth (`r ≤ d`), and primitive-root fixity equivalence above depth (`d + m`).
3. Hereditary base-`λ_0` Cantor-tree evaluation/fixity over `q_0`-fixed anchors and bounded sub-`λ_0` digits, yielding a pure-`ZF` (zero `DC`) refutation of any uniform digit bound `η_star < λ_0`.

## Key Theorems Verified
- `t3_acc_moved_not_in_core_omega`: Pure `Acc.rec` proof (zero classical/decidability hypotheses) that `Acc lt y ∧ lt y (q0 y)` excludes `y` from `Core_ω(q0)`.
- `t3_wellfounded_core_omega_iff_fix`: Under `∀ y, Acc lt y` and strict monotonicity of `q0`, `(∀ r, ∃ x, t3_iter q0 r x = y) ↔ q0 y = y` (with shrinking cases `lt (q0 y) y` refuted constructively via `t3_acc_not_shrinking`).
- `t3_partial_iter_laver_conj` / `t3_partial_iter_laver_conj_comm`: Exact conjugation `L (Nat.add m d) (t3_iter q0 d u) = t3_iter q0 d (L m u)` and commuted `Nat.add d m` form.
- `t3_below_depth_constant_q0_action`: For `Nat.le r d`, `L r (t3_iter q0 d u) = q0 (t3_iter q0 d u)`.
- `t3_above_depth_fix_iff_root_fix`: For injective `q0`, `L (Nat.add d m) (t3_iter q0 d u) = t3_iter q0 d u ↔ L m u = u`.
- `t3_BaseTree`, `t3_evalTree`, `t3_validTree`, `t3_evalTree_fixed_of_valid`: Genuine finite-depth algebraic expression tree (anchors and nested exponent/coefficient/rest subtrees) preserved by any `cb`-homomorphism fixing valid anchors and bounded digits.
- `t3_hereditary_base_tree_bounded_digit_refutation`: Pure-`ZF` contradiction from a single uniform bound `η_star < lam0` on all hereditary coefficients of `treeSeq k` (even when depths and `q0`-fixed anchors vary arbitrarily with `k`).
- `t3_lw409_gen133_master_kernel`: Unified synthesis packaging all four results with `[]` axioms.

## Verification
- Toolchain: Lean `v4.36.0` (`-DwarningAsError=true`).
- Kernel checks: `leanchecker Gen133RoleCCores`, `Lean.collectAxioms` across both `env.constants.map₁` and `env.constants.map₂` (`bad=0`).
- Temporary `.olean` and `_audit_gen133.lean` cleaned up post-verification.
