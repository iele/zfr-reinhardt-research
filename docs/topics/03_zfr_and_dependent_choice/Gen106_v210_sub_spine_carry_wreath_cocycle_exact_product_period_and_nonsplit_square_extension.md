# Wave 39 Gen-106 — Track 1 (`LW-326`, `v2.1.0-gen106`)

**Milestone:** Opening the `v2.x` Era & Second Hundred Waves (Fast-Track Zero-Axiom Mode `[]` + Backward Contradiction Targeting).

## Mathematical Target

Multi-Phase Sub-Spine Carry-Wreath Cocycle $W_{p+2, q+2} \subseteq V_{\lambda+2}$ of exact period $(p+2)(q+2)$ and non-split cyclic prime-power extensions $\mathbb{Z}/((p+2)(q+2))\mathbb{Z} \twoheadrightarrow \mathbb{Z}/(p+2)\mathbb{Z}$ across `ZFR` (using zero `Nat.mod` and zero `Nat.sub`).

- Partition `K = {κ_n : n < ω}` into `P = p + 2 ≥ 2` congruence sub-spines `Y_{P, c} = {κ_{P*m + c} : m < ω}` (`0 ≤ c < P`).
- Dynamics `t1_carryStep p q (c, r)`:
  - if `c < p + 1`, `(c + 1, r)` (charge shift `0`);
  - if `c = p + 1`, `(0, t1_modPred q r)` (carry charge `-1 mod (q + 2)`).

## Standalone Lean 4 Module

- **File:** `/working_dir/c_6705a5668959e9be/Gen106Track1Cores.lean`
- **Namespace:** `Wave39Gen106`
- **Imports:** None (standalone zero-axiom Lean 4 `v4.36.0`)

### 8 Required Public `t1_`-Prefixed Theorems

| # | Theorem | Statement Summary |
|---|---|---|
| 1 | `t1_carry_preserves_bounds` | `t1_carryStep p q` preserves `c < p + 2 ∧ r < q + 2`. |
| 2 | `t1_iter_phase_shift` | For `c + d < p + 2`, `d` steps send `(c, r)` to `(c + d, r)`. |
| 3 | `t1_phase_wrap_carry` | `p + 2` steps send `(c, r)` to `(c, t1_modPred q r)` (returning to phase `c` with carry `-1 mod (q + 2)`). |
| 4 | `t1_iter_pred_period` | `t1_modPred q` has exact period `q + 2` and no fixed point for `1 ≤ m < q + 2`. |
| 5 | `t1_carry_full_period` | `(q + 2) * (p + 2)` steps fix every `(c, r)` with `c < p + 2, r < q + 2`. |
| 6 | `t1_carry_no_shorter_fix` | No positive step count `1 ≤ M < (q + 2) * (p + 2)` fixes any valid `(c, r)`. |
| 7 | `t1_nonsplit_square_vs_diag` | Diagonal `t1_diagStep p` fixes every valid pair in `p + 2` steps, whereas `t1_carryStep p p` moves every valid pair at `p + 2` steps and has exact period `(p + 2)^2` (`p = 0 ⟹` period `4` non-split `ℤ/4ℤ ↠ ℤ/2ℤ`). |
| 8 | `t1_fiber_barrier_theorem` | `(p + 2)` steps fix every phase `c` and act on the fiber `{(c, r) : r < q + 2}` as a fixed-point-free transitive `(q + 2)`-cycle with no proper non-empty invariant subset. |

### Key Implementation Notes

- Zero `Nat.mod` and zero `Nat.sub`: uses custom `t1_mul`, `t1_modPred`, and `t1_sub` (defined via `Nat.pred` recursion with `t1_sub_zero := rfl`, `t1_sub_succ_succ`, and `t1_zero_sub`).
- Eliminated `propext` in `t1_sub_of_add_eq` by replacing `Nat.succ_ne_zero` with pure kernel `nomatch h`.
- Constructive division-with-remainder `t1_div_rem` decomposes any `1 ≤ M < (q + 2) * (p + 2)` as `a * (p + 2) + b` with `b < p + 2` to rule out shorter fixed pairs.

## Verification Results

- **Toolchain:** `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- `lean -DwarningAsError=true Gen106Track1Cores.lean`: **exit `0`**
- `lean -DwarningAsError=true -o Gen106Track1Cores.olean Gen106Track1Cores.lean`: **exit `0`**
- `leanchecker Gen106Track1Cores`: **exit `0`**
- `Lean.collectAxioms` audit (via `CoreM` over all `Wave39Gen106.*` declarations):
  - `map1: checked=101, bad=0`
  - `map2: checked=0, bad=0`
  - `EXIT_AXIOMS=0`
- Forbidden-token `grep`: clean of code matches (only lines 11 and 24 comments mentioning avoided constants/tactics).

## Scope & Abstraction Boundary

- The standalone Lean 4 module proves the exact carry-wreath period, fixed-point-freeness, non-split square contrast, and fiberwise transitivity barrier completely constructively over `Nat`.
- Realizing `W_{p+2, q+2}` as equivalence classes of `[Y_{p+2, c}]_fin` subsets inside `V_{λ+2}` under the elementary action of `j_{(d)}` in `ZFR` is a metatheoretic instantiation outside the zero-import Lean module.
