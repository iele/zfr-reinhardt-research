# Wave 37 Gen-97 — Track 1 (`LW-299`, `v1.92.0-gen97`, 300th Structural Lemma Wave)

**Mode:** Fast-Track Zero-Axiom (`[]`) + Backward Contradiction Targeting  
**Standalone Lean File:** `/working_dir/c_6705a5668959e9be/Gen97Track1Cores.lean`  
**Toolchain:** Lean `4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`)  
**Namespace:** `Wave37Gen97` (zero imports, zero `structure`, zero `Classical`/`propext`/`funext`/`omega`/`by_cases`)

## Mathematical Results (`LW-299`)

### 1. Universal Right-Application Irreflexivity & Super-Critical Spine Acyclicity

- **Critical point range exclusion (`t1_crit_not_in_range`):** For any `g` in `t1_EmbSys` and any `α : Nat`: if `α < crit g`, then `g(α) = α < crit g`; if `crit g ≤ α`, then `crit g < g(crit g) ≤ g(α)`. In both cases `g(α) ≠ crit g`.
- **Universal right-application irreflexivity (`t1_self_app_irrefl`):** Since `crit(g ⋆ w) = g(crit w)`, `crit(g ⋆ w) ≠ crit g` immediately gives `g ⋆ w ≠ g` — even when `crit w < crit g`.
- **Non-decreasing embeddings (`t1_emb_nondecreasing`):** By induction on `β` using strict monotonicity on `Nat`, `β ≤ g(β)` for every `g` and `β`.
- **Super-critical spine acyclicity (`t1_super_crit_spine_lt`, `t1_super_crit_spine_ne`):** For any left-associated spine `t1_foldLeftApp app g (w₁ :: ws)` with `crit g ≤ crit w₁` and `∀ w ∈ ws, crit g < crit w`, the first step lifts `crit g < crit(g ⋆ w₁)`, and `t1_spine_tail_lt` preserves strict inequality along `ws` via `crit w ≤ acc(crit w)`. Hence `t1_foldLeftApp app g (w₁ :: ws) ≠ g`.

### 2. Right-Power Critical Climb & Pure-`ZF` Non-Associativity of `⋆`

- **Right-power critical climb (`t1_rightPow_crit`):** For `crit j = κ 0` and `j(κ k) = κ (k + 1)`, `crit(R_k(j)) = κ k` for every `k : Nat`.
- **Pairwise distinctness (`t1_rightPow_pairwise_ne`):** For strictly increasing `κ`, `k₁ ≠ k₂ → R_{k₁}(j) ≠ R_{k₂}(j)`.
- **Pure-`ZF` non-associativity (`t1_rightPow2_ne_leftPow2`):** `crit(R_2(j)) = κ 2`, whereas `crit(L_2(j)) = crit((j ⋆ j) ⋆ j) = (j ⋆ j)(κ 0) = κ 0` (since `κ 0 < κ 1 = crit(j ⋆ j)`). Since `κ 0 < κ 2`, `R_2(j) ≠ L_2(j)`.

## Public `t1_`-Prefixed Theorems (8 Total)

| # | Theorem Name | Statement Summary |
|---|--------------|-------------------|
| 1 | `Wave37Gen97.t1_crit_not_in_range` | `∀ g α, g(α) ≠ crit g` |
| 2 | `Wave37Gen97.t1_self_app_irrefl` | `∀ g w, g ⋆ w ≠ g` |
| 3 | `Wave37Gen97.t1_emb_nondecreasing` | `∀ g β, β ≤ g(β)` |
| 4 | `Wave37Gen97.t1_super_crit_spine_lt` | `crit g ≤ crit w₁ → AllSuperCrit (crit g) ws → crit g < crit(foldLeftApp g (w₁ :: ws))` |
| 5 | `Wave37Gen97.t1_super_crit_spine_ne` | `foldLeftApp g (w₁ :: ws) ≠ g` |
| 6 | `Wave37Gen97.t1_rightPow_crit` | `∀ k, crit(R_k(j)) = κ k` |
| 7 | `Wave37Gen97.t1_rightPow_pairwise_ne` | `∀ k₁ k₂, k₁ ≠ k₂ → R_{k₁}(j) ≠ R_{k₂}(j)` |
| 8 | `Wave37Gen97.t1_rightPow2_ne_leftPow2` | `R_2(j) ≠ L_2(j)` |

## Verification Summary

- `lean -DwarningAsError=true Gen97Track1Cores.lean`: **exit `0`**, zero warnings, zero errors.
- `lean -DwarningAsError=true -o Gen97Track1Cores.olean Gen97Track1Cores.lean`: **exit `0`**.
- `leanchecker Gen97Track1Cores`: **exit `0`** (`LEANCHECKER_EXIT=0`).
- `Lean.collectAxioms` audit across both `env.constants.map₁` and `env.constants.map₂`:
  - `map₁: checked=64, bad=0`
  - `map₂: checked=0, bad=0`
  - `TOTAL: checked=64, bad=0` (axiom list `[]` on every declaration).
- Forbidden-token grep (`structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`, `Nat.mod`, `Nat.mul_add`, `Nat.add_mul`, `Nat.right_distrib`, `Nat.le_step`, `import`, `#print axioms`): **0 code matches** (1 mention only inside a comment).

## Scope / Abstraction Boundary

`Gen97Track1Cores.lean` formalizes the critical-point algebra of the elementary embedding shelf (`t1_EmbSys` with `set_option genInjectivity false`) in standalone Lean `4.36.0` over `Nat`. It does not import Mathlib or construct the full cumulative hierarchy `V_λ` or elementary embeddings inside ZF; it constructively verifies (axiom list `[]`, zero `DC`/`AC`) every deduction from the critical-point axioms.
