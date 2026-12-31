# Wave 37 Gen-96 — Track 1 (`LW-296`, `v1.91.0-gen96`)

**Mode:** Fast-Track Zero-Axiom (`[]`) + Backward Contradiction Targeting  
**Standalone Lean File:** `/working_dir/c_6705a5668959e9be/Gen96Track1Cores.lean`  
**Toolchain:** Lean `4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`)  
**Namespace:** `Wave37Gen96` (zero imports, zero `structure`, zero `Classical`/`propext`/`funext`/`omega`/`by_cases`)

## Mathematical Results (`LW-296`)

### 1. Universal `-1` Cocycle Action Across the Free 1-Generator Left-Distributive Laver Shelf `A_j`

- **Cyclic shifts mod `(k + 2)` (no `Nat.mod`):** `t1_modSucc k` and `t1_modPred k` satisfy `t1_modPred_modSucc_id` (`t1_modPred k (t1_modSucc k r) = r`), `t1_modSucc_modPred_id`, and fixed-point-freeness `t1_modSucc_ne_self` for all `r < k + 2`.
- **Shelf syntax & conjugation action:** `t1_ShelfTerm` (`gen | app u v`) acts on `{r < k + 2}` via mutually recursive `t1_shelfAct` and `t1_shelfInv`:
  - `t1_shelfAct k gen := t1_modPred k`, `t1_shelfInv k gen := t1_modSucc k`.
  - `t1_shelfAct k (app u v) r := t1_shelfAct k u (t1_shelfAct k v (t1_shelfInv k u r))`.
  - `t1_shelfInv k (app u v) r := t1_shelfAct k u (t1_shelfInv k v (t1_shelfInv k u r))`.
- **Universal `-1` cocycle (`t1_shelf_universal_cocycle`):** By structural induction on `e : t1_ShelfTerm`, for every `r < k + 2`, `t1_shelfAct k e r = t1_modPred k r` and `t1_shelfInv k e r = t1_modSucc k r`.
- **Left-distributivity (`t1_shelf_left_distrib`):** `t1_shelfAct k (app u (app v w)) r = t1_shelfAct k (app (app u v) (app u w)) r` for all `u, v, w` and `r < k + 2`.

### 2. Pure-`ZF` Corollaries on `A_j` (Zero `DC`, Zero `UF(ω)`)

- **Composition vs. self-application (`t1_comp_ne_app`):** On `A_3^*` (`k = 1`, `r = 0`), `(u ∘ v)` maps `0 ↦ 2 ↦ 1`, while `(u ⋆ v)` maps `0 ↦ 2`, giving `1 ≠ 2` for all `u, v ∈ A_j`.
- **Period-`(k+1)` inversion (`t1_iter_modPred_eq_modSucc`):** For every `r < k + 2`, `(t1_modPred k)^(k+1) r = t1_modSucc k r ≠ r`.
- **Universal shelf torsion-freeness (`t1_shelf_torsion_free`):** For every `e : t1_ShelfTerm` and `m < n`, setting `k := n - m - 1` (`n = m + (k + 1)`), `t1_iter (t1_shelfAct k e) m 0 ≠ t1_iter (t1_shelfAct k e) n 0`.
- **Universal shelf aperiodicity of `ACF(P_fin(V_{λ+2}))` (`t1_shelf_acf_aperiodic`):** For every `e : t1_ShelfTerm`, `m < n`, `n = m + (k + 1)`, and `r < k + 2`, `t1_iter (t1_shelfAct k e) (k + 1) r ≠ r`.
- **Universal shelf aperiodicity of `LO(V_{λ+2})` (`t1_shelf_lo_aperiodic`):** No antisymmetric order on `{x < k + 2}` with a minimum `rMin < k + 2` can preserve `rMin` under `(t1_shelfAct k e)^(k+1)`.

## Public `t1_`-Prefixed Theorems (8 Total)

| # | Theorem Name | Statement Summary |
|---|--------------|-------------------|
| 1 | `Wave37Gen96.t1_modPred_modSucc_id` | `r < k + 2 → t1_modPred k (t1_modSucc k r) = r` |
| 2 | `Wave37Gen96.t1_shelf_universal_cocycle` | `∀ k e r, r < k + 2 → t1_shelfAct k e r = t1_modPred k r ∧ t1_shelfInv k e r = t1_modSucc k r` |
| 3 | `Wave37Gen96.t1_shelf_left_distrib` | `t1_shelfAct k (app u (app v w)) r = t1_shelfAct k (app (app u v) (app u w)) r` |
| 4 | `Wave37Gen96.t1_comp_ne_app` | `∀ u v, t1_shelfAct 1 u (t1_shelfAct 1 v 0) ≠ t1_shelfAct 1 (app u v) 0` |
| 5 | `Wave37Gen96.t1_iter_modPred_eq_modSucc` | `∀ k r, r < k + 2 → t1_iter (t1_modPred k) (k + 1) r = t1_modSucc k r` |
| 6 | `Wave37Gen96.t1_shelf_torsion_free` | `∀ e m n, m < n → ∃ k, t1_iter (t1_shelfAct k e) m 0 ≠ t1_iter (t1_shelfAct k e) n 0` |
| 7 | `Wave37Gen96.t1_shelf_acf_aperiodic` | `∀ e m n k r, n = m + (k + 1) → r < k + 2 → t1_iter (t1_shelfAct k e) (k + 1) r ≠ r` |
| 8 | `Wave37Gen96.t1_shelf_lo_aperiodic` | No antisymmetric order on `{x < k + 2}` has its minimum fixed by `e^{k+1}` |

## Verification Summary

- `lean -DwarningAsError=true Gen96Track1Cores.lean`: **exit `0`**, zero warnings, zero errors.
- `lean -DwarningAsError=true -o Gen96Track1Cores.olean Gen96Track1Cores.lean`: **exit `0`**.
- `leanchecker Gen96Track1Cores`: **exit `0`** (`LEANCHECKER_EXIT=0`).
- `Lean.collectAxioms` audit across both `env.constants.map₁` and `env.constants.map₂`:
  - `map₁: checked=75, bad=0`
  - `map₂: checked=0, bad=0`
  - `TOTAL: checked=75, bad=0` (axiom list `[]` on every declaration).
- Forbidden-token grep (`structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`, `Nat.mod`, `Nat.mul_add`, `Nat.add_mul`, `Nat.right_distrib`, `Nat.le_step`, `import`, `#print axioms`): **0 code matches** (2 mentions only inside comments).

## Scope / Abstraction Boundary

`Gen96Track1Cores.lean` formalizes the algebraic left-distributive shelf action, universal `-1` cocycle, torsion-freeness, and cyclic `ACF`/`LO` aperiodicity theorems in standalone Lean `4.36.0` over `t1_ShelfTerm` and `{r < k + 2}`. It does not import Mathlib or construct the full cumulative hierarchy `V_λ` or elementary embeddings inside ZF; it constructively verifies (axiom list `[]`) every algebraic deduction from the shelf conjugation law.
