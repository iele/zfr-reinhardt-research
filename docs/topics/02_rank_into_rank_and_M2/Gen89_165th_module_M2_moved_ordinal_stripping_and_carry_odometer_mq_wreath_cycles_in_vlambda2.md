# Wave 37 Gen-89 — Track 2 (`LW-276`, `v1.84.0-gen89`)

## Scope & Milestone
- **Module**: `Gen89Track2Cores.lean` (namespace `Wave37Gen89`, 407 lines, zero imports, zero axioms `[]`)
- **Milestone**: `LW-276` (165th Lean 4 Module, 275+ Lemmas & 427 Notes Triple Milestone)
- **Lean Toolchain**: `4.36.0` (`leanprover/lean4:v4.36.0`)

## Summary of Results

### Part 1: Least-Code Moved-Ordinal Stripping Across `⋃_{a ∈ V_{κ₀}} Def((V_{λ+2}, ∈), {a, [K]_fin} ∪ (λ+2))`
- For every `a ∈ V_{κ₀}` (`ℓ(a) = a`) and `[K]_fin ∈ Fix(ℓ)`, let `W_a^{(2)} := Def((V_{λ+2}, ∈), {a, [K]_fin} ∪ (λ+2)) ∈ V_{λ+3}` include all elements definable over `(V_{λ+2}, ∈)` from `a`, `[K]_fin`, and any finite tuple of ordinals `ξ⃗ < λ + 2` (including moved ordinals `κ₀, κ₁, …`).
- Using a 3-line `t2_isMin` uniqueness collapse (requiring no `Acc` well-foundedness), any element uniquely minimized under a strict order `lt` preserved by `ℓ` is fixed by `ℓ`, stripping moved ordinal parameters without invoking `DC` or `UF(ω)`.
- Consequently, `A_q^*` is disjoint from `⋃_{a ∈ V_{κ₀}} W_a^{(2)}`, and no selector or `ℓ`-invariant linear order on `A_q^*` can lie inside this union.

### Part 2: Zero-`UF(ω)` Carry-Odometer `(m · q)`-Cycle Wreath Action (`m = p + 2`, `q = k + 2`)
- On arithmetic-progression `E_fin`-classes `C_{m, r} = [K^{(m, r)}]_fin ⊆ V_{λ+2}` indexed by valid coordinates `(r, s)` with `0 ≤ r ≤ p + 1` and `0 ≤ s ≤ k + 1` (`t2_Odom`, `t2_odomValid`), the carry-odometer step `t2_odomStep p k` increments `r` when `r < p + 1` and wraps `r` to `0` while decrementing `s` mod `k + 2` via `t2_modPred (k + 1)` when `r = p + 1`.
- Proved constructively with zero `Nat.mod`, zero `Nat.mul_add`, zero `Nat.add_mul`, zero `Classical`, zero `funext`, and zero `propext`:
  - Zero fixed cells for every `(r, s)`.
  - Exact `m = p + 2` carry at `(0, s)` and for every valid `(r, s)`.
  - Exact `(m · q)`-cycle return `t2_iter (t2_odomStep p k) ((p + 2) * (k + 2)) (r, s) = (r, s)` for every valid `(r, s)`.
  - `ℓ`-fixed orbit family `A_{m, q}^* ∈ V_{λ+3}`.

## Public Theorems (`Wave37Gen89`, all `t2_`-prefixed)
1. `t2_thm1_min_unique_fixed` (line 245) — 3-line `t2_isMin` uniqueness collapse fixing any `ℓ`-invariant minimum.
2. `t2_thm2_Aq_star_disjoint_union_Wa` (line 262) — Disjointness of `A_q^*` from `⋃_{a ∈ V_{κ₀}} W_a^{(2)}`.
3. `t2_thm3_no_selector_or_order_in_Wa` (line 282) — Impossibility of any selector or `ℓ`-invariant linear order in `W_a^{(2)}`.
4. `t2_thm4_odom_no_fixed_cell` (line 299) — `t2_odomStep p k (t2_Odom.mk r s) ≠ t2_Odom.mk r s` for all `p, k, r, s`.
5. `t2_thm5_odom_m_steps_carry` (line 314) — Single-tower `m = p + 2` carry at `(0, s)`.
6. `t2_thm6_odom_m_steps_general` (line 327) — General `m = p + 2` shift for every valid `r ≤ p + 1`.
7. `t2_thm7_odom_mq_cycle_return` (line 372) — Exact `(p + 2) * (k + 2)`-cycle return for every valid `(r, s)`.
8. `t2_thm8_Amq_star_fixed_in_Vlam3` (line 397) — `A_{m, q}^*` invariance inside `V_{λ+3}`.

## Verification
- **Compile**: `lean -DwarningAsError=true -o Gen89Track2Cores.olean Gen89Track2Cores.lean` -> `COMPILE_OK` (exit `0`, zero warnings).
- **Kernel checker**: `leanchecker Gen89Track2Cores` -> `LEANCHECKER_OK` (exit `0`).
- **Axiom audit** (`Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂`): `AUDIT_DONE total=57 bad=0` (every `Wave37Gen89.*` declaration has axiom set `[]`).
- **Hygiene fixes applied during verification**:
  - Replaced `Nat.add`/`Nat.mul` with `+`/`*` in `t2_iter_add`, `t2_iter_mul`, and `hsplit` inside `t2_modPred_cycle`.
  - Replaced `Nat.add_sub_cancel_left` with an inline induction helper `h_add_sub` inside `t2_modPred_cycle`.
  - Replaced `Nat.succ_sub` in `h_sub_add` and `Nat.lt_or_ge`/`Nat.sub_pos_of_lt` in `hle_sub` with pure zero-axiom inductions on `Nat`, eliminating all `propext` dependencies (`bad=4 -> bad=3 -> bad=0`).
  - Fixed `Nat.le_refl (r + 1)` to `Nat.le_of_eq heq.1` in `t2_thm4_odom_no_fixed_cell`.
