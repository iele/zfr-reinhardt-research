# Wave 37 Gen-95 — Track 1 (`LW-293`, `v1.90.0-gen95`, Sextuple Grand Jubilee)

**Mode:** Fast-Track Zero-Axiom (`[]`) + Backward Contradiction Targeting  
**Standalone Lean File:** `/working_dir/c_6705a5668959e9be/Gen95Track1Cores.lean`  
**Toolchain:** Lean `4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`)  
**Namespace:** `Wave37Gen95` (zero imports, zero `structure`, zero `Classical`/`propext`/`funext`/`omega`/`by_cases`)

## Mathematical Results (`LW-293`)

### 1. Constructive Finite-Puncture Laver Generation of Every Cofinite Subset `K_{d₀} \ F`

- **Laver index-punch operator (`t1_punch m Y`):**
  - `i < m` → `Y i` (`κ_i < κ_m = crit(j_{(m)})` fixed).
  - `i = m` → `false` (`κ_m ∉ ran(j_{(m)} ↾ Ord)` punched out).
  - `i = j + 1 > m` → `Y j` (`j_{(m)}(κ_j) = κ_{j+1}`).
- **Single-point puncture identity (`t1_punch_single_eq_del`):** For every `r ≥ d₀`, `t1_punch r (t1_tail d₀)` is pointwise equal (`t1_ExtEq`) to `t1_del d₀ r`.
- **Finite-list puncture generation (`t1_punch_chain_gen`):** Using fuel-bounded structural recursion `t1_punchChainFuel d₀ fuel xs` (zero `termination_by` axioms) and `t1_shiftDown rs := rs.map Nat.pred`, every strictly sorted list `d₀ ≤ r₁ < r₂ < ... < r_k` (`t1_StrictSortedGe d₀ xs`) satisfies `t1_ExtEq (t1_punchChainFuel d₀ xs.length xs) (t1_tailWithout d₀ xs)`.

### 2. Zero-`DC` Infinite-Exponent Cofinite-Puncture Monochromaticity vs. Parity-Cocycle Expulsion

- **Puncture-chain invariance (`t1_punch_chain_color_inv`):** Any coloring `c : (Nat → Bool) → Ord` invariant under `t1_punch m` for all `m ≥ d₀` satisfies `c (t1_punchChainFuel d₀ xs.length xs) = c (t1_tail d₀)`.
- **Infinite-exponent cofinite-puncture monochromaticity (`t1_cofinite_monochromatic`):** Adding pointwise extensionality (`t1_ExtEq X Y → c X = c Y`), **every** `X` agreeing pointwise with `t1_tailWithout d₀ xs` (`t1_StrictSortedGe d₀ xs`) satisfies `c X = c (t1_tail d₀)` — zero `DC`, zero `UF(ω)`, zero `AD`!
- **Parity cocycle flip & expulsion (`t1_parity_cocycle_single_flip`, `t1_parity_cocycle_not_punch_inv`, `t1_parity_cocycle_not_od_vlambda`):** `t1_parityBool [d₀] ≠ t1_parityBool []` collides head-on with `t1_cofinite_monochromatic`, proving `c_par ∉ OD(V_λ)`.
- **Ramsey re-derivation of `𝒴_{even} ∉ OD(V_λ)` (`t1_yeven_not_od_vlambda`):** No extensional `t1_punch m`-invariant predicate (`m ≥ d₀`) can accept `t1_tail d₀` and reject `t1_tailWithout d₀ [d₀]`.

## Public `t1_`-Prefixed Theorems (8 Total)

| # | Theorem Name | Statement Summary |
|---|--------------|-------------------|
| 1 | `Wave37Gen95.t1_punch_single_eq_del` | `d₀ ≤ r → t1_ExtEq (t1_punch r (t1_tail d₀)) (t1_del d₀ r)` |
| 2 | `Wave37Gen95.t1_punch_chain_gen` | `xs.length ≤ fuel → t1_StrictSortedGe d₀ xs → t1_ExtEq (t1_punchChainFuel d₀ fuel xs) (t1_tailWithout d₀ xs)` |
| 3 | `Wave37Gen95.t1_punch_chain_color_inv` | `t1_punch m`-invariance (`m ≥ d₀`) implies `c (t1_punchChainFuel d₀ fuel xs) = c (t1_tail d₀)` |
| 4 | `Wave37Gen95.t1_cofinite_monochromatic` | Every cofinite `X ≡ t1_tailWithout d₀ xs` satisfies `c X = c (t1_tail d₀)` |
| 5 | `Wave37Gen95.t1_parity_cocycle_single_flip` | `t1_parityBool [d₀] ≠ t1_parityBool []` |
| 6 | `Wave37Gen95.t1_parity_cocycle_not_punch_inv` | No extensional `t1_punch d₀`-invariant `c` matches `t1_parityBool` on `[]` and `[d₀]` |
| 7 | `Wave37Gen95.t1_parity_cocycle_not_od_vlambda` | `c_par ∉ OD(V_λ)` from `t1_cofinite_monochromatic` |
| 8 | `Wave37Gen95.t1_yeven_not_od_vlambda` | `𝒴_{even} ∉ OD(V_λ)` from `t1_cofinite_monochromatic` |

## Verification Summary

- `lean -DwarningAsError=true Gen95Track1Cores.lean`: **exit `0`**, zero warnings, zero errors.
- `lean -DwarningAsError=true -o Gen95Track1Cores.olean Gen95Track1Cores.lean`: **exit `0`**.
- `leanchecker Gen95Track1Cores`: **exit `0`** (`LEANCHECKER_EXIT=0`).
- `Lean.collectAxioms` audit across both `env.constants.map₁` and `env.constants.map₂`:
  - Initial run caught `Quot.sound` in `t1_punch_chain_gen` and `t1_parity_cocycle_not_punch_inv` from direct `unfold ...; match Nat.decLt ...` elaboration; replaced with pure helpers (`t1_eq_or_lt_of_le`, `t1_lt_or_ge`, `t1_le_of_not_lt`, `t1_tailWithout_lt`, `t1_tailWithout_ge`).
  - Final run: `map₁: checked=121, bad=0`, `map₂: checked=0, bad=0`, `TOTAL: checked=121, bad=0` (axiom list `[]` on every declaration).
- Forbidden-token grep (`structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`, `Nat.mod`, `Nat.mul_add`, `Nat.add_mul`, `Nat.right_distrib`, `Nat.le_step`, `import`, `#print axioms`): **0 code matches** (1 mention only inside a comment).

## Scope / Abstraction Boundary

`Gen95Track1Cores.lean` formalizes the combinatorial/algebraic ZF core deductions in standalone Lean `4.36.0` over critical index predicates `Nat → Bool` and strictly sorted finite deletion lists `List Nat` (fuel-bounded recursion, zero `termination_by` axioms). It does not import Mathlib or construct the full cumulative hierarchy `V_λ` or Woodin-style elementary embeddings `j_{(m)}` inside ZF; it constructively verifies (axiom list `[]`, zero `DC`/`AC`/`UF(ω)`/`AD`) every deduction from the Laver puncture action and invariance hypotheses.
