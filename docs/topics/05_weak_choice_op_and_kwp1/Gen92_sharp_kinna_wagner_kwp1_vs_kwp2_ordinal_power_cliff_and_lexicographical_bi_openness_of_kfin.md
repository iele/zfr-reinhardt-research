# Wave 37 Gen-92 — Track 1 (`LW-284`, `v1.87.0-gen92`)

**Mode:** Fast-Track Zero-Axiom (`[]`) + Backward Contradiction Targeting  
**Standalone Lean File:** `/working_dir/c_6705a5668959e9be/Gen92Track1Cores.lean`  
**Toolchain:** Lean `4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`)  
**Namespace:** `Wave37Gen92` (zero imports, zero `structure`, zero `Classical`/`propext`/`funext`/`omega`/`by_cases`)

## Mathematical Results (`LW-284`)

### 1. Pure-`ZF` Ordinal-Subset Period-`2` Collapse & `KWP_1` Expulsion / Laver Aperiodicity

- **Core mechanism (`Per_2^*(g) ∩ P^1(Ord) = ∅`):** For any elementary `g` acting on `P^1(Ord)` equipped with `minSymDiff : SetOrd → SetOrd → Nat` witnessing `z₁ ≠ z₂ → minSymDiff z₁ z₂ ∈ z₁ Δ z₂`, symmetry `minSymDiff a b = minSymDiff b a`, elementarity `gOrd (minSymDiff z (gSet z)) = minSymDiff (gSet z) (gSet (gSet z))`, and `x ∈ z ↔ gOrd x ∈ gSet z`, no `Z ∈ P^1(Ord)` can satisfy `gSet Z ≠ Z ∧ gSet (gSet Z) = Z`.
  - Setting `ξ_* := minSymDiff Z (gSet Z)`, we obtain `gOrd ξ_* = minSymDiff (gSet Z) (gSet (gSet Z)) = minSymDiff (gSet Z) Z = ξ_*`.
  - Hence `ξ_* ∈ Z ↔ gOrd ξ_* ∈ gSet Z ↔ ξ_* ∈ gSet Z`, contradicting `ξ_* ∈ Z Δ gSet Z`.
- **Multi-level Laver aperiodicity:** For any `ι : P^2(λ) ↪ P^1(Ord)` (`ι ∈ KWP_1(P^2(λ))`) and any `d : Nat`, `m < n`, let `p = n - m ≥ 1` (`t1_lt_exists_pos_diff`). If `(j_{(d)})^m(ι) ≡ (j_{(d)})^n(ι)`, then `g := (j_{(d)})^p` commutes with `ι_m := (j_{(d)})^m(ι)`. Evaluating `ι_m` at the period-`2` cell `Y_0 = 𝒴_{2p, 0} ∈ A_{2p}^* ⊆ P^2(λ)` yields `Z := ι_m(Y_0) ∈ P^1(Ord)` with `gSet Z ≠ Z ∧ gSet (gSet Z) = Z`, deriving `False`.
- **`[K]_fin`-free expulsion from `OD(V_λ)`:**
  - `KWP_1(P^2(λ)) ∩ OD(V_λ) = ∅`: If `ι` is `j_{(d)}`-fixed (`m = 0, n = 1, p = 1`), the `A_2^*` period-`2` cell derives `False`.
  - `KWP_1(V_{λ+2}) ∩ OD(V_λ) = ∅`: Pulling back any `j_{(d)}`-fixed `ιV2 : V_{λ+2} ↪ P^1(Ord)` along the `j_{(d)}`-equivariant embedding `P^2(λ) ↪ V_{λ+2}` yields a `j_{(d)}`-fixed `KWP_1` injection on `P^2(λ)`, deriving `False`.

### 2. Sharp `KWP_1` vs. `KWP_2` Cliff & Constructive `<_{lex}`-Bi-Openness of `[K]_fin`

- **`KWP_2(P^2(λ)) ∩ OD ≠ ∅`:** The identity `t1_kwp2_id : P^2(λ) → P^2(λ)` is injective, `0`-definable, and `j_{(d)}`-fixed for every `d : Nat`.
- **Period-`(q+2)` survival in `P^2(λ)`:** For every `q : Nat`, the explicit cyclic phase map `t1_cycNext (q + 2)` (defined without `Nat.mod`) satisfies `iter^(q+2)(0) = 0` and `iter^k(0) = k ≠ 0` for all `1 ≤ k < q + 2`.
- **Constructive `<_{lex}`-bi-openness of `[K]_fin ⊆ P^1(λ)` (zero `DC`, zero `UF(ω)`):** For every `S ∈ [K]_fin` with witnesses `a ∈ S` and `b ∉ S`:
  - Deleting `a` yields `S^- ∈ [K]_fin` with `S^- Δ S = {a}`, hence `min(S^- Δ S) = a ∈ S \ S^-` and `S^- <_{lex} S`.
  - Inserting `b` yields `S^+ ∈ [K]_fin` with `S Δ S^+ = {b}`, hence `min(S Δ S^+) = b ∈ S^+ \ S` and `S <_{lex} S^+`.
  - Therefore `[K]_fin` has zero `<_{lex}`-minima and zero `<_{lex}`-maxima.

## Public `t1_`-Prefixed Theorems (8 Total)

| # | Theorem Name | Statement Summary |
|---|--------------|-------------------|
| 1 | `Wave37Gen92.t1_no_period2_setOrd` | `∀ Z : SetOrd, ¬ (gSet Z ≠ Z ∧ gSet (gSet Z) = Z)` |
| 2 | `Wave37Gen92.t1_no_period2_kwp1_fixed` | No `ι ∈ KWP_1(P^2(λ))` commutes with `g` having a period-`2` cell `Y_0` |
| 3 | `Wave37Gen92.t1_laver_aperiodic_kwp1` | `∀ d m n, m < n → ¬ t1_FuncEq ((j_d)^m ι) ((j_d)^n ι)` |
| 4 | `Wave37Gen92.t1_kwp1_p2_not_od_vlambda` | `j_d(ι) ≡ ι → False` (`KWP_1(P^2(λ)) ∩ OD(V_λ) = ∅`) |
| 5 | `Wave37Gen92.t1_kwp1_vlambda2_not_od_vlambda` | `j_d`-fixed `ιV2 : V_{λ+2} ↪ P^1(Ord) → False` (`KWP_1(V_{λ+2}) ∩ OD(V_λ) = ∅`) |
| 6 | `Wave37Gen92.t1_kwp2_p2_has_od_fixed` | `id_{P^2(λ)}` is injective and `j_d`-fixed for all `d` (`KWP_2(P^2(λ)) ∩ OD ≠ ∅`) |
| 7 | `Wave37Gen92.t1_period_survives_p2` | Explicit cyclic period-`(q+2)` witness (`t1_cycNext (q + 2)`) for all `q : Nat` |
| 8 | `Wave37Gen92.t1_kfin_lex_bi_open` | Every `S ∈ [K]_fin` has `S^- <_{lex} S <_{lex} S^+` in `[K]_fin` |

## Verification Summary

- `lean -DwarningAsError=true Gen92Track1Cores.lean`: **exit `0`**, zero warnings, zero errors.
- `lean -DwarningAsError=true -o Gen92Track1Cores.olean Gen92Track1Cores.lean`: **exit `0`**.
- `leanchecker Gen92Track1Cores`: **exit `0`** (`LEANCHECKER_EXIT=0`).
- `Lean.collectAxioms` audit across both `env.constants.map₁` and `env.constants.map₂`:
  - `map₁: checked=120, bad=0`
  - `map₂: checked=0, bad=0`
  - `TOTAL: checked=120, bad=0` (every declaration in `Wave37Gen92` has axiom list `[]`).
- Forbidden-token grep (`structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`, `Nat.mod`, `Nat.mul_add`, `Nat.add_mul`, `Nat.right_distrib`, `Nat.le_step`, `import`, `#print axioms`): **0 code matches** (2 mentions only inside comments).

## Note on Scope / Abstraction Boundary

`Gen92Track1Cores.lean` formalizes the algebraic/combinatorial ZF core arguments inside standalone Lean `4.36.0` using explicit single-constructor `inductive` interfaces (`t1_ElemSetOrd`, `t1_Kwp1Inj`, `t1_LaverSystem`, `t1_V2Embed`, `t1_KFinSpace`) with `set_option genInjectivity false` and explicit pattern matching. It does **not** import Mathlib or formalize the full cumulative hierarchy `V_λ` / Woodin-style elementary embeddings `j_{(d)}` inside ZF; rather, it verifies constructively (zero axioms `[]`) that every deduction from the stated elementary-embedding and `[K]_fin` properties holds without `AC`, `DC`, `UF(ω)`, or `Classical`.
