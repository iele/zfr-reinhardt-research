# Wave 37 Gen-86 — Track 3 (`LW-268`, `v1.81.0-gen86`): Formalization & Audit Note

**Formalization file**: `Gen86Track3Cores.lean` (namespace `Wave37Gen86`, zero imports, all declarations `t3_`-prefixed)  
**Toolchain**: Lean 4 `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/`)

## Mathematical Results (`LW-268`)

1. **Zero-`DC` `rBC(λ_0)` Ghost-Core Absence on `V_{λ_0+1}` (`t3_vlambda1_agrees_below_delta0`, `t3_disagree_implies_in_tower_band`, `t3_vlambda1_not_in_range_of_band`, `t3_ghost_core_empty_on_vlambda1`)**
   - Ranks `< λ_0` are decomposed into `t3_RankBand.belowDelta0` (fixed pointwise by `h`) and `t3_RankBand.inTowerBand n` (shifted by `t3_bandShift` to `n + 1`).
   - `t3_bandShiftIter_not_in_range`: for every `n0 : Nat` and `b : t3_RankBand`, `t3_bandShiftIter (n0 + 1) b ≠ inTowerBand n0`.
   - `t3_vlambda1_agrees_below_delta0`: every `x ∈ V_{λ_0+1}` agrees identically with `h(x)` on `V_{δ_0}`.
   - `t3_disagree_implies_in_tower_band`: every disagreement witness `z` between `x` and `h(x)` lies in some tower band `[κ_n(h), κ_{n+1}(h))`.
   - `t3_vlambda1_not_in_range_of_band` & `t3_ghost_core_empty_on_vlambda1`: any disagreement witness at band `n0` forces `x ∉ ran(h^{n0 + 1})`, hence `Core_∞(h ↾ V_{λ_0+1}) = Fix(h ↾ V_{λ_0+1})` and `Ghost_∞(h) ∩ V_{λ_0+1} = ∅` in zero-`DC`, zero-`UA`.

2. **`Core_∞(h ↾ P(Ord)) = Fix(h ↾ P(Ord))` & Zero-Choice Union-Over-`V_{δ_0}` Equivariant `KWP_1` Expulsion (`t3_core_inf_ord_eq_fix`, `t3_core_inf_pow_ord_eq_fix`, `t3_kwp1_union_Vdelta0_expulsion`, `t3_zero_ua_cuf_sub_union_kwp1_refutation`)**
   - `t3_core_inf_ord_eq_fix`: 4-line `Acc.rec` collapse proving every `α ∈ Core_∞(hOrd)` satisfies `hOrd α = α`.
   - `t3_core_inf_pow_ord_eq_fix`: every `S : Ord → Prop` agrees with `hOrdSet S` at every ordinal `α ∈ Core_∞(hOrd)`.
   - `t3_kwp1_union_Vdelta0_expulsion`: for every `a ∈ V_{δ_0}` (`h a = a`), any `h`-equivariant `KWP_1` slice `W_a` with injective code `c_a : U → (Ord → Prop)` fixes every `x ∈ W_a` whose code lies in `Fix(hOrdSet)`. Taking the zero-Choice union over all `a ∈ V_{δ_0}` proves `CUF_{K_h}(λ_0) ∩ ⋃_{a ∈ V_{δ_0}} W_a^{KWP_1} = ∅`.
   - `t3_zero_ua_cuf_sub_union_kwp1_refutation`: head-on zero-`DC`, zero-`UA` refutation `ZF + rBC(λ_0) + UF(ω) + (CUF_{K_h}(λ_0) ⊆ ⋃_{a ∈ V_{δ_0}} W_a^{KWP_1}) ⊢ False`.

## Verification Summary

| Check | Command / Scope | Result |
|---|---|---|
| Strict compile | `lean -DwarningAsError=true -o Gen86Track3Cores.olean Gen86Track3Cores.lean` | Exit `0`, zero warnings |
| Kernel check | `leanchecker Gen86Track3Cores` (with `$LEAN_BIN` on `PATH`) | Exit `0` |
| Axiom & prefix audit | `Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂` | `total=60 bad=0 unprefixed=0` (`[]` on every declaration) |

## Public Theorems (All `t3_`-prefixed)

1. `Wave37Gen86.t3_vlambda1_agrees_below_delta0`
2. `Wave37Gen86.t3_disagree_implies_in_tower_band`
3. `Wave37Gen86.t3_vlambda1_not_in_range_of_band`
4. `Wave37Gen86.t3_ghost_core_empty_on_vlambda1`
5. `Wave37Gen86.t3_core_inf_ord_eq_fix`
6. `Wave37Gen86.t3_core_inf_pow_ord_eq_fix`
7. `Wave37Gen86.t3_kwp1_union_Vdelta0_expulsion`
8. `Wave37Gen86.t3_zero_ua_cuf_sub_union_kwp1_refutation`

## Hygiene Notes

- Zero imports; `set_option genInjectivity false in` immediately above `t3_RankBand`.
- Zero uses of `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`, `Nat.mod`, `Nat.right_distrib`, `Nat.le_step`, `rw` on `Iff`, `#print axioms`, or multi-constructor wildcard matches.
