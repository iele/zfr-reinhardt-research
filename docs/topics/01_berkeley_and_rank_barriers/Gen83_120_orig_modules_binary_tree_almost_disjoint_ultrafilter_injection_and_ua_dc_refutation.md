# Wave 37 Gen-83 — Track 3 (`LW-259`, `v1.78.0-gen83`): Formalization & Audit Note

**Formalization file**: `Gen83Track3Cores.lean` (namespace `Wave37Gen83`, zero imports, all declarations `t3_`-prefixed)  
**Toolchain**: Lean 4 `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/`)

## Mathematical Results (`LW-259`)

1. **Binary-Tree Almost-Disjoint Family & Zero-Choice Pushforward Injection `2^ω ↪ NPUF(ω)` (`t3_prefCode_inj`, `t3_prefCode_almost_disjoint`, `t3_pushforward_prefCode_is_npuf`, `t3_uf_omega_inj_npuf`)**
   - Binary prefix value `t3_prefVal A 0 = 0`, `t3_prefVal A (n+1) = 2 * t3_prefVal A n + t3_bit01 (A n)` paired injectively with `n` via `t3_prefCode A n = t3_pair n (t3_prefVal A n)` (where `t3_pair i j = t3_pow2 i * (j + j + 1)`).
   - `t3_prefCode_inj`: injectivity of `n ↦ t3_prefCode A n` from `t3_pair_inj_left`.
   - `t3_prefCode_almost_disjoint`: if `A m₀ ≠ B m₀`, then `t3_prefCode A k = t3_prefCode B n → n ≤ m₀`, using `t3_pair_inj_left`, `t3_pair_inj_right`, and `t3_prefVal_ne_of_lt` (proved via `t3_nat_double_inj` and `t3_nat_even_ne_odd`, zero `Nat.mod`).
   - `t3_pushforward_prefCode_is_npuf`: for any `U0` satisfying `t3_IsNPUF U0`, its pushforward along `t3_prefCode A` satisfies `t3_IsNPUF`, using `n ≤ t3_pair n j` (`t3_le_pair_left`) to preserve unboundedness (`non_bdd`) constructively.
   - `t3_uf_omega_inj_npuf`: `ran(t3_prefCode A)` lies in `U_A`, whereas if `A m ≠ B m`, `{n | t3_prefCode B n ∈ ran(t3_prefCode A)} ⊆ [0, m]` fails `U0.non_bdd`; by decidability of `Bool` (`t3_bool_eq_of_not_ne`), `U_A = U_B → ∀ m, A m = B m` with zero Choice.

2. **Head-On Refutation Under Goldberg's `ZF + DC + rBC(λ_0) + UA` (`t3_not_wo_and_no_dc_npuf_omega`)**
   - Combines `t3_uf_omega_inj_npuf` with pullback hypotheses for `¬WO(2^ω)` and `ℵ(2^ω)-DC → False` to conclude `(WO_NPUF → False) ∧ (AlephDC_NPUF → False)`.

3. **Zero-`DC` `rBC(λ_0)` Corona Localization & Countdown `2(k+1)`-Block Shift Aperiodicity (`t3_npuf_union_eq_univ`, `t3_npuf_corona_not_in_range`, `t3_npuf_shift_aperiodic`)**
   - `t3_npuf_union_eq_univ`: every `U ∈ NPUF(K_h)` satisfies `∀ n, ∃ S, U S ∧ S n` (witnessed by `fun _ => True`).
   - `t3_npuf_corona_not_in_range`: instantiating at `n = 0` (`κ 0 = δ_0 = crit(h) ∉ ran(h)`) gives `InRan U → False` (`U ∉ ran(h)`).
   - `t3_npuf_shift_aperiodic`: using zero-`Nat.mod` countdown `2(k+1)`-block parity `t3_blockParity k x = (t3_iterStep k x (false, k)).1`, shifting by `k + 1` flips parity everywhere (`t3_blockParity_shift_flip`), so for every `m < n`, `∃ S, t3_shiftUF m U S ∧ (t3_shiftUF n U S → False)`.

## Verification Summary

| Check | Command / Scope | Result |
|---|---|---|
| Strict compile | `lean -DwarningAsError=true -o Gen83Track3Cores.olean Gen83Track3Cores.lean` | Exit `0`, zero warnings |
| Kernel check | `leanchecker Gen83Track3Cores` (with `$LEAN_BIN` on `PATH`) | Exit `0` |
| Axiom & prefix audit | `Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂` | `total=83 bad=0 unprefixed=0` (`[]` on every declaration) |

## Public Theorems (All `t3_`-prefixed)

1. `Wave37Gen83.t3_prefCode_inj`
2. `Wave37Gen83.t3_prefCode_almost_disjoint`
3. `Wave37Gen83.t3_pushforward_prefCode_is_npuf`
4. `Wave37Gen83.t3_uf_omega_inj_npuf`
5. `Wave37Gen83.t3_not_wo_and_no_dc_npuf_omega`
6. `Wave37Gen83.t3_npuf_union_eq_univ`
7. `Wave37Gen83.t3_npuf_corona_not_in_range`
8. `Wave37Gen83.t3_npuf_shift_aperiodic`

## Hygiene Notes

- Zero imports; zero `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.mod`, `Nat.right_distrib`, `Nat.le_step`, `#print axioms`, or multi-constructor wildcard matches.
- Core `Nat.add_sub_cancel` / `Nat.add_sub_cancel_left` introduced `propext` in `t3_npuf_shift_aperiodic`; both were replaced by custom zero-axiom `t3_nat_add_sub_cancel` and `t3_nat_add_sub_cancel_left`.
