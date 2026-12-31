# Wave 37 Gen-91 — Track 3 (`LW-283`, `v1.86.0-gen91`): Formalization & Audit Note

**Formalization file**: `Gen91Track3Cores.lean` (namespace `Wave37Gen91`, zero imports, all declarations `t3_`-prefixed)  
**Toolchain**: Lean 4 `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/`)

## Mathematical Results (`LW-283`)

1. **Zero-`DC`, Zero-`AC` Proto-to-Full Rank-Berkeley Collapse (`t3_least_proto_rbc_is_limit`, `t3_least_proto_rbc_is_full_rbc`, `t3_proto_iff_full_rbc_exists`)**
   - `t3_least_proto_rbc_is_limit`: proves the least `0`-proto rank-Berkeley cardinal `lambda_min` cannot be a successor ordinal `succOrd β₀`: at a reflected rank `η > max(lambda_min, α₁^*)`, an embedding `e : V_η ≺ V_η` (`crit(e) < lambda_min`) fixes `0`-definable `β₀` (ruling out `crit(e) = β₀` via `crit(e) < e(crit(e))`), forcing `crit(e) < β₀` and contradicting the failure rank `α₁^*`.
   - `t3_least_proto_rbc_is_full_rbc`: proves no pair `(β₀, α₀)` with `β₀ < lambda_min < α₀` can bound all `crit(j) < lambda_min` on `V_{α₀}` by `≤ β₀`, using limit-ordinality (`succOrd β₀ < lambda_min`), its failure rank `α₁^*`, and restriction from a reflected `η ≥ max(α₀, α₁^*)`.
   - `t3_proto_iff_full_rbc_exists`: proves `(∃ lam, ProtoRBC lam) ↔ (∃ lam, FullRBC lam)` in zero-`DC` `ZF`.

2. **Direct Constraints on Asperó's 2026 Open Question 2.5 (`ZF + Set-OP + rBC`) (`t3_iterDec_succ_eq_incMod`, `t3_h_fixed_selector_refuted_by_iter`, `t3_every_acf_selector_aperiodic`, `t3_every_lo_aperiodic`, `t3_lo_empty_in_def_Vlambda_min_ord`)**
   - `t3_iterDec_succ_eq_incMod`: proves the coprime `(q + 1)`-cycle identity `t3_iterDec k (k + 1) r = t3_incMod k r ≠ r` (zero `Nat.mod`, zero `Nat.gcd`).
   - `t3_h_fixed_selector_refuted_by_iter`: instantiating `q = d + 2 = (d + 1) + 1`, any `h^{d+1}`-fixed selector on `A_{d+2}^*(h)` contradicts `t3_iterDec d (d + 1) r0 ≠ r0`.
   - `t3_every_acf_selector_aperiodic`: every finite-choice selector `F ∈ ACF(P_fin(V_{lambda_min+2}))` is 100% aperiodic under every `rBC` embedding `h` (`∀ m < n, h^m(F) ≠ h^n(F)`).
   - `t3_every_lo_aperiodic`: via the `h`-equivariant canonical bridge `LO ↦ ACF`, every linear order `L ∈ LO(V_{lambda_min+2})` is 100% aperiodic under every `rBC` embedding `h` (`∀ m < n, h^m(L) ≠ h^n(L)`).
   - `t3_lo_empty_in_def_Vlambda_min_ord`: combining cofinal `FullRBC(lambda_min)` with least-code moved-ordinal stripping and aperiodicity, proves `LO(V_{lambda_min+2}) ∩ Def((V_{lambda_min+4}, ∈), V_{lambda_min} ∪ (lambda_min + 4)) = ∅` (zero `DC`, zero `UF(ω)`, zero `UA`).

## Verification Summary

| Check | Command / Scope | Result |
|---|---|---|
| Strict compile | `lean -DwarningAsError=true -o Gen91Track3Cores.olean Gen91Track3Cores.lean` | Exit `0`, zero warnings |
| Kernel check | `PATH="$LEAN_BIN:$PATH" LEAN_PATH="." leanchecker Gen91Track3Cores` | Exit `0` |
| Axiom & prefix audit | `Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂` | `total=70 bad=0 unprefixed=0` (`[]` on every declaration) |

## Public Theorems (All `t3_`-prefixed)

1. `Wave37Gen91.t3_least_proto_rbc_is_limit`
2. `Wave37Gen91.t3_least_proto_rbc_is_full_rbc`
3. `Wave37Gen91.t3_proto_iff_full_rbc_exists`
4. `Wave37Gen91.t3_iterDec_succ_eq_incMod`
5. `Wave37Gen91.t3_h_fixed_selector_refuted_by_iter`
6. `Wave37Gen91.t3_every_acf_selector_aperiodic`
7. `Wave37Gen91.t3_every_lo_aperiodic`
8. `Wave37Gen91.t3_lo_empty_in_def_Vlambda_min_ord`

## Hygiene Notes

- Zero imports; zero `sorry`; zero `inductive` declarations added (all proofs use pure `Nat`, `Ord`, `Emb`, and `V` combinators).
- Zero uses of `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`, `Nat.mod`, `Nat.mul_add`, `Nat.add_mul`, `Nat.right_distrib`, `Nat.le_step`, `rw` on `Iff`, `#print axioms`, or multi-constructor wildcard matches.
