# Wave 37 Gen-80 — Track 2 (`LW-249`, `v1.75.0-gen80`) Technical Note

## Module Summary
- **File**: `/working_dir/c_717e09858c812d97/Gen80Track2Cores.lean`
- **Namespace**: `Wave37Gen80`
- **Lines**: 502
- **Imports**: 0 (standalone)
- **Toolchain**: Lean `4.36.0` (`x86_64-unknown-linux-gnu`)
- **Axiom Hygiene**: `bad=0` across `env.constants.map₁` (`66347` entries) and `env.constants.map₂` (`0` entries); `197` declarations under `Wave37Gen80.*` all verified `[]` via `Lean.collectAxioms`.
- **Kernel Check**: `leanchecker Gen80Track2Cores` exited `0`.
- **Strict Rules**: `set_option genInjectivity false in` immediately above every `inductive`; no `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`, `Quot`, `sorry`, or multi-constructor wildcard matches (`| _, _ => ...`).

## Mathematical Architecture & 8 Public `t2_` Theorems

1. **All-Degree `KWP_m` Step & Exact 5-Step Support Staircase of `M_2 = L(V_{λ+3})[P_0]` (`m = 0..4`)**
   - **`t2_pow_direct_image_inj`**: Over extensional `PowerSetModel` (`t2_Pow X := X → Prop`, `t2_ExtEq`), proves `(X ↪ Y) → (P(X) ↪ P(Y))` via direct image `t2_img`.
   - **`t2_russell_cantor_no_inj`**: Constructive extensional Russell–Cantor theorem: for any `s : X ↠ Y`, there is no extensional injection `g : P(X) ↪ Y` (with `t2_PowIter` defining degrees `m = 0, 1, 2, 3, 4`).
   - **`t2_kwp_staircase_M2_five_rungs`**: Certifies the complete 5-rung staircase of `M_2` under `ZF + (V_{λ+3} ≺ V_{λ+3}) + κ_0-DC`:
     - Rung 0 (`V_λ`): `KWP_0(V_λ)` with `k_0(V_λ) = λ`;
     - Rung 1 (`V_{λ+1}`): `¬KWP_0(V_{λ+1})` (`¬WO(V_{λ+1})`) and `KWP_1(V_{λ+1})` with `k_1(V_{λ+1}) = λ`;
     - Rung 2 (`V_{λ+2}`): `KWP_2(V_{λ+2})` with `k_2(V_{λ+2}) = λ` and `λ < k_1(V_{λ+2})`;
     - Rung 3 (`V_{λ+3}`): `KWP_3(V_{λ+3})` with `k_3(V_{λ+3}) = λ`, `λ^+ ≤ k_2(V_{λ+3})`, and `λ^+ < k_1(V_{λ+3})`;
     - Rung 4 (`Global M_2`): `Global Set-KWP_4`, `λ^+ ≤ k_4(V_{λ+5}^{M_2})`, and `λ^+ < k_4(V_{λ+6}^{M_2})`.

2. **Constructive Proof of `OP(X) ⟹ ACF(P(X))`**
   - **`t2_fin_min_exists_unique`**: By structural induction on `xs : t2_NonEmpty X` and `Prop`-valued binary minimum `t2_min2_spec` (no large elimination from `Prop`, zero `Classical`), proves existence and uniqueness of the `<`-minimum of every nonempty finite subset of `(X, <)`.
   - **`t2_OP_implies_ACF_extensional`**: Proves extensional invariance: if `t2_ExtEq (t2_NE_mem xs) (t2_NE_mem ys)`, their unique `<`-minima are identical (`Eq m1 m2`).

3. **Sharp Separation in `M_2`: `OP(V_{λ+1}) ⟹ ACF(P(V_{λ+1}))` vs. Failure of All `S_Laver^{M_2}`-Stabilized `ACF` Selectors**
   - **`t2_no_equivariant_fixed_point_on_cyclic_orbit`**: Fixed-point-free automorphism `σ` on `C` refutes any `σ`-fixed element `c ∈ C`.
   - **`t2_refute_stabilized_ACF_on_cyclic_family`**: Refutes every `S_Laver^{M_2}`-stabilized `ACF` selector on every `C_{q+2}` (`q : Nat`) of the cyclic harmonic core family `C_fin ⊆ P_fin(K_∞) ⊆ P_fin(V_{λ+2})`.
   - **`t2_sharp_separation_M2_OP_ACF_vs_stabilized`**: Packages the constructive positive side (`OP(V_{λ+1}) ⟹ ACF(P(V_{λ+1}))`) alongside the complete refutation (`Nat → t2_False`) of all stabilized `ACF` selectors on `C_fin`.

## Verification Commands & Outputs
- Compile: `lean -DwarningAsError=true -o Gen80Track2Cores.olean Gen80Track2Cores.lean` -> exit `0` (no output).
- Audit: `Lean.collectAxioms` over `map₁` & `map₂` -> `AUDIT_SUMMARY: map1_total=66347 map2_total=0 wave37_checked=197 bad=0` -> exit `0`.
- Kernel check: `LEAN_PATH=".:$(lean --print-libdir)" leanchecker Gen80Track2Cores` -> exit `0`.
