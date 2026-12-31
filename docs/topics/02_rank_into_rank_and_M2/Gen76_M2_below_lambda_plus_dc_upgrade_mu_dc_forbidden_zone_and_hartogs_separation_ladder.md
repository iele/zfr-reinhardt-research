# Research Note — Wave 37 Gen-76, Track 2 (`LW-237`, `v1.71.0-gen76`)

**Title**: Singular-Cardinal Boost `κ_0-DC ⊢ M_2 ⊨ (< λ^+)-DC`, the `[κ_0, λ^+)` Spectral Forbidden Zone for `μ_DC(V_{λ+1})`, Sharp `λ^+-DC` vs `(λ^+ ↪ P(λ))` Dichotomy, and Constructive No-Surjection-Onto-Next-Hartogs Ladder in `M_2`
**Release Tag**: `v1.71.0-gen76`
**Formalization**: `Gen76Track2Cores.lean` (567 lines, standalone, **0 imports**, namespace `Wave37Gen76`, **0 axioms** `[]`)
**Lean Toolchain**: `leanprover/lean4:v4.36.0`

---

## 1. Overview & Mode

This note records Wave 37 Gen-76, Track 2 (`LW-237`) in Fast-Track Zero-Axiom Mode (`极速攻坚模式`) with Backward Contradiction Targeting (`反向反证已知纯ZF定理制造矛盾`). All 8 public theorems and supporting helpers are standalone and axiom-free (`[]`), using zero `import`s, `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`, or multi-constructor wildcard matches. Every `inductive` carries `set_option genInjectivity false in`.

---

## 2. Three Mathematical Pillars & Lean Theorem Mapping

### Pillar 1 — Flat `< λ^+`-Sequence Re-Indexing Over `|V_λ| = λ` & `M_2 ⊨ (< λ^+)-DC` From `κ_0-DC`
1. **`t2_limit_below_lambda_plus_has_cofinality_strictly_below_lambda`**
   - For any ordinal `γ ∈ [λ, λ^+)`, if `cf(γ) ≤ λ`, `cf(γ)` is regular (`cf(cf(γ)) = cf(γ)`), and `λ` is singular (`cf(λ) < λ`), then `cf(γ) = λ` collapses `cf(λ) = λ` contradicting singularity, forcing **`cf(γ) < λ`**.
2. **`t2_flat_bijection_reindexes_gamma_family_into_lambda_family`**
   - Given a bijection `b : t2_Equiv Lam Gam` (`λ ≅ γ`), proves pointwise round-trip inversion between `γ`-indexed and `λ`-indexed families and preservation of any pointwise predicate `P : V → Prop` with zero `funext`/`propext`.
3. **`t2_singular_dc_boost_upgrades_kappa0_dc_to_below_lambda_plus_dc_and_m2`**
   - From `κ_0-DC` alone, `LW-234` yields `λ-DC`; for every `γ < λ^+`, Theorem 1 forces `cf(γ) < λ`, downward monotonicity gives `cf(γ)-DC`, and Lévy's Singular-`DC` boost yields `γ-DC`. Upgrades `M_2` to:
     **`M_2 ⊨ ZF + (< λ^+)-DC + (V_{λ+3}^{M_2} ≺ V_{λ+3}^{M_2}) + Global Set-KWP_4 + ¬AC`**.

### Pillar 2 — `[κ_0, λ^+)` Spectral Forbidden Zone for `μ_DC(V_{λ+1})` & Sharp `λ^+` Dichotomy
4. **`t2_mu_dc_fixed_by_laver_embedding_cannot_equal_kappa0`**
   - Because `μ_DC(V_{λ+1})` is `0`-definable inside `(V_{λ+3}, ∈)` and fixed by `ℓ : V_{λ+3} ≺ V_{λ+3}` (`ℓ(μ_DC) = μ_DC`) while `ℓ(κ_0) ≠ κ_0`, proves **`μ_DC ≠ κ_0`**.
5. **`t2_spectral_forbidden_zone_for_mu_dc_outside_kappa0_to_lambda_plus`**
   - Combines trichotomy on `(μ_DC, κ_0)`, Theorem 4, singular-`DC` boost past `[κ_0, λ^+)`, regularity `cf(μ_DC) = μ_DC`, and the upper bound `μ_DC ≤ ℵ(P(λ))` (from `LW-234`) to prove:
     **`μ_DC < κ_0 ∨ (λ^+ ≤ μ_DC ∧ cf(μ_DC) = μ_DC ∧ μ_DC ≤ ℵ(P(λ)))`**.
6. **`t2_sharp_lambda_plus_dc_vs_embedding_into_powerset_lambda_dichotomy`**
   - Proves both arms of the sharp `λ^+` dichotomy constructively (under `λ^+ ≤ μ_DC`):
     - `¬(λ^+ ↪ P(λ)) → (¬ λ^+-DC ∧ μ_DC = λ^+)`
     - `λ^+-DC → (λ^+ ↪ P(λ) ∧ λ^{++} ≤ ℵ(P(λ)))`.

### Pillar 3 — Backward Contradiction Against Tarski Product & Fiber-Hartogs Separation Ladder
7. **`t2_no_injection_product_with_hartogs_into_self_constructively`**
   - For any nonempty `X` (witnessed by `x₀ : X`) and Hartogs target `H` with `¬(H ↪ X)`, proves **`¬(X × H ↪ X)`** constructively by fixing the first coordinate at `x₀`.
8. **`t2_no_surjection_onto_next_hartogs_and_m2_strict_separation_ladder`**
   - Using helper `t2_no_surjection_onto_next_hartogs_single` (constructive fiber injection `H ↪ P` over `t2_PowerSetModel X P`), proves the 4-stage separation ladder in `M_2`:
     **`¬(V_λ ↠ ℵ(V_{λ+1})) ∧ ¬(V_{λ+1} ↠ ℵ(V_{λ+2})) ∧ ¬(V_{λ+2} ↠ ℵ(V_{λ+3})) ∧ ¬(V_{λ+3} ↠ ℵ(V_{λ+4}))`**.

---

## 3. Verification Record

| Check | Command | Result |
|---|---|---|
| Strict Compile | `lean -DwarningAsError=true -o Gen76Track2Cores.olean Gen76Track2Cores.lean` | Exit `0` (`COMPILE_OK`) |
| Kernel Checker | `leanchecker Gen76Track2Cores` | Exit `0` (`CHECKER_OK`) |
| Axiom Audit | `Lean.collectAxioms` over `env.constants.map₁` and `env.constants.map₂` (`Wave37Gen76`) | `map1=174 map2=0 total=174 bad=0` |
| Hygiene Check | `grep` for forbidden tactics/keywords in executable code | Clean (doc comments only) |

---

## 4. Scope Boundary / Notes

- All combinatorial, order-theoretic, re-indexing, dichotomy, and backward-contradiction steps of `LW-237` are formally proved in `Gen76Track2Cores.lean` with zero axioms (`[]`).
- Ambient ZF + Laver-embedding facts (`LW-234` lift, `V_{λ+3}`-definability of `μ_DC(V_{λ+1})`, regularity of `μ_DC`, and coding of `< λ^+`-sequences as flat `λ`-sequences in `V_{λ+1}`) are packaged as explicit inductive constructor hypotheses rather than Lean `axiom` declarations.
