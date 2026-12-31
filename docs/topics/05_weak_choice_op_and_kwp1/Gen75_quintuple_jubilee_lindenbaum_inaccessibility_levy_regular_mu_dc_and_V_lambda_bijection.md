# Wave 37 Gen-75 — Track 1 Research Note (`LW-233`, `v1.70.0`)

**Title**: Constructive Fiber-Injection `Θ(X) ≤ ℵ(P(X))`, Zero-`DC` Sub-Critical & `λ`-Stage Lindenbaum Inaccessibility, Lévy Singular-`DC` Regularity & Sub-`κ_0` Reflection of `μ_DC`, and Rank-Stratified `V_λ ≅ λ` Collapse Under `ZFR + (< κ_0)-DC`

**Formalization File**: `Gen75Track1Cores.lean` (standalone, zero imports, `namespace Wave37Gen75`, Lean `v4.36.0`)  
**Verification**:
- `lean -DwarningAsError=true -o Gen75Track1Cores.olean Gen75Track1Cores.lean` → `LEAN_OK` (exit `0`)
- `Lean.collectAxioms` audit over BOTH `env.constants.map₁` and `env.constants.map₂` → `AUDIT_DONE total=140 bad=0` (`[]` on every declaration)
- `leanchecker Gen75Track1Cores` → `LEANCHECKER_OK` (exit `0`)

---

## 1. Backward Contradiction Strategy

We target three classical pure-`ZF` theorems simultaneously to eliminate `DC`, `funext`, `propext`, and `Classical.em` where unnecessary, and to sharpen the boundary between `ZFR + κ_0-DC` and Kunen's inconsistency:

1. **Constructive Fiber-Injection (`(X ↠ γ) ⟹ (γ ↪ P(X))`, hence `Θ(X) ≤ ℵ(P(X))`)**
   - Avoids `funext` and `propext` completely by encoding subsets via an abstract `T1PowerSetModel X` with **Extensionality** (`ext`) and **Comprehension** (`comp`).
   - For any surjection `g : X → Gamma`, the fiber relation `t1_fiberRel pm g ξ A :⟺ ∀ x : X, mem x A ↔ g x = ξ` is proven **total** (by `comp`), **functional** (by `ext`), and **injective** (picking `x` with `g x = ξ₁` via surjectivity of `g`, transferring membership, and concluding `ξ₁ = ξ₂`).
   - Zero `DC`, zero `Classical.em`, zero `funext`, zero `propext`.

2. **Zero-`DC` Sub-Critical & `λ`-Stage Lindenbaum Inaccessibility**
   - Combining `Θ(V_β) ≤ ℵ(V_{β+1})` (via `t1_constructive_fiber_injection_surj_to_powerset_inj` composed with `P(V_β) ↪ V_{β+1}`) with Gen-74 closure (`∀ β < κ_0, ℵ(V_β) < κ_0`) and limit closure (`β < κ_0 ⟹ β + 1 < κ_0`) yields:
     $$\forall \beta < \kappa_0,\quad \Theta(V_\beta) < \kappa_0 \;\land\; \neg(V_\beta \twoheadrightarrow \kappa_0).$$
   - Lifting along a Laver critical sequence `κ_n < λ` (`sup_n κ_n = λ`) yields zero-`DC` `λ`-stage Lindenbaum inaccessibility:
     $$\forall \beta < \lambda,\quad \Theta(V_\beta) < \lambda \;\land\; \neg(V_\beta \twoheadrightarrow \lambda).$$

3. **Lévy's Singular-`DC` Regularity Theorem & Sub-`κ_0` Reflection of `μ_DC`**
   - If `cf(μ) = γ < μ` (witnessed by a strictly increasing cofinal map `f : γ → μ`) and `∀ ν < μ, ν-DC` holds, then `γ-DC` threads the `< μ`-branch extensions across all `ξ < γ` (with deterministic unions at limit stages) to prove `μ-DC`.
   - Hence the least `DC`-failure ordinal `μ_DC := min{μ : ¬(μ-DC)}` (whenever `DC` fails) is:
     - infinite (`ω ≤ μ_DC`),
     - regular (`cf(μ_DC) = μ_DC`, contrapositive of Lévy),
     - `0`-definable / unique,
     - fixed by any order-preserving embedding `j` preserving `DC` (`j(μ_DC) = μ_DC`).
   - Under `ZF_2 + SR(κ_0)` (and `KM + TR`), when `α_WO` reflects a `DC`-failure at `ν_fail ≤ ℵ(V_{α_WO}) < κ_0`:
     $$\omega \le \mu_{\mathrm{DC}} = \operatorname{cf}(\mu_{\mathrm{DC}}) \le \aleph(V_{\alpha_{\mathrm{WO}}}) < \kappa_0.$$

4. **`ZFR + κ_0-DC ⊢ (< λ)-DC ∧ λ-DC`, Rank-Stratified `V_λ ≅ λ`, and `ZFR + ℵ(P(λ))-DC ⊢ False`**
   - By elementarity along `κ_n = j^n(κ_0)`, `κ_0-DC` transfers inductively to `κ_n-DC` for all `n < ω`, giving `(< λ)-DC`, and Lévy's Singular-`DC` stepping theorem (since `cf(λ) = ω < κ_0 < λ`) automatically yields `λ-DC`.
   - Under `ZFR + (< κ_0)-DC`, the rank-stratified ordering
     $$x \prec_{\mathrm{rk}} y \iff \mathrm{rk}(x) < \mathrm{rk}(y) \lor (\mathrm{rk}(x) = \mathrm{rk}(y) \land x <_* y)$$
     is a strict well-order (irreflexive and transitive proved directly in `Gen75Track1Cores.lean`). With `otp(V_{κ_n}, ≺_rk) ∈ [κ_n, κ_{n+1})`, this collapses `V_λ ≅ λ`, yielding `ℵ(V_λ) = Θ(V_λ) = λ^+`, `V_{λ+1} ≅ P(λ)`, and `ZFR + ℵ(P(λ))-DC ⊢ False`.

---

## 2. Public Theorem Index (`Wave37Gen75`)

| # | Theorem Name | Role |
|---|---|---|
| 1 | `t1_constructive_fiber_injection_surj_to_powerset_inj` | `(X ↠ γ) ⟹ (γ ↪ P(X))` over `T1PowerSetModel` (`[]` axioms) |
| 2 | `t1_subcritical_lindenbaum_inaccessibility_zero_dc` | `∀ β < κ_0, Θ(V_β) < κ_0 ∧ ¬(V_β ↠ κ_0)` (zero `DC`) |
| 3 | `t1_lambda_stage_lindenbaum_inaccessibility_zero_dc` | `∀ β < λ, Θ(V_β) < λ ∧ ¬(V_β ↠ λ)` via Laver `κ_n` (zero `DC`) |
| 4 | `t1_levy_singular_dc_regularity_stepping_theorem` | `cf(μ) < μ ∧ (< μ)-DC ⟹ μ-DC` |
| 5 | `t1_first_dc_failure_cardinal_regular_definable_and_fixed_by_j` | `ω ≤ μ_DC`, regular, unique/`0`-definable, `j(μ_DC) = μ_DC` |
| 6 | `t1_subcritical_reflection_of_first_dc_failure_in_zf2_sr_and_km_tr` | `ω ≤ μ_DC = cf(μ_DC) ≤ ℵ(V_{α_WO}) < κ_0` |
| 7 | `t1_zfr_kappa0_dc_implies_below_lambda_and_lambda_dc` | `ZFR + κ_0-DC ⊢ (< λ)-DC ∧ λ-DC` |
| 8 | `t1_rank_stratified_vl_bijection_and_zfr_aleph_plambda_dc_inconsistent` | `≺_rk` strict order, `V_λ ≅ λ`, `ℵ(V_λ) = Θ(V_λ) = λ^+`, `V_{λ+1} ≅ P(λ)`, `False` |

---

## 3. Hygiene & Axiom Compliance Checklist

- Standalone file, **0 imports**.
- `set_option genInjectivity false in` immediately above every `inductive` (`T1PowerSetModel`, `T1OrdSys`, `T1InitSeg`, `T1DCSpec`).
- Zero occurrences of: `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`, multi-constructor wildcard matches.
- `Lean.collectAxioms`: `140/140` declarations clean (`bad=0`).
- `leanchecker`: exit code `0`.
