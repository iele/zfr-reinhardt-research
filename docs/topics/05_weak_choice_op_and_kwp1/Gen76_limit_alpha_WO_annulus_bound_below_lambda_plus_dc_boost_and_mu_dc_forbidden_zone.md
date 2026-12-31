# Wave 37 Gen-76 — Track 1 Research Note (`LW-236`, `v1.71.0-gen76`)

**Title**: Transfinite Annulus-Patching Bound `μ_DC ≤ cf(α_WO)` for Limit `α_WO`, Pure-`ZF` Singular-Cardinal Boost `(< λ)-DC ⟺ λ-DC ⟺ (< λ^+)-DC`, the `[κ_0, λ^+)` Spectral Forbidden Zone for `μ_DC` in `ZFR`, and the Sharp `λ^+-DC` vs `(λ^+ ↪ P(λ))` Dichotomy

**Formalization File**: `Gen76Track1Cores.lean` (standalone, zero imports, `namespace Wave37Gen76`, Lean `v4.36.0`)  
**Verification**:
- `lean -DwarningAsError=true -o Gen76Track1Cores.olean Gen76Track1Cores.lean` → `LEAN_OK` (exit `0`)
- `Lean.collectAxioms` audit over BOTH `env.constants.map₁` and `env.constants.map₂` → `AUDIT_DONE total=119 bad=0` (`[]` on every declaration)
- `leanchecker Gen76Track1Cores` → `LEANCHECKER_OK` (exit `0`)

---

## 1. Mathematical Summary

### 1.1 Universal Transfinite Annulus-Patching Bound for Limit `α_WO`
If `α_WO` is a limit ordinal with cofinality `θ = cf(α_WO)` and `θ-DC` suffices to select strict well-orders `<_ξ` on the disjoint entry-stage annuli `A_ξ` (along a strictly increasing cofinal sequence `β : θ → α_WO`), then the patched lexicographic relation
$$x \prec y \iff \xi(x) < \xi(y) \lor \bigl(\xi(x) = \xi(y) \land x <_{\xi(x)} y\bigr)$$
is constructively proven to be irreflexive, transitive, trichotomous, and **well-founded via double `Acc.rec`** (`t1_patchLt_acc_aux`). This yields a strict well-order on `V_{α_WO}`, contradicting `¬WO(V_{α_WO})`. Therefore:
- `¬(cf(α_WO)-DC)`,
- `μ_DC ≤ cf(α_WO) ≤ α_WO`,
- `ω-DC ⟹ cf(α_WO) ≠ ω`.

Combined with the successor case `α_WO = β + 1 ⟹ μ_DC ≤ ℵ(V_{β+1}) < κ_0`, both cases establish the complete sub-critical bound `ω ≤ μ_DC = cf(μ_DC) < κ_0` in `ZF_2 + SR(κ_0)` (and `< κ_min` in `KM + TR`).

### 1.2 Pure-`ZF` Singular-Cardinal Boost: `(< λ)-DC ⟺ λ-DC ⟺ (< λ^+)-DC`
When `λ` is singular (`cf(λ) < λ`), any limit ordinal `γ ∈ [λ, λ^+)` whose cofinality `θ = cf(γ)` is regular and satisfies `θ ≤ λ` cannot have `θ = λ` (since `θ` is regular while `λ` is singular). Hence **`cf(γ) < λ`**. By well-founded ordinal induction (`Acc.rec` on `t1_wf O`) combining `succ_step` at successors and Lévy's Singular-`DC` Stepping Theorem (`macro_step`) at limits:
$$(< \lambda)\text{-}\mathrm{DC} \iff \lambda\text{-}\mathrm{DC} \iff (< \lambda^+)\text{-}\mathrm{DC}.$$
In single-embedding `ZFR`, elementarity transfer along `κ_n = j^n(κ_0)` upgrades `ZFR + κ_0-DC` directly to **`ZFR + κ_0-DC ⊢ (< λ^+)-DC`**.

### 1.3 The `[κ_0, λ^+)` Spectral Forbidden Zone & Sharp `λ^+-DC` Dichotomy
In `ZFR`:
1. `μ_DC ≠ κ_0` because `j(μ_DC) = μ_DC` while `κ_0 < j(κ_0)`.
2. If `κ_0 < μ_DC`, then `κ_0-DC` holds, which boosts to `(< λ^+)-DC`, forcing `λ^+ ≤ μ_DC`.

Therefore `μ_DC ∉ [κ_0, λ^+)`, yielding the spectral dichotomy:
$$\mu_{\mathrm{DC}} < \kappa_0 \quad\lor\quad \bigl(\lambda^+ \le \mu_{\mathrm{DC}} = \operatorname{cf}(\mu_{\mathrm{DC}}) \le \aleph(\mathcal{P}(\lambda))\bigr).$$

Combining `¬WO(P(λ))` (`V_{λ+1} ≅ P(λ)`) with Jech–Lévy at `μ = λ^+` under `(< λ^+)-DC`:
- `¬(λ^+ ↪ P(λ)) ⟹ ¬(λ^+-DC) ∧ μ_DC = λ^+`;
- `λ^+-DC ⟹ (λ^+ ↪ P(λ)) ∧ λ^{++} ≤ ℵ(P(λ))` (using successor minimality `t1_succ_le_of_lt`).

---

## 2. Public Theorem Index (`Wave37Gen76`)

| # | Theorem Name | Role |
|---|---|---|
| 1 | `t1_annulus_patching_lex_well_founded_order_constructive` | Double `Acc.rec` strict well-order on disjoint entry annuli |
| 2 | `t1_limit_alpha_wo_refutes_cf_dc_and_bounds_mu_dc` | `α_WO limit ⟹ ¬(cf(α_WO)-DC) ∧ μ_DC ≤ cf(α_WO) ≤ α_WO ∧ cf(α_WO) ≠ ω` |
| 3 | `t1_two_case_subcritical_bound_for_mu_dc_in_zf2_sr_and_km_tr` | Successor vs limit cases yield `ω ≤ μ_DC = cf(μ_DC) < κ_0` |
| 4 | `t1_singular_limit_below_lambda_plus_has_cofinality_lt_lambda` | Singular `λ` forces `cf(γ) < λ` for every regular `cf(γ) ≤ λ` |
| 5 | `t1_pure_zf_singular_cardinal_dc_boost_equiv` | `(< λ)-DC ⟺ λ-DC ⟺ (< λ^+)-DC` via `Acc.rec` + Lévy stepping |
| 6 | `t1_zfr_kappa0_dc_boosts_to_below_lambda_plus_dc` | `ZFR + κ_0-DC ⊢ λ-DC ∧ (< λ^+)-DC` |
| 7 | `t1_zfr_spectral_forbidden_zone_for_mu_dc` | `μ_DC ∉ [κ_0, λ^+)` and spectral dichotomy in `ZFR` |
| 8 | `t1_sharp_lambda_plus_dc_vs_powerset_lambda_injection_dichotomy` | `¬(λ^+ ↪ P(λ)) ⟹ μ_DC = λ^+`; `λ^+-DC ⟹ (λ^+ ↪ P(λ)) ∧ λ^{++} ≤ ℵ(P(λ))` |

---

## 3. Hygiene & Axiom Compliance Checklist

- Standalone file, **0 imports**.
- `set_option genInjectivity false in` immediately above every `inductive` (`T1OrdSys`, `T1InitSeg`, `T1DCSpec`).
- Zero occurrences of: `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`, multi-constructor wildcard matches.
- `Lean.collectAxioms`: `119/119` declarations clean (`bad=0`).
- `leanchecker`: exit code `0`.
