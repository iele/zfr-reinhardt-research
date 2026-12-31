# Wave 37 Gen-77 — Track 1 Research Note (`LW-239`, `v1.72.0-gen77`)

**Title**: Constructive 8-Line Kinna–Wagner Proper-Subset Selection (`KWP_1(X) ⟹ KW(X)`), Constructive 6-Line Russell–Cantor Bound `Θ(X) ≤ k(P(P(X)))`, Choice-Transfer `α_WO ≤ k(V_α) + 1`, and Sub-`κ_0` Reflection of the Infinite `0`-Definable Kinna–Wagner / Lindenbaum Tower Under `ZF_2 + SR(κ_0) + Global Set-KWP_1` & `KM + TR + Global Set-KWP_1`

**Formalization File**: `Gen77Track1Cores.lean` (standalone, zero imports, `namespace Wave37Gen77`, Lean `v4.36.0`)  
**Verification**:
- `lean -DwarningAsError=true -o Gen77Track1Cores.olean Gen77Track1Cores.lean` → `LEAN_OK` (exit `0`)
- `Lean.collectAxioms` audit over BOTH `env.constants.map₁` and `env.constants.map₂` → `AUDIT_DONE total=119 bad=0` (`[]` on every declaration)
- `leanchecker Gen77Track1Cores` → `LEANCHECKER_OK` (exit `0`)

---

## 1. Mathematical Summary

### 1.1 Constructive 8-Line Kinna–Wagner Selector (`KWP_1(X) ⟹ KW(X)`)
Over an extensional `T1PowerSetModel` (`ext` + `comp`, zero `funext`, zero `propext`, zero `Classical.em`), given any map `F : X → P(γ)` and subset `A ⊆ X` with `x₁, x₂ ∈ A` explicitly separated at some ordinal `ξ < γ`, taking the `<`-least separating ordinal `ξ₀` produces the canonical sub-selection
$$c_F(A) = \{u \in A : \xi_0 \in F(u)\}$$
which is constructively proven to be both **strictly nonempty** (`∃ u ∈ A, u ∈ c_F(A)`) and **strictly proper** (`∃ v ∈ A, v ∉ c_F(A)`).

### 1.2 Constructive 6-Line Russell–Cantor Lower Bound (`(P(P(X)) ↪ P(γ)) → ¬(X ↠ γ)`)
If `g : X ↠ γ` is surjective, then direct image `g[·] : P(X) ↠ P(γ)` is constructively surjective (`g[g⁻¹[Y]] = Y`, `t1_direct_image_surj_from_surj`). Given any injective relation `F : P(P(X)) ↪ P(γ)`, define the diagonal set
$$D = \{A \in \mathcal{P}(X) : \neg \exists S, Y.\; F(S, Y) \land g[A] = Y \land A \in S\}.$$
Picking `Y_D` with `F(D, Y_D)` and `A_0 ∈ P(X)` with `g[A_0] = Y_D` yields the intuitionistic contradiction `A_0 ∈ D ↔ ¬(A_0 ∈ D)`, hence `False` with zero `Classical.em`, zero `funext`, zero `propext`.

Corollaries:
- `Θ(V_β) ≤ k(V_{β+2})` (`t1_lindenbaum_vb_le_kw_rank_vb_plus_two`).
- Choice-transfer bound `∀ α ≥ α_WO, α_WO ≤ k(V_α) + 1` (`t1_choice_transfer_alpha_wo_le_kw_rank_plus_one`).

### 1.3 Uniqueness, Elementarity & Infinite Sub-`κ_0` KW / Lindenbaum Tower
The Kinna–Wagner support rank `k(V_α)` is uniquely determined (`0`-definable) and equivariant under every elementary embedding `j : (V, ∈) ≺ (V, ∈)`:
$$j(k(V_\alpha)) = k(V_{j(\alpha)}).$$
Defining `β_0 = α_WO` and `β_{n+1} = k(V_{β_n + 2})` yields a strictly increasing, `j`-fixed `ω`-tower (`β_0 < β_1 < β_2 < ...`, `j(β_n) = β_n`). Under `ZF_2 + SR(κ_0) + Global Set-KWP_1` (and `KM + TR + Global Set-KWP_1`), reflection traps every `β_n` and its `j`-fixed supremum `β_ω = sup_n β_n` strictly below `κ_0` (resp. `κ_min`). In `ZFR`, `j(λ) = λ` forces `j(k(V_{λ+3})) = k(V_{λ+3}) ≥ Θ(V_{λ+1})`.

---

## 2. Public Theorem Index (`Wave37Gen77`)

| # | Theorem Name | Role |
|---|---|---|
| 1 | `t1_constructive_kinna_wagner_proper_subset_selector_zero_em` | `KWP_1(X) ⟹ KW(X)` proper-subset selector (`[]` axioms) |
| 2 | `t1_constructive_russell_cantor_kw_lower_bound` | `(X ↠ γ) → ¬(P(P(X)) ↪ P(γ))` (6-line intuitionistic diagonal) |
| 3 | `t1_lindenbaum_vb_le_kw_rank_vb_plus_two` | `Θ(V_β) ≤ k(V_{β+2})` |
| 4 | `t1_choice_transfer_alpha_wo_le_kw_rank_plus_one` | `∀ α ≥ α_WO, α_WO ≤ k(V_α) + 1` |
| 5 | `t1_kw_rank_unique_and_elementary_equivariant` | `k(V_α)` unique & `j(k(V_α)) = k(V_{j(α)})` |
| 6 | `t1_infinite_zero_definable_kw_tower_strict_and_j_fixed` | `β_0 < β_1 < β_2 < ...` strictly increasing & `j(β_n) = β_n` |
| 7 | `t1_subcritical_reflection_of_kw_tower_and_sup_below_kappa0` | `∀ n, β_n < κ_0` & `β_ω = sup_n β_n < κ_0` (`j`-fixed) |
| 8 | `t1_zfr_kw_rank_v_lambda_plus_three_j_fixed_ge_theta_v_lambda_plus_one` | `ZFR`: `j(k(V_{λ+3})) = k(V_{λ+3}) ≥ Θ(V_{λ+1})` |

---

## 3. Hygiene & Axiom Compliance Checklist

- Standalone file, **0 imports**.
- `set_option genInjectivity false in` immediately above every `inductive` (`T1PowerSetModel`, `T1OrdSys`, `T1InitSeg`).
- Zero occurrences of: `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`, multi-constructor wildcard matches.
- `Lean.collectAxioms`: `119/119` declarations clean (`bad=0`).
- `leanchecker`: exit code `0`.
