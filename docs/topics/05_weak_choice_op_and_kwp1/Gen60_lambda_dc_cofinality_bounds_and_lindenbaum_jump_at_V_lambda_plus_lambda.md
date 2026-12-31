# Wave 37 Gen-60 (`LW-188` — 60th Generation Milestone) — Track 1 Pure-ZF & Lean 4 Research Note

**Deliverables:**
- Lean 4 core file: `./Gen60Track1Cores.lean` (compiled to `./Gen60Track1Cores.olean`)
- Namespace: `Wave37Gen60` (all helper definitions prefixed with `t1_`)
- Toolchain: Lean `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true`)
- Axiom audit: **27 / 27** `Wave37Gen60.*` constants checked via `Lean.collectAxioms` across both `env.constants.map₁` and `env.constants.map₂` — **`bad=0` (all `[]`)**
- Kernel check: `leanchecker Gen60Track1Cores` exited `0` (`COMPILE AND LEANCHECKER OK`)

---

## Helper Definitions (`t1_*`)

| Name | Definition | Role |
|---|---|---|
| `t1_isSup` | `(∀ η, P η → le η S) ∧ (∀ B, (∀ η, P η → le η B) → le S B)` | Supremum predicate without `structure`. |
| `t1_pairPow` | `fun i A z => ∃ y, A y ∧ pairY i y = z` | Constructive product-absorption embedding `Ord_lam × P(Y) ↪ P(Y)`. |
| `t1_projSlice` | `fun S i y => S (pairY i y)` | Slice projection recovering `A` verbatim from `t1_pairPow pairY i A`. |

Private internal lemma: `t1_indexed_inj_transport` (transports equality of indexed injections across equal indices via `cases hξ`).

---

## The 8 Verified Pure-`ZF` Zero-Axiom Theorems (`LW-188`)

### 1. `simultaneous_family_of_sub_injections_and_least_index_witness_inject_sup_into_product`
**Pure-`ZF` Hartogs Cofinality Engine:** Given a cofinal sequence `α : μ → H` with a least-witness selector `leastIdx : ∀ β < H, μ`, a simultaneous family of injections `e_ξ : α_ξ ↪ X`, and a product injection `pairInj : μ × X ↪ X`, constructs `F β hβ := pairInj (leastIdx β hβ) (e (leastIdx β hβ) ... β ...)` and proves injectivity, colliding directly with Hartogs's non-injection theorem to derive `False`.

### 2. `simultaneous_family_of_sub_surjections_and_product_surjection_surject_onto_sup`
**Pure-`ZF` Lindenbaum Cofinality Engine:** Given a cofinal sequence `α : μ → Θ`, a simultaneous family of surjections `p_ξ : X ↠ α_ξ`, and a product surjection `(projIdx, projVal) : X ↠ μ × X`, defines `P z := p (projIdx z) ... (projVal z)`, proves surjectivity onto `< Θ`, and collides directly with Lindenbaum's non-surjection theorem to derive `False`.

### 3. `mu_choice_from_lambda_dc_yields_simultaneous_family_from_pointwise_nonempty_fibers`
Uses `AC_μ` (implied by `λ-DC` for every `μ ≤ λ`) to upgrade pointwise non-empty fibers of sub-injections and sub-surjections into simultaneous families, immediately applying Theorems 1 and 2 to prove `cf(ℵ(X)) > μ` and `cf(Θ(X)) > μ` under product absorption (hence `cf(ℵ(X)) > λ` and `cf(Θ(X)) > λ` at `μ = λ`).

### 4. `powerset_absorbs_ordinal_product_constructively_zero_choice`
Constructively (zero Choice) proves that from `pairY : Ord_lam × Y ↪ Y`:
- `t1_pairPow pairY` separates distinct indices (`i1 ≠ i2` with witness `y0` where `A1 y0`) and distinct subsets at the same index (`¬ (A1 y0 ↔ A2 y0)`), and
- `t1_projSlice pairY (t1_pairPow pairY i A) i y ↔ A y` recovers `A` verbatim on slice `i`.

### 5. `additively_closed_limit_lambda_absorbs_lambda_product_into_V_lambda_plus_lambda_zero_choice`
Models the additive closure of `λ = κ_ω(j)` via `pairV : Ord_lam × V_ll → V_ll` with inverse projections `unpairIdx`, `unpairVal`, proving in pure `ZF` (zero Choice) that `V_{λ+λ}` both absorbs `Ord_lam × V_{λ+λ}` injectively and surjects onto `Ord_lam × V_{λ+λ}`.

### 6. `zfr_lambda_dc_forces_strict_lindenbaum_and_hartogs_jump_at_V_lambda_plus_lambda`
Combines Theorems 2, 3, and 5 to prove that under `ZFR + λ-DC`, `T_λ = sup_{ξ < λ} Θ(V_{λ+ξ})` satisfies `T_λ ≤ Θ(V_{λ+λ})`, `T_λ ≠ Θ(V_{λ+λ})`, and hence **`sup_{ξ < λ} Θ(V_{λ+ξ}) < Θ(V_{λ+λ})`** (and identically for `ℵ`).

### 7. `zfr_lambda_dc_kwp1_forces_strict_cofinality_gap_between_S_lambda_and_gamma_V_lambda_plus_lambda_plus_2`
Chains `S_λ ≤ T_λ` (`LW-182` + `LW-185`), `T_λ < Θ(V_{λ+λ})` (Theorem 6), and `Θ(V_{λ+λ}) ≤ γ(V_{λ+λ+2})` (`LW-182`) to establish the strict cofinality gap **`S_λ < Θ(V_{λ+λ})`** and **`S_λ < γ(V_{λ+λ+2})`** under `ZFR + λ-DC + Set-KWP₁`.

### 8. `exact_shield_audit_why_V_lambda_plus_omega_lacks_omega_product_absorption`
Backward diagnosis by contrapositive of Theorem 2: if `V_{λ+ω}` admitted a surjection `V_{λ+ω} ↠ ω × V_{λ+ω}` together with a simultaneous family of surjections onto `Θ(V_{λ+n}) < Θ(V_{λ+ω})`, even plain `ω-DC` would force `sup_{n < ω} Θ(V_{λ+n}) < Θ(V_{λ+ω})`. This isolates why additive closure of `λ` enables product absorption at `V_{λ+λ}` while finite offsets `n + 3` are cofinal in `ω`.

---

## Verification Summary

- **Compilation:** `lean -DwarningAsError=true -o Gen60Track1Cores.olean Gen60Track1Cores.lean` — exit `0`.
- **Kernel checker:** `leanchecker Gen60Track1Cores` — exit `0` (`COMPILE AND LEANCHECKER OK`).
- **Axiom check:** `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` — `Checked 27 Wave37Gen60 constants; bad=0`.
- **Hygiene:** Zero imports, zero forbidden constructs/tactics in code.
