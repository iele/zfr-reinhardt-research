# Wave 37 Gen-63 (`LW-197` — 100th Original Zero-Axiom Module Milestone) — Track 1 Pure-ZF & Lean 4 Research Note

**Deliverables:**
- Lean 4 core file: `./Gen63Track1Cores.lean` (compiled to `./Gen63Track1Cores.olean`)
- Namespace: `Wave37Gen63` (all helper definitions prefixed with `t1_`)
- Toolchain: Lean `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true`)
- Axiom audit: **27 / 27** `Wave37Gen63.*` constants checked via `Lean.collectAxioms` across both `env.constants.map₁` and `env.constants.map₂` — **`bad=0` (all `[]`)**
- Kernel check: `leanchecker Gen63Track1Cores` exited `0` (`COMPILE AND LEANCHECKER OK`)

---

## Helper Definitions (`t1_*`)

| Name | Definition | Role |
|---|---|---|
| `t1_leftPow` | `0 ↦ j`, `m + 1 ↦ app j (t1_leftPow app j m)` | Left Laver powers `e_m = L_m(j, j)`. |
| `t1_iter` | Structural recursion on `Nat` | `n`-fold iterate of an endomorphism. |
| `t1_paramMinFiber` | `fun f => inW f ∧ ρ p f = ρ_min` | Parameterized minimal-rank fiber of a witness pool `inW`. |

Private internal lemmas: `t1_strict_mono_nat`, `t1_nat_lt_witness`, `t1_seq_mono_not_lt` (all pure structural induction on `Nat`, zero `omega`).

---

## The 8 Verified Pure-`ZF` Zero-Axiom Theorems (`LW-197`)

### 1. `left_laver_powers_of_reinhardt_embedding_shift_tail_of_critical_sequence_by_one`
By `Nat` induction on `m` quantifying over all `r : Nat` using the intertwining law `ordMap (app e1 e2) (ordMap e1 ξ) = ordMap e1 (ordMap e2 ξ)`, proves:
**`ordMap (t1_leftPow app j m) (κ_seq (m + r)) = κ_seq (m + r + 1)`**.

### 2. `iterates_of_mth_laver_power_on_kappa_m_enumerate_exact_tail_of_critical_tower`
By `Nat` induction on `k` from Theorem 1, proves:
**`t1_iter (ordMap (t1_leftPow app j m)) k (κ_seq m) = κ_seq (m + k)`**.

### 3. `every_mth_laver_power_has_critical_point_kappa_m_and_identical_omega_limit_lambda`
Using Theorem 2 and monotonicity of `κ_seq`, proves that for every `m : Nat`, `λ` is the exact supremum of `{t1_iter (ordMap e_m) k (κ_seq m) : k : Nat}`, and hence `ordMap e_m lam = lam`. Every `e_m` is therefore a Reinhardt embedding with `crit(e_m) = κ_m` and identical `κ_ω(e_m) = λ`.

### 4. `parameter_in_V_lambda_is_fixed_by_all_sufficiently_high_laver_powers`
Since `V_λ = ⋃_{m < ω} V_{κ_m}` and `e_m` fixes `V_{κ_m}` pointwise, every parameter `p ∈ V_λ` is fixed by some `e_m` that simultaneously fixes `λ`.

### 5. `V_lambda_parameterized_ordinal_rank_invariant_has_e_m_invariant_minimal_kwp1_fiber`
For any `V_λ`-parameterized `∈`-definable ordinal rank invariant `ρ` and any `p` fixed by `e_m` (with `ordMap e_m ρ_min = ρ_min`), proves that the parameterized minimal fiber `t1_paramMinFiber inW ρ p ρ_min` is **non-empty** and **`actW e_m`-closed**.

### 6. `every_V_lambda_parameterized_minimal_kwp1_fiber_is_dedekind_infinite`
Combines Theorem 5 with `LW-170` aperiodicity of `actW (e_m m)` to embed `Nat` injectively into `t1_paramMinFiber inW ρ p (ρ_min p)` for **every `p ∈ V_λ`** — refuting all `V_λ`-parameterized `∈`-definable `KWP₁` and finite-pool `KWP₂` selectors above `V_λ` (including selectors using `p = κ_0`, `(κ_0, ..., κ_r)`, or `j ↾ V_{κ_r}`).

### 7. `no_V_lambda_parameterized_definable_linear_order_exists_on_Q_bdd_lambda_or_V_lambda_plus_2`
Direct `Set-OP` kill: for any `∈`-definable family `R p` on `Q_bdd(λ)` (or `V_{λ+2}`) and period-2 flip pairs `(q0 m, q1 m)` under `actQ e_m`, proves constructively that for every `p ∈ V_λ`, `R p` cannot be asymmetric and connected.

### 8. `exact_parameter_rank_threshold_any_selector_for_Q_bdd_lambda_requires_parameter_of_rank_at_least_lambda`
Contrapositive threshold summary: any parameter `p` admitting an `∈`-definable strict linear order on `Q_bdd(λ)` must satisfy `¬ inV_lam p` (`rk(p) ≥ λ`).

---

## Verification Summary

- **Compilation:** `lean -DwarningAsError=true -o Gen63Track1Cores.olean Gen63Track1Cores.lean` — exit `0`.
- **Kernel checker:** `leanchecker Gen63Track1Cores` — exit `0` (`COMPILE AND LEANCHECKER OK`).
- **Axiom check:** `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` — `Checked 27 Wave37Gen63 constants; bad=0`.
- **Hygiene:** Zero imports, zero forbidden constructs/tactics in code.
