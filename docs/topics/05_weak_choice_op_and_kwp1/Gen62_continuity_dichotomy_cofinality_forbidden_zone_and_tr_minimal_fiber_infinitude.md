# Wave 37 Gen-62 (`LW-194`) — Track 1 Pure-ZF & Lean 4 Research Note

**Deliverables:**
- Lean 4 core file: `./Gen62Track1Cores.lean` (compiled to `./Gen62Track1Cores.olean`)
- Namespace: `Wave37Gen62` (all helper definitions prefixed with `t1_`)
- Toolchain: Lean `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true`)
- Axiom audit: **20 / 20** `Wave37Gen62.*` constants checked via `Lean.collectAxioms` across both `env.constants.map₁` and `env.constants.map₂` — **`bad=0` (all `[]`)**
- Kernel check: `leanchecker Gen62Track1Cores` exited `0` (`COMPILE AND LEANCHECKER OK`)

---

## Helper Definitions (`t1_*`)

| Name | Definition | Role |
|---|---|---|
| `t1_minFiber` | `fun f => inW f ∧ ρ f = ρ_min` | Minimal-rank fiber of a witness pool `inW` under ordinal invariant `ρ`. |
| `t1_iter` | Structural recursion on `Nat` | `n`-fold iterate of an endomorphism. |

Private internal lemmas: `t1_strict_inc_nondec`, `t1_not_lt_trans_lt`.

---

## The 8 Verified Pure-`ZF` Zero-Axiom Theorems (`LW-194`)

### 1. `sub_critical_cofinality_forces_j_continuity_at_limit_ordinal_zero_choice`
When `cf(μ) = ν < κ_0` (`j ν = ν`, `∀ ξ < ν, j ξ = ξ`), proves constructively that `j(μ)` is the exact supremum of `{j(α) : α < μ}`, so no `η_* < j(μ)` can bound `j[μ]`.

### 2. `critical_cofinality_forces_j_discontinuity_and_strict_upward_movement_zero_choice`
When `cf(μ) = κ_0`, taking `η_* := (j δ)(κ_0)` proves:
- `η_* < j(μ)`,
- `∀ α < μ, j(α) < η_*` (`j` is strictly discontinuous at `μ`),
- `μ < j(μ)` and `j(μ) ≠ μ` (using `∀ α, ¬ lt (j α) α`, so `Fix(j)` contains zero ordinals of cofinality `κ_0`).

### 3. `exact_continuity_dichotomy_between_sub_critical_and_critical_cofinality_zero_choice`
Packages Theorems 1 and 2 into the exact dichotomy for `cf(μ) = ν ≤ κ_0`:
- `μ` is `j`-continuous **iff** `ν < κ_0`,
- `μ` is `j`-discontinuous **iff** `ν = κ_0`.

### 4. `no_j_fixed_point_exists_in_critical_interval_between_kappa0_and_lambda_zero_choice`
By `Nat` induction on the critical sequence `κ_n` (`κ_{n+1} = j κ_n`, cofinal in `λ`), proves constructively that **`[κ_0, λ) ∩ Fix(j) = ∅`**.

### 5. `cofinality_forbidden_zone_for_every_j_fixed_ordinal_in_zfr_zero_dc`
**Zero-`DC` Cofinality Forbidden Zone `[κ_0, λ]`:**
For any `j`-fixed ordinal `Θ` in pure `ZFR` (zero `DC`), `μ := cf(Θ)` is `j`-fixed and idempotent (`cf(μ) = μ`), while `cf(λ) = ω < κ_0 < λ`. Theorem 4 excludes `[κ_0, λ)` and `cf(λ) ≠ λ` excludes `λ`, leaving:
**`cf(Θ) < κ_0 ∨ λ < cf(Θ)`**.

### 6. `tr_ordinal_rank_invariant_preserves_nonempty_j_invariant_minimal_kwp1_fiber`
For any `j_*`-closed pool `inW` and `TR`-definable ordinal invariant `ρ : Witness → Ord` commuting with `j` whose attained minimum `ρ_min` is `j_ord`-fixed, proves that `t1_minFiber inW ρ ρ_min` is **inhabited** and **`j_*`-closed**.

### 7. `every_tr_minimal_ordinal_rank_kwp1_fiber_is_dedekind_infinite_and_refutes_finite_kwp2_collapse`
Combines Theorem 6 with aperiodicity of `j_*` on `inW` (`LW-167`/`LW-170`) to construct an explicit injection `g : Nat → Witness` into `t1_minFiber inW ρ ρ_min`. Thus **no `TR`-definable ordinal rank minimization can select a canonical `KWP₁` witness or collapse `W` to a finite `KWP₂` pool**.

### 8. `zfr_plus_kappa0_dc_already_pushes_cofinality_of_V_lambda_plus_k_invariants_strictly_above_lambda`
**Upgrade of `LW-188` from `λ-DC` down to `(< κ_0)-DC`:**
Combining `¬ (cf(Θ_k) < κ_0)` (from `(< κ_0)-DC`) with the zero-`DC` Cofinality Forbidden Zone `[κ_0, λ]` (Theorem 5) immediately forces **`λ < cf(Θ_k)`**!

---

## Verification Summary

- **Compilation:** `lean -DwarningAsError=true -o Gen62Track1Cores.olean Gen62Track1Cores.lean` — exit `0`.
- **Kernel checker:** `leanchecker Gen62Track1Cores` — exit `0` (`COMPILE AND LEANCHECKER OK`).
- **Axiom check:** `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` — `Checked 20 Wave37Gen62 constants; bad=0`.
- **Hygiene:** Zero imports, zero forbidden constructs/tactics in code.
