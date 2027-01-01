# Wave 49 Gen-150 (`v2.45.0-gen150`, `LW-459`) — 83rd Adversarial Audit Report
**Campaign 2 Phase 2 Round 3: Top-Ceiling A (`ZF + 1-ext(κ) + TR(κ) + μ-DC`)**
**Role B: Adversarial Prosecutor & Countermodeler (`namespace Wave49Gen150T2`)**

## Verdict
**BOTH FALSE CLAIMS REFUTED.** Cutting at a non-fixed successor `α = β + 1` causes strict domain drift `dom_0 < dom_1 < ...` (making a `t`-fixed ceiling `η(β) = sup_k t^k(β + 1)` via `H`-regularity indispensable), and `SR(κ)` arbitrarily high critical points `crit(qHigh K) > x_∞` coexist cleanly with the universal ceiling `x_∞ ≤ λ(q)` without contradiction.

## Prosecution of False Claim 1 (Cutting at Non-Fixed `α = β + 1` Without `H`-Regularity)
- **Domain-Drift Breakdown**: When `α < t(α)`, `f_0 = t ↾ α` is not an endomorphism `α → α`, and its pushed iterates drift upward across domains `α < t(α) < t^2(α) < ...`.
- **Verified Lean 4 Theorems (`Wave49Gen150Cores.lean`, `Wave49Gen150T2`)**:
  - `domain_drifts_strictly`: strictly monotone `t` with `α < t α` satisfies `∀ m, iterNat t m α < iterNat t (m + 1) α`.
  - `domain_not_fixed_at_step1`: `iterNat t 1 α ≠ α`.
  - `tDrift_escapes_cut` (`0 < 1 ∧ ¬ (tDrift 0 < 1)`) and `tDrift_domain_step`.
  - `domain_invariant_at_fixed_eta` (`t η = η → ∀ m, iterNat t m η = η`) and `endomorphism_of_fixed_eta` (`t η = η → x < η → t x < η`), confirming why `η(β)` must be fixed.

## Prosecution of False Claim 2 (`SR(κ)` High-Critical-Point Reversal Paradox)
- **Quantifier Confusion**: `x_N` minimizes over **all** `SmallRowGood` maps, not just iterates of a single `q`. For `qHigh K` with `crit(qHigh K) > x_∞`, we have `x_N < x_∞ < crit(qHigh K) ≤ crit(qHigh_{M_N}) < λ(qHigh K)`, satisfying `x_∞ ≤ λ(qHigh K)` with room to spare while low witnesses come from `qLow` (`λ(qLow) = λ_0 = x_∞`).
- **Verified Lean 4 Theorems (`Wave49Gen150Cores.lean`, `Wave49Gen150T2`)**:
  - Over `Ord := Nat × Nat` (`< ω²`): `xRow N := (0, N)`, `xInf := (1, 0)`.
  - `qLow_strictMono`, `qLow_iter_at_zero`, `qLow_ceiling_holds` (`ordLe xInf lambdaLow ∧ ∀ N, ordLt (xRow N) lambdaLow`).
  - `qHigh_fixes_below_crit`, `qHigh_fixes_xInf`, `qHigh_fixes_xRow`, `qHigh_moves_crit`, `qHigh_iter_crit`.
  - `sr_high_crit_coexistence`: `∀ K N m, ordLt xInf (critHigh K) ∧ ordLt (critHigh K) (lambdaHigh K) ∧ ordLt xInf (lambdaHigh K) ∧ ordLt (xRow N) (iterOrd (qHigh K) m (critHigh K)) ∧ ordLt (iterOrd (qHigh K) m (critHigh K)) (lambdaHigh K)`.

## Verification
- File: `lean/standalone_cores/Wave49Gen150Cores.lean` (standalone, zero imports)
- Compilation: `lean -DwarningAsError=true -o Gen150RoleBCores.olean Gen150RoleBCores.lean` → `COMPILE OK` (first-shot, zero errors/warnings)
- Axiom audit (`Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` for `Wave49Gen150T2.*`): `AUDIT map1=54 map2=0 total=54 bad=0`
- Kernel check: `leanchecker Gen150RoleBCores` → `LEANCHECKER OK`
- Temp cleanup: `_audit_gen150.lean` and `Gen150RoleBCores.olean` removed (`NO_TEMP_FILES`).
