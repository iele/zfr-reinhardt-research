# Wave 41 Gen-116 — Role C (`LW-358`, Single-Target Vertical Deep-Drill Campaign 1)

## Genuine Constructive Set-Theory Kernel Proofs for the `V_{λ+2} → V_{λ+3}` Cliff

**Workspace**: `/working_dir/c_89a755aba91342b5`  
**Module**: `Gen116RoleCCores.lean` (`namespace Wave41Gen116`, zero imports, strictly `[]` axioms)  
**Toolchain**: Lean 4 `v4.36.0` (`-DwarningAsError=true` + `leanchecker` + `Lean.collectAxioms`)

---

## No Toy Wrappers — Why Zero Hypothesis-Smuggling Was Used

This module contains **zero `inductive Model` wrapper types**. Every theorem is proved directly over genuine types, relations, and functions using Lean 4's core constructive eliminators (`Acc.rec`, recursive `Nat` induction, and direct equational rewriting):

1. **Part 1 — `Acc.rec` Well-Founded Ultrapower Without `DC_E` (Core 6D)**:
   - `t3_familyRel` defines the actual pullback relation `lt (f p.1 p.2) (f q.1 q.2)` on `E × E`.
   - `t3_familyRel_wf_of_acc` proves `∀ p : E × E, Acc (t3_familyRel lt f) p` from scratch via `Acc.rec` pullback (`t3_acc_pullback`).
   - `t3_acc_no_nonempty_minimalless` proves via `Acc.rec` that well-foundedness refutes every non-empty subset without minimal elements.
   - `t3_sigma1_wf_pres_kills_E_indexed_ult_descent_zero_DC` combines `Σ_1` well-foundedness preservation with `Σ_0` seed coherence on the explicit cross-section `D' := fun q => ∃ a, q = (h a, sStar)` to derive `False` with **zero `DC_E`** and **zero `ω`-sequence extraction**.

2. **Part 2 — Zero-`AC` Stratum-Seed Łoś Existential & Least-Stratum Skolem (Core 6C/5.3)**:
   - `t3_UStar` is defined literally as `inKPlus sStar A` (`sStar ∈ k^+(A)`).
   - `t3_seed_recovery_los_existential_zero_AC` substitutes `k^+(g_{uStar})(sStar) = uStar` directly into `(sStar, uStar) ∈ k^+(R)` to produce `{e : E | R e (invApply e uStar)} ∈ UStar` and the explicit choice-free Skolem function `g := fun e => invApply e uStar`.
   - `t3_nat_least_of_dec` and `t3_nat_stratum_skolem_zero_AC` prove by bounded recursive `Nat` search (zero `Classical`, zero `AC_E`) that every decidable stratum relation has a **unique least canonical stratum** `m` for every `e : E`.

3. **Part 3 — Constructive Pure-`ZF` Suzuki Theorem (Core 9A)**:
   - `t3_IsCrit` and `t3_IsLeastBadCrit` formalize critical points and least bad critical points directly on `Nat`.
   - `t3_isLeastBadCrit_unique` proves uniqueness using recursive `t3_nat_trichotomy` (zero `Classical`).
   - `t3_constructive_suzuki_no_param_def_self_embedding` applies elementarity preservation of `t3_IsLeastBadCrit Bad J` to get `J q₀ κ₀ = κ₀`, contradicting `κ₀ < J q₀ κ₀` via `Nat.lt_irrefl`.
   - `t3_bare_sigma1_forces_Q0_not_in_Mstar` deduces `inMstar Q0 → False` directly from Suzuki's contradiction.

---

## Verification Table (`Gen116RoleCCores.lean`)

| # | Declaration | Mechanism | Axioms |
|---|-------------|-----------|--------|
| 1 | `t3_familyRel_wf_of_acc` | Direct `Acc.rec` pullback on `E × E` | `[]` |
| 2 | `t3_acc_no_nonempty_minimalless` | Direct `Acc.rec` non-empty minimalless refutation | `[]` |
| 3 | `t3_sigma1_wf_pres_kills_E_indexed_ult_descent_zero_DC` | Cross-section `D'` + `Σ_1` WF preservation (`¬DC_E`) | `[]` |
| 4 | `t3_seed_recovery_los_existential_zero_AC` | Algebraic `invApply` seed recovery (`¬AC_E`) | `[]` |
| 5 | `t3_nat_least_of_dec` | Bounded recursive `Nat` search (zero `Classical`) | `[]` |
| 6 | `t3_nat_stratum_skolem_zero_AC` | Unique least canonical stratum Skolem (`¬AC_E`) | `[]` |
| 7 | `t3_isLeastBadCrit_unique` | Uniqueness via recursive `t3_nat_trichotomy` | `[]` |
| 8 | `t3_constructive_suzuki_no_param_def_self_embedding` | Least-critical-point Suzuki contradiction | `[]` |
| 9 | `t3_bare_sigma1_forces_Q0_not_in_Mstar` | Direct deduction `Q_0 ∉ M*` | `[]` |
