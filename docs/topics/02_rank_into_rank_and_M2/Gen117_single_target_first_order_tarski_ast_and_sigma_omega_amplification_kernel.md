# Wave 41 Gen-117 — Role C (`LW-361`, `v2.12.0-gen117`)

## Zero-Wrapper First-Order Syntax, Tarski Satisfaction & `Σ_1 ⇒ Σ_ω` Amplification Kernel

**Workspace**: `/working_dir/c_89a755aba91342b5`  
**Module**: `Gen117RoleCCores.lean` (`namespace Wave41Gen117`, zero imports, strictly `[]` axioms)  
**Toolchain**: Lean 4 `v4.36.0` (`-DwarningAsError=true` + `leanchecker` + `Lean.collectAxioms`)

---

## Mathematical Summary

This module replaces all model wrappers with a genuine, de Bruijn indexed first-order `{=, ∈}` formula AST (`t3_Form`) and recursive Tarski satisfaction predicate (`t3_sat`):

1. **Part 1 — Syntax, Tarski Satisfaction & Bounded Transfer**:
   - `t3_Form`: `varEq`, `varMem`, `neg`, `conj`, `ex` (covering all `Σ_n` and `Π_n` for arbitrary `n : Nat`).
   - `t3_consEnv`: variable assignment extension binding de Bruijn index `0`.
   - `t3_sat`: recursive Tarski satisfaction parameterized by domain predicate `Dom` and membership relation `mem`.
   - `t3_qf_indep_of_dom`: structural induction proving quantifier-free formulas (`t3_isQF`) are independent of `Dom`.
   - `t3_sigma1_upward`: upward `Σ_1` persistence under domain inclusion `Dom₁ ⊆ Dom₂`.

2. **Part 2 — Domain-Equality Absoluteness & Full `Σ_ω`-Elementarity Amplification**:
   - `t3_sat_ext_dom`: structural induction across ALL `φ : t3_Form` (arbitrary quantifier alternation depth) proving `Dom₁ ↔ Dom₂` implies identical truth values for every formula and environment.
   - `t3_sat_congr_env`: pointwise environment congruence proved without function extensionality.
   - `t3_fixed_set_structure_full_sigma_omega_elementarity`: chains ambient `j`-elementarity, domain-equality absoluteness (`j_{U^*}(𝔄_ω) = 𝔄_ω`), and pointwise agreement `kPlus = j` on `Dom_W` to conclude full `Σ_ω`-elementarity of `kPlus` on `(Dom_W, mem)`.

3. **Part 3 — Concrete Counterexample Showing `j(𝔄_ω) = 𝔄_ω` Is Essential**:
   - `t3_succ_preserves_qf`: `Nat.succ` preserves all quantifier-free `{=, <}` formulas on `Nat`.
   - `t3_nonsurjective_without_ambient_j_fails_pi1`: `Nat.succ` is injective and preserves all quantifier-free formulas, yet fails `φ_min := ¬∃ x, x < env 0` at `env 0 = 0` vs. `Nat.succ 0 = 1`.

---

## Verification Table (`Gen117RoleCCores.lean`)

| # | Declaration | Proof Method | Axioms |
|---|-------------|--------------|--------|
| 1 | `t3_qf_indep_of_dom` | Structural induction on `t3_Form` | `[]` |
| 2 | `t3_sigma1_upward` | Direct witness lifting + `t3_qf_indep_of_dom` | `[]` |
| 3 | `t3_sat_ext_dom` | Full structural induction on `t3_Form` (`Σ_ω`) | `[]` |
| 4 | `t3_sat_congr_env` | Pointwise induction (zero `funext`) | `[]` |
| 5 | `t3_fixed_set_structure_full_sigma_omega_elementarity` | `Iff.trans` chain of (3), (4), ambient `j` | `[]` |
| 6 | `t3_succ_preserves_qf` | Structural induction on `t3_Form` | `[]` |
| 7 | `t3_nonsurjective_without_ambient_j_fails_pi1` | Explicit `¬∃ x, x < env 0` counterexample | `[]` |
