# Wave 40 Gen-115 — Track 1 (`LW-353`, `v2.10.0-gen115` · 125th Standalone Core File & 9th `$I_0`-Filtered Wave)

- **Target**: `LW-16`(4), `LW-18`(3)(a)–(b), & `LW-22`(3)(a)–(b) in pure `ZF_2 + TR` (exact `cf(M(θ))` continuity dichotomy, Regime II seed-hull / strict RK-climb dichotomy, set-exhaustion collapse `M^{set}(θ) = M(θ) = Σ_∅(θ)`, and unconstrained global `k`-rigidity).
- **Mode**: Strict 8-Rule `$I_0` & 4-Family `ZFC` Filter Mode · Fast-Track Zero-Axiom Mode (`[]`) · Backward Contradiction Targeting.
- **Namespace**: `Wave40Gen115` (`Gen115Track1Cores.lean`, standalone, zero imports, strictly `[]` axioms).

## 1. Pre-Flight 8-Rule Calibration Receipt (Double-`ZFC`-Escape)
- Combines the universal sub-ceiling `M(θ) = Σ_∅(θ)` over class-preserving Reinhardt witnesses with unconstrained Kunen-killed global `k : V ≺ V` fixing `θ` (`k[𝒰_∅(θ)] ⊆ 𝒰_∅(θ)`) — strictly impossible in `ZFC + I_0(λ)`, `-2`-shifted `M_0`, 1-embedding `CanonicalModel N`, `AD_ℝ`, and `ZFC-2` extenders.
- All declarations are `t1_`-prefixed, with `set_option genInjectivity false in` immediately above every `inductive` type and zero forbidden tactics/lemmas (`NO_FORBIDDEN_TOKENS`).

## 2. Core Mathematical Results
1. **Set-Exhaustion Collapse (`LW-22`(3)(a))**: From `M^{set}(θ) ≤ M(θ) ≤ Σ_∅(θ)` and flat-set realization `Σ_∅(θ) ≤ M^{set}(θ)`, antisymmetry and transitivity yield `M^{set}(θ) = M(θ) ∧ M(θ) = Σ_∅(θ)`.
2. **Exact `cf(M(θ))` Continuity Dichotomy (`LW-16`(4))**:
   - Backward contradiction: `cf(M(θ)) < θ` forces `σ_e = M(L)`, refuting `σ_e < M(L)`.
   - Dichotomy equivalence: using `lt_or_le cfM theta`, proves `θ ≤ cf(M(θ)) ↔ σ_e < M(L)` constructively.
3. **Regime II Seed-Hull & Strict RK-Climb Dichotomy (`LW-18`(3)(a)–(b))**:
   - **Regime IIa (`cf(M(θ)) = θ`)**: `σ_e ∈ H_e ∧ U_e^{sup} ≡_RK U_e`.
   - **Regime IIb (`cf(M(θ)) > θ`)**: `σ_e ∉ H_e` and strict RK climb `U_e ≤_RK U_e^{sup}` with `¬(U_e^{sup} ≤_RK U_e)`.
4. **Unconstrained Global `k`-Rigidity (`LW-22`(3)(b))**:
   - Fixing `θ` preserves `sup k[M(θ)] = M(θ)` when `M(θ)` is unattained.
   - Backward contradiction: when `cf(M(θ)) < crit(k)` and `sup k[M(θ)] = M(θ)`, `k(M(θ)) = M(θ)` and `¬(M(θ) < k(M(θ)))`.

## 3. Public `t1_`-Prefixed Theorems (`Gen115Track1Cores.lean`)
| # | Theorem | Role |
|---|---|---|
| 1 | `t1_set_exhaustion_collapse_eq` | `M^{set}(θ) = M(θ) ∧ M(θ) = Σ_∅(θ)` |
| 2 | `t1_cf_lt_crit_forces_sup_continuity_contra` | Refutes `σ_e < M(L)` under `cf(M(θ)) < θ` |
| 3 | `t1_continuity_dichotomy_iff` | `θ ≤ cf(M(θ)) ↔ σ_e < M(L)` |
| 4 | `t1_regime_IIa_eq_theta_rk_equiv` | `σ_e ∈ H_e ∧ U_e^{sup} ≡_RK U_e` |
| 5 | `t1_regime_IIb_gt_theta_strict_rk_climb` | `σ_e ∉ H_e` and strict RK climb `U_e <_RK U_e^{sup}` |
| 6 | `t1_unconstrained_k_unattained_sup_preserved` | `sup k[M(θ)] = M(θ)` when `M(θ)` is unattained |
| 7 | `t1_unconstrained_k_cf_lt_crit_fixes_M_contra` | `¬(M(θ) < k(M(θ))) ∧ k(M(θ)) = M(θ)` |
| 8 | `t1_lw353_milestone_125_standalone_synthesis` | Master 125th Standalone Core File synthesis |

## 4. Verification Summary (`Lean v4.36.0`)
| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen115Track1Cores.olean Gen115Track1Cores.lean` | `COMPILE_EXIT=0` |
| `leanchecker Gen115Track1Cores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`map₁` / `map₂` for `Wave40Gen115.*`) | `map1: checked=26, bad=0` · `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |

## 5. Abstraction Boundary
- The Lean 4 kernel validates the abstract `t1_OrdOrder` deductions, RK dichotomies, and `k`-rigidity contradictions constructively (`[]` axioms). Constructing the full `ZF_2 + TR` embeddings `e, k`, cofinality computations for `M(θ)`, and the ultrapower seed hull `H_e` lies outside this standalone kernel file.
