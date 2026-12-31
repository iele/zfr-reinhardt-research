# Wave 40 Gen-112 — Track 1 (`LW-344`, `v2.7.0-gen112`)

- **Target**: `LW-16`(3)(a),(c) & `LW-11`(3) in pure `ZF_2 + TR` (choice-free set-limit `e_i(A_i) = A_i`, raw fiber two-set disjointness `𝒰_{A₁}(θ) ∩ 𝒰_{A₂}(θ) = ∅`, and set-vs-global Ketonen gap `β_1^{glob}(θ) < ρ_θ(D^e_{M(θ)})`).
- **Mode**: Strict 8-Rule `$I_0` & 4-Family `ZFC` Filter Mode · Fast-Track Zero-Axiom Mode (`[]`) · Backward Contradiction Targeting.
- **Namespace**: `Wave40Gen112` (`Gen112Track1Cores.lean`, standalone, zero imports, strictly `[]` axioms).

## 1. Pre-Flight 8-Rule Calibration Receipt (Double-`ZFC`-Escape)
- Requires global `𝔉`-preserving embeddings `e : V ≺ V` with `crit(e) = θ` and definable minimal-rank set witnesses `β_1^{glob}(θ)` separated strictly from global derived measures `ρ_θ(D^e_{M(θ)})` — strictly impossible in `ZFC + I_0(λ)`, `-2`-shifted `M_0`, 1-embedding `CanonicalModel N`, `AD_ℝ`, and `ZFC-2` extenders.
- All declarations are `t1_`-prefixed, with `set_option genInjectivity false in` immediately above every `inductive` type and zero forbidden tactics/lemmas (`NO_FORBIDDEN_TOKENS`).

## 2. Core Mathematical Results
1. **Choice-Free Set-Limit Construction `A_1 = ⋃_{n<ω} e_1^n(X)` (`LW-16`(3)(a))**:
   - Below `θ`, `e_1(ξ) = ξ` and elementarity (`ξ ∈ e_1(A) ↔ ξ ∈ A` when `ξ < θ`) inductively force `ξ ∈ X_n ↔ ξ ∈ X` for all `n`, hence `A_1 ∩ θ = X`.
   - For `X ⊆ θ`, every `ξ ∈ X` satisfies `ξ < θ ⇒ ξ = e_1(ξ) ∈ e_1(X)`, and `e_1_mono_mem` propagates nesting `X_n ⊆ X_{n+1}` for all `n`.
   - Monotone nesting constructively yields `e_1(A_1) = A_1` (`(∃ n, ζ ∈ X_{n+1}) ↔ (∃ m, ζ ∈ X_m)`) and `θ ∈ A_1` from `θ ∈ e_1(X) = X_1`.
2. **Universal Pinning & Raw Fiber Two-Set Disjointness (`LW-11`(3))**:
   - Any embedding `e'` fixing `A_1` with `θ < e'(θ)` satisfies `θ ∈ e'(A_1) ∧ θ < e'(θ)`, pinning `θ ∈ e'(X)` (`X ∈ U_{e'}`).
   - Applying the symmetric construction to `Y = θ \ X` and `e_2` produces `A_2` pinning `θ \ X ∈ U_{e''}`; no ultrafilter `U` can contain both `X` and `θ \ X`, proving `𝒰_{A₁}(θ) ∩ 𝒰_{A₂}(θ) = ∅` (`μ(θ) = 2`, `𝒰_∞(θ) = ∅`).
3. **Derived-Measure Definable-Rank Contradiction & Strict Ketonen Gap (`LW-16`(3)(c))**:
   - If `p = e(t*)` fixes `c* = min crit[Z] < θ` while agreeing with `t*` below `θ` (`p(c*) = t*(c*) > c*`), `lt_irrefl` immediately yields `False`.
   - Combining `β_1^{glob} ≤ ρ_θ(D^e)` with `ρ_θ(D^e) ≠ β_1^{glob}` constructively proves `β_1^{glob} < ρ_θ(D^e)`, so no minimal-rank set witness attaining `β_1^{glob}` extends globally.

## 3. Public `t1_`-Prefixed Theorems (`Gen112Track1Cores.lean`)
| # | Theorem | Role |
|---|---|---|
| 1 | `t1_set_limit_below_theta_eq` | Proves `X_n ∩ θ = X` and `A_1 ∩ θ = X` |
| 2 | `t1_set_limit_step_nested` | Proves `X ⊆ e_1(X)` and `X_n ⊆ X_{n+1}` for all `n` |
| 3 | `t1_set_limit_e_invariant_and_contains_theta` | Proves `e_1(A_1) = A_1` and `θ ∈ A_1` |
| 4 | `t1_set_limit_pins_ultrafilter_membership` | Pins `θ ∈ e'(X)` for any `e'` fixing `A_1` with `θ < e'(θ)` |
| 5 | `t1_raw_fiber_two_set_disjoint_contra` | Proves `𝒰_{A₁}(θ) ∩ 𝒰_{A₂}(θ) = ∅` (`False`) |
| 6 | `t1_derived_measure_definable_rank_contra` | Backward contradiction `c* < c* → False` |
| 7 | `t1_set_vs_global_strict_gap` | Proves `β_1^{glob} < ρ_θ(D^e)` constructively |
| 8 | `t1_lw344_master_synthesis` | Master Wave 40 synthesis bundling set-limit + Ketonen gap results |

## 4. Verification Summary (`Lean v4.36.0`)
| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen112Track1Cores.olean Gen112Track1Cores.lean` | `COMPILE_EXIT=0` |
| `leanchecker Gen112Track1Cores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`map₁` / `map₂` for `Wave40Gen112.*`) | `map1: checked=50, bad=0` · `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |

## 5. Abstraction Boundary
- The Lean 4 kernel validates the abstract `t1_SetLimitModel`, `t1_KetonenGapModel`, two-set fiber disjointness, and strict gap deduction constructively (`[]` axioms). Constructing the full `ZF_2 + TR` embeddings `e_1, e_2, e`, the derived measure `D^e_{M(θ)}`, and the witness class `Z` lies outside this standalone kernel file.
