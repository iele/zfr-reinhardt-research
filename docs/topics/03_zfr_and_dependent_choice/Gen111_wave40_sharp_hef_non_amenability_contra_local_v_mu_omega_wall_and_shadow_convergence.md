# Wave 40 Gen-111 — Track 1 (`LW-341`, `v2.6.0-gen111`)

- **Target**: `LW-06` Thm 2.1(1) & `LW-25`(2)(c) + Thm P-6 / Bonus R-2 in pure `ZFR` / `ZF_2 + TR` (Sharp Non-Amenability `k ↾ V_{μ+1}^{HEF(j)} ∉ HEF(j)`, localized `V_{μ+ω}` non-amenability wall, and pointwise convergence of amenable shadows `k̃_r → k ↾ HEF(j)`).
- **Mode**: Strict 8-Rule `$I_0` & 4-Family `ZFC` Filter Mode · Fast-Track Zero-Axiom Mode (`[]`) · Backward Contradiction Targeting.
- **Namespace**: `Wave40Gen111` (`Gen111Track1Cores.lean`, standalone, zero imports, strictly `[]` axioms).

## 1. Pre-Flight 8-Rule Calibration Receipt (Double-`ZFC`-Escape)
- Requires `k^+(j) = j` with `crit(j_n) < λ(j) < μ = crit(k)`, direct-limit embeddings `j_{n, ω} : V → HEF(j) = N_ω(j)`, and Pure-`ZF` Sharp Anti-Commutation `LW-01` — strictly impossible in `ZFC + I_0(λ)`, `-2`-shifted `M_0`, 1-embedding `CanonicalModel N`, `AD_ℝ`, and `ZFC-2` extenders.
- All declarations are `t1_`-prefixed, with `set_option genInjectivity false in` immediately above every `inductive` type and zero forbidden tactics/lemmas (`NO_FORBIDDEN_TOKENS`).

## 2. Core Mathematical Results
1. **Direct-Limit Sharp Non-Amenability (`LW-06` Thm 2.1(1))**:
   - From `j_{n, ω}(eval e₀ a) = k_H (j_{n, ω} a)`, commutation `k_H (j_{n, ω} a) = j_{n, ω}(k_V a)`, and injectivity of `j_{n, ω}`, stage `n` decodes to `eval e₀ a = k_V a` for all `a ∈ Dom`.
   - Applying the same decode at stage `n + 1` to `j_n e₀` gives `eval (j_n e₀) a = k_V a = eval e₀ a`; code extensionality on `Dom` then forces `j_n e₀ = e₀`, colliding directly with `LW-01` anti-commutation (`j_n e₀ ≠ e₀`) → `False`.
2. **Localized `V_{μ+ω}` Non-Amenability Wall (`LW-25` Thm P-6 & Bonus R-2)**:
   - Any outer lift `h` agreeing with a stage-`s` amenable code `e₀` on `Dom` cannot commute with both `j_{s, ω}` and `j_{s+1, ω}` while obeying `LW-01` anti-commutation (otherwise `j_s e₀ = e₀`, yielding `False`). Hence every such outer lift must actively move `j_s ↾ V_{μ+ω}`.
3. **Pointwise Convergence & Eventual Stabilization of Amenable Shadows (`LW-25`(2)(c))**:
   - For `k̃_r(j_{r, ω}(x)) = j_{r, ω}(k_V(x))`, any `y ∈ HEF(j)` with `f_j(y) ≤ r` lies in `ran(j_{r, ω})`, forcing `k̃_r(y) = k_H(y)` for all `r ≥ f_j(y)` and `k̃_{r₁}(y) = k̃_{r₂}(y) = k_H(y)` for all `r₁, r₂ ≥ f_j(y)`.
   - Yet constructively (`Amenable(k̃_r)` vs. `¬ Amenable(k_H)`), `k̃_r ≠ k_H` for every individual `r : Nat`.

## 3. Public `t1_`-Prefixed Theorems (`Gen111Track1Cores.lean`)
| # | Theorem | Role |
|---|---|---|
| 1 | `t1_direct_limit_stage_n_decode` | Stage-`n` decoding `eval e₀ a = k_V a` via commutation + injectivity |
| 2 | `t1_direct_limit_shift_fix_code` | Stages `n` & `n + 1` + code extensionality force `j_n e₀ = e₀` |
| 3 | `t1_sharp_non_amenability_contra` | Backward contradiction against `LW-01` anti-commutation (`False`) |
| 4 | `t1_local_V_mu_omega_no_js_preserving_lift` | Bonus R-2: no `j_s`-preserving lift agrees with a stage-`s` code |
| 5 | `t1_shadow_pointwise_convergence` | `f_j(y) ≤ r → k̃_r(y) = k_H(y)` |
| 6 | `t1_shadow_eventual_stabilization` | `f_j(y) ≤ r₁, r₂ → k̃_{r₁}(y) = k̃_{r₂}(y) = k_H(y)` |
| 7 | `t1_shadow_ne_global_restriction` | `∀ r, k̃_r ≠ k_H` constructively + witness inequality forwarding |
| 8 | `t1_lw341_master_synthesis` | Master Wave 40 synthesis bundling non-amenability + shadow limits |

## 4. Verification Summary (`Lean v4.36.0`)
| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen111Track1Cores.olean Gen111Track1Cores.lean` | `COMPILE_EXIT=0` |
| `leanchecker Gen111Track1Cores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`map₁` / `map₂` for `Wave40Gen111.*`) | `map1: checked=40, bad=0` · `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |

## 5. Abstraction Boundary
- The Lean 4 kernel validates the abstract `t1_DirectLimitModel`, `t1_ShadowModel`, Bonus R-2 lift refutation, and pointwise stabilization constructively (`[]` axioms). Constructing the full `ZFR` / `ZF_2 + TR` embeddings `j, k`, the direct limit `N_ω(j) = HEF(j)`, and the `LW-01` anti-commutation proof lies outside this standalone kernel file.
