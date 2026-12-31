# Wave 39 Gen-109 — Track 1 (`LW-335`, `v2.4.0-gen109`)

- **Target**: `LW-22`(1)(a) & (2)(a)–(b) in pure `ZFR` / `ZF_2 + TR` (two global elementary embeddings `j, k` with `k^+(j) = j` and `λ(j) < crit(k) < Γ'`).
- **Mode**: Strict 8-Rule `$I_0` & 4-Family `ZFC` Filter Mode · Fast-Track Zero-Axiom Mode (`[]`) · Backward Contradiction Targeting.
- **Namespace**: `Wave39Gen109` (`Gen109Track1Cores.lean`, standalone, zero imports, strictly `[]` axioms).

## 1. Pre-Flight 8-Rule Calibration Receipt (Double-`ZFC`-Escape)
- Escapes all four `ZFC` calibration families (`ZFC + I_0(λ)` / `-2`-shifted `M_0`, 1-embedding `CanonicalModel N`, `AD_ℝ`, and `I_3..VP` / `ZFC-2` extenders): requires TWO elementary embeddings `j, k` with `k^+(j) = j` and `λ(j) < crit(k) < Γ'`, generating a commuting 2D `ω^2`-Ketonen grid `t1_grid j_uf k_uf V0 r t` equipped with independent bi-clocks `(f_j, f_k)`.
- Respects `LW-22` Defect C4-1: zero reliance on false class `Σ^1_1`-elementarity `k^+(U_∅) = U_∅`.
- All declarations are `t1_`-prefixed, with `set_option genInjectivity false in` placed immediately above every `inductive` type and zero forbidden tactics/lemmas (`NO_FORBIDDEN_TOKENS`).

## 2. Core Mathematical Results
1. **Bounded-Order-Type Rigidity (`LW-22`(1)(a))**: If a well-ordered rank spectrum `R` of length `m` lies in `Fix(j)` and its collapse map commutes with `j`, every rank index `< m` stays strictly below `crit(j)`. Thus `otp(R) ≥ crit(j)` refutes pointwise fixation by `j` (backward collision against `LW-11`(1) forcing `sup n_j = ω`).
2. **Bi-Clock Orthogonality (`LW-22`(2)(a))**: Under `k_uf ∘ j_uf = j_uf ∘ k_uf` and the orthogonality laws (`f_j(k_uf u) = f_j(u)`, `f_k(j_uf u) = f_k(u)`, strict successor advance on the matched coordinate), applying `j_uf^r` shifts `f_j` by `+r` while leaving `f_k` frozen, and symmetrically for `k_uf^t`.
3. **2D Grid Injectivity**: Combining bi-clock decoupling with custom zero-axiom `t1_add_left_cancel` establishes `t1_grid j_uf k_uf V0 r1 t1 = t1_grid j_uf k_uf V0 r2 t2 → r1 = r2 ∧ t1 = t2` for any base ultrafilter moved by both `j_uf` and `k_uf`.
4. **Dual `ω^2`-Ketonen Grid Embeddings (`LW-22`(2)(b))**:
   - **Regime (C) (Forward Lex)**: When `V0 ◁ k_uf V0` and `∀ t, k_uf^t(V0) ◁ j_uf(V0)`, `t1_grid` embeds `(ω × ω, <_{lex})` strictly monotonically into `(UF, ◁)`.
   - **Regime (B) (Reverse Lex)**: By swapping `(j_uf, f_j) ↔ (k_uf, f_k)` via `k_comm_j.symm`, `t1_grid` embeds `(ω × ω, <_{rev-lex})` strictly monotonically into `(UF, ◁)` when `V0 ◁ j_uf V0` and `∀ r, j_uf^r(V0) ◁ k_uf(V0)`.

## 3. Public `t1_`-Prefixed Theorems (`Gen109Track1Cores.lean`)
| # | Theorem | Role |
|---|---|---|
| 1 | `t1_bounded_otp_rigidity_contra` | Refutes pointwise `j`-fixation of a spectrum with `otp ≥ crit(j)` |
| 2 | `t1_biclock_j_shift_k_frozen` | `j_uf^r` shifts `f_j` by `+r` and preserves `f_k` |
| 3 | `t1_biclock_grid_injective` | Injectivity of `(r, t) ↦ t1_grid j_uf k_uf V0 r t` on `Nat × Nat` |
| 4 | `t1_forward_lex_same_row` | Within-row Ketonen monotonicity (`t1 < t2`) |
| 5 | `t1_forward_lex_cross_row` | Cross-row Ketonen monotonicity (`r1 < r2`) in Regime (C) |
| 6 | `t1_forward_lex_omega_sq_grid` | Full forward-lex `ω^2`-Ketonen embedding in Regime (C) |
| 7 | `t1_reverse_lex_omega_sq_grid` | Full reverse-lex `ω^2`-Ketonen embedding in Regime (B) |
| 8 | `t1_lw335_biclock_grid_synthesis` | Master synthesis bundling injectivity + Regimes (C) and (B) |

## 4. Verification Summary (`Lean v4.36.0`)
| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen109Track1Cores.olean Gen109Track1Cores.lean` | `COMPILE_EXIT=0` |
| `leanchecker Gen109Track1Cores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`map₁` / `map₂` for `Wave39Gen109.*`) | `map1: checked=48, bad=0` · `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |

## 5. Key Proof Note & Abstraction Boundary
- Added the 3-line helper `t1_iter_succ_inner` (`t1_iter f n (f x) = f (t1_iter f n x)`) to align `t1_iter j_uf s (j_uf _)` with `t1_iter j_uf s.succ _` in `t1_forward_lex_cross_row`, and resolved the equality branch with `rw [← heq]`.
- The Lean 4 kernel validates the abstract `t1_BiClockGridModel` axioms and derivations constructively (`[]` axioms); instantiating `t1_BiClockGridModel` inside full `ZFR` / `ZF_2 + TR` (including `LW-11`(1) forcing `sup n_j = ω` and the large-cardinal existence of `j, k`) lies outside this standalone kernel file.
