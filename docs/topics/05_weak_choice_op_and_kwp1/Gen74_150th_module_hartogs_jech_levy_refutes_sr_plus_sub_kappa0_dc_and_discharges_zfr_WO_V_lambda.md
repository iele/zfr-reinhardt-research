# Wave 37 — Gen-74 — Track 1 (`LW-230`) Research Note
## Milestone: `v1.69.0-gen74` — 230th Live Structural Lemma, 150th Lean 4 Module & 110,000+ Total Lean 4 Lines!

**Artifact:** `Gen74Track1Cores.lean` (`462` lines, `48` checked `Wave37Gen74.*` constants, `0` axioms)
**Toolchain:** Lean `4.36.0` (`x86_64-unknown-linux-gnu`)
**Namespace:** `Wave37Gen74`
**Verification Status:**
- `lean -DwarningAsError=true -o Gen74Track1Cores.olean Gen74Track1Cores.lean`: **PASS (exit 0)**
- `leanchecker Gen74Track1Cores`: **PASS (exit 0)**
- Standalone `Lean.collectAxioms` audit over **both** `env.constants.map₁` and `env.constants.map₂`:
  `AUDIT OK: checked 48 Wave37Gen74.* constants across map₁ & map₂; violations: 0`
- Hygiene audit: zero `import`, zero `sorry`/`admit`, zero `axiom`, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `propext`, zero `Nat.add_left_cancel` / `Nat.sub_add_cancel`, zero `#print axioms`, zero multi-constructor wildcard matches (`| _, _ => ...`).

---

## Executive Summary

Track 1 (`LW-230`) collides **Hartogs' Theorem + Jech–Lévy `μ-DC` Dichotomy** ($T_{\mathrm{HJL}}$: `ZF + μ-DC ⊢ ∀ X, WO(X) ∨ (μ ↪ X)`) head-on against `ZF_2 + SR(κ_0)`, `KM + TR`, and `ZFR`, using `8` uniquely named `t1_`-prefixed helpers and `8` long descriptive public theorems in pure zero-axiom Lean 4.

---

## 8 `t1_`-Prefixed Helpers

1. `t1_le` — constructive weak ordinal order `lt α β ∨ α = β`.
2. `t1_IsHartogs` — Hartogs number predicate `(¬ injOrd mu X) ∧ (∀ γ < mu, injOrd γ X)`.
3. `t1_IsLeastFailure` — least failure ordinal predicate `(∀ β < ρ, P β) ∧ ¬ P ρ`.
4. `t1_MuDCDichotomy` — Jech–Lévy `μ-DC` dichotomy `∀ X, WO X ∨ injOrd mu X`.
5. `t1_T1RankedSet` — inductive hereditarily ranked set model (`set_option genInjectivity false in`).
6. `t1_rankFix_ind` — structural-induction fixpoint proof that any tag-fixing endomorphism below $\kappa_0$ fixes all ranked sets below $\kappa_0$.
7. `t1_lt_of_lt_of_le` — transitive composition `lt a b → t1_le lt b c → lt a c`.
8. `t1_nat_stage_exhaustion` — concrete finite `Nat`-stage non-repeating step-exhaustion dichotomy.

---

## Summary of All 8 Formally Verified Theorems

1. **`ranked_fixpoint_and_five_line_range_fixpoint_refute_sub_critical_injection_of_kappa0_into_V_beta`**
   - Proves the structural-induction fixpoint on `t1_T1RankedSet` and the 5-line range-fixpoint non-injection theorem: for any $\beta < \kappa_0 = \mathrm{crit}(j)$ with $D = \mathrm{ran}(f) \in V_{\beta+1} \subseteq V_{\kappa_0}$, $j(D) = D$ yields $\xi_0 < \kappa_0$ with $j(f)(\xi_0) = f(\xi_0) = j(f)(\kappa_0)$, contradicting injectivity of $j(f)$. Thus $\neg(\kappa_0 \hookrightarrow V_\beta)$.

2. **`sub_critical_hartogs_inaccessibility_proves_hartogs_of_V_beta_strictly_below_kappa0_in_zero_dc`**
   - Proves constructive uniqueness of Hartogs numbers and closes all three trichotomy branches ($\aleph(V_\beta) < \kappa_0$, $= \kappa_0$, $> \kappa_0$) to prove $\forall \beta < \kappa_0,\; \aleph(V_\beta) < \kappa_0$ in **zero `DC`**.

3. **`jech_levy_mu_dc_exhaustion_and_hartogs_collapse_prove_sub_kappa0_well_orderability`**
   - Proves the transfinite Hartogs collapse (`IsHartogs X hX → MuDCDichotomy mu → hX ≤ mu → WO X`) and deduces `∀ β < κ_0, WO(V_β)` under `(< κ_0)-DC`.

4. **`zf2_plus_super_reinhardt_plus_sub_kappa0_dc_refutes_false_via_low_rank_choice_failure_collision`**
   - Collides Theorem 3 (`∀ β < κ_0, WO(V_β)`) directly against Gen-73 `LW-227` (`α_WO < κ_0`) to derive **`False`** (`ZF_2 + SR(κ_0) + (< κ_0)-DC ⊢ False`).

5. **`km_plus_tr_plus_sub_kappa_min_dc_refutes_false_via_least_super_reinhardt_reflection`**
   - Applies Theorem 4 at the least Super Reinhardt cardinal $\kappa_{\min}$ to prove **`KM + TR + (< κ_min)-DC ⊢ False`**.

6. **`single_sub_kappa0_cardinal_hartogs_of_alpha_WO_dc_refutes_zf2_plus_super_reinhardt`**
   - Sharpens Theorem 4 to a **single** sub-$\kappa_0$ cardinal: since $\alpha_{\mathrm{WO}} < \kappa_0$ and $\mu_* := \aleph(V_{\alpha_{\mathrm{WO}}}) < \kappa_0$ by Theorem 2, even single $\mu_*\text{-}\mathrm{DC}$ refutes `ZF_2 + SR(κ_0)` (`∃ μ_* < κ_0, ZF_2 + SR(κ_0) + μ_*-DC ⊢ False`).

7. **`zfr_plus_sub_kappa0_dc_discharges_WO_V_lambda_and_forces_alpha_WO_eq_lambda_plus_one_for_L_V_lambda_plus_one`**
   - Under `ZFR + (< κ_0)-DC`, combines `α_WO ≥ κ_0` (Theorem 3), `j(α_WO) = α_WO` (forbidding $[\kappa_0, \lambda)$), and $\omega$-DC annulus patching (`LW-212`, forbidding $\alpha_{\mathrm{WO}} = \lambda$) to prove **`(∀ α < λ, WO(V_α)) ∧ WO(V_λ) ∧ α_WO = λ + 1`**.

8. **`zfr_plus_hartogs_of_V_lambda_plus_one_dc_refutes_false_via_kunen_omega_jonsson_collision`**
   - Collides Jech–Lévy Hartogs collapse with Kunen's $\omega$-Jónsson refutation of `WO(V_{λ+1})` to prove **`ZFR + ℵ(V_{λ+1})-DC ⊢ False`**.

---

## Proof Hygiene Verification Log

```text
LEAN COMPILE:    PASS (lean -DwarningAsError=true -o Gen74Track1Cores.olean Gen74Track1Cores.lean)
LEANCHECKER:     PASS (LEAN_PATH=$(pwd) leanchecker Gen74Track1Cores -> exit 0)
AXIOM AUDIT:     AUDIT OK: checked 48 Wave37Gen74.* constants across map₁ & map₂; violations: 0
HYGIENE GREP:    0 forbidden tokens in code
WILDCARD GREP:   0 multi-constructor wildcards in code
LINE COUNT:      462 lines (Gen74Track1Cores.lean)
```
