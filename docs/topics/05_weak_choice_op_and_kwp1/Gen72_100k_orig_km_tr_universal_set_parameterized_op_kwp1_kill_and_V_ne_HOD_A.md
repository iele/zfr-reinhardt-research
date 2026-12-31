# Wave 37 — Gen-72 — Track 1 (`LW-224`) Research Note
## Milestone: `v1.67.0-gen72` — 100,000+ Original Zero-Axiom Lean 4 Lines, 106,000+ Total Lines & 225+ Lemmas

**Artifact:** `Gen72Track1Cores.lean` (`1,080` lines, `160` checked `Wave37Gen72.*` constants, `0` axioms)
**Toolchain:** Lean `4.36.0` (`x86_64-unknown-linux-gnu`)
**Namespace:** `Wave37Gen72`
**Verification Status:**
- `lean -DwarningAsError=true -o Gen72Track1Cores.olean Gen72Track1Cores.lean`: **PASS (exit 0)**
- `leanchecker Gen72Track1Cores`: **PASS (exit 0)**
- Standalone `Lean.collectAxioms` audit over **both** `env.constants.map₁` and `env.constants.map₂`:
  `AUDIT OK: checked 160 Wave37Gen72.* constants across map₁ & map₂; violations: 0`
- Hygiene audit: zero `import`, zero `sorry`/`admit`, zero `axiom`, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `propext`, zero `Nat.add_left_cancel` / `Nat.sub_add_cancel`, zero `#print axioms`. Every `inductive` carries `set_option genInjectivity false in`. Every helper definition is prefixed with `t1_`.

---

## Executive Summary

Track 1 (`LW-224`) marks the historic **`v1.67.0-gen72`** milestone by moving beyond fixed-$\lambda$ `ZFR` to **Super / Totally Reinhardt** ($\mathrm{ZF}_2 + \mathrm{SR}$ / $\mathrm{KM} + \mathrm{TR}$) and directly advancing Goldberg's MathOverflow `#512602` (`KM + TR` + `Set-OP` / `Set-KWP_1`).

All **8 core theorems** are formalized constructively in pure zero-axiom Lean 4 without classical logic, function extensionality, or propositional extensionality.

---

## Summary of All 8 Formally Verified Theorems

### 1. Post-Parameter Reinhardt Embedding & Above-Parameter Critical Tower
**Lean name:** `Wave37Gen72.super_reinhardt_post_parameter_embedding_fixes_arbitrary_set_parameter_while_generating_above_parameter_critical_tower`

Under `SR` / `TR`, for every set parameter $p : \mathrm{VSet}$ of arbitrary rank $\mathrm{rk}(p)$, there exists an embedding index $j_p$ with:
- $\mathrm{rk}(p) < \mathrm{crit}(j_p)$,
- $j_p(p) = p$ identically,
- $\forall n \in \mathbb{N},\; \mathrm{rk}(p) < j_p^n(\mathrm{crit}(j_p))$ (proved constructively by `Nat.rec`),
- $\mathrm{rk}(p) < \lambda_p := \omega\text{-}\mathrm{lim}(j_p)$.

### 2. Constructive Single-Point Toggle Parity Doublet $D^{(p)}$
**Lean name:** `Wave37Gen72.post_parameter_parity_doublet_is_swapped_by_its_generating_reinhardt_embedding_while_parameter_is_fixed`

Using self-contained `Bool`-XOR helpers (`t1_xor`, `t1_parityPrefix`, `t1_toggleAt`, `t1_shiftDown`), the theorem proves:
1. Disjointness / deduplication: no finite-support configuration has both even and odd parity prefix (`t1_parityPrefix_even_odd_disjoint`).
2. Shift-down parity flip: removing $\kappa_0^{(p)}$ (when $s(0) = \mathrm{true}$, modeling $j_p(K^{(p)}) = K^{(p)} \setminus \{\kappa_0^{(p)}\}$) strictly flips the parity bit (`t1_shiftDown_flips_parity_when_head_true`).
3. Toggle crossing: toggling index $0$ strictly moves any configuration into the opposite parity class (`t1_toggle0_crosses_parity_class`).
4. Doublet swap under fixed parameter: $j_p(p) = p$, $j_p(K_{\mathrm{even}}^{(p)}) = K_{\mathrm{odd}}^{(p)}$, $j_p(K_{\mathrm{odd}}^{(p)}) = K_{\mathrm{even}}^{(p)}$, and $K_{\mathrm{even}}^{(p)} \neq K_{\mathrm{odd}}^{(p)}$.

### 3. Universal Elimination of Set-Parameterized Global `OP` & `AC_2`
**Lean name:** `Wave37Gen72.km_plus_tr_refutes_all_set_parameterized_definable_global_op_and_two_element_choice_class_selectors`

For **every** set parameter $p : \mathrm{VSet}$:
- **Global `OP`:** No `TR`-elementary class relation `lt_class : VSet → VSet → VSet → Prop` can strictly linearly order $\{K_{\mathrm{even}}^{(p)}, K_{\mathrm{odd}}^{(p)}\}$ (`False`). Evaluating `TR`-elementarity at $j_p$ fixes $p$ and swaps the pair, contradicting asymmetry.
- **Global `AC_2`:** No `TR`-elementary two-element choice class function `choose2 : VSet → VSet → VSet` can select an element from the $j_p$-fixed unordered pair $\{K_{\mathrm{even}}^{(p)}, K_{\mathrm{odd}}^{(p)}\}$ (`False`). Applying $j_p$ yields $K_{\mathrm{even}}^{(p)} = K_{\mathrm{odd}}^{(p)}$, contradicting distinctness.

### 4. Universal Elimination of Set-Parameterized Global `KWP_1`
**Lean name:** `Wave37Gen72.km_plus_tr_refutes_all_set_parameterized_definable_global_kwp1_class_injections_into_powerset_of_ordinals`

Combines Theorem 3 with the parameter-free $0$-definable reduction `t1_opFromKwp1`:
$$x <_F^{(p)} y \;\iff\; \exists \delta \in \mathrm{Ord},\; (\forall \gamma < \delta,\; F(p, x, \gamma) \leftrightarrow F(p, y, \gamma)) \land \neg F(p, x, \delta) \land F(p, y, \delta).$$
Supporting constructive lemmas (`t1_opFromKwp1_asymm`, `t1_opFromKwp1_total_of_least_diff`, `t1_opFromKwp1_tr_forward`, `t1_opFromKwp1_tr_elementary`) prove that `t1_opFromKwp1` inherits `TR`-elementarity from `F_class` and yields a strict linear ordering on $\{K_{\mathrm{even}}^{(p)}, K_{\mathrm{odd}}^{(p)}\}$, deriving `False` for every set parameter $p : \mathrm{VSet}$.

### 5. Regularity of $\lambda_A$ in $L(A)$ and Refutation of $V = L(A)$
**Lean name:** `Wave37Gen72.super_reinhardt_proves_post_parameter_lambda_is_regular_inside_L_of_A_and_refutes_V_eq_L_of_A_for_every_set_A`

For **every** set $A : \mathrm{VSet}$, taking $j_A$ with $\mathrm{rk}(A) < \mathrm{crit}(j_A)$ and $j_A(A) = A$:
- Laver-power stabilization bounds every $L(A)$-function $f : \mu \to \lambda_A$ ($\mu < \lambda_A$) strictly below some $\kappa_m < \lambda_A$, proving $\lambda_A$ is regular inside $L(A)$ (`isRegularInL A (omegaLim j_A)`).
- Since the critical tower $K^{(A)} = \{\kappa_n : n < \omega\}$ witnesses $\mathrm{cf}^V(\lambda_A) = \omega$, we get $K^{(A)} \notin L(A)$ and hence $\exists z,\; z \notin L(A)$, i.e., $V \neq L(A)$ for every set $A$.

### 6. Unconditional Refutation of $V = \mathrm{HOD}_A$ for Every Set Parameter $A$
**Lean name:** `Wave37Gen72.super_reinhardt_unconditionally_refutes_V_eq_HOD_of_A_for_every_set_parameter_A`

Since $\mathrm{HOD}_A$ carries a canonical $A$-definable `TR`-elementary global linear ordering `lt_HOD A`:
1. Theorem 3 implies $\neg(K_{\mathrm{even}}^{(A)} \in \mathrm{HOD}_A \land K_{\mathrm{odd}}^{(A)} \in \mathrm{HOD}_A)$.
2. By $j_A$-symmetry of `inHOD` (with $j_A(A) = A$), $K_{\mathrm{even}}^{(A)} \in \mathrm{HOD}_A \leftrightarrow K_{\mathrm{odd}}^{(A)} \in \mathrm{HOD}_A$.
3. Therefore **both** parity doublets lie strictly outside $\mathrm{HOD}_A$:
   $$K_{\mathrm{even}}^{(A)} \notin \mathrm{HOD}_A \;\land\; K_{\mathrm{odd}}^{(A)} \notin \mathrm{HOD}_A, \qquad \text{hence } V \neq \mathrm{HOD}_A.$$

### 7. Single-Set Set-Level $S_{\mathrm{rBC}}(\lambda)$ Elimination on $X_{\mathrm{all}}(\lambda) \in V_{\lambda+3}$
**Lean name:** `Wave37Gen72.zero_definable_master_test_set_X_all_lambda_defeats_every_set_level_op_and_kwp1_witness_in_full_rbc_stabilizer`

For the single $0$-definable master test set
$$X_{\mathrm{all}}(\lambda) := \{x : \exists h \in E_{\mathrm{rBC}},\; x = [K_h]_{\mathrm{even}} \lor x = [K_h]_{\mathrm{odd}}\},$$
and the stabilizer $S_{\mathrm{rBC}}(\lambda) := \{z : \exists \alpha_0 < \lambda,\; \forall h \in E_{\mathrm{rBC}},\; \alpha_0 < \mathrm{crit}(h) \to h(z) = z\}$:
- No set-level linear ordering $L_{\mathrm{ord}} \in S_{\mathrm{rBC}}(\lambda)$ can linearly order $X_{\mathrm{all}}(\lambda)$ (`False`).
- No set-level `KWP_1` map $F_{\mathrm{set}} \in S_{\mathrm{rBC}}(\lambda)$ can separate $X_{\mathrm{all}}(\lambda)$ via least differing ordinals (`False`).

### 8. Exact Survival Criterion for Non-Uniform `Set-OP` and `Set-KWP_1` in `KM + TR`
**Lean name:** `Wave37Gen72.exact_survival_criterion_for_non_uniform_set_op_and_set_kwp1_in_km_plus_tr`

Synthesizes Theorems 3, 4, and 7 to isolate the exact remaining open gap in Goldberg's MathOverflow `#512602`:
- Every uniform set-parameterized `TR`-elementary class selector for `OP`, `AC_2`, or `KWP_1` is **refuted** (`False`).
- Every $S_{\mathrm{rBC}}(\lambda)$-stabilized set-level witness on $X_{\mathrm{all}}(\lambda)$ is **refuted** (`False`).
- Any surviving non-uniform set-level `OP` witness $L_X$ on $X_{\mathrm{all}}(\lambda)$ **must**:
  1. Lie outside $S_{\mathrm{rBC}}(\lambda)$ (`¬ t1_InSrBC ... L_X`);
  2. Drift under arbitrarily high-critical-point $\mathrm{rBC}(\lambda)$ embeddings ($\forall \alpha_0 < \lambda,\; \exists h \in E_{\mathrm{rBC}},\; \alpha_0 < \mathrm{crit}(h) \land h(L_X) \neq L_X$);
  3. Have rank $\ge \lambda$ (`¬ ltO (rk L_X) lam`).

---

## Proof Hygiene Verification Log

```text
LEAN COMPILE:    PASS (lean -DwarningAsError=true -o Gen72Track1Cores.olean Gen72Track1Cores.lean)
LEANCHECKER:     PASS (LEAN_PATH=$(pwd) leanchecker Gen72Track1Cores -> exit 0)
AXIOM AUDIT:     AUDIT OK: checked 160 Wave37Gen72.* constants across map₁ & map₂; violations: 0
HYGIENE GREP:    0 forbidden tokens in code
LINE COUNT:      1080 lines (Gen72Track1Cores.lean)
```
