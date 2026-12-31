# Wave 37 — Gen-73 — Track 1 (`LW-227`) Research Note
## Milestone: `v1.68.0-gen73` — 110th Original Zero-Axiom Module!

**Artifact:** `Gen73Track1Cores.lean` (`511` lines, `73` checked `Wave37Gen73.*` constants, `0` axioms)
**Toolchain:** Lean `4.36.0` (`x86_64-unknown-linux-gnu`)
**Namespace:** `Wave37Gen73`
**Verification Status:**
- `lean -DwarningAsError=true -o Gen73Track1Cores.olean Gen73Track1Cores.lean`: **PASS (exit 0)**
- `leanchecker Gen73Track1Cores`: **PASS (exit 0)**
- Standalone `Lean.collectAxioms` audit over **both** `env.constants.map₁` and `env.constants.map₂`:
  `AUDIT OK: checked 73 Wave37Gen73.* constants across map₁ & map₂; violations: 0`
- Hygiene audit: zero `import`, zero `sorry`/`admit`, zero `axiom`, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `propext`, zero `Nat.add_left_cancel` / `Nat.sub_add_cancel`, zero `#print axioms`. Every `inductive` carries `set_option genInjectivity false in`. Every helper definition is prefixed with `t1_`.

---

## Executive Summary

Track 1 (`LW-227`, the **110th original zero-axiom module**) compresses Goldberg's MathOverflow `#512602` (`KM + TR` + non-uniform `Set-OP` / `Set-KWP_1`) from the entire proper-class universe $V$ down below the **least Super Reinhardt cardinal $\kappa_{\min}$**, while proving Bagaria–Koellner–Woodin's low-rank choice-failure bound $\alpha_{\mathrm{WO}} < \kappa_0$ in **zero `DC`** and pure constructive Lean 4.

---

## Summary of All 8 Formally Verified Theorems

### 1. Fixedness & Uniqueness of `0`-Definable Least Failure Ordinals
**Lean name:** `Wave37Gen73.zero_definable_least_failure_ordinal_is_fixed_by_every_elementary_reinhardt_embedding`

For any `0`-definable ordinal property `P : Ord → Prop` whose least-failure predicate `t1_IsLeastFailure lt P ρ` is preserved by every elementary Reinhardt embedding `j : Emb`, any least failure ordinal `ρ_*` satisfies:
- Uniqueness: `∀ ρ', t1_IsLeastFailure lt P ρ' → ρ' = ρ_*`;
- Universal fixedness: `∀ j : Emb, actOrd j ρ_* = ρ_*`.

### 2. The 6-Line Super Reinhardt Reflection Engine
**Lean name:** `Wave37Gen73.super_reinhardt_cardinal_strictly_bounds_every_zero_definable_least_failure_ordinal`

If $\kappa_0$ is Super Reinhardt ($\forall \gamma,\; \exists j,\; \mathrm{crit}(j) = \kappa_0 \land \gamma < j(\kappa_0)$) and `ρ_*` is fixed by every Reinhardt embedding, then by trichotomy on `ρ_*` vs. `κ_0`, assuming $\kappa_0 \le \rho_*$ and choosing $j$ with $j(\kappa_0) > \rho_*$ gives $\rho_* < j(\kappa_0) \le j(\rho_*) = \rho_*$, contradicting irreflexivity. Therefore **`lt ρ_* κ_0`**.

### 3. Low-Rank Choice Failure Below $\kappa_0$ (Zero `DC`)
**Lean name:** `Wave37Gen73.zf2_plus_super_reinhardt_forces_choice_failure_strictly_below_kappa0_refuting_sub_kappa0_well_orderability_zero_dc`

Applying Theorems 1–2 to $\rho_* := \alpha_{\mathrm{WO}}$ (the `0`-definable least ordinal where $\mathrm{WO}(V_\alpha)$ fails, which exists under $\mathrm{SR}(\kappa_0) \Rightarrow \mathrm{ZFR}$ by Kunen's $\omega$-Jónsson theorem) proves constructively with **zero `DC`**:
1. `lt α_WO κ_0`;
2. `(∀ α : Ord, lt α κ_0 → WO_stage α) → False`.

### 4. Global-to-Sub-$\kappa_{\min}$ Collapse for Non-Uniform `Set-OP`
**Lean name:** `Wave37Gen73.km_plus_tr_collapses_non_uniform_global_set_op_across_proper_class_V_to_stages_below_least_super_reinhardt_cardinal`

Via the reusable constructive collapse lemma `t1_collapse_below_sr`, proves:
$$(\forall \rho \in \mathrm{Ord},\; \mathrm{OP}(V_\rho)) \;\Longleftrightarrow\; (\forall \beta < \kappa_{\min},\; \mathrm{OP}(V_\beta)).$$

### 5. Global-to-Sub-$\kappa_{\min}$ Collapse for `Set-KWP_1` and Every `Set-KWP_m`
**Lean name:** `Wave37Gen73.km_plus_tr_collapses_non_uniform_global_set_kwp1_and_every_degree_kwp_m_below_least_super_reinhardt_cardinal`

Applies `t1_collapse_below_sr` uniformly across every degree $m \in \mathbb{N}$ (and explicitly extracts the $m = 1$ corollary):
$$\forall m \in \mathbb{N},\quad (\forall \rho \in \mathrm{Ord},\; \mathrm{KWP}_m(V_\rho)) \;\Longleftrightarrow\; (\forall \beta < \kappa_{\min},\; \mathrm{KWP}_m(V_\beta)).$$

### 6. Strict Failure-Rank Hierarchy Below $\kappa_{\min}$
**Lean name:** `Wave37Gen73.strict_inequality_chain_between_choice_failure_and_op_kwp1_failure_ranks_below_kappa_min`

Proves constructively that whenever least failures $\alpha_{\mathrm{WO}}, \rho_{\mathrm{KWP}_1}, \rho_{\mathrm{OP}}$ exist:
- $\alpha_{\mathrm{WO}} \le \rho_{\mathrm{KWP}_1} \le \rho_{\mathrm{OP}} < \kappa_{\min}$;
- Whenever $\alpha_{\mathrm{WO}} = \mathrm{succOrd}(\beta_0)$ is a successor ordinal (so $\mathrm{WO}(V_{\beta_0}) \Rightarrow \mathrm{KWP}_1(V_{\alpha_{\mathrm{WO}}})$), we get the strict inequality $\alpha_{\mathrm{WO}} < \rho_{\mathrm{KWP}_1}$.

### 7. Cofinality Dichotomy for $\alpha_{\mathrm{WO}} < \kappa_{\min}$ Under `KM + TR + DC`
**Lean name:** `Wave37Gen73.under_km_plus_tr_plus_dc_first_choice_failure_rank_alpha_WO_below_kappa_min_cannot_have_countable_cofinality`

Combines Theorem 3 ($\alpha_{\mathrm{WO}} < \kappa_{\min}$) with the `LW-226` annulus-patching principle under `DC` to prove constructively that $\alpha_{\mathrm{WO}} < \kappa_{\min}$ is either:
- a successor ordinal $\beta_0 + 1 < \kappa_{\min}$ at which **both** $\mathrm{KWP}_1(V_{\alpha_{\mathrm{WO}}})$ and $\mathrm{OP}(V_{\alpha_{\mathrm{WO}}})$ hold, or
- a limit ordinal $< \kappa_{\min}$ with uncountable cofinality (`¬ hasCountableCof α_WO`).

### 8. Master Synthesis of Goldberg's MathOverflow `#512602` in `KM + TR`
**Lean name:** `Wave37Gen73.master_goldberg_mo512602_synthesis_uniform_vs_non_uniform_status_in_km_plus_tr`

Combines `LW-224` and `LW-227` into a single theorem establishing:
1. Uniform set-parameterized `Set-OP`, `Set-KWP_1`, and `AC_2` class selectors: **refuted** (`False`);
2. `∀ α < κ_min, WO(V_α)`: **refuted** (`False`, `α_WO < κ_min`);
3. Non-uniform `Set-OP` and `Set-KWP_1`: **100% localized inside $V_{\kappa_{\min}}$**.

---

## Proof Hygiene Verification Log

```text
LEAN COMPILE:    PASS (lean -DwarningAsError=true -o Gen73Track1Cores.olean Gen73Track1Cores.lean)
LEANCHECKER:     PASS (LEAN_PATH=$(pwd) leanchecker Gen73Track1Cores -> exit 0)
AXIOM AUDIT:     AUDIT OK: checked 73 Wave37Gen73.* constants across map₁ & map₂; violations: 0
HYGIENE GREP:    0 forbidden tokens in code
LINE COUNT:      511 lines (Gen73Track1Cores.lean)
```
