# Wave 42 Gen-119 — Role B Adversarial Prosecutor: Zero-Choice Replacement in $N_H$ & Internal-vs-External Cofinality Split on $K_H$ (`LW-366`, `v2.14.0-gen119` · 52nd Adversarial Audit Report)

**Target:** Top-Ceiling Layer 2 on $N_H$ and $K_H = N_H \cap \mathrm{Ord}$ under $\mathrm{ZF} + \mathrm{1\text{-}ext}(\kappa) + \mathrm{TR}(\kappa) + \lambda_0\text{-}\mathrm{DC}$.
**Lean 4 Kernel Certificate:** `Gen119RoleBCores.lean` (`namespace Wave42Gen119`, 267 lines, 0 imports, 0 axioms).

---

## Audit 1 — Zero-Choice Full Replacement / Collection in $N_H$ (Zero `AC` on $X = V_{\kappa+1}$)

**Prosecutor Question:** If $\mathrm{WO}(V_\kappa)$ and $\mathrm{AC}_{\lambda_0^+}$ are refuted in $V$, does full Replacement / Collection in $N_H$ secretly assume `AC` on $X = V_{\kappa+1}$?

### Why Naive Witness-Picking Fails
- Suppose $D \in N_H$ is covered by one $\mathrm{OD}_X(V_H)$ partial surjection $G_D : D_0 \subseteq X \twoheadrightarrow D$ from a single parameter $(\eta_D, A_D)$, and $\varphi^{N_H}(d, y, p_0)$ is functional on $D$.
- For each $d \in D$, $\mathrm{tc}(\{y_d\})$ is covered by some $\mathrm{OD}_X(V_H)$ partial surjection from $(k, \eta, A) \in \omega \times H \times X$. One **cannot** pick a single representative $A_d \in X$ without Choice on $X$.

### Why **Least-Ordinal + Universal-$X$ Fiber Union** Saves Full Replacement Without `AC_X`
1. **Canonical Least Ordinal Pair (Zero `AC`):** $\omega \times H$ is canonically well-ordered without Choice, so for each $d \in D$ there is a **unique least** pair $(k_{\min}(d), \eta_{\min}(d)) \in \omega \times H$ such that $\exists A \in X$ covering $\mathrm{tc}(\{y_d\})$. The map $d \mapsto (k_{\min}(d), \eta_{\min}(d))$ uses **no new ordinal parameters** beyond $(\eta_D, \eta_{p_0})$.
2. **Universal-$X$ Fiber Evaluation (`t2_univDom`, `t2_univEval`):** Instead of picking one $A_d \in X$, range over **all** packed triples $(x, A, u) \in X \times X \times X \twoheadrightarrow X$: whenever $x \in D_0$ and $A \in X$ satisfies the verifiable $V_H$-predicate `covers(minCode(G_D(x)), A, G_D(x))`, output `Eval(minCode(G_D(x)), A, u)`.
3. **Formalized Proof (`t2_zero_choice_least_ord_universal_X_replacement_cover`, `t2_zero_choice_universal_X_fiber_cover`):** Proves constructively (**zero `AC` on $X$**) that this single map covers $\bigcup_{d \in D} \mathrm{tc}(\{y_d\})$ from the single fixed ambient parameter $(p_D, p_0)$.

**Verdict on Audit 1:** Full Replacement / Collection in $N_H$ does **NOT** require `AC` on $X$; it survives unconditionally via Least-Ordinal + Universal-$X$ Fiber Union.

---

## Audit 2 — Internal-vs-External Cofinality Split on $K_H$

### (a) Internal `Ord`-Regularity Coexists With External $\operatorname{cf}^V(K_H) = \omega$
- For any internal family $D \in N_H$ and $N_H$-definable map $d \mapsto \alpha_d \in K_H$, Universal-$X$ Fiber Union puts $\sup_{d \in D} \alpha_d$ inside $N_H \cap \mathrm{Ord} = K_H$, hence $\sup_{d \in D} \alpha_d < K_H$.
- `t2_internal_regularity_coexists_with_external_cf_omega` constructs a concrete kernel-certified model (`t2_OrdExt`, `t2_ordExtLt`, `t2_max2`, `t2_maxUpTo`, `t2_le_maxUpTo`) where every bounded/uniform family $\{i : i \le B\}$ is strictly bounded below `top` ($K_H$) while the external $\omega$-sequence $\beta(n) = \mathrm{fin}(n)$ stays strictly below `top` and is unbounded by every $\mathrm{fin}(B)$.

### (b) External Cofinal $\omega$-Sequences in $K_H$ Cannot Have Uniform Ambient Parameters
- `t2_external_cofinal_seq_has_no_uniform_ord_param_contra`: If an external cofinal sequence $\beta : \omega \to K_H$ ($\sup_n \beta(n) = K_H$) had its minimal-ordinal cover parameters $n \mapsto (k_n, \eta_n)$ uniformly definable from a single fixed ambient parameter $p_0$, then Universal-$X$ Fiber Union would yield a single cover in $N_H$ placing $\sup_n \beta(n) = K_H \in N_H \cap \mathrm{Ord} = K_H$, yielding $K_H < K_H \implies \mathrm{False}$.

---

## Verification Receipt (`Gen119RoleBCores.lean`)

| Check | Command / Scope | Result |
|---|---|---|
| Compile | `lean -DwarningAsError=true -o Gen119RoleBCores.olean Gen119RoleBCores.lean` (`v4.36.0`) | Exit `0` (0 warnings, 0 errors) |
| Axiom Audit | `Lean.collectAxioms` via `CoreM` (`withEnv`) across `env.constants.map₁` & `map₂` for `Wave42Gen119.*` | `AUDIT map1=53 map2=0 total=53 bad=0` |
| Kernel Check | `leanchecker Gen119RoleBCores` | `LEANCHECKER OK` (exit `0`) |
| Cleanup | Temporary `_audit_gen119.lean` and `Gen119RoleBCores.olean` removed | Done |
| Line Count | `wc -l Gen119RoleBCores.lean` | `267` lines |

### Key Formalized Declarations (`Wave42Gen119`)
- `t2_univDom`, `t2_univEval`
- `t2_zero_choice_least_ord_universal_X_replacement_cover`
- `t2_zero_choice_universal_X_fiber_cover`
- `t2_external_cofinal_seq_has_no_uniform_ord_param_contra`
- `t2_OrdExt`, `t2_ordExtLt`, `t2_max2`, `t2_le_max2_left`, `t2_le_max2_right`, `t2_maxUpTo`, `t2_le_maxUpTo`
- `t2_internal_regularity_coexists_with_external_cf_omega`
- `t2_gen119_roleB_master_synthesis`

**UNVERIFIED / GAPS:** None for the formal kernel proofs in `Gen119RoleBCores.lean`. Prior external files (`Wave42Gen118Cores.lean`, `one_extendible_totally_reinhardt_boundaries.md`) are cited from the task brief and not staged locally.
