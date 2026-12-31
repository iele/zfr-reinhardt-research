# Wave 42 Gen-118 — Role B Top-Ceiling Prosecutor & Line-Pinned Bug Audit (`LW-363`, `v2.13.0-gen118`)

**Target:** `ZF + 1-ext(κ) + TR(κ) + μ-DC` & `N_H` (`docs/topics/04_second_order_and_tr/one_extendible_totally_reinhardt_boundaries.md` line 84), plus `E(E)` vs `ℰ_0(E)` quantifier split (`LW-26` Thm 1B-1 / `LW-29` / `LW-32`).
**Lean 4 Kernel Certificate:** `Gen118RoleBCores.lean` (`namespace Wave42Gen118`, 202 lines, 0 imports, 0 axioms).

---

## Audit 1 — Exact Prosecution of `one_extendible_totally_reinhardt_boundaries.md` Line 84 (`"N_H ⊨ T + DC_ω + Club-BC(κ)"`)

*(Note: `docs/topics/04_second_order_and_tr/one_extendible_totally_reinhardt_boundaries.md` is not present in the local sandbox directory; the exact line-84 quotation is audited as supplied in the task brief.)*

Recall $N_H := \{z \in V_H : \mathrm{tc}(\{z\}) \text{ is covered by an } \mathrm{OD}_X(V_H) \text{ partial surjection from } X = V_{\kappa+1}\}$ and $K_H := N_H \cap \mathrm{Ord}$.

### (a) Why the Naive Packing Proof Does **NOT** Establish External Closure $(N_H)^\omega \cap V \subseteq N_H$
- For an arbitrary sequence $\langle z_n : n < \omega \rangle \in (N_H)^\omega \cap V$, each witness $g_n : X \rightharpoonup \mathrm{tc}(\{z_n\})$ uses both a parameter $A_n \in X$ **and** an ordinal parameter $\eta_n \in H$ (or finite tuple $\vec\eta_n \in [H]^{<\omega}$).
- Packing $\langle A_n \rangle$ into $A^* \in X = V_{\kappa+1}$ and formula codes $\langle k_n \rangle \in \omega^\omega$ into $X$ succeeds, **but an arbitrary $\langle \eta_n : n < \omega \rangle \in H^\omega$ cannot be packed into $X$ or $[H]^{<\omega}$**.
- **Sharp Refutation at $\operatorname{cf}^V(K_H) = \omega$ (`t2_cofinal_seq_in_KH_escapes_NH_contra`, `t2_external_omega_closure_refutes_cf_omega`):**
  - If $\alpha : \omega \to K_H$ is cofinal in $K_H$, then $\forall n < \omega,\; \alpha(n) \in K_H \subseteq N_H$.
  - Yet $\langle \alpha(n) : n < \omega \rangle \notin N_H$: since $N_H$ is closed under $\sup$, $\langle \alpha(n) \rangle \in N_H$ forces $K_H = \sup_n \alpha(n) \in N_H \cap \mathrm{Ord} = K_H$, giving $K_H < K_H \implies \mathrm{False}$.

### (b) Why Internal Dependent Choice $N_H \models \mu\text{-}\mathrm{DC}$ ($\forall \mu \le \lambda_0$) **DOES** Succeed
- **Single-Parameter Domain Pullback (`t2_single_param_pullback_serial`, `t2_single_param_pullback_transfers_DC_omega`, `t2_single_param_pullback_transfers_mu_DC`):**
  - If $R \in N_H$ is a serial relation on $Y \in N_H$, then $Y \subseteq \mathrm{tc}(\{R\})$ is covered by a **single** $\mathrm{OD}_X(V_H)$ partial surjection $G_Y : D_Y \twoheadrightarrow Y$ ($D_Y \subseteq X$) using **one fixed ambient ordinal parameter** $\eta_Y$ and one $A_Y \in X$.
  - Pulling $\mathrm{Step}$ back to $R_X(a, b) :\leftrightarrow a, b \in D_Y \land \mathrm{Step}(G_Y(a), G_Y(b))$ preserves seriality on $D_Y$ constructively (**zero `AC`**).
  - Running $\mathrm{DC}_\omega$ (or $\mu\text{-}\mathrm{DC}$, $\mu \le \lambda_0$) in $V$ produces a branch $a : \mu \to D_Y \subseteq X$, which packs into a single code $a^* \in X = V_{\kappa+1}$ with **zero new ordinal parameters**. Pushing back via $n \mapsto G_Y(\mathrm{unpack}(a^*, n))$ puts the branch inside $N_H$.
- **Verdict on Line 84:**
  - The *statement* $N_H \models T + \mathrm{DC}_\omega + \mathrm{Club}\text{-}\mathrm{BC}(\kappa)$ (and indeed $N_H \models T_{\mathrm{ord}} + \lambda_0\text{-}\mathrm{DC} + \mathrm{Club}\text{-}\mathrm{BC}(\kappa)$ when $V \models \lambda_0\text{-}\mathrm{DC}$) is **TRUE**.
  - The *naive justification* packing arbitrary $\omega$-sequences of covers fails for external sequences (refuted when $\operatorname{cf}^V(K_H) = \omega$) and must be replaced by **Single-Parameter Domain Pullback** on $D_Y \subseteq X$.

---

## Audit 2 — `E(E)` vs `ℰ_0(E)` Quantifier Precision Split (`LW-26` Thm 1B-1 / `LW-29` / `LW-32`)

- **Plain `E(E)` ($h : (E, \in) \prec (E, \in)$):** $\Delta_0(E, \mathrm{Sat}_E, h)$ over $V_{\lambda+3}$; suffices for $\Sigma_1$-reflected $m$-fold $\star$-square-root chains $h_i^+(h_i) = h_{i+1}$.
- **Full `ℰ_0(E)` ($\mu_h$-uniformization over all $R \in V_{\lambda+3}$):** $\Pi_1$ over $V_{\lambda+3}$ per `2006.01103` Lem 4.7(2); requires $\Sigma_2$-reflection.
- **Constructive Separation (`t2_bounded_vs_unbounded_uniformization_split`):** Kernel-certified countermodel (`t2_EmbTag`, `t2_RelTag`) proving that satisfying every bounded $\Delta_0$ `E(E)` check does not entail $\Pi_1$-universal $\mu_h$-uniformization over $V_{\lambda+3}$.

---

## Verification Receipt (`Gen118RoleBCores.lean`)

| Check | Command / Scope | Result |
|---|---|---|
| Compile | `lean -DwarningAsError=true -o Gen118RoleBCores.olean Gen118RoleBCores.lean` (`v4.36.0`) | Exit `0` (0 warnings, 0 errors) |
| Axiom Audit | `Lean.collectAxioms` via `CoreM` (`withEnv`) across `env.constants.map₁` & `map₂` for `Wave42Gen118.*` | `AUDIT map1=50 map2=0 total=50 bad=0` |
| Kernel Check | `leanchecker Gen118RoleBCores` | `LEANCHECKER OK` (exit `0`) |
| Cleanup | Temporary `_audit_gen118.lean` and `Gen118RoleBCores.olean` removed | Done |
| Line Count | `wc -l Gen118RoleBCores.lean` | `202` lines |

### Key Formalized Declarations (`Wave42Gen118`)
- `t2_cofinal_seq_in_KH_escapes_NH_contra`, `t2_external_omega_closure_refutes_cf_omega`
- `t2_pullbackStep`, `t2_single_param_pullback_serial`, `t2_single_param_pullback_transfers_DC_omega`, `t2_single_param_pullback_transfers_mu_DC`
- `t2_EmbTag`, `t2_RelTag`, `t2_elemCheck`, `t2_muUnif`, `t2_bounded_vs_unbounded_uniformization_split`
- `t2_gen118_roleB_master_synthesis`

**UNVERIFIED / GAPS:** `docs/topics/04_second_order_and_tr/one_extendible_totally_reinhardt_boundaries.md` and `2006.01103` Lem 4.7(2) are cited from the task brief and are not staged in the local sandbox directory. All formal proofs in `Gen118RoleBCores.lean` are 100% kernel-verified with zero axioms.
