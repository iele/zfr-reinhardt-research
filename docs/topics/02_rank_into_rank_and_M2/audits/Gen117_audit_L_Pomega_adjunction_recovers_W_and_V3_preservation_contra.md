# Wave 41 Gen-117 — Role B Adversarial Prosecutor & Gödel-II Calibration Audit (`LW-360`, `v2.12.0-gen117`)

**Single-Target Deep-Drill Campaign 1 — Round 2:** Layer-2 prosecution of the $\Sigma_1 \Rightarrow \Sigma_\omega$ inner-model amplification $(\mathcal{L}_\omega = L(P_\omega),\; j_0 = j_{U^*} \upharpoonright \mathcal{L}_\omega)$ inside $W = L(E)[Q_0]$ ($E = V_{\lambda+2}^W$, $Q_0 \in V_{\lambda+3}^W$, zero `DC_E`).
**Lean 4 Kernel Certificate:** `Gen117RoleBCores.lean` (`namespace Wave41Gen117`, 173 lines, 0 imports, 0 axioms).

---

## Prosecutor Check #1 — The `I_0(λ)` Trap & Exact Refutation of $V_{\lambda+3}$-Preservation on $(\mathcal{L}_\omega, j_0)$

### Why `ZFC + I_0(λ)` Does Not Yield `ZF + (V_{λ+4} ≺ V_{λ+4})` via Schlutzenberg `2006.01077` Thm 4.2
- In `ZFC + I_0(λ)` with $j : L(V_{\lambda+1}) \prec L(V_{\lambda+1})$, although $L(V_{\lambda+1}) = L(V_{\lambda+3}^{L(V_{\lambda+1})})$, adjoining $j \upharpoonright V_{\lambda+4}^{L(V_{\lambda+1})}$ to $L(V_{\lambda+1})$ adds $j \upharpoonright V_{\lambda+2}^{L(V_{\lambda+1})} \subseteq V_{\lambda+2}^{L(V_{\lambda+1})}$ as a **new element of rank $\lambda + 3$** (since $j \upharpoonright V_{\lambda+2}^{L(V_{\lambda+1})} \notin L(V_{\lambda+1})$ by Suzuki).
- This destroys $V_{\lambda+3}$-preservation ($V_{\lambda+3}^{L[j]} \supsetneq V_{\lambda+3}^{L}$), blocking Schlutzenberg `2006.01077` Thm 4.2 at rank $\lambda + 3$.

### Exact Mirror Blowtorch Applied to $(\mathcal{L}_\omega = L(P_\omega),\; j_0 = j_{U^*} \upharpoonright \mathcal{L}_\omega)$ in $W = L(E)[k_0]$
1. **Singleton Recovery (`t2_singleton_map_recovers_k0`, `t2_k0_unique_from_singletons`):** For every $e \in E = V_{\lambda+2}^{\mathcal{L}_\omega}$, $\{e\} \in P_\omega$ and $j_0(\{e\}) = \{k_0(e)\}$, so $j_0 \upharpoonright V_{\lambda+4}^{\mathcal{L}_\omega}$ uniquely recovers $k_0 = j_0 \upharpoonright E$.
2. **Exact Reconstruction Identity (`t2_adjunction_of_j0_recovers_full_W`):**
   - $\mathcal{L}_\omega[j_0 \upharpoonright V_{\lambda+4}^{\mathcal{L}_\omega}] \subseteq W$ because $\mathcal{L}_\omega \subseteq W$ and $j_0 \upharpoonright V_{\lambda+4}^{\mathcal{L}_\omega} \in W$ (definable from $U^* \in W$).
   - $W = L(E)[k_0] \subseteq \mathcal{L}_\omega[j_0 \upharpoonright V_{\lambda+4}^{\mathcal{L}_\omega}]$ because $E \in \mathcal{L}_\omega$ and $k_0$ is recovered from $(E, j_0 \upharpoonright V_{\lambda+4}^{\mathcal{L}_\omega})$.
   - Hence **$\mathcal{L}_\omega[j_0 \upharpoonright V_{\lambda+4}^{\mathcal{L}_\omega}] = W$ exactly**.
3. **Backward Contradiction (`t2_schlutzenberg_V3_preservation_on_L_Pomega_contra`, `t2_L_Pomega_strict_V3_expansion`):**
   - If adjoining $j_0 \upharpoonright V_{\lambda+4}^{\mathcal{L}_\omega}$ to $\mathcal{L}_\omega$ preserved $V_{\lambda+3}$ ($V_{\lambda+3}^{W_{\mathrm{adj}}} \subseteq P_\omega$), then since $k_0 \in V_{\lambda+3}^W = V_{\lambda+3}^{W_{\mathrm{adj}}}$, we would obtain $k_0 \in P_\omega \subseteq P_1$, colliding directly with $k_0 \in P_0 \setminus P_1$ (`False`).
   - **Verdict:** $(\mathcal{L}_\omega, j_0)$ is **never** a $V_{\lambda+3}$-preserving Schlutzenberg $I_{0,\lambda+2}$ pair when $Q_0 = k_0$: $P_\omega \subsetneq V_{\lambda+3}^W$ strictly expands.

---

## Prosecutor Check #2 — Exact Consistency-Strength Sandwich for Bare $\Sigma_1$-$V_{\lambda+3}$ in $W = L(E)[Q_0]$

- **Why the `-2`-rank restriction does NOT expand $V_{\lambda+2}$ (`t2_seed_sStar_stays_inside_E_contrast`):**
  - Unlike $k_0 \in V_{\lambda+3}^W \setminus P_\omega$, the restriction $s^* = k^+ \upharpoonright V_{\lambda+1}^W$ **already belongs to $E = V_{\lambda+2}^W$**.
  - Adjoining $s^*$ to $L(V_{\lambda+1}^W)$ stays inside $E = V_{\lambda+2}^W$ ($L(V_{\lambda+1}^W)[s^*] \subseteq E$).
- **Sharp Lower/Upper Sandwich (Zero `DC`):**
  $$I_0^\# / \forall A \subseteq V_{\lambda+1}(A^\#\text{ exists}) \;\le\; \big(W = L(E)[Q_0] \models \Sigma_1\text{-}V_{\lambda+3}\big) \;<\; \big(\text{blocked from } V_{\lambda+3}\text{-preserving } I_{0,\lambda+2}\text{ on } \mathcal{L}_\omega\text{ by } k_0 \notin P_\omega\big).$$
  Specifically, at even $\bar\lambda = \kappa_\omega(k^+) \le \lambda$, $j_{U^*} \upharpoonright L(V_{\bar\lambda+1}^W)$ preserves $V_{\bar\lambda+1}^W$ and yields $\forall A \subseteq V_{\bar\lambda+1}^W,\; A^\#$ exists (and $\operatorname{Con}(\mathrm{ZFC}+I_0)$ via Kunen collapse), whereas $I_{0,\lambda+2}$-style $V_{\lambda+3}$-preservation on $(\mathcal{L}_\omega, j_0)$ is unconditionally blocked by $k_0 \notin P_\omega$.

---

## Verification Receipt (`Gen117RoleBCores.lean`)

| Check | Command / Scope | Result |
|---|---|---|
| Compile | `lean -DwarningAsError=true -o Gen117RoleBCores.olean Gen117RoleBCores.lean` (`v4.36.0`) | Exit `0` (0 warnings, 0 errors) |
| Axiom Audit | `Lean.collectAxioms` via `CoreM` (`withEnv`) across `env.constants.map₁` & `map₂` for `Wave41Gen117.*` | `AUDIT map1=9 map2=0 total=9 bad=0` |
| Kernel Check | `leanchecker Gen117RoleBCores` | `LEANCHECKER OK` (exit `0`) |
| Cleanup | Temporary `_audit_gen117.lean` and `Gen117RoleBCores.olean` removed | Done |
| Line Count | `wc -l Gen117RoleBCores.lean` | `173` lines |

### Formalized Declarations (`Wave41Gen117`)
- `t2_SetEq`, `t2_SubModel`
- `t2_singleton_map_recovers_k0`
- `t2_k0_unique_from_singletons`
- `t2_adjunction_of_j0_recovers_full_W`
- `t2_schlutzenberg_V3_preservation_on_L_Pomega_contra`
- `t2_L_Pomega_strict_V3_expansion`
- `t2_seed_sStar_stays_inside_E_contrast`
- `t2_gen117_roleB_master_synthesis`

**UNVERIFIED / GAPS:** None for the formal kernel proofs in `Gen117RoleBCores.lean`. The external citation `Schlutzenberg 2006.01077 Thm 4.2` and prior-wave label `t1_Q_escapes_Pomega` / `Wave 9-B Thm 3.1` are referenced from the task brief (not staged in the local sandbox directory).
