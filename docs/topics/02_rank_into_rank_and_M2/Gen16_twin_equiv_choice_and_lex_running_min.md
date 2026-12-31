# Wave 37 Gen-16 (Re-Targeted Track 2 / `LW-57`): Twin-Section Equality-Kernel Equivalence, Branch-WF Canonical Choice vs. `LW-03`, & Pure-`ZF` Running-Minimum Stabilization for `<_{\mathrm{lex}}` `\omega`-Descending Chains

## 1. Scope & Provenance
- **Target Theory:** Pure `ZF` (zero `AC`, zero `DC_ω`, zero `WO(V_λ)`) and `ZF + DC_ω` inside $\mathcal{L}_3 = L(V_{\lambda+3})$ under $V_{\lambda+3} \prec V_{\lambda+3}$ / $V_{\lambda+4} \prec V_{\lambda+4}$.
- **Lean 4 Verification:** All 8 theorems (`twin_eq_equiv`, `branch_wf_canonical_choice_exists`, `branch_wf_canonical_choice_unique`, `lex_desc_delta_ne`, `lex_desc_flip_01_forces_gt_delta`, `lex_desc_running_min_stabilizes`, `lex_desc_first_min_strictly_below`, `stone_section_nested_omega_inter`) verified with **strictly zero axioms** (`axioms = []`) in [`Wave37Gen16Cores.lean`](../../../lean/standalone_cores/Wave37Gen16Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` **PASS**).

## 2. Theorem 16.2A — Exact Parameter Split of `\mathcal{T}_{\mathcal{L}_3}(s_0, k_0)` & Branch-WF Canonical Choice vs. `LW-03`

1. **Equality-Kernel Equivalence & Canonical Choice (`twin_eq_equiv`, `branch_wf_canonical_choice_exists`, `branch_wf_canonical_choice_unique`):**
   - On $\mathcal{F}_3(s_0)$, self-application square + $B$-agreement $(h^+(h) = k_0^+(k_0) \land h(B) = k_0(B))$ is the equality kernel of $h \mapsto (h^+(h), h(B))$, forming a genuine basepoint-free equivalence relation (`twin_eq_equiv`), whereas the coding order $<_{W, \mathcal{T}}^{\mathcal{L}_3}$ depends on the parameter tuple $(s_0, k_1 := k_0^+(k_0), J'_{k_0}(W), \gamma_*) \in V_{\lambda+3}$.
   - In Branch WF, every nonempty subset $A \subseteq \mathcal{T}_{\mathcal{L}_3}(s_0, k_0)$ in $\mathcal{L}_3$ has a unique canonical element ($k_0$ if $k_0 \in A$, else $\min_{<_{W, \mathcal{T}}^{\mathcal{L}_3}}(A \setminus \{k_0\})$), endowing $\mathcal{P}(\mathcal{T}_{\mathcal{L}_3}(s_0, k_0)) \setminus \{\emptyset\}$ with an explicit $(s_0, k_0, W)$-definable choice function inside $\mathcal{L}_3$.
2. **Calibration Against `LW-03` (Fiber Non-Selection / Stone-Dense Non-Lifting):**
   `LW-03` and `vlambda3_minimal_fiber_and_filter_internality.md` Thm 4 forbid Stone-clopen isolation $\operatorname{int}_{\tau_{\mathrm{St}}}(\mathcal{L}_{4,1}(s_0)) \neq \emptyset$ and uniform global sections across all of $I_\infty^{(1)}$; because Branch WF's choice function selects locally within a single $(k_1, J'_{k_0}(W))$-parameterized class, it does not contradict `LW-03` without an external selector across $(k_1, J'_{k_0}(W))$-classes.

## 3. Theorem 16.2B — Pure-`ZF` Running-Minimum Stabilization for `<_{\mathrm{lex}}` `\omega`-Descending Chains

**Theorem 16.2B (`lex_desc_delta_ne`, `lex_desc_flip_01_forces_gt_delta`, `lex_desc_running_min_stabilizes`, `lex_desc_first_min_strictly_below`, `stone_section_nested_omega_inter`, Pure `ZF`, 0 axioms).**
For **any** strict $<_{\mathrm{lex}}$-descending $\omega$-sequence $X_0 >_{\mathrm{lex}} X_1 >_{\mathrm{lex}} \cdots$ of subsets of a well-ordered set $(\Lambda, <)$ with least disagreement ordinals $\delta_n := \min(X_n \triangle X_{n+1})$:
1. $\delta_{n+1} \neq \delta_n$ for all $n < \omega$, and every $0 \to 1$ coordinate flip at step $n \to n+1$ occurs strictly above $\delta_n$;
2. At every running minimum $m$ ($\forall k \ge m,\, \delta_m \le \delta_k$), for **all** $k \ge m + 1$, $X_k \upharpoonright \delta_m = X_{m+1} \upharpoonright \delta_m$, $\delta_m \notin X_k$, and strictly $\delta_m < \delta_k$;
3. Taking least suffix minima $\delta_{m_0} < \delta_{m_1} < \cdots \uparrow \lambda_0$ ($\operatorname{cf}(\lambda_0) = \omega$) produces a coherent prefix limit $X_\infty^* := \bigcup_{r < \omega} (X_{m_r+1} \cap (\delta_{m_r} + 1))$ satisfying $X_\infty^* <_{\mathrm{lex}} X_n$ for all $n < \omega$, with nested Stone-section intersection $\bigcap_{r < \omega} S_{W_*^{(\delta_{m_r})}, \gamma_\infty^*}(s_0) = S_{W_*^{(\lambda_0)}, \gamma_\infty^*}(s_0)$.
