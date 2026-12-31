# Wave 41 Gen-116 — Role B Adversarial Prosecutor, Vacuity Auditor & Barrier Analysis

**Single-Target Deep-Drill:** The Pure-`ZF` $\Sigma_1 / \Sigma_2$-$V_{\lambda+3}$ Cliff in Constructible Single-Parameter Adjunctions $W = L(E)[Q_0]$ ($E = V_{\lambda+2}^W$, $Q_0 \in V_{\lambda+3}^W$, zero `AC`, zero `DC_E`).
**Lean 4 Kernel Certificate:** `Gen116RoleBCores.lean` (`namespace Wave41Gen116`, 168 lines, 0 imports, 0 axioms).

---

## Audit 1 — Vacuity Refutation of `LW-66` Part (1) (`hBounded`)

*(Note: `Wave37Gen19Cores.lean:185` is cited from the task brief; that file is not present in the local sandbox directory, so line-level inspection of the original file is flagged under `UNVERIFIED / GAPS`.)*

In `LW-66`, `sigma2_bounded_height_kills_L_E_P` assumed a bounded-height constructibility hypothesis `hBounded` (`∃ c_0 ∈ V_{λ+3}^W (WF(c_0) ∧ V_{λ+3}^W ⊆ M(c_0))` or `V_{λ+3}^W ⊆ L_γ(E)[Q_0]` for an ordinal `γ < Θ^W(E)` coded in `V_{λ+3}^W`). **Both interpretations are provably FALSE (`⊢ False`) in pure `ZF` (zero `AC`, zero `DC`):**

### (a) Mostowski-Code Interpretation (`V_{λ+3}^W ⊆ M(c_0)`)
- Any code $c_0 \in V_{\lambda+3}^W = \mathcal{P}^W(E)$ induces a well-founded Mostowski collapse $\pi : D_0 \twoheadrightarrow M(c_0)$ with $D_0 \subseteq E$.
- Composing with inclusion into $\mathcal{P}^W(E)$ yields a partial surjection $\pi : D_0 \twoheadrightarrow \mathcal{P}^W(E)$.
- The explicit diagonal set $D := \{e \in D_0 : e \notin \pi(e)\} \in \mathcal{P}^W(E)$ satisfies $D \neq \pi(e)$ for every $e \in D_0$, contradicting $\mathcal{P}^W(E) \subseteq M(c_0)$.
- **Formalized in Lean 4:** `t2_diagSet_not_in_range`, `t2_no_partial_surj_onto_powerset`, `t2_lw66_bounded_mostowski_code_vacuous_contra`.

### (b) Ordinal-Height Interpretation (`γ < Θ^W(E)`) — Proof that $\eta^*(W) \ge \Theta^W(E)$
- If $\gamma < \Theta^W(E)$ is witnessed by a prewellordering $R$ on $E$ with projection $\pi_R : E \twoheadrightarrow \gamma$, then composing:
  1. flat tuple unpairing $E \twoheadrightarrow \omega \times E^{<\omega} \times E^{<\omega}$ (simplified in Lean to $\omega \times E \times E$),
  2. $\pi_R$ on the ordinal-parameter coordinate, and
  3. choice-free fine-structural term evaluation $\mathrm{Eval}_\gamma : \omega \times E^{<\omega} \times \gamma^{<\omega} \twoheadrightarrow L_\gamma(E)[Q_0]$
  yields a choice-free surjection $\Psi_R : E \twoheadrightarrow L_\gamma(E)[Q_0]$ inside $W$.
- Hence $D_R := \{e \in E : e \notin \Psi_R(e)\} \in V_{\lambda+3}^W \setminus L_\gamma(E)[Q_0]$.
- Therefore $\eta^*(W) := \min\{\eta \in \mathrm{Ord} : V_{\lambda+3}^W \subseteq L_\eta(E)[Q_0]\} \ge \Theta^W(E)$ **unconditionally in pure `ZF`**.
- **Formalized in Lean 4:** `t2_compose_term_surjection`, `t2_term_surjection_below_Theta_misses_subset`, `t2_eta_star_ge_Theta_lower_bound`.

**Prosecutor Verdict on `LW-66` Part (1):** **VACUOUSLY TRUE (`⊢ ¬hBounded` in pure `ZF`).** It cannot be used as a non-vacuous step to drop $\Sigma_3$-$V_{\lambda+3}$ to $\Sigma_2$-$V_{\lambda+3}$ without `DC_E`.

---

## Audit 2 — Testing $\Sigma_2$-$V_{\lambda+3}$ Without `DC_E` & Bare $\Sigma_1$-$V_{\lambda+3}$

### Structural Contrast: `-2`-Shifted $M_0$ vs. `+2`-Rank $W = L(E)[Q_0]$
- In `-2`-shifted $M_0 = L(V_{\lambda+1})[s_0]$, $s_0 \in V_{\lambda+1} = E^{M_0}$, so adjoining $s_0$ adds no new parameter outside $E^{M_0}$ and $M_0 = L(V_{\lambda+1})$ collapses (no descending tower $W_0 \supsetneq W_1$).
- At `+2`-rank $W = L(E)[Q_0]$ with $Q_0 \in V_{\lambda+3}^W = \mathcal{P}^W(E) \setminus E$, `Core 9B` forces $Q_0 \notin M^* = L(E)[Q_1]$ and hence $V_{\lambda+3}^{M^*} \subsetneq V_{\lambda+3}^W$.

### (i) Can $\Sigma_2$-$V_{\lambda+3}$ Without `DC_E` (e.g., $M^\dagger = L(\mathcal{E}_0(\lambda))[k]$ where $\operatorname{cf}(\Theta) = \omega \implies \neg\mathrm{DC}_E$) Bypass `Ult(W, U_h^*)` Well-Foundedness?
- $\Sigma_2$-reflection of $\exists h, P \,[h \in \mathcal{E}_0(E) \land h^+(P) = Q]$ from $Q_1 = k^+(Q_0)$ down to $Q_0$ uses **zero `DC_E`** and produces $(h, P) \in \mathcal{E}_0(E) \times V_{\lambda+3}^W$ with $h^+(P) = Q_0$.
- **Why pushing forward a coded $L_\gamma(E)[P]$ fails (2 independent blockers):**
  1. **Wrong target direction:** Pushing forward a witness for $X \in L_\gamma(E)[P]$ produces a structure targeting $h^+(X) \in L(E)[Q_0]$, whereas we already know $V_{\lambda+3}^W \subseteq L(E)[Q_0]$. Refuting `Core 9B` requires $Q_0 \in L(E)[Q_1]$, not $h^+(X) \in L(E)[Q_0]$.
  2. **Loss of well-foundedness for $h \in \mathcal{E}_0(E) \setminus \mathcal{E}_1(E)$:** Without `DC_E` (or $\mathcal{E}_1(E)$-strength guaranteeing $\mathrm{WF}(\mathrm{Ult}(W, U_h^*))$), `WF(E, R_∈)` does **not** transfer to `WF(E, h^+(R_∈))`. The concrete constructive model `t2_E0_not_E1_wf_loss_witness` certifies `∀ n, Acc t2_baseLt n` alongside `NoMin` and `¬ Acc t2_shiftedLt 0` on the pushed-forward cross-section `t2_crossSection`.
- **Verdict on $\Sigma_2$-$V_{\lambda+3}$ without `DC_E`:** The coded-model pushforward bypass is **BLOCKED** by both direction mismatch and `E_0 \ E_1` well-foundedness loss.

### (ii) Exact Barrier Under Bare $\Sigma_1$-$V_{\lambda+3} + \mathrm{DC}_E$ (e.g., $W = L(\mathcal{E}_1(\lambda))[k]$)
- The predicate $h \in \mathcal{E}_0(E)$ involves universal quantification over $V_{\lambda+3}^W$ (Goldberg–Schlutzenberg Lemma 4.7(2) $\mu_h$-uniformization / elementarity verification over $E$-subsets), making `∃ h, P ∈ V_{λ+3}^W [h ∈ E_0(E) ∧ h^+(P) = k]` **at least $\Sigma_2$ over $V_{\lambda+3}^W$** ($\exists\,\Pi_1$).
- Therefore bare $\Sigma_1$-$V_{\lambda+3}$ reflection cannot directly reflect `∃ h, P [h ∈ E_0(E) ∧ h^+(P) = Q]` down from $Q_1$ to $Q_0$ unless $h$ can be restricted to a $\Delta_0$-definable subalgebra (not established here).

---

## Verification Receipt (`Gen116RoleBCores.lean`)

| Check | Command / Scope | Result |
|---|---|---|
| Compile | `lean -DwarningAsError=true -o Gen116RoleBCores.olean Gen116RoleBCores.lean` (`v4.36.0`) | Exit `0` (0 warnings, 0 errors) |
| Axiom Audit | `Lean.collectAxioms` via `CoreM` (`withEnv`) across `env.constants.map₁` & `map₂` for `Wave41Gen116.*` | `AUDIT map1=28 map2=0 total=28 bad=0` |
| Kernel Check | `leanchecker Gen116RoleBCores` | `LEANCHECKER OK` (exit `0`) |
| Cleanup | Temporary `_audit_gen116.lean` and `Gen116RoleBCores.olean` removed | Done |
| Line Count | `wc -l Gen116RoleBCores.lean` | `168` lines |

### Key Formalized Declarations (`Wave41Gen116`)
- `t2_SetEq`, `t2_no_self_neg_iff`, `t2_diagSet`
- `t2_diagSet_not_in_range`, `t2_no_partial_surj_onto_powerset`, `t2_lw66_bounded_mostowski_code_vacuous_contra`
- `t2_compose_term_surjection`, `t2_term_surjection_below_Theta_misses_subset`, `t2_eta_star_ge_Theta_lower_bound`
- `t2_acc_refutes_desc_chain`, `t2_baseLt`, `t2_baseLt_acc`, `t2_shiftedLt`, `t2_crossSection`, `t2_shiftedLt_no_min`, `t2_E0_not_E1_wf_loss_witness`

**UNVERIFIED / GAPS:** `Wave37Gen19Cores.lean:185` is not present in the local sandbox directory, so its exact statement text could not be inspected directly; the refutation covers both formulations stated in the task brief. Whether a $\Delta_0$-definable subalgebra suffices to capture $h \in \mathcal{E}_0(E)$ for bare $\Sigma_1$-$V_{\lambda+3}$ reflection remains open.
