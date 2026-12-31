# 58th Adversarial Audit Report (`LW-384`, Wave 44 Gen-125, `v2.20.0-gen125`)

**Role B:** Adversarial Prosecutor & Countermodeler on Top-Ceiling B (`ZFR + λ-DC`, at $\delta = (\lambda^+)^V$)  
**Verdict:** **Dual False-Kill Trap REFUTED** — neither Claim (A) nor Claim (B) yields an inconsistency in `ZFR + λ-DC`.

---

## 1. Prosecution of Claim (A): The "Pure-`ZF` $\omega$-Limit Club Intersection Paradox"

**Deceptive claim:**  
In pure `ZF`, any club $F \subseteq \delta$ intersects $S_\omega^\delta$ (via $x_\omega = \sup_{n<\omega} x_n \in F \cap S_\omega^\delta$). Since $(S_\omega^\delta)^{N_\delta(j)} \cap F_\kappa = \emptyset$ and every $\gamma \in (S_\omega^\delta)^{N_\delta(j)}$ has $\operatorname{cf}^V(\gamma) = \omega$, this allegedly contradicts pure-`ZF` $\omega$-limit stationarity.

**Autopsy (Exact Fallacy & One-Way Inclusion):**  
The argument conflates $(S_\omega^\delta)^{N_\delta(j)}$ with $(S_\omega^\delta)^V$, ignoring the strict inclusion
$$(S_\omega^\delta)^{N_\delta(j)} \subsetneq (S_\omega^\delta)^V.$$
1. **External club $F_\kappa \notin N_\delta(j)$:** For any $\omega$-sequence $x_0 < x_1 < \dots$ in $F_\kappa$, its supremum $x_\omega = \sup_{n<\omega} x_n$ genuinely lies in $F_\kappa \cap (S_\omega^\delta)^V \neq \emptyset$ in $V$.
2. **Cofinality masking at critical points:** Every $\eta \in F_\kappa \cap (S_\omega^\delta)^V$ has its witnessing cofinal $\omega$-sequence $\langle c_n : n < \omega \rangle \in V$ **outside** $N_\delta(j)$ ($\langle c_n \rangle \notin N_\delta(j)$), because $\eta = \kappa_\eta = \operatorname{crit}(i_{\eta,\delta})$ is regular in $N_\delta(j)$ and therefore contains zero cofinal $<\eta$-sequences in $N_\delta(j)$.
3. **Zero-choice internal stationarity (`C ∩ (S_ω^δ)^{N_δ(j)} ≠ ∅`) lands strictly in the gaps:**  
   Take any internal club $C \in \operatorname{Club}^{N_\delta(j)}(\delta)$ and pick $\alpha_0 = \kappa_\beta < \delta$. Defining by pure-`ZF` ordinal well-ordering inside $N_\delta(j)$:
   $$x_0 := \min(C \setminus \kappa_\beta), \qquad x_{n+1} := \min(C \setminus (x_n + 1)),$$
   yields a definable sequence $\langle x_n : n < \omega \rangle \in N_\delta(j)$ with **zero Choice**. Because $C \cap \kappa_{\beta+1} = j_\beta(C_\beta)$ is unbounded in $\kappa_{\beta+1}$, we have $x_0 < x_1 < \dots < \kappa_{\beta+1}$, so its limit
   $$x_\omega := \sup_{n<\omega} x_n \in C \cap (S_\omega^\delta)^{N_\delta(j)}$$
   is trapped strictly inside the open gap $(\kappa_\beta, \kappa_{\beta+1})$, which is automatically disjoint from $C_\kappa$ and $F_\kappa$.

---

## 2. Prosecution of Claim (B): The "$U_\omega \cap N_\delta(j) = W_\delta = U_{\omega_1} \cap N_\delta(j) \implies U_\omega = U_{\omega_1}$" Collapse Trap

**Deceptive claim:**  
If two normal ultrafilters $U_\omega$ and $U_{\omega_1}$ on $\delta$ agree on $N_\delta(j)$, they must coincide ($U_\omega = U_{\omega_1}$).

**Autopsy (Exact Fallacy):**  
Two distinct ultrafilters $U_1 \neq U_2$ on $\mathcal{P}(\delta)^V$ trivially share the exact same trace $W_\delta = U_1 \cap \mathcal{B}_N = U_2 \cap \mathcal{B}_N$ on any coarse subalgebra $\mathcal{B}_N \subsetneq \mathcal{P}(\delta)^V$ that omits the separating stationary sets $(S_\rho^\delta)^V \notin \mathcal{B}_N$.

---

## 3. Constructive Zero-Axiom 4-Block Countermodel (`Wave44Gen125`)

In `lean/standalone_cores/Wave44Gen125Cores.lean` (zero imports, zero axioms `[]`, all declarations `t2_`-prefixed):

| Component | Key Declarations | Role in Autopsy |
|---|---|---|
| 4-block residue model | `t2_mul4`, `t2_Res4`, `t2_res4`, `t2_res4_mul4_0..3`, `t2_exists_block` | Avoids `Nat.mod`/`Nat.div`/`Nat.sub` and `propext` |
| Coarse subalgebra $\mathcal{B}_N$ | `t2_InnerAlg`, `t2_innerAlg_top/bot/compl/inter/union` | Ties `{4k, 4k+1, 4k+2}` together; leaves gap element `4k+3` free |
| Separating sets | `t2_S1`, `t2_S2`, `t2_Fext`, `t2_Sinner`, `t2_S1_not_innerAlg`, `t2_S2_not_innerAlg`, `t2_Fext_not_innerAlg`, `t2_Sinner_in_innerAlg`, `t2_Sinner_disjoint_Fext` | `S_inner ∈ ℬ_N` is disjoint from `F_ext ∉ ℬ_N` |
| Trace collapse | `t2_W`, `t2_U1`, `t2_U2`, `t2_U1_ne_U2`, `t2_U2_ne_U1`, `t2_trace_collapse`, `t2_Sinner_not_in_filters` | `U_1 ≠ U_2` both extend `F_ext`, omit `S_inner`, and collapse to `W` on `ℬ_N` |
| Inner club & gap geometry | `t2_Unbounded`, `t2_Sinner_unbounded`, `t2_InnerClub`, `t2_innerClub_hits_Sinner` | Inner clubs meet both `S_inner` and `F_ext` unboundedly even though `S_inner ∩ F_ext = ∅` |
| Explosion contrast | `t2_full_alg_collapse_contra`, `t2_gen125_roleB_master_synthesis` | Shows why `U_1 = U_2` fails unless `S_1 ∈ ℬ_N` |

---

## 4. Verification Contract

- Checked with `lean -DwarningAsError=true`, `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` (`bad=0`), and `leanchecker`.
- Temporary `_audit_gen125.lean` and `Gen125RoleBCores.olean` deleted after verification.
