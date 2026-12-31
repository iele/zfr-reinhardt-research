# Wave 44 Gen-125 (`LW-385`, `v2.20.0-gen125`) — Direct-Limit Prikry-Tail Normal-Measure Kernel, Universal External Club-Trace Collapse & Gap-Trapped Internal `ω`-Limit Geometry

**Role**: C — Zero-Wrapper Constructive Kernel Verifier on Top-Ceiling B (`ZFR + λ-DC`)
**Kernel**: `lean/standalone_cores/Wave44Gen125Cores.lean` (`namespace Wave44Gen125`, zero imports, strictly `[]` axioms, zero toy wrappers)

## 1. Direct-Limit Prikry-Tail Equivalence (`t3_prikry_tail_of_W_delta`, `t3_prikry_tail_compl_of_not_W_delta`, `t3_prikry_tail_iff_W_delta`)

For any $X \in N_\delta$ represented at stage $\alpha_0 < \delta$ by stage projections $X_\eta$ satisfying:
1. Initial agreement below $\kappa(\eta+1)$: $\forall x < \kappa(\eta+1),\ X(x) \leftrightarrow X_{\eta+1}(x)$,
2. Successor internal embedding step: $X_{\eta+1} = j_\eta(X_\eta)$,
3. Elementarity of $i_{\eta,\delta}$: $j_\eta(X_\eta)(\kappa_\eta) \leftrightarrow j_\delta(X)(\delta)$,

with $\kappa_\eta < \kappa(\eta+1)$ for all $\eta < \delta$, chaining (3) $\to$ (2) $\to$ (1) constructively yields:
- **Positive branch**: $j_\delta(X)(\delta) \implies \forall \eta \in [\alpha_0, \delta),\ X(\kappa_\eta)$ (and hence $F_\kappa \setminus \alpha_0 \subseteq X$).
- **Negative branch**: $\neg j_\delta(X)(\delta) \implies \forall \eta \in [\alpha_0, \delta),\ \neg X(\kappa_\eta)$ (and hence $X \cap (F_\kappa \setminus \alpha_0) = \emptyset$).
- With complement closure of $N_\delta$ and $j_\delta(\delta \setminus X)(\delta) \leftrightarrow \neg j_\delta(X)(\delta)$, the negative branch is equivalent to $(\delta \setminus X) \in W_\delta$.

## 2. Universal External Club-Trace Collapse (`t3_universal_club_trace_collapse`, `t3_disjoint_measures_collapse_on_N_delta`)

Let $U$ be **any** proper, upward-closed external filter on $\delta$ in $V$ containing every tail $F_\kappa \setminus \alpha_0$ ($\alpha_0 < \delta$). With explicit decidability `dec_W : j_δ X δ ∨ ¬ j_δ X δ` (zero axioms `[]`):
- If $X \in W_\delta$, $U$ contains $F_\kappa \setminus \beta_0 \subseteq X$, so $U(X)$.
- If $U(X)$ and $\neg j_\delta(X)(\delta)$, then $U$ contains $F_\kappa \setminus \beta_0 \subseteq \delta \setminus X$, contradicting properness of $U$.

Hence **$U \cap N_\delta = W_\delta$**. For any two such filters $U_1, U_2$ concentrating on disjoint external sets $S_1 \cap S_2 = \emptyset$ ($U_1(S_1), U_2(S_2)$), they share the **exact same trace on $N_\delta$**, and consequently **neither $S_1$ nor $S_2$ belongs to $N_\delta$**.

## 3. Internal-Stationarity Non-Stationarity & Open-Gap $(\kappa_\beta, \kappa_{\beta+1})$ Trapping

- **`t3_internal_stationary_disjoint_from_C_kappa_tail`**: Any $S \in N_\delta$ with $\neg j_\delta(S)(\delta)$ (e.g., $(S_\mu^\delta)^{N_\delta}$ for $\mu < \delta$) misses a final tail of $C_\kappa$ and $F_\kappa$, so $\delta \setminus S$ belongs to every $F_\kappa$-tail-extending filter $U$ in $V$.
- **`t3_inner_club_omega_limit_trapped_in_gap`**: Any internal $\omega$-chain `seq : Nat → Ord` inside $C \cap (\kappa_\beta, \kappa_{\beta+1})$ with $\operatorname{cf}(\kappa_{\beta+1}) > \omega$ and $\omega$-closure of $C$ satisfies
  $$\kappa_\beta < \sup_n \operatorname{seq}(n) < \kappa_{\beta+1} \land C(\sup_n \operatorname{seq}(n)) \land \neg C_\kappa(\sup_n \operatorname{seq}(n)).$$
  Thus internal $\omega$-limits land strictly inside open critical gaps, explaining why internal stationarity of $(S_\omega^\delta)^{N_\delta}$ is compatible with $(S_\omega^\delta)^{N_\delta} \cap C_\kappa = \emptyset$.

## 4. Verification Summary

- Toolchain: Lean 4 `v4.36.0` (`-DwarningAsError=true`), `leanchecker`, and `MetaM` `Lean.collectAxioms` across `env.constants.map₁` & `map₂`.
- Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrappers.
