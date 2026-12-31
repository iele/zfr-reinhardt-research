# Wave 44 Gen-126 (`LW-388`, `v2.21.0-gen126`) — Direct-Limit Rank-Stabilization `ZFC` Oasis Transfer, Jónsson Range-Starvation & Cofinal `δ`-Ladder in `θ_δ = (δ^+)^{N_δ(j)}`

**Role**: C — Zero-Wrapper Constructive Kernel Verifier on Top-Ceiling B (`ZFR + λ-DC`)
**Kernel**: `lean/standalone_cores/Wave44Gen126Cores.lean` (`namespace Wave44Gen126`, zero imports, strictly `[]` axioms, zero toy wrappers)

## 1. Rank-Stabilization Transfer & Choice-Oasis Inheritance (`t3_rank_stabilizes_to_N_infty`, `t3_oasis_well_ordering_transfer`)

In the decreasing/directed tower $N_\alpha$, since $N_{\alpha+1} = N_\alpha$ and $\operatorname{crit}(i_{\alpha+1,\beta}) = \kappa_{\alpha+1}$ for $\beta \ge \alpha + 1$, every object $x$ of rank $\operatorname{rk}(x) < \kappa_{\alpha+1}$ satisfies
$$x \in N_\alpha \iff \forall \beta \ge \alpha,\ x \in N_\beta.$$
Consequently, at stage $\delta$, any internal well-ordering witness $W \in N_\infty$ of rank $< \kappa_{\delta+1}$ for a set $A \in N_\infty$ of rank $< \kappa_{\delta+1}$ automatically transfers back to $N_\delta$ (`t3_oasis_well_ordering_transfer`), covering $\mathcal{P}(\delta)^{N_\delta}$ and $\mathcal{P}(\mathcal{P}(\delta))^{N_\delta}$.

## 2. Jónsson Range-Starvation (`t3_jm_range_starved_of_unbounded_N_delta_subsets`)

By downward hereditary successor-gap escape applied to $J_{\mathrm{img}} := j_m[\delta]$ with regularity of $\delta$ (`Unbounded δ B → otp B = δ`), **no unbounded subset $B \subseteq j_m[\delta]$ belongs to $N_\delta$**:
$$[j_m[\delta]]^\delta \cap N_\delta(j) = \emptyset.$$
This completely starves any internal Erdős–Hajnal $\omega$-Jónsson map $f \in N_\delta$ on $\delta$ of an unbounded $N_\delta$-domain contained in $j_m[\delta]$.

## 3. Choice-Free Strictly Increasing Cofinal `δ`-Ladder in `θ_δ = (δ^+)^{N_δ(j)}`

Define $\gamma(\alpha) := \sup \{i_\alpha(\zeta) : \zeta < \theta(\alpha)\}$. From stagewise coherence $i_\alpha(\zeta) = i_{\alpha+1}(i_{\alpha,\alpha+1}(\zeta))$ and the local `ZFC`-oasis discontinuity $i_{\alpha,\alpha+1}(\zeta) \le \xi(\alpha) < \xi(\alpha) + 1 < \theta(\alpha+1)$:

1. **`t3_stage_sup_le_image_xi`**: $\gamma(\alpha) \le i_{\alpha+1}(\xi(\alpha))$.
2. **`t3_stage_sup_strict_step`**: Strict monotonicity of $i_{\alpha+1}$ yields
   $$\gamma(\alpha) \le i_{\alpha+1}(\xi(\alpha)) < i_{\alpha+1}(\xi(\alpha)+1) \le \gamma(\alpha+1), \qquad \gamma(\alpha) < \theta_\delta.$$
3. **`t3_stage_sup_monotone_and_cofinal`**: For $\alpha \le \beta < \delta$, $\gamma(\alpha) \le \gamma(\beta)$; and by direct-limit exhaustion, for every $w < \theta_\delta$ there exists $\alpha < \delta$ with $w = i_\alpha(\zeta) \le \gamma(\alpha) < \gamma(\alpha+1)$.

Thus $\langle \gamma(\alpha) : \alpha < \delta \rangle$ is a choice-free monotone, successor-strictly-increasing, cofinal $\delta$-ladder in $\theta_\delta = (\delta^+)^{N_\delta(j)}$.

## 4. Verification Summary

- Toolchain: Lean 4 `v4.36.0` (`-DwarningAsError=true`), `leanchecker`, and `MetaM` `Lean.collectAxioms` across `env.constants.map₁` & `map₂`.
- Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrappers.
