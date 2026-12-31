# Wave 43 Gen-124 (`LW-382`, `v2.19.0-gen124`) — Hereditary Successor-Gap Ideal, Kunen Fixed-Point Club Exclusion & Two-Sided Bernstein Splitting

**Role**: C — Zero-Wrapper Constructive Kernel Verifier on Top-Ceiling B (`ZFR + λ-DC`)
**Milestone**: Historic 200th Lean 4 Module
**Kernel**: `lean/standalone_cores/Wave43Gen124Cores.lean` (`namespace Wave43Gen124`, zero imports, strictly `[]` axioms, zero toy wrappers)

## 1. Downward Hereditary Successor-Gap Escape (`t3_hereditary_successor_gap_escape`)

Let $\delta = (\lambda^+)^V$ and suppose $A \subseteq \delta$ satisfies the cofinal successor-gap bound
$$\forall \alpha_0 < \delta,\ \exists \beta \in [\alpha_0, \delta),\ \operatorname{otp}(A \cap \kappa_\beta) < \kappa_\beta.$$
For any $B \subseteq A$ with $\operatorname{otp}(B) = \delta$, if $B = i_{\alpha_0,\delta}(X_0)$ for some $X_0 \in N_{\alpha_0}$, then pulling back to a gap stage $\beta \ge \alpha_0$ yields $X_\beta \in N_\beta$ with $X_\beta = B \cap \kappa_\beta \subseteq A \cap \kappa_\beta$. By $\operatorname{otp}$-monotonicity,
$$\operatorname{otp}(X_\beta) \le \operatorname{otp}(A \cap \kappa_\beta) < \kappa_\beta.$$
Since $\operatorname{crit}(i_{\beta,\delta}) = \kappa_\beta$, elementarity gives $\delta = \operatorname{otp}(B) = i_{\beta,\delta}(\operatorname{otp}(X_\beta)) = \operatorname{otp}(X_\beta) < \kappa_\beta < \delta$, contradicting irreflexivity.

## 2. Constructive Interval Disjointness for $C_m$ (`t3_fix_club_interval_disjoint`, `t3_unbounded_sub_C_m_escapes_N_delta`)

For the Kunen fixed-point club $C_m := \{\theta < \delta : j_m(\theta) = \theta\}$, monotonicity of $j_m$ and the critical jump $\kappa(\eta+1) < j_m(\eta)$ constructively rule out every $\theta \in [\eta, \kappa(\eta+1))$:
$$\theta < \kappa(\eta+1) < j_m(\eta) \le j_m(\theta),$$
so $j_m(\theta) = \theta$ implies $\theta < \theta$. Using linearity (`le_or_lt η θ`), every element of $C_m \cap \kappa(\eta+1)$ satisfies $\theta < \eta$, giving
$$C_m \cap \kappa(\eta+1) \subseteq [0, \eta).$$
By `t3_fix_club_otp_lt_kappa`, $\operatorname{otp}(C_m \cap \kappa(\eta+1)) \le \eta < \eta + 1 < \kappa(\eta+1)$. Applying `t3_hereditary_successor_gap_escape` with regularity of $\delta$ (`Unbounded δ B → otp B = δ`) yields:

> **No unbounded subset $B \subseteq C_m$ in $V$ can belong to $N_\delta(j)$.**

## 3. $j_m$-Invariance of $W_\delta$ & Two-Sided Bernstein Splitting (`t3_W_delta_jm_invariant`, `t3_moved_half_unbounded`, `t3_omega_closed_jm_fixed_two_sided_split`)

- **$j_m$-Invariance**: Defining $W_\delta(X) :\iff X \in N_\delta \land \delta \in e_\delta^{(1)}(X)$, the identities $j_m(\delta) = \delta$ and $j_m(e_\delta^{(1)}) = e_\delta^{(1)}$ give $X \in W_\delta \iff j_m(X) \in W_\delta$ directly via `Iff.intro`.
- **Moved-Half Cofinality (Constructive)**: Without `Classical` or `by_cases`, for any $X \in N_\delta$ whose tail cuts $X \setminus \alpha_0$ remain unbounded in $N_\delta$, we cannot have $X \setminus \alpha_0 \subseteq C_m$ for any $\alpha_0 < \delta$; otherwise $X \setminus \alpha_0$ would contradict `t3_unbounded_sub_C_m_escapes_N_delta`.
- **Fixed-Half $\omega$-Club Generation & Bernstein Split**: For any unbounded, $j_m$-closed, $\omega$-sup-closed $X \in N_\delta$ with $X \subseteq \delta$, constructive `Nat`-iteration `t3_iter_jm j_m n x` stays inside $X$ (`t3_iter_jm_mem`) and its supremum above any $x \in X$ with $\alpha_0 < x$ yields a fixed point $\sup_n j_m^n(x) \in (X \cap C_m) \setminus (\alpha_0 + 1)$. With explicit ordinal-equality decidability `eq_dec : ∀ a b, a = b ∨ a ≠ b` (strictly `[]` axioms), relative-complement closure of $N_\delta$ rules out $X \setminus C_m \in N_\delta$ as well:
  1. $X \cap C_m$ is cofinal in $\delta$,
  2. $X \setminus C_m$ cannot be bounded below $\delta$,
  3. $X \cap C_m \notin N_\delta$,
  4. $X \setminus C_m \notin N_\delta$.

## 4. Verification Summary

- Toolchain: Lean 4 `v4.36.0` (`-DwarningAsError=true`), `leanchecker`, and `MetaM` `Lean.collectAxioms` across `env.constants.map₁` & `map₂`.
- Zero `import`, `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `sorry`, or banned `Nat.*` lemmas.
