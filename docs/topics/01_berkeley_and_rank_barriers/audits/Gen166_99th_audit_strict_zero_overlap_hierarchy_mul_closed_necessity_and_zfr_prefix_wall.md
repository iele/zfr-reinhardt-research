# Wave 56 Gen-166 (`LW-507`, Role B — 99th Adversarial Structural Audit): Strict Separation `InfiniteOverlap ⊊ OrbitReturn ⊊ CoarseProximity`, `IsMulClosed` Necessity, & Quantifier-Reversal Survival Walls

## 1. Audit Summary (`Wave56Gen166T2`, `61/61` Declarations `collectAxioms = []`)

Verified axiom-free (`499` lines, `bad=0`, `leanchecker` PASS) in [`Wave56Gen166Cores.lean`](../../../../lean/standalone_cores/Wave56Gen166Cores.lean):

1. **Audit 99-A (Strict Downward Weakening Hierarchy):**
   - `orbit_return_strictly_weaker_than_infinite_overlap` & `unbounded_iterate_return_beats_every_bounded_iterate`: $q_1(x) = x + 1$ on $A_1 = \{k(k+1) : k \in \mathbb{N}\}$ has **empty 1-step overlap** ($q_1[A_1] \cap A_1 = \emptyset$) and defeats every bounded-iterate cap $N < \omega$, yet satisfies `OrbitReturn` at unbounded point-dependent iterates $n_y = 2(k+1) \to \infty$.
   - `coarse_proximity_zero_exact_orbit_hits`: $q_2(x) = 2x + 1$ on $A_2 = \{2k : k \in \mathbb{N}\}$ satisfies **$q_2^n[A_2] \cap A_2 = \emptyset$ for every $n \ge 1$** (zero exact orbit hits!), yet satisfies `CoarseProximity` for every $\Delta \ge 1$.
2. **Audit 99-B (Three Sharp Escape & Survival Walls):**
   - **Wall 99-B1 (`add_closed_without_mul_closed_collision` vs. `double_scale_lock_when_mul_closed_and_below`):** $q_{\mathrm{add}}(x) = 2x$ preserves addition (`IsAddClosed`) while moving $M_0 = 4 \mapsto 8$ and colliding $q_{\mathrm{add}}(M_0(\beta_k+1)) = 16 \in [M_0(\beta_m+1), M_0(\beta_m+1)+1]$ with $\beta_k = 1 < \beta_m = 3 < M_0$, proving `IsMulClosed` on the inner scale $M_0 > \beta_m$ is strictly indispensable.
   - **Wall 99-B2 (`post_q_error_bound_trivially_escapes`):** Reversing `∀ Δ, ∀ A, ∃ q` to `∀ A, ∃ q, ∃ Δ` collapses the constraint across every strictly increasing map (including `ZFC + I_3` and `ZFR`).
   - **Wall 99-B3 (`zfr_finite_prefix_fixing_survival`):** Reversing `∃ q, ∀ K < ω` to `∀ K < ω, ∃ q_K` holds via critical-point shifting above $\sup_{k < K} a_k$ (`ZFR ⊢ BCP_rank([Ord]^{<ω})`), setting the exact target for **Rung 2 (`Gen-167`, 100th Audit)**.
