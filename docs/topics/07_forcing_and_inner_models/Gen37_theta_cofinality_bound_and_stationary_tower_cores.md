# Wave 37 Gen-37 (Track 2 / `LW-120` Milestone): Pure-`ZF` `Θ(X)` Cofinality Bound Closing the Gen-33 Unbounded-Slice Gap & Canonical-Model / Stationary-Tower Cores

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen37Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS; **120th Live Structural Weapon `LW-120`**).

## 1. Closing the Gen-33 Unbounded-Slice Gap: `AC_γ + (γ × X ↪ X) ⇒ cf(Θ(X)) > γ`

Resolving the Gen-33 open question on whether unbounded slices $S \subseteq \theta_{\lambda+3}$ of size $\le \lambda$ can exist:
1. **General Pure-`ZF` Cofinality Bound & `M₂ + λ-DC` Corollary (`ac_gamma_forces_cf_theta_gt_gamma`, `lambda_dc_forces_all_three_thetas_gt_lambda`, `unbounded_lambda_slice_impossible_under_lambda_dc`):**
   Whenever $\gamma \times X \hookrightarrow X$ via flat pairing and $\mathsf{AC}_\gamma$ holds, no sequence $\langle \alpha_\xi < \Theta(X) : \xi < \gamma \rangle$ can be cofinal in $\Theta(X)$: otherwise $\mathsf{AC}_\gamma$ selects surjections $\langle g_\xi : X \twoheadrightarrow \alpha_\xi \mid \xi < \gamma \rangle$ gluing into a single surjection $X \twoheadrightarrow \Theta(X)$, contradiction. Under `M₂ + λ-DC` ($\implies \mathsf{AC}_\lambda$), applying this to $X \in \{V_{\lambda+1}, V_{\lambda+2}, V_{\lambda+3}\}$ proves
   $$\operatorname{cf}^{M_2}(\theta_{\lambda+2}) > \lambda, \qquad \operatorname{cf}^{M_2}(\theta_{\lambda+3}) > \lambda, \qquad \operatorname{cf}^{M_2}(\Theta_3) > \lambda,$$
   forcing **every** slice $S \subseteq \operatorname{Fix}(J'_{k_0}) \cap \theta_{\lambda+3}$ of size $|S| \le \lambda$ to be **automatically bounded** below $\theta_{\lambda+3}$ (removing any boundedness hypothesis from `LW-99` / `LW-108` under `λ-DC`).
2. **Pure-`ZF` Finite-Choice Sharpness (`pure_zf_finite_choice`):**
   Structural induction on $n < \omega$ proves $\mathsf{AC}_n$ in pure `ZF` (forcing $\operatorname{cf}^{M_2}(\Theta(X)) \ge \omega$ unconditionally), whereas $\gamma = \omega$ without $\mathsf{AC}_\omega$ remains consistent in choiceless symmetric/inner models, confirming the $\mathsf{AC}_\gamma$ hypothesis is exact.

## 2. Canonical-Model Tower Sealing & Stationary-Tower Cores (`Chapter 7`)

1. **Club Non-Ultrafilterhood, Uniform `HOD` Surjection, & Tail-Constancy Uniqueness (`canonical_model_club_not_ultra`, `canonical_model_hod_surjection_core`, `canonical_model_singular_collapse_uniqueness`, `canonical_model_and_tower_sealing.md`):**
   Two disjoint stationary subsets $S_0, S_1$ refute ultrafilterhood of the club filter; $F_\beta(\langle x, y \rangle) = f_x(y)$ surjects onto $\beta$ with zero Choice; and directedness makes tail-constancy values unique.
2. **Stationary-Tower Prop A1 Symmetry Kill (`stationary_tower_propA1_symmetry_kill`, `stationary_tower_and_canonical_model_N.md`):**
   Pointwise fixity on $\tau \cap A$ immediately refutes any transposition $\pi(a_\alpha) = a_\beta \neq a_\alpha$ with $a_\alpha \in \tau \cap A$.
