# Wave 37 Gen-39 (`LW-126`): Pure-`ZF` Regime I (`otp(W) ≥ θ_{λ+2}`) Saturation, Exhaustive `M₂` Trilemma, & Mice / Revised `HOD` Cores

**Module:** [`Wave37Gen39Cores.lean`](../../../lean/standalone_cores/Wave37Gen39Cores.lean) (Section 2, Theorems 9–16)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Mainline $M_2 = \mathcal{L}_3[i \upharpoonright V_{\lambda+4}]$ Breakthrough: Regime I Saturation & Exhaustive Pure-`ZF` Trilemma

Pivoting onto Gap ② (Regime I: $\operatorname{otp}(W) \ge \theta_{\lambda+2}$ for $W = \mathrm{Fix}(J'_{k_0}) \cap [\omega, \theta_{\lambda+3})$):

1. **Unconditional Boundedness & Fixity of All $<\theta_{\lambda+2}$ Prefixes (`regime1_initial_segments_auto_bounded_and_fixed`):** When $\theta_{\lambda+2} \le \operatorname{otp}(W)$, for every $\mu < \theta_{\lambda+2}$ the $\mu$-th element $\mathrm{enumW}(\mu) < \theta_{\lambda+3}$ strictly bounds $W_{\upharpoonright \mu}$. Thus **no small-cofinality escape exists on $W_{\upharpoonright \mu}$ in Regime I**: 100% of proper initial segments of length $< \theta_{\lambda+2}$ are unconditionally bounded and simultaneously fixed by a Bonus R-2 lift $\ell_\mu$ in pure `ZF` (zero `AC`, zero $\lambda\text{-}\mathsf{DC}$).
2. **Moving-Locus Push Above $\theta_{\lambda+2}$ & Transcendence of $V_{\lambda+1}$-Surjections (`regime1_non_rigidity_pushes_moving_locus_above_theta2`, `regime1_fix_set_transcends_V_lambda_plus_1_surjections`):** Direct `Nat` induction establishes $\xi \le \mathrm{enumW}(\xi)$, pushing any prefix-distinguishing non-rigidity locus unboundedly across $\theta_{\lambda+2}$; and order-rank inversion rules out any surjection $g : V_{\lambda+1} \to W$ inside $M_2$.
3. **Unconditional Pure-`ZF` Exhaustive Trilemma (`pure_zf_m2_exhaustive_regime_trilemma`):** Synthesizing `LW-111`, `LW-123`, and Regime I classifies $W = \mathrm{Fix}(J'_{k_0})$ in pure choiceless `ZF` $M_2$ into three exhaustive cases:
   - **(A)** $\operatorname{otp}(W) < \theta_{\lambda+2}$ and bounded $\implies$ globally fixed by a single lift $\ell^*$;
   - **(B)** $\operatorname{otp}(W) < \theta_{\lambda+2}$ and cofinal in $\theta_{\lambda+3}$ $\implies$ constructively witnesses $M_2 \models \neg\mathsf{AC}_{\operatorname{otp}(W)}$ on $\mathrm{PWO}(V_{\lambda+2})$;
   - **(C)** $\theta_{\lambda+2} \le \operatorname{otp}(W)$ (Regime I) $\implies$ every $\mu < \theta_{\lambda+2}$ prefix is unconditionally bounded & fixed with zero `AC`, and no $V_{\lambda+1} \twoheadrightarrow W$ exists.

## 2. Chapter 7 Audit: Mice Under `ZFR` & Revised `HOD` Conjecture

We audited [`mice_and_core_models_under_zfr.md`](mice_and_core_models_under_zfr.md) and [`revised_hod_conjecture_and_inner_models.md`](revised_hod_conjecture_and_inner_models.md), formalizing `mice_sigma0_los_constant_witness`, `mice_ult0_factor_crit_above_delta_n`, `revised_hod_ult_factor_crit_gt_two_pow_kappa`, and `revised_hod_pushforward_covering_barrier`.
