# Wave 37 Gen-29 (Track 1 / `LW-95`): Goldberg's `N_\nu \models \mathsf{NBG} + \mathsf{TR} + \mathsf{KWP}_1^* + \mathsf{KWP}_2`, `NBG + TR` Global Refutations, Weak-Choice Spectrum Above `\lambda`, & `SVC` No-Capture

## 1. Powerset-Surjection Interleaving & `NBG + TR` Global Refutations

Auditing [`goldberg_Nnu_and_powerset_surjections.md`](goldberg_Nnu_and_powerset_surjections.md) and [`weak_choice_spectrum_above_lambda.md`](weak_choice_spectrum_above_lambda.md):

1. **Zero-Choice Dualization `KWP^*_\alpha \implies KWP_{\alpha+1}` (`kwp_star_implies_kwp_succ`):**
   Every surjection $\pi : \mathcal{P}^\alpha(\gamma) \twoheadrightarrow X$ dualizes via $x \mapsto \pi^{-1}(\{x\})$ to an injection $X \hookrightarrow \mathcal{P}^{\alpha+1}(\gamma)$ with zero Choice. Because Goldberg's model $N_\nu$ satisfies $\mathsf{NBG} + \mathsf{TR} + \mathsf{KWP}_1^*$, all $\mathsf{KWP}_\alpha$ and $\mathsf{KWP}_\alpha^*$ for $\alpha \ge 2$ hold there, isolating the quotient-embedding barrier $\mathcal{P}(\gamma)/E \hookrightarrow \mathcal{P}(\delta)$ as the exact open gap between $\mathsf{KWP}_1^*$ and $\mathsf{KWP}_1$.
2. **`NBG + TR` Global Class-Choice Refutations (`nbg_tr_refutes_global_ac2`, `nbg_tr_refutes_finite_orbit_lo`, `nbg_tr_finite_cycle_kill`, `nbg_tr_refutes_global_ladder`):**
   Machine-checks `NBG + TR` refutations of global $\mathsf{AC}_2$, finite-orbit linear orderings (`MC_{fin}(LO)`), and global class ladder systems.

## 2. Weak-Choice Failures Above `\lambda` & `SVC` No-Capture (`svc_and_omega_jonsson_dichotomy.md`)

- **Simultaneous `¬PP ∧ ¬DCB ∧ ¬WPP`, Tarski Square Failure, & `¬MC_{<\operatorname{cf}(\eta)}^{\eta^+}` (`pp_dcb_wpp_simultaneous_kill`, `tarski_square_fails_on_hybrid`, `mc_lt_cf_eta_kill_core`):**
  At $B = \mathcal{P}(\eta)$ and $A = B \oplus \delta$ ($\delta = \eta^+$ measurable or $\theta_{\varepsilon+2}$), $B \hookrightarrow A$, $A \not\hookrightarrow B$, $B \oplus B \twoheadrightarrow A$, and $|A \times A| \neq |A|$ fail simultaneously, while `ZF + rBC(λ)` refutes $\mathsf{MC}_{<\operatorname{cf}(\eta)}^{\eta^+}$.
- **`SVC` No-Capture (`svc_no_capture_reduction_core`):**
  Verifies the retraction-to-surjection reduction showing no fixed set $S$ can cover $\mathcal{P}(\delta) \le^* \theta \times S$ across all $\delta$ under `ZF + rBC(λ)`, ruling out `SVC` in every $\mathcal{P}(\mathrm{Ord})$-correct inner model.

## 3. Lean 4 Kernel Verification

All 9 main theorems in `Wave37Gen29.Track1` ([`Wave37Gen29Cores.lean`](../../../lean/standalone_cores/Wave37Gen29Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
