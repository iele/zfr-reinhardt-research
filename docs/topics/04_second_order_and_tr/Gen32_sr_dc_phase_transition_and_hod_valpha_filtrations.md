# Wave 37 Gen-32 (Track 1 / `LW-104`): Super-Reinhardt `DC` Phase Transition, Two-Embedding Tower Gap Nesting, & `HOD_{V_α}`/`SVC` Filtrations

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen32Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. Super-Reinhardt `DC` Phase Transition (`super_reinhardt_dc_phase_transition.md`)

1. **Anti-Commutation Lower-Fixes-Higher Kill (`anti_commutation_lower_fixes_higher_kill`, Thm 1.1(1)):**
   If $p = e(s)$ fixes the minimal critical point $c = \operatorname{min\_crit}(Z)$ ($p(c) = c$) while $p(c) = s(c) > c$, irreflexivity immediately refutes $j^+(k) = k$ whenever $\operatorname{crit}(j) < \operatorname{crit}(k)$.
2. **4-Line `D**`-Genericity Kill on `Col(λ₀, θ)` (`dstar_genericity_kill_col_lambda0`, Thm 2.2(3)):**
   From $j_0(\kappa_{n-1}) = \kappa_n$, $g'(\kappa_n) = \kappa_0$, and $g'(j_0(\kappa_{n-1})) = j_0(g(\kappa_{n-1}))$, we obtain $j_0(g(\kappa_{n-1})) = \kappa_0$, contradicting $\kappa_0 = \operatorname{crit}(j_0) \notin \operatorname{ran}(j_0)$.
3. **Pure-`ZF₂` Well-Foundedness of $\omega$-Generator `SR` Towers (`sr_applied_tower_wellfounded_core`, Thm 3.1(2)):**
   Zero-Choice `Acc` induction refutes any $\Phi(0, \alpha)$ whose witness pulls back to $\zeta < \alpha$ satisfying $\Phi(n+1, \zeta)$.

## 2. Two-Embedding Tower Gap Nesting (`two_embedding_tower_gap_nesting.md`)

1. **Bounded-Order-Type Rigidity `< crit(j)` (`bounded_otp_rigidity_lt_crit`, Thm 1(1)(a)):**
   Any $j$-fixed set of ordinals $R \subseteq \operatorname{Fix}(j)$ must have $\operatorname{otp}(R) < \operatorname{crit}(j)$: otherwise its strictly increasing enumeration $e$ satisfies $e(\kappa_0) < e(j(\kappa_0)) = j(e(\kappa_0)) = e(\kappa_0)$.
2. **Bi-Clock Orthogonality & Bilateral Gap-Lock Exclusion (`biclock_orthogonality_fixity`, Thm 2(1)(a); `bilateral_gap_lock_exclusion`, Thm 2(2)(a)(ii)):**
   Any injective $k_t$ commuting with $j_r$ preserves exact fixity ($j_r(k_t(W)) = k_t(W) \iff j_r(W) = W$); and a strictly monotone $k_1$ fixing $\gamma = j_0(\nu_0)$ while sending $\nu_t \mapsto \nu_{t+1}$ forbids $\gamma \in (\nu_t, \nu_{t+1})$.

## 3. `HOD_{V_α}` & `SVC` Filtrations (`hod_valpha_and_svc_filtrations.md`)

1. **Period-2 Ketonen Cycle Refutation (`period2_ketonen_cycle_wf_kill`, Thm 1.2):**
   Zero-`DC` `Acc` induction refutes mutual internality $\mu_0 \sqsubset \mu_m \sqsubset \mu_0$, pinning the odd cutoff $\beta(\varepsilon+1) = \varepsilon+2$.
2. **`SVC` Measurable-Successor Inaccessibility (`svc_measurable_successor_inacc_kill`, Thm 2.2(2)):**
   Combining $\delta < \aleph(\mathcal{P}(\gamma))^{M_\alpha}$ (from $\delta \hookrightarrow \mathcal{P}(\gamma)^{M_\alpha}$), $\aleph(\mathcal{P}(\gamma))^{M_\alpha} \le \aleph(\mathcal{P}(\gamma))^V$, and $\aleph(\mathcal{P}(\gamma))^V \le \delta$ (from $\delta$-completeness in $V$) yields an immediate order contradiction, proving $V$-measurable successors $> \theta_{\alpha+1}^{M_\alpha}$ are strongly inaccessible in $M_\alpha$.
