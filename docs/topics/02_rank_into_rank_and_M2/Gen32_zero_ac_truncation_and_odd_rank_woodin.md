# Wave 37 Gen-32 (Track 2 / `LW-105`): Pure-`ZF` Zero-`AC` Single-`R_*` Tail-Collapse Truncation Audit, Odd-Rank Woodin Structure, & Filter Self-Internality

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen32Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. Pure-`ZF` Zero-`AC` Rank-`0`-Merge Truncation $R_*^{\langle \xi \rangle} \in \mathrm{PWO}(V_{\lambda+2})$

Auditing whether a single PWO $R_* \in \mathrm{PWO}(V_{\lambda+2})$ of arbitrary order type $\beta_* < \theta_{\lambda+3}$ (including $\theta_{\lambda+2} \le \beta_* < \theta_{\lambda+3}$) can canonically generate all $R_\xi$ ($\xi < \beta_*$) without Choice:
1. **Zero-`AC` Canonical Generation of Exact Order Type $\xi$:**
   For every infinite ordinal $\xi < \beta_*$, merging $\{x \in V_{\lambda+2} : |x|_{R_*} \ge \xi\}$ into the $0$-th equivalence class $\{x \in V_{\lambda+2} : |x|_{R_*} = 0\}$ while keeping ranks $1 \le |x|_{R_*} < \xi$ unchanged defines $R_*^{\langle \xi \rangle} \in \mathrm{PWO}(V_{\lambda+2})$ on all of $V_{\lambda+2}$ with **exact order type $1 + (-1 + \xi) = \xi$** in pure `ZF` (zero `AC`, zero $B \in V_{\lambda+2}$).
2. **Top-Length Automatic Fixity vs. Proper-Truncation `iff` Circularity (`top_length_auto_in_range_and_fixed`, `truncation_in_range_iff_fixed`, `truncation_pullback_commutes`):**
   - **Top length $\beta_* = \operatorname{otp}(R_*)$:** Because $C_*^* \in \operatorname{dom}(h^+)$ satisfies $h^+(C_*^*) = k_0^+(R_*)$, $\ell(\operatorname{otp}(C_*^*)) = J'_{k_0}(\beta_*) = \beta_*$, which by `P2(1)` forces both $\operatorname{otp}(C_*^*) = \beta_*$ and $\ell(\beta_*) = \beta_*$ automatically.
   - **Proper truncations $\xi < \beta_*$:** Because $h^+$ acts on $V_{\lambda+3}$ rather than ordinals $\ge \lambda$, $h^+((C_*^*)^{\langle \xi_0 \rangle}) = (k_0^+(R_*))^{\langle j_{h, C_*^*}^{(2)}(\xi_0) \rangle}$, so $k_0^+(R_*^{\langle \xi \rangle}) \in \operatorname{ran}(h^+)$ holds **if and only if** $\xi \in \operatorname{ran}(\ell)$, which under `P2(1)` holds **if and only if** $\ell(\xi) = \xi$ already — isolating why an independent index domain $(G_S, B)$ (`LW-102`) is needed to pin proper truncations!

## 2. Pure-`ZF` Odd-Rank Woodin Structure & Minimal-Fiber Filter Internality

1. **Odd-Rank $L(V_{\lambda+3})$ Non-Properness, Period-2 Swap, & Suzuki Barrier (`odd_rank_L3_factorization_nonproper`, `odd_rank_od_lo_refuted_by_swap`, `odd_rank_suzuki_blocks_internal_j1`):**
   In `odd_rank_L_vlambda3_woodin_structure.md`, $j \upharpoonright \mathcal{L}_3$ is never proper ($j_1(\iota_{\kappa_0}) = \iota_{j(\kappa_0)} \neq \iota_{\kappa_0}$), a period-2 swap $S_0 \leftrightarrow S_1$ kills any $j_n$-fixed linear order on $V_{\lambda+2}$, and Suzuki's theorem blocks $j_1 \in \operatorname{Def}(\mathcal{L}_5; V)$.
2. **Filter Self-Internality Refutation & Mandatory Discontinuity (`filter_self_internality_refutation`, `diamond_rank_mandatory_discontinuity`):**
   In `vlambda3_minimal_fiber_and_filter_internality.md`, choosing a minimal-$\operatorname{crit}$ witness in $B_\omega$ refutes $\Phi \sqsubset \Phi$, and maximality of $\eta^*(s_0)$ forces $\eta^*(s_0) \notin \operatorname{ran}(k_0^\star)$.
