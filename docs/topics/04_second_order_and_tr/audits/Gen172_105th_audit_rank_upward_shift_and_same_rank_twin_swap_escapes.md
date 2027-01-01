# 105th Structural Audit (`Gen-172`, `LW-525`): Why Bare `1-ext(κ) + TR(κ)` and `1-ext(κ) + I_3(κ) + FullKetonenUA(κ)` Survive Trace-Shift Forcing

- **Audit Core**: `Wave62Gen172T2` in [`lean/standalone_cores/Wave62Gen172Cores.lean`](../../../../lean/standalone_cores/Wave62Gen172Cores.lean) (`560` lines, 182nd standalone core; strictly `[]` axioms across `map₁` and `map₂`, `leanchecker` PASS)
- **Target Audited**: Does `oneExtendible_intI3_forces_trace_shift_and_twin_ultrafilter` (`LW-524`) unconditionally refute bare `1-ext(κ) + TR(κ)` or `1-ext(κ) + I_3(κ) + FullKetonenUA(κ)`?
- **Audit Verdict**: **NO (`+0` global open-axiom breakthroughs).** While `LW-524` eliminates **all** $\kappa$-definable traces in pure `ZF` (a strict generalization of `Gen-171`), two sharp, finite-countermodel-verified escape doors remain:

## 1. Exact Calibrated Escape Doors (Zero-Axiom Countermodels)

1. **Escape Door A — Upward Ketonen-Rank Shift Under `FullKetonenUA` (`full_ua_rank_upward_shift_escapes_trace_fixity`)**:
   Even if **every** Ketonen rank fiber on $\kappa$ has size $\le 1$ (`FullKetonenUA`), the pushed embedding $r_0 = p(t_0) : V_H \prec V_H$ fixing $\kappa$ need not fix the Ketonen rank $\alpha_p = \rho_\kappa(\mathrm{trace}(p, \kappa, \kappa))$ when $\alpha_p > \kappa$ is not $\kappa$-definable in $V_H$. Explicitly, `map₁` shifts $\mathrm{rank}(u_0) = 0 < 1 = \mathrm{rank}(r_0(u_0))$ strictly upward while fixing $\kappa$ and flipping $\mathrm{movedSet}$ from outside $u_0$ to inside $r_0(u_0)$.
2. **Escape Door B — Same-Rank Twin Swap Without `UA` (`non_ua_same_rank_twin_swap_escapes_trace_fixity`)**:
   Without `UA`, $r_0$ can fix **both** $\kappa$ and the Ketonen rank $\alpha_p$ while swapping two distinct twin ultrafilters $u_0 \ne u_1$ in the same Ketonen rank fiber $\mathcal{M}_{\alpha_p}(\kappa)$ (`map₂`), flipping $\mathrm{movedSet} \notin u_0$ to $\mathrm{movedSet} \in u_1$.
3. **Sharp Flip Ceiling (`abstract_trace_fixed_iff_fixSet_mem_pushed`, `rank_strict_shift_refutes_selfLiftFixed`)**:
   Calibrates the exact ceiling: trace fixity is constructively equivalent to $\mathrm{fixSet} \in r_0(u_0)$ and strictly incompatible with any upward Ketonen-rank shift.
