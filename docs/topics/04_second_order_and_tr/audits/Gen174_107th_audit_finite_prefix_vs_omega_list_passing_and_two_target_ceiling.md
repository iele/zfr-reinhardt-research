# 107th Structural Audit (`Gen-174`, `LW-531`, Stage 2 / Direction C): Exact Gap Between `Extendible(κ) + ListPassingIntI3(κ) ⊢ False` and Open `Extendible(κ) + FirstOrderTR0(κ)`

- **Audit Core**: `Wave64Gen174T2` in [`lean/standalone_cores/Wave64Gen174Cores.lean`](../../../../lean/standalone_cores/Wave64Gen174Cores.lean) (184th standalone core; strictly `[]` axioms across `map₁` and `map₂`, `leanchecker` PASS)
- **Audit Verdict**: `TwoTargetExt + ListPassingIntI3(κ) ⊢ False` (`LW-530`) is a genuine, kernel-verified pure-`ZF` refutation strictly weaker than upstream `ProtoBerkeley` (no arbitrary transitive sets $M$, only internal embeddings on $V_\kappa$ plus two rank-hierarchy witnesses $d, e$). Bare `Extendible(κ) + FirstOrderTR0(κ)` remains **open (`+0`)** through exactly two calibrated structural gaps:

1. **Gap 1 — Finite-Prefix Passing vs. Simultaneous $\omega$-List Passing (`finite_prefix_passing_escapes_omega_list_contradiction`, `gap1Model`)**:
   In `gap1Model`, for every finite prefix $N \in \mathbb{N}$ of $s : \mathbb{N} \to U$, a non-trivial witness $t_N$ passes $s_0, \dots, s_{N-1}$, yet no single $t$ passes all $s_n$ simultaneously. This is the exact razor's edge separating single-parameter `FirstOrderTR0(κ)` from `ListPassingIntI3(κ)`.
2. **Gap 2 — Single-Target `1-ext(κ, H₁)` Ceiling Failure (`single_target_ceiling_blocks_twin_series`, `gap2Model`)**:
   Without a second target $H_2 > \mathrm{kRank}(H_1)$, the `TwinSeries` step $b_{n+1} = \mathrm{kRank}_{H_1}(d(s_n))$ escapes $H_1$ and cannot close.
3. **Exact Threshold Verification (`two_target_and_omega_pass_forces_false`)**:
   Combining `TwoTargetCeiling` and `OmegaListPass` constructively forces `False`.
