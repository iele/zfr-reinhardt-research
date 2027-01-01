# Gen-174 (`LW-530`, Stage 2 / Direction C): Pure-`ZF` Two-Target Extendible + `ListPassingIntI3` Refutation (`⊢ False`) via `TwoMaps.lean`'s `TwinSeries` Engine

- **Module**: [`lean/extendible_cliff/TwoTargetExtendibleListPassingCliff.lean`](../../../lean/extendible_cliff/TwoTargetExtendibleListPassingCliff.lean) (27th `extendible_cliff/` module; `-DwarningAsError=true`, `8/8` public theorems audited strictly within `[propext, Classical.choice, Quot.sound]`, full-DAG `leanchecker --fresh` PASS)
- **Companion Zero-Axiom Core**: `Wave64Gen174T1` in [`lean/standalone_cores/Wave64Gen174Cores.lean`](../../../lean/standalone_cores/Wave64Gen174Cores.lean) (184th standalone core; strictly `[]` axioms across `map₁` and `map₂`, `leanchecker` PASS)
- **Honest Global Status**: **NEW pure-`ZF` `⊢ False` theorem** porting `TwoMaps.lean`'s `TwinSeries` engine off `ProtoBerkeley` / arbitrary transitive sets $M$ directly onto rank-hierarchy embeddings (`TwoTargetExt` + `ListPassingIntI3 κ`); bare `Extendible(κ) + FirstOrderTR0(κ)` remains **open (`+0`)** via the finite-prefix vs. $\omega$-list gap calibrated in the 107th Audit (`LW-531`).

## 1. Main Verified First-Order `ZF` Theorems (`Bk.ModelsZFAxioms`)

1. **`TwoTargetExt` Twin-Series Construction (`ModelsZFAxioms.twoTargetExt_build_twinSeries`)**:
   Given one closed-rank embedding $d : V_{\theta_1} \prec V_{\theta_2}$ ($\mathrm{crit}(d) = \kappa$, $d(\kappa) = H_1$, $\kappa \in \theta_1$, $H_1 \in \theta_2$, needed because $\mathrm{KW}(\kappa,\kappa) \subseteq V_{\kappa+2} \setminus V_{\kappa+1}$) and a **1-extendible** witness $e : V_{\kappa+1} \prec V_{H_2+1}$ ($\mathrm{crit}(e) = \kappa$) with $H_1 \in H_2$, `TwoTargetExt.kRankBound` automatically gives $\mathrm{kRank}_{H_1}(\mathrm{KW}(H_1, H_1)) \subseteq H_2$ via `Thin.bound`, and constructs the exact ping-pong $\omega$-sequence $b_0 = H_1$, $b_{n+1} = \mathrm{kRank}_{H_1}(d(s_n)) \in H_2$, $s_n = \mathrm{trace}(e, \kappa, b_n) \in \mathrm{KW}(\kappa, \kappa)$.
2. **Pure-`ZF` Two-Target Refutation (`ModelsZFAxioms.no_twoTargetExt_listPassingIntI3_auto`, `⊢ False`)**:
   With **zero `AC`, zero `DC`, zero `UA`, zero `ProtoBerkeley`, and zero arbitrary transitive sets $M$**:
   $$\mathsf{ZF} \;\vdash\; \mathrm{TwoTargetExt}(\kappa, H_1, H_2, \theta_1, \theta_2, d, e) \;\land\; \mathrm{ListPassingIntI3}(\kappa) \;\longrightarrow\; \bot.$$
   *Proof mechanism*: Any non-trivial internal elementary embedding $t_0 : V_\kappa \prec_{\mathrm{int}} V_\kappa$ passing $s$ and moving the least ordinal $x_0 = \min X(\kappa, s) \in \kappa$ pushes via $e$ to $r := e(t_0) : V_{H_2} \prec V_{H_2}$ fixing every $b_n$ (hence $H_1$), hence fixing every $d(s_n)$ by `Ketonen.lean`'s `fixed_of_rank_eq`, hence fixing $d(s)$ and therefore fixing $d(x_0) = x_0$, contradicting $t_0(x_0) \ne x_0$.
3. **Unbounded 1-Extendible / `Extendible(κ)` Corollary (`ModelsZFAxioms.no_extendible_listPassingIntI3`, `⊢ False`)**:
   Combining one closed-rank $d : V_{\theta_1} \prec V_{\theta_2}$ with unbounded 1-extendible targets at $\kappa$ automatically refutes `ListPassingIntI3 κ` in pure `ZF`.
