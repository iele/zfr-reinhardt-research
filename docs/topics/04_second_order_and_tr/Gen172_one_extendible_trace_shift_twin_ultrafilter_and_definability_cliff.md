# Gen-172 (`LW-524`): Unconditional Pure-`ZF` 1-Extendible Trace-Shift Twin Ultrafilter Theorem & $\kappa$-Definable Trace Refutation (`⊢ False`)

- **Module**: [`lean/extendible_cliff/OneExtendibleTraceShiftAndDefinabilityCliff.lean`](../../../lean/extendible_cliff/OneExtendibleTraceShiftAndDefinabilityCliff.lean) (`1,076` lines, 25th `extendible_cliff/` module; `-DwarningAsError=true`, `13/13` public theorems audited strictly within `[propext, Classical.choice, Quot.sound]`, full-DAG `leanchecker --fresh` PASS)
- **Companion Zero-Axiom Core**: `Wave62Gen172T1` in [`lean/standalone_cores/Wave62Gen172Cores.lean`](../../../lean/standalone_cores/Wave62Gen172Cores.lean) (`560` lines, 182nd standalone core; strictly `[]` axioms, `leanchecker` PASS)
- **Honest Global Status**: `+0` global open-axiom breakthroughs. Bare `ZF + 1-ext(κ) + TR(κ)` (and even `ZF + 1-ext(κ) + I_3(κ) + FullKetonenUA(κ)`) remains **open** (see the 105th Structural Audit `LW-525`).

## 1. Main Verified First-Order `ZF` Theorems (`Bk.ModelsZFAxioms`)

Completely eliminating the `trace(p, κ, κ) ∈ minKetonenFiber κ` assumption of `Gen-171` for all $\kappa$-definable traces, `OneExtendibleTraceShiftAndDefinabilityCliff.lean` proves in pure first-order `ZF` (zero `AC`, zero `DC`, zero `TR`, zero `UA`):

1. **Full Elementarity of `selfLiftFixed` (`ModelsZFAxioms.selfLiftFixed_elementary`)**:
   For any `ClosedRank κ` with $\omega$-regularity and any `eq : Elementary (vRank κ) q`, every $N$-th self-lift `selfLiftFixed κ q N` ($N \in \omega^V$) is a full `Elementary (vRank κ)` embedding.
2. **Exact Pure-`ZF` Pushed-Trace Fixity Equivalence (`ModelsZFAxioms.pushed_trace_fixed_iff_movedSet_not_mem`)**:
   For any 1-extendible witness $(\kappa, H, p)$ and any `Elementary (vRank κ) t` whose pushforward $r := p(t)$ fixes $\kappa$, letting $u := \mathrm{trace}(p, \kappa, \kappa)$,
   $$r(u) = u \;\Longleftrightarrow\; \mathrm{movedSet}(t, \kappa) \notin r(u) \;\Longleftrightarrow\; \kappa \setminus \mathrm{movedSet}(t, \kappa) \in r(u).$$
3. **Unconditional Pure-`ZF` Trace-Shift & Twin-Ultrafilter Forcing (`ModelsZFAxioms.oneExtendible_intI3_forces_trace_shift_and_twin_ultrafilter`)**:
   With **zero** `UA` and **zero** `minRankTrace` assumptions: given any 1-extendible witness $(\kappa, H, p)$ and any single non-trivial `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), compiling the self-lift pool $\mathcal{C}(\kappa) = \{ \mathrm{selfLiftFixed}(\kappa, q', N) : \mathrm{IsIntElem}(V_\kappa, q') \}$ into `UP IsVModel` (`UP.isSelfLiftPoolM`) and taking the least ordinal $x_0$ moved by a member of $\mathcal{C}(\kappa)$ avoiding $u = \mathrm{trace}(p, \kappa, \kappa)$ unconditionally yields $t_0$ (`Elementary (vRank κ) t₀`) with $r_0 := p(t_0)$ satisfying:
   - $r_0(\kappa) = \kappa$ ($\mathrm{movedSet}(t_0, \kappa) \notin \mathrm{trace}(p, \kappa, \kappa)$),
   - **$r_0(\mathrm{trace}(p, \kappa, \kappa)) \ne \mathrm{trace}(p, \kappa, \kappa)$** (producing a distinct, $(V_H, \in, \kappa)$-elementarily-equivalent twin countably complete ultrafilter on $\kappa$), and
   - **$\mathrm{movedSet}(t_0, \kappa) \in r_0(\mathrm{trace}(p, \kappa, \kappa))$**.
4. **Pure-`ZF` $\kappa$-Definable Trace Refutation (`ModelsZFAxioms.no_1extendible_intI3_with_elemFixed_trace`, `⊢ False`)**:
   If $\mathrm{trace}(p, \kappa, \kappa)$ is fixed by every `Elementary (vRank H) r` fixing $\kappa$ (in particular, if $\mathrm{trace}(p, \kappa, \kappa)$ is uniquely definable in $(V_H, \in, \kappa)$ by **any** first-order property—such as unique minimal-rank ultrafilter, unique normal measure, or unique ultrafilter of a $\kappa$-definable Ketonen rank), then `1-ext(κ) + (∃ non-trivial IsIntElem (vRank κ) q) ⊢ False`.
