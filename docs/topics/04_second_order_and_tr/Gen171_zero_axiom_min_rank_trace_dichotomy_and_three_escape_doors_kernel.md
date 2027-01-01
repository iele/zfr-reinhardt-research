# Gen-171 (`LW-523`): Zero-Axiom (`[]`) Minimal-Rank Trace Dichotomy, Least-Crit Stretch, and Three-Escape-Door Synthesis Kernel

- **Module**: `Wave61Gen171T3` in [`lean/standalone_cores/Wave61Gen171Cores.lean`](../../../lean/standalone_cores/Wave61Gen171Cores.lean) (`841` lines, 181st standalone core; `157/157` declarations strictly `[]`, `47/47` theorems strictly `[]`, `leanchecker` PASS)
- **Scope**: Completely constructive, `propext`-free, `funext`-free, `Classical.choice`-free algebraic kernel packaging both the positive cliffs (`LW-521`) and the three finite escape countermodels (`LW-522`) into a single verified master theorem (`t3_lw523_gen171_master_synthesis_kernel`).

## 1. Key Zero-Axiom Theorems Verified in `Wave61Gen171T3`

1. **Abstract Least-Crit Stretch (`t3_least_crit_must_stretch_top`)**:
   In any well-ordered ambient structure with an automorphic pushforward preserving the internal-embedding pool, fixing the top parameter $\kappa$ forces the least movable critical point $c_{\min}$ to be fixed; contrapositively, every witness moving $c_{\min}$ stretches $\kappa$.
2. **Abstract Minimal-Rank Trace Avoidance Refutation (`t3_min_rank_trace_refutes_ideal_witness`)**:
   Whenever the trace $u_{\mathrm{tr}}$ belongs to the minimal-rank fiber $\mathcal{M}_0$, any non-trivial witness whose moved set lies in the canonical ideal $\mathcal{I}_{\mathrm{can}} = \bigcap_{u \in \mathcal{M}_0} (\mathcal{P} \setminus u)$ yields a direct constructive contradiction (`False`).
3. **Singleton-Fiber Dichotomy Collapse (`t3_singleton_fiber_forces_ideal_or_false`)**:
   Under $|\mathcal{M}_0| = 1$, the corona $\mathcal{C} = \emptyset$, so every subset is either in $\mathcal{F}_{\mathrm{can}}$ or in $\mathcal{I}_{\mathrm{can}}$; combining with any non-ideal family of witnesses immediately refutes `SingletonMinFiber` (`False`).
4. **Master Synthesis Kernel (`t3_lw523_gen171_master_synthesis_kernel`)**:
   Conjoins the positive minimal-rank cliff, the unconditional least-crit stretch, and all three finite escape-door witnesses (Ketonen rank gap, corona split, and higher critical point) in a single `[]`-axiom theorem.
