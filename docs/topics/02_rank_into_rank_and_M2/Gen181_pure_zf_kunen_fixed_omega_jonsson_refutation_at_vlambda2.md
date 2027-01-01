# Gen-181 (`LW-551`, Track IX SEAL): Pure-`ZF` Kunen–Erdős–Hajnal `j`-Fixed $\omega$-Jónsson Refutation at $V_{\lambda+2} \prec V_{\lambda+2}$ (`⊢ False`)

- **Module**: [`lean/first_order_zf/ChoicelessPartitionAndKunenOmegaSequenceCliff.lean`](../../../lean/first_order_zf/ChoicelessPartitionAndKunenOmegaSequenceCliff.lean) (`712` lines, 23rd `first_order_zf/` module; `-DwarningAsError=true`, `10/10` public theorems strictly `[propext, Classical.choice, Quot.sound]`, full-DAG `leanchecker --fresh` PASS)
- **Main Verified Theorems (`Bk.ModelsZFAxioms`)**:
  - `range_j_cofinal_in_lam` & `pullback_omega_seq_in_range` (pure `desc`-based choiceless pullback of any $\omega$-sequence in $j''\lambda$, zero `AC`/`DC`).
  - `no_vlambda2_elem_fixing_hits_crit_on_range` (`⊢ False`): no $j$-fixed $f : {}^\omega\lambda \to \lambda$ in $V_{\lambda+2}$ can hit $\kappa$ on ${}^\omega(j''\lambda)$.
  - `no_vlambda2_elem_fixing_omega_jonsson` & `no_vlambda2_elem_with_param_free_omega_jonsson` (`⊢ False`): no $j$-fixed (or fixed-parameter definable) $\omega$-Jónsson function on $\lambda$ can exist in $V_{\lambda+2}$.
