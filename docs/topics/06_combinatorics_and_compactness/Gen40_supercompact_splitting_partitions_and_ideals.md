# Wave 37 Gen-40 (`LW-128`): Supercompactness Splitting, Infinitary Partition Relations, & Saturated / Precipitous Ideals Above `λ`

**Module:** [`Wave37Gen40Cores.lean`](../../../lean/standalone_cores/Wave37Gen40Cores.lean) (Section 1, Theorems 1–8)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Launching the Chapter 6 (`06_combinatorics_and_compactness/`) Audit Campaign

Having completed 100% of Chapters 1, 2, 3, 4, and 5, this note audits and formalizes three foundational Chapter 6 notes above $\lambda$:

1. [`strong_and_supercompactness_splitting_above_lambda.md`](strong_and_supercompactness_splitting_above_lambda.md) (`CLEANLY DEAD` as pure-`ZF` refutation):
   - `sc_fe_ord_min_ne_crit` (Thm 1.2(2)): any parameter-free definable $j$-fixed ordinal $\tau_0 = j(\tau_0)$ satisfies $\tau_0 \neq \kappa_0$.
   - `f_pi_cube_principality_kill` (Thm 1.3(1)): pure-`ZF` $\mathcal{F}_\pi$ cube-principality kill (no FIP filter extending all co-singletons contains $\{x^*\}$).
   - `wo_set_fine_filter_empty_inter` (Thm 1.3(3)): universal $\mathsf{SC}_{\mathcal{P}_\mu}^{\mathrm{wo\text{-}set}}(\mu, \omega_1)$ kill via cofinal empty intersection.
   - `sc_emb_covering_injects_powerset` (Thm 2.1(1)): zero-`DC` $\mathsf{SC}_{\mathrm{emb}}(\mu, \omega_1)$ covering-to-powerset extensional injection.
   - `sc_pmu_fine_ultrafilter_linear_order` (Thm 2.1(2)): fine-ultrafilter linear order irreflexivity and totality on separated subsets of $\lambda$.
2. [`infinitary_partition_relations_above_lambda.md`](infinitary_partition_relations_above_lambda.md) (`CLEANLY DEAD`):
   - `i_m_zero_not_omega1_complete` (Thm A(1)): non-$\omega_1$-completeness of $F^m_0(\kappa)$ ($m \ge 2$).
   - `c_omega_atom_no_clash_with_atomless` (Thm B): reconciliation of $C_\omega(\kappa)$ atomicity with atomlessness of $F^2_0(\kappa)$.
3. [`saturated_ideals_and_precipitous_filters.md`](saturated_ideals_and_precipitous_filters.md) (`CLEANLY DEAD` — finite SAT artifacts vs. genuine conditional pure-`ZF` obstructions):
   - `monotone_covering_anti_covering_kill` (§3.4b, 3.5b, 3.6): directed monotone covering union bound and co-small concentrating-map exclusion.
