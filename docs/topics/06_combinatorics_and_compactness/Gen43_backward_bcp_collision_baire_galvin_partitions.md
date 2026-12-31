# Wave 37 Gen-43 (`LW-137`): Backward Collision Against `T₃ = ¬BCP_rank([Ord]^ω)` & Baire Category / Galvin Set Mappings / Higher Partitions

**Module:** [`Wave37Gen43Cores.lean`](../../../lean/standalone_cores/Wave37Gen43Cores.lean) (Section 1, Theorems 1–8)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Backward Collision Test Against Known Pure-`ZF` Theorem `T₃ = ¬BCP_rank([Ord]^ω)`

1. **Exact Bridge Contradiction (`backward_collision_finite_to_omega_bcp_bridge_kills_zfr`):** Pairing `ZFR ⊢ BCP_rank([Ord]^{<ω})` with our machine-checked pure-`ZF` theorem `T₃ : ¬BCP_rank([Ord]^ω)` immediately triggers `False` under any uniformization/amalgamation bridge lifting level-wise finite-prefix witnesses to a single countable-sequence witness.
2. **Dead-End Tree Shield Protecting `ZFR + λ-DC` (`backward_collision_lambda_dc_stops_at_cf_omega_tree_pruning`):** Constructs an explicit zero-axiom dead-end tree on `Nat × Nat` where every finite level $n$ is non-empty (`(n, n) ∈ T_n`) yet zero infinite branches exist—demonstrating why level-wise non-emptiness fails the `DC_ω` extension premise when dead-end leaves occur at every finite depth.

## 2. Chapter 6 Convergence Audit (13 of 17 Original Notes Audited — Only 4 Left!)

We audited [`baire_category_and_non_stationary_ideals.md`](baire_category_and_non_stationary_ideals.md), [`galvin_set_mappings_and_hypergraphs.md`](galvin_set_mappings_and_hypergraphs.md), and [`higher_partitions_and_small_sets.md`](higher_partitions_and_small_sets.md), formalizing `tryba_ek_fixed_point_continuity`, `no_kappa_kurepa_measurable_succ`, `galvin_club_diag_inter_inclusion`, `galvin_k_m_delta_free_collapse`, `partition_omega_two_implies_s_omega_atom`, and `j_delta_small_cover_kill`.
