# Wave 37 Gen-40 (`LW-129`): `M₂` Regime I Least-Moved-Index Cofinality in `θ_{λ+2}`, `HOD` Potentialism, & Raw Mitchell Order Cores

**Module:** [`Wave37Gen40Cores.lean`](../../../lean/standalone_cores/Wave37Gen40Cores.lean) (Section 2, Theorems 9–16)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Mainline $M_2 = \mathcal{L}_3[i \upharpoonright V_{\lambda+4}]$ Breakthrough: Dissecting Regime I Door I-a vs. Door I-b

Building on `LW-126` (every proper prefix $W_{\upharpoonright\mu}$, $\mu < \theta_{\lambda+2}$, has a pure-`ZF` fixing lift in $\mathcal{F}_3(k_0)$), we isolate the exact constructive obstruction separating global stabilization on $W_{\upharpoonright\theta_{\lambda+2}}$ from cofinal non-rigidity:

1. **Cofinal Single-Lift Stabilization (`regime1_cofinal_single_lift_fixes_full_theta2_prefix`):** If any single lift $\ell^* \in \mathcal{F}_3(k_0)$ fixes cofinally many prefixes below $\theta_{\lambda+2}$, then $\ell^*$ fixes the entire $\theta_{\lambda+2}$-prefix $W_{\upharpoonright\theta_{\lambda+2}}$ pointwise in pure `ZF` (zero `AC`).
2. **Constructive Unique Least-Moved Index (`regime1_non_fixity_constructive_least_moved_index`):** Using pure `Nat` recursion and `Nat.decEq` (zero `by_cases`, zero `Classical`), every lift $\ell$ moving some $\mathrm{enumW}(\xi_0)$ ($\xi_0 < \theta_{\lambda+2}$) possesses a unique least moved index $\delta(\ell) \le \xi_0 < \theta_{\lambda+2}$.
3. **Unconditional Cofinality of the Least-Moved-Index Spectrum & Pairwise Distinct Extraction (`regime1_least_moved_index_cofinal_in_theta2`, `regime1_strict_delta_chain_forces_pairwise_distinct_lifts`):** If no lift in $\mathcal{F}_3(k_0)$ fixes all of $W_{\upharpoonright\theta_{\lambda+2}}$, then $\{\delta(\ell) : \ell \in \mathcal{F}_3(k_0)\}$ is unconditionally cofinal in $\theta_{\lambda+2}$ with zero `AC`, and any chain with strictly increasing $\delta$-indices consists of pairwise extensionally distinct fiber embeddings in $\mathcal{F}_3(k_0)$.

## 2. Chapter 7 Audit: `HOD` Potentialism & Blurry-`OD` Mitchell Order

We audited [`hod_potentialism_and_canonical_inner_models.md`](hod_potentialism_and_canonical_inner_models.md) and [`mitchell_order_and_blurry_od_inner_models.md`](mitchell_order_and_blurry_od_inner_models.md) in full, formalizing `hod_pot_rbc_kills_hod_hypothesis_partition`, `mitchell_raw_irreflexive_no_los` (pure-`ZF` $U \not\triangleleft U$ without Łoś or `AC`), `mitchell_extensionality_implies_ae_choice`, and `hod_pot_equal_successor_regular_in_V`.
