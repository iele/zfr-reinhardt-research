# Wave 37 Gen-42 (`LW-134`): `P_κ(γ)` Clubs / `WRP` / `SRP`, Mutual Stationarity & Chang Transfer, and Silver `GCH` / Galvin–Hajnal Canonization

**Module:** [`Wave37Gen42Cores.lean`](../../../lean/standalone_cores/Wave37Gen42Cores.lean) (Section 1, Theorems 1–8)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Chapter 6 (`06_combinatorics_and_compactness/`) Convergence Audit — Round 3 (10 of 17 Notes Audited, Only 7 Left!)

1. [`p_kappa_gamma_clubs_wrp_and_srp.md`](p_kappa_gamma_clubs_wrp_and_srp.md) (`CLEANLY DEAD`):
   - `menas_rowbottom_part_kappa_gamma` (Thm 3.3(1)): pure-`ZF` Menas–Rowbottom $\mathrm{Part}(\mathcal{U}_k)$ pullback for $\prec_{\mathrm{ord}}$.
   - `wrp_menas_domain_reflection_core` (Thm 3.1(1)): pure-`ZF` downward Jech domain reflection.
2. [`mutual_stationarity_scales_and_chang_transfer.md`](mutual_stationarity_scales_and_chang_transfer.md) (`CLEANLY DEAD`):
   - `chang_normal_measure_transfer_core` (Thm 3.1): pure-`ZF` normal-measure Chang transfer $(\delta^+, \delta) \twoheadrightarrow (\mu^+, \mu)$.
   - `zfr_shifted_omega_product_no_scale` (Thm 2.1): pure-`ZFR` refutation of equivalence-class scales in $j$-shifted $\prod_n \rho_n / \mathrm{Fin}$.
   - `global_wcg_delta_kill` (Thm 2.3): pure-`ZF + rBC(λ₀)` global kill of $\mathsf{wCG}_\delta(S)$ on normal $\delta$-complete atoms.
3. [`silver_gch_galvin_hajnal_and_canonization.md`](silver_gch_galvin_hajnal_and_canonization.md) (`CLEANLY DEAD`):
   - `silver_tournament_in_degree_bound` (Thm 1.1(2)): pure-`ZF` tournament counting step in Choiceless Hartogs–Silver.
   - `infinite_sigma_anti_covering_wf` (Thm 2.1): pure-`ZF` well-foundedness of derived $U_\xi$ in infinite-$\sigma$ anti-covering.
   - `derived_measure_non_selective_diag` (Thm 3.2(1)): pure-`ZF` diagonalization killing selectivity on $\mu_j^{(\varepsilon)}$.
