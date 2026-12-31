# Wave 37 Gen-42 (`LW-136`): Exact `ZF + rBC(λ_min)` Critical-Point Gap Survival Threshold on `(q_{d₁}, W⃗)` & Choiceless AEC / Higher Borel Turbulence Cores

**Module:** [`Wave37Gen42Cores.lean`](../../../lean/standalone_cores/Wave37Gen42Cores.lean) (Section 3, Theorems 17–24)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Mainline `ZF + rBC(λ_min)` Escape-vs.-Collapse Diagnosis on `(q_{d₁}, W⃗)`

Building on `LW-130` and `LW-133`, we prove the exact theorems explaining *how* `rBC(λ_min)` survives feeding $(q_{d_1}, \vec{W}) \in V_{\lambda_{\min}}$ back into the Berkeley witness property, and *what exact gap-closing hypothesis* would collapse `ZF + rBC(λ_min)` to `False`:

1. **Above-$e_1(K_0)$ Escape (`rbc_high_crit_above_e1K0_fixes_entire_stream`):** Because $\operatorname{rank}(W_m) < e_1(K_0) < \lambda_{\min}$ for every $m < \omega$ (`LW-130`), any `rBC(λ_min)` witness embedding $h$ with $\operatorname{crit}(h) \ge e_1(K_0)$ automatically fixes $\vec{W}$ coordinatewise.
2. **Inter-Rung Critical-Point Exclusion Below $\lambda(q_{d_1})$ (`stream_fixer_forbids_crit_on_tau_orbit`, `fixed_q_forbids_crit_on_entire_q_ladder`):** Whenever $h$ fixes $(q_{d_1}, \vec{W})$, $h$ fixes every $\tau(W_m)$ and every critical-ladder rung $\kappa_m(q_{d_1})$—forcing $\operatorname{crit}(h)$ strictly into the open inter-rung gaps $(\kappa_m(q_{d_1}), \kappa_{m+1}(q_{d_1})) \setminus \{\tau(W_k)\}$ (or above $\lambda(q_{d_1})$).
3. **Exact Pure-`ZF` Collapse Threshold (`no_crit_gap_above_alpha_kills_rbc`):** `ZF + rBC(λ_min)` is inconsistent **if and only if** some single parameter $P \in V_{\lambda_{\min}}$ definably pins an entire tail $(\alpha, \lambda_{\min})$ ($\mathrm{Fix}_{\mathrm{Ord}}(\mathrm{Stab}(P)) \supseteq (\alpha, \lambda_{\min})$), leaving zero inter-rung critical-point gap above $\alpha$.

## 2. Chapter 8 Convergence Audit (14 of 16 Original Notes Audited — Only 2 Notes Left!)

We audited [`choiceless_aecs_and_hanf_numbers.md`](choiceless_aecs_and_hanf_numbers.md) and [`higher_borel_equivalence_relations_and_turbulence.md`](higher_borel_equivalence_relations_and_turbulence.md) in full, formalizing `c3_bound_reflects_hanf_rank_core`, `boney_tameness_pullback_core`, `j_fixed_ebd_non_smooth_core`, and `eq_j_inflationary_aperiodicity_core`. Only **2 untouched notes** remain in Chapter 8!
