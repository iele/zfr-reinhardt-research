# Wave 37 Gen-41 (`LW-131`): `β`-PCF Anti-Covering, Approachability / `SSR` / `FRP`, & Magidor–Radin–Laver Combinatorics Above `λ`

**Module:** [`Wave37Gen41Cores.lean`](../../../lean/standalone_cores/Wave37Gen41Cores.lean) (Section 1, Theorems 1–8)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Chapter 6 (`06_combinatorics_and_compactness/`) Audit — Round 2 (6 of 16 Notes Audited)

1. [`beta_pcf_and_anti_covering.md`](beta_pcf_and_anti_covering.md) (`CLEANLY DEAD`):
   - `beta_pcf_rk_equiv_fixed_point` (Thm A.1): pure-`ZF` decomposability rigidity forcing $j \upharpoonright \Delta(U) = \mathrm{id}$.
   - `beta_pcf_no_tcf_lambda0_core` (Thm B.2): pure-`ZF` refutation of $\operatorname{tcf}(\prod_{\alpha < \lambda_0} \mu_\alpha / J_{\mathrm{bd}})$ via $\kappa_\omega(j) = \lambda_0$ and $f^*(j(\kappa_k)) = \sup j[\mu_{\kappa_k}]$.
2. [`approachability_ssr_diamond_and_frp.md`](approachability_ssr_diamond_and_frp.md) (`CLEANLY DEAD`):
   - `cardinal_size_surjection_kill` (Lem 0.2): pure-`ZF` Cardinal-Size Surjection Lemma contradiction core.
   - `thin_stationary_not_club_delta` (Thm 1.3(1)): choice-free Devlin–Shelah weak-diamond kill $\neg\Phi_\delta(S)$ on thin stationary partitions.
   - `unif_approachability_normal_kill` (Thm 2.2(2)): pure-`ZF` refutation of $S_\omega^\delta \in I_{\mathrm{unif}}[\delta]$ on normal $\omega_1$-complete filters.
   - `ssr_singular_eta_nogo` (Thm 2.1(1)): simultaneous stationary reflection $\neg\mathsf{SSR}(\operatorname{cf}(\eta), \eta^+)$ barrier.
3. [`magidor_radin_laver_combinatorics_above_lambda.md`](magidor_radin_laver_combinatorics_above_lambda.md) (`CLEANLY DEAD`):
   - `add_gamma_zfr_non_lifting_kill` (Thm D2 Case 1): pure-`ZFR` non-lifting across $\operatorname{Add}(\gamma, 1)$ ($\gamma \ge \kappa_0$).
   - `single_valued_laver_forces_wo` (Thm D1(2)): any single-valued Laver function $f : \kappa \to V_\kappa$ induces a choice-free injection $V_\kappa \hookrightarrow \kappa$ ($\mathrm{WO}(V_\kappa)$), refuting single-valued Laver functions above $\lambda$.
