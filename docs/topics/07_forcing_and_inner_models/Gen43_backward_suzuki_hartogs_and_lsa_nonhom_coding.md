# Wave 37 Gen-43 (`LW-138`): Backward Collisions in `M₂` Against `T₄ = EvenUndefinable` & `T₁ = Hartogs(V_{λ+2})` & `AD⁺`/`LSA` / Taranovsky / Non-Homogeneous Coding Cores

**Module:** [`Wave37Gen43Cores.lean`](../../../lean/standalone_cores/Wave37Gen43Cores.lean) (Section 2, Theorems 9–16)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Backward Collision Tests Against Known Pure-`ZF` Theorems `T₄` & `T₁` in $M_2$

1. **Colliding `LW-114` Singleton Subfibers Against `T₄ = EvenUndefinable` (`backward_collision_even_undefinable_vs_singleton_fiber`):** If the $\Sigma_1^{V_{\lambda+3}}$ extendibility condition defining the singleton subfiber $\mathcal{F}_3^{(2)}(t_0) = \{k_0\}$ reflected to a $V_{\lambda+2}$-internal formula from a $k_0$-fixed parameter $p \in V_{\lambda+2}$ pinning $\operatorname{crit}(k_0)$, then $k_0(\operatorname{crit}(k_0)) = \operatorname{crit}(k_0)$ would trigger `False` in 4 lines—isolating $\Sigma_1^{V_{\lambda+3}} \not\to V_{\lambda+2}$ powerset-quantifier non-reflection as the exact 1-quantifier shield of $M_2$.
2. **Colliding $\mathcal{F}_3(k_0)$ Against `T₁ = Hartogs(V_{λ+2})` (`backward_collision_hartogs_v2_vs_F3_surjection`):** Any $V_{\lambda+2}$-coded collapse of $\mathcal{F}_3(k_0)$ onto $[0, \theta_{\lambda+3})$ collides directly with $\neg(V_{\lambda+2} \twoheadrightarrow \theta_{\lambda+3})$, confirming $\mathcal{F}_3(k_0) \subseteq \mathcal{P}(V_{\lambda+3})$ sits one powerset higher at $\Theta_3 \ge \theta_{\lambda+3}$.

## 2. Chapter 7 Convergence Audit (20 of 23 Original Notes Audited — Only 3 Left!)

We audited [`ad_plus_lsa_and_nairian_consistency_analysis.md`](ad_plus_lsa_and_nairian_consistency_analysis.md), [`determinacy_beyond_continuum_and_taranovsky.md`](determinacy_beyond_continuum_and_taranovsky.md), and [`non_homogeneous_coding_and_consistency_windows.md`](non_homogeneous_coding_and_consistency_windows.md), formalizing `ad_lsa_pwo_compression_strong_inacc`, `ad_lsa_svc_refutes_rbc_via_measurable_succ`, `det_beyond_X_collection_forces_Theta_regular`, `det_beyond_solovay_fix_j_notin_U`, `nonhom_selector_parity_no_embedding`, and `nonhom_ultrapower_recovers_E_kills_internal_V2`.
