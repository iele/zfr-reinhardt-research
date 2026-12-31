# Wave 37 Gen-33 (Track 1 / `LW-107`): `FSR` Supremum `j`-Chains, Global Post-`M₂` `TR` Chains, & Logic Compactness Under `rBC(λ)` (`Chapter 6` Opening)

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen33Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. `FSR` Supremum `j`-Chain Analysis (`fsr_and_supremum_jchain_analysis.md`)

1. **Choice-Free Ketonen Simulation-Relation Soundness & Anti-Singleton $\bigcap F^{\mathrm{SR}+}(\theta) = \emptyset$ (`ketonen_sim_relation_sound`, Lem 1(2); `anti_singleton_fsr_plus_empty_inter`, Thm 1(2)(b)):**
   `Acc` induction verifies soundness $F(u, v) \implies \operatorname{rk}(u) \le \operatorname{rk}(v)$ of the choice-free simulation relation inside $(V_{\theta+5}, \in)$, while minimal-rank definability of any nonempty $I \subseteq U_B(\theta)$ contradicts Step-1 exclusion, forcing $\bigcap F^{\mathrm{SR}+}(\theta) = \emptyset$.
2. **`n_j`-Clock Shell Shift & Sub-$\kappa_m$ Cofinality Fixity (`nj_clock_shell_shift`, Thm 2(1)(a); `sub_kappa_cofinality_forces_fix`, Thm 2(1)(b)):**
   In pure `ZFR`, $W \in F_n \implies j^k(W) \in F_{n+k}$ for all $k < \omega$, and any cofinal witness $g : \mu \to \xi$ with $\mu < \operatorname{crit}(j)$ fixed by $j$ forces $j(\xi) = \xi$ ($S_{<\kappa_m}^{\Gamma'} \in W \implies j_m(W) = W$).

## 2. Global Post-`M₂` `TR` Chain Analysis (`global_post_M2_tr_chain_analysis.md`)

1. **Empty Global Measure Intersection $U_\infty(\theta) = \emptyset$ (`empty_global_measure_intersection`, Step 4(2)):**
   Because $U_\infty(\theta) \subseteq U_{F_\infty}(\theta)$ and Step 1 forbids any $U_e \in U_{F_\infty}(\theta)$ from attaining $F_\infty(\theta)$, $U_\infty(\theta) = \emptyset$.
2. **Global $\mathfrak{G}$-Unboundedness Below $M$ (`global_G_unbounded_below_M`, Step 5(2)):**
   The strict Step-2 jump $\neg(\Phi(\operatorname{jump}(B)) \le_{\mathfrak{G}} \Phi(B))$ rules out any single class $B^*$ dominating all $\Phi(A)$ modulo $\mathfrak{G}$.

## 3. Logic Compactness & Rank-Berkeley Cardinals (`logic_compactness_and_rank_berkeley.md`)

1. **Pure-`ZF` Repair of Osinski Rank-Type Preservation (`osinski_rank_type_preservation`, §1.2):**
   Antisymmetry turns the two Cantor-theorem bounds ($\eta \le \zeta \le \eta$ and $j(\lambda) \le \lambda \le j(\lambda)$) into exact equalities $\eta = \zeta \land j(\lambda) = \lambda$ without Choice.
2. **Stone-Space $[\mu, \mu]$-Compactness Pullback (`stone_space_mu_mu_compact_pullback`, §3 Obs 2(2)):**
   Pulling back an ultrafilter $U^*$ on $j(\mathbb{B})$ via $W(a) := U^*(j(a))$ (with $j(\bot) = \bot$) preserves properness ($\neg W(\bot)$) and extends $\bigcup_{\beta < \mu} G_\beta$, proving Stone spaces are $[\mu, \mu]$-compact under `rBC(λ)`.
