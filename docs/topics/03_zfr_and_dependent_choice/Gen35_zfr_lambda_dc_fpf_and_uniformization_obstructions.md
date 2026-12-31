# Wave 37 Gen-35 (Track 1 / `LW-113`): `TBL-5A` Tail Closure & `ZFR + λ-DC` Fixed-Point-Free / Ultrapower Uniformization Obstructions

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen35Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. Closing the `global_chain_enum_collapse_and_case_R.md` §6 Tail (`TBL-5A`)

- **`TBL-5A` Synchronization Kill (`tbl5a_sync_kill`, §6):**
  Disjointness $P_\Phi \cap \operatorname{Fix}(e') = \emptyset$ inside any proper filter $U$ closed under binary intersections forbids $P_\Phi \in U$ and $\operatorname{Fix}(e') \in U$ simultaneously, killing $e'(U) = U$.

## 2. `ZFR + λ-DC` Fixed-Point-Free (`FPF`) & Ultrapower Uniformization Obstructions (`Chapter 3`)

1. **`V_{λ+1}`-Closure Łoś Constant Selector, `FPF` Atom Rigidity, & `D_kill` on $\operatorname{Col}(\lambda^+, V_{\lambda+1})$ (`vlambda1_closure_los_constant`, `fpf_atom_ketonen_wf_fix`, `dkill_col_lambda_plus_first_seq`, `zfr_lambda_dc_fpf_and_ultrapower_gap.md`):**
   Constant selector agreement $h(x) = a_0$ on $T \in U$ combines with $x \in B(h(x))$ on $S \in U$ to force $B(a_0) \in U$; Ketonen well-foundedness (`Acc`) on $j^{-1}(u) <_k u$ forces $j(u) = u$ on atoms; and $c^{H'}(0) = \kappa_0 = j(c^H(0))$ kills $j$-lifting over $\operatorname{Col}(\lambda^+, V_{\lambda+1})$.
2. **Universal Ordinal-Map Section Bound, Stabilization Divergence, $N_\omega(j)$ $W_\mu$ Completeness Kill, & $\mathsf{AC}_\lambda$ Non-WO of $\mu_{k_0}$ (`universal_ordinal_map_bound_kill`, `no_berkeley_stabilization_divergence_core`, `n_omega_w_mu_empty_inter`, `ac_lambda_muk0_min_crit_kill`, `zfr_lambda_dc_fpf_uniformization_obstructions.md`):**
   Any cofinal $g : \delta \to T$ induces a forbidden global section; $d(Z) = \emptyset$ forces $\sup_n f_j(\beta_n) = \omega$; factoring $\alpha \in \bigcap_{m>M_0} j_{m,\omega}(B_m)$ against $B_{r+1} \cap \operatorname{ran}(j_r) = \emptyset$ kills $\omega_1$-completeness of $W_\mu$ in $N_\omega(j)$; and pushing $u$ into $A_\omega$ with $\operatorname{crit}(\operatorname{push}(u)) = \operatorname{crit}(u) < \operatorname{crit}(t^*)$ refutes well-orderability of $\mu_{k_0}$ under $\mathsf{AC}_\lambda$.
