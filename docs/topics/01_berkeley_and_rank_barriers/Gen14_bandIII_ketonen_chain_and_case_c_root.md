# Wave 37 Gen-14 (Re-Targeted Track 3 / `LW-52`): Unconditional Elimination of Band III Subcase (i) `d_1(\beta^*_{k_*}) = \beta^*_{k_*}` & Finite Preimage-Depth Reduction of Wall 1 Case (a) to Unique Case-(c) Root

## 1. Scope & Provenance
- **Target Theory:** Strictly plain first-order `ZF + rBC(λ_min)` (zero `AC`, zero `DC_\omega`, zero `SR`/`TR`/`ZFR`).
- **Lean 4 Verification:** All 8 algebraic cores (`kill_bandIII_subcase_i`, `bandIII_strict_ketonen_chain`, `bandIII_dstar1_strict_sep`, `bandIII_iter_rank_strict_sep`, `preimage_root_not_in_ran`, `preimage_root_gt_fixed`, `preimage_depth_shift`, `preimage_root_strict_chain`) verified with **strictly zero axioms** (`axioms = []`) in [`Wave37Gen14Cores.lean`](../../../lean/standalone_cores/Wave37Gen14Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` **PASS**).

## 2. Theorem G14-3A — Unconditional Elimination of Band III Subcase (i) via `LW-17` Lemma 0(c)(i)

In `LW-49`, the Ketonen ranks $\rho_{\Gamma^*_{1,0}}^{(K^*)}(W^*_{k_*, m}) = d_1^m(\beta^*_{k_*}) = (d_1^m(d^*))^{k_*}(\alpha^*_{1,0})$ were shown to satisfy $\beta^*_{k_*} > \alpha^*_{1,0} > \lambda_{\min}$ (killing Bands I, II, & $=\lambda_{\min}$), leaving a dichotomy between Subcase (i) $d_1(\beta^*_{k_*}) = \beta^*_{k_*}$ and Subcase (ii) $d_1(\beta^*_{k_*}) > \beta^*_{k_*}$. Subcase (i) is now **eliminated unconditionally**:

**Theorem G14-3A (`kill_bandIII_subcase_i`, `bandIII_strict_ketonen_chain`, `bandIII_dstar1_strict_sep`, `bandIII_iter_rank_strict_sep`, Plain `ZF + rBC(λ_min)`, 0 axioms).**
*Because $K^* < K_1$ and $d_1$ fixes both $K^*$ and $\Gamma^*_{1,0}$ (`LW-24`(2)(a)), $r := d_1 \upharpoonright V_{K^*} : V_{K^*} \prec V_{K^*}$ is fully elementary and fixes $\Gamma^*_{1,0}$, while $r(W^*_{k_*}) = d_1(W^*_{k_*}) = W^*_{k_*, 1} \neq W^*_{k_*}$ (`LW-46`). By `LW-17` Lemma 0(c)(i) (`No-Berkeley.md` Lem 3):*
1. $W^*_{k_*} \lhd_{\Gamma^*_{1,0}}^{(K^*)} d_1(W^*_{k_*})$ and $\beta^*_{k_*} < d_1(\beta^*_{k_*})$ **hold unconditionally** (Subcase (i) is impossible).
2. For all $m < \omega$, $W^*_{k_*, m} \lhd_{\Gamma^*_{1,0}}^{(K^*)} W^*_{k_*, m+1}$, and for all $m < n < \omega$:
   $$\lambda_{\min} < \alpha^*_{1,0} < \big(d^*_{(m)}\big)^{k_*}(\alpha^*_{1,0}) = d_1^m(\beta^*_{k_*}) < d_1^n(\beta^*_{k_*}) = \big(d^*_{(n)}\big)^{k_*}(\alpha^*_{1,0}) < \Theta(V_{\Gamma^*_{1,0}+3}) < K^*.$$

## 3. Theorem G14-3B — Finite Preimage-Depth Reduction of Wall 1 Case (a) to a Unique Case-(c) Root

**Theorem G14-3B (`preimage_root_not_in_ran`, `preimage_root_gt_fixed`, `preimage_depth_shift`, `preimage_root_strict_chain`, Plain `ZF + rBC(λ_min)`, 0 axioms).**
*In surviving Wall 1 ($\alpha_1^* > \Gamma_1$, where $d_1(\alpha_1^*) > \alpha_1^*$ and $d_1(\Gamma_1) = \Gamma_1$), let $S(\alpha_1^*) := \{\beta \in \mathrm{Ord} : \exists m < \omega,\, d_1^m(\beta) = \alpha_1^*\}$, and let $\alpha_{1,\mathrm{root}} := \min S(\alpha_1^*)$ with unique depth $n_0 < \omega$ such that $d_1^{n_0}(\alpha_{1,\mathrm{root}}) = \alpha_1^*$:*
1. $\alpha_{1,\mathrm{root}} \notin d_1[K_1]$ (`preimage_root_not_in_ran`) and $\Gamma_1 < \alpha_{1,\mathrm{root}} \le \alpha_1^* < \Theta(V_{\Gamma_1+3}) < K_1$ (`preimage_root_gt_fixed`).
2. For all $k < \omega$, $d_1^{n_0+k}(\alpha_{1,\mathrm{root}}) = d_1^k(\alpha_1^*)$ and $d_1^k(\alpha_{1,\mathrm{root}}) < d_1^{k+1}(\alpha_{1,\mathrm{root}})$.
3. **Elimination of Case (a) as an independent branch:** Case (a) ($\alpha_1^* \in d_1[K_1]$, $n_0 \ge 1$) is merely the $n_0$-th forward $d_1$-iterate of a unique **Case-(c) root** $\alpha_{1,\mathrm{root}} \in (\Gamma_1, \Theta(V_{\Gamma_1+3})) \setminus d_1[K_1]$ ($n_0 = 0$), collapsing all of Wall 1 onto the single Case-(c) non-range root problem.
