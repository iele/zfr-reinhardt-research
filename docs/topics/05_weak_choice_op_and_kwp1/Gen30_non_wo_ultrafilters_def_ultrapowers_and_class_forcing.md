# Wave 37 Gen-30 (Track 1 / `LW-98`): Non-Well-Orderable Ultrafilters, `V_{λ+1}`–`V_{λ+2}` Definable Ultrapowers, & Class-Forcing `j`-Lift Kill

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen30Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS; completes **100% of Chapter 5**).

## 1. Pure-`ZF` Steel's Conjecture & Mutual Internality (`ultrafilters_on_non_well_orderable_sets.md`)

1. **Choiceless, Łoś-Free Steel's Conjecture Minimal-Element Kill (`steel_non_wo_min_element_kill`, Thm 1):**
   No sequence of countably complete ultrafilters $\langle U_n : n < \omega \rangle$ on arbitrary (possibly non-well-orderable) sets $X_n$ with $U_{n+1} \sqsubset U_n$ can share a common discontinuity point $\delta$: assuming $A_m$ carries a function $g_m : X_m \to \mathrm{Ord}$ stepping strictly down modulo the relational witness $Z_m(y)$, no pair $(m, y)$ with $y \in A_m$ can achieve the global minimum ordinal value $g_m(y)$. Zero Choice and zero Łoś's theorem are used.
2. **Mutual Internality Commutation (`internal_relation_swap_symmetry`, §2.4):**
   Whenever a normal measure $W$ on $\mu > \lambda$ concentrates on $\operatorname{Fix}(j) \cap \mu \in W$, any pair of predicates $P, Q$ satisfying $P(\alpha) \iff Q(j(\alpha))$ obeys $P \in W \iff Q \in W$, establishing quantifier commutation between $\mu_j$ (on $V_{\varepsilon+1}$) and $W$ (on $\mu$).

## 2. Exact `j^m(W) = W` Thresholds & `Ult_{Def}(V_{λ+2}, W)` (`ultrafilters_on_vlambda1_vlambda2_and_def_ultrapowers.md`)

1. **Cube Principality on $\mathcal{P}(\lambda)$ (`cube_principality_plambda`, Thm 1.1(1)):**
   Without Choice or `Classical.em`, any $\lambda^+$-complete ultrafilter $W$ on $\mathcal{P}(\lambda)$ concentrates on the single subset $x^* := \{\alpha < \lambda : \{x \subseteq \lambda : \alpha \in x\} \in W\}$ and is therefore principal.
2. **General `Fix(k_N)`-Descent Kill (`fix_kN_descent_kill`, Thm 1.2(ix)) & $k[\lambda] \notin k(\tau)$ Barrier (`k_lambda_not_in_range_at_below_crit`, Thm 1.3):**
   On any set $T$, a $k$-fixed ultrafilter $W$ cannot concentrate on a disjoint difference slice $D = (\operatorname{Fix}(k_{N_0}) \setminus \operatorname{Fix}(k_{N_0-1})) \cap T$ with $D \cap k(D) = \emptyset$. On $[V_{\lambda+1}]^{\le \lambda}$, $k(h(\alpha_0)) = k[\lambda]$ at $\alpha_0 < \kappa_0$ is blocked because $\kappa_0 \in k(\lambda) \setminus k[\lambda]$.
3. **No Finite $j$-Invariant $\operatorname{Ext}_{\kappa_0}(F)$ (`no_finite_ext_kappa0_periodic`, Prop 2.1(i)) & Rigid `Ult_{Def}` Rudin–Keisler Core (`ult_def_rk_equiv_core`, Thm 3.1(3)):**
   No non-principal $j$-invariant filter $F$ admits a finite nonempty $j$-invariant extension set $\operatorname{Ext}_{\kappa_0}(F)$ (since finite orbits force $j^{m+1}(W) = W$). Moreover, mutual pushforward maps $f : X \to Y$ and $g : Y \to X$ certify $W \equiv_{\mathrm{RK}} \mu_k$ on $\mathrm{Ult}_{\mathrm{Def}}(V_{\lambda+2}, W) \cong V_{\lambda+2}$.

## 3. Universal Class-Product `j`-Lift Kill (`class_forcing_and_km_class_dc_over_zfr_sr.md`)

- **Universal 5-Line Class-Product `j`-Lift Kill (`class_product_j_lift_kill`, Thm 2.2(3)):**
  Over any $j$-invariant unbounded class product $\mathbb{P}$, no elementary $j^+ : V[G] \prec V[G]$ can lift $j : V \prec V$: choosing $\alpha_0 \notin \operatorname{ran}(j)$, $G \upharpoonright \gamma$ is definable inside $V_{\mathrm{rest}} := V[H_\gamma \upharpoonright ((j(\gamma)+1) \setminus \{\alpha_0\})]$, forcing the coordinate generic $H_\gamma(\alpha_0) \in V[G \upharpoonright \gamma] \subseteq V_{\mathrm{rest}}$, contradicting product genericity.
