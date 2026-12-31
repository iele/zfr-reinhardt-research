# Wave 37 Gen-37 (Track 3 / `LW-121`): `r`-Free 3rd-Level Off-Ladder Critical-Point Packing `f_{c, d, a} := e_{c, d}(e_{a, d}) ∈ Stab(W)` & Ellis / Complete-Boolean-Algebra Cores

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen37Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. `r`-Free 3rd-Level Off-Ladder Critical-Point Packing & Infinite Off-Ladder Towers (`ZF + rBC(λ_min)`, Zero `DC`)

Advancing the Gen-36 (`LW-118`) pure 2-generator grid $e_{a, b} := d_1^{(b)}(d_1^{(a)}) \in \mathrm{Stab}(W)$ ($d_1(W) = W \land q_{d_1}(W) = W$, **zero use of $r$**) to 3rd-level self-application $f_{c, d, a} := e_{c, d}(e_{a, d}) \in \mathcal{R}_{K_1}^{(1)}(\Gamma_1)$:
1. **`r`-Free 3D Stabilization & Off-Ladder Multi-Point Packing (`fcda_fixes_W`, `fcda_crit_eq_d1d_kappa_succ`, `fcda_off_ladder_packing`):**
   For all $(c, d, a) \in \omega^3$, $f_{c, d, a}(W) = W$ ($f_{c, d, a} \in \mathrm{Stab}(W)$) and
   $$\operatorname{crit}(f_{c, d, a}) = e_{c, d}\big(\kappa_{d+1}(d_1)\big) = d_1^{(d)}\big(\kappa_{c+1}(d_1)\big).$$
   Consequently, for every $d \ge 1$ and every $c < d$, **all $d$ critical points $\eta_{0, d} < \eta_{1, d} < \cdots < \eta_{d-1, d}$ ($\eta_{c, d} := \operatorname{crit}(f_{c, d, a})$) lie strictly inside $(\kappa_{d+1}(d_1), \kappa_{d+2}(d_1))$ off the entire $\kappa_n(d_1)$-ladder** — reproducing and strengthening Gen-35's multi-point critical-point packing **without using $r$ at all**.
2. **Infinite Strictly Ascending Tower at Every Off-Ladder Critical Point (`fcda_tower_strictly_increasing_in_a`):**
   For each fixed off-ladder critical point $\eta_{c, d} \in (\kappa_{d+1}, \kappa_{d+2})$ ($c < d$), varying $a < \omega$ yields an infinite family $\{f_{c, d, a} : a < \omega\} \subseteq \mathrm{Stab}(W)$ **all sharing critical point $\eta_{c, d}$**, with $f_{c, d, a}(\eta_{c, d}) = e_{c, d}(d_1^{(d)}(\kappa_{a+1}))$ strictly increasing in $a$ ($f_{c, d, a_1} \neq f_{c, d, a_2}$ for all $a_1 \neq a_2$).

## 2. Ellis Semigroups & Complete Boolean Algebras (`Chapter 8`)

1. **Choiceless Hindman–Strauss Convolution & Finite-Union Idempotent Kill (`ellis_conv_ld_action`, `ellis_fin_union_no_nonprincipal_idemp`, `ellis_semigroups_and_topological_dynamics.md`):**
   Left-continuous convolution preserves $(U \circ V) \cdot W = U \cdot (V \cdot W)$ with zero `AC`/Łoś, and $|s \cup t| > n$ ($s \neq t \in A_n$) kills non-principal $\omega_1$-complete idempotents on $(\mathrm{Fin}(X), \cup)$.
2. **CBA Left-Adjoint Retraction & Pure-`ZF` Movement Lemma (`cba_retraction_left_adjoint_core`, `cba_movement_lemma_core`, `complete_boolean_algebras_maharam_and_rvm.md`):**
   Left adjointness $\pi(b) \le c \iff b \le j(c)$ with order-reflecting $j$ yields $b \le j(\pi(b))$ and $\pi(j(c)) = c$; and for $f : \kappa_0 \hookrightarrow X$ with $j(X) = X$, $j(f)(\kappa_0) \notin j[X]$.
