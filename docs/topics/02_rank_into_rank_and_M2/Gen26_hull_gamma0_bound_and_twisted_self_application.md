# Wave 37 Gen-26 (Track 2 / `LW-87`): Unconditional `H_\Theta \subseteq \gamma_0 < \gamma_*` Bound, `X_{M_2}` Escape, & Twisted Self-Application Square `h^+(h) = k_0^+(k_0)` in `M_2`

## 1. Unconditional Resolution of `H_\Theta` Boundedness (`H_\Theta \subseteq \gamma_0 < \gamma_* < \Theta_3`)

Resolving the Gen-25 dichotomy (`LW-84`) deterministically into Branch 2:

1. **Strict Upper Bound by $\gamma_0 = \min C_{\mathrm{elem}}$ (`hull_bounded_by_min_C_elem`, `no_H_theta_ceiling_above_gamma_star`):**
   Recall $\gamma_0 := \min\{\gamma \in ((\lambda+3)\cdot\omega, \Theta_3) : L_\gamma(V_{\lambda+3}) \prec L_{\Theta_3}(V_{\lambda+3})\} < \gamma_1^* \le \gamma_* < \Theta_3$. Every ordinal $\xi \in H_\Theta := \mathrm{Hull}^{L_{\Theta_3}(V_{\lambda+3})}(V_{\lambda+3} \cup \{V_{\lambda+3}\}) \cap \Theta_3$ is the unique witness in $L_{\Theta_3}(V_{\lambda+3})$ to a first-order formula $\varphi(y, x, V_{\lambda+3})$ with $x \in V_{\lambda+3} \subseteq L_{\gamma_0}(V_{\lambda+3})$. By elementarity $L_{\gamma_0}(V_{\lambda+3}) \prec L_{\Theta_3}(V_{\lambda+3})$, that unique witness already lies in $L_{\gamma_0}(V_{\lambda+3}) \cap \Theta_3 = \gamma_0$. Therefore **$H_\Theta \subseteq \gamma_0 < \gamma_* < \Theta_3$ unconditionally**, and **no ordinal $\xi_0 \ge \gamma_*$ admits an $H_\Theta$-ceiling**.

2. **Contrast with Extended $M_2$-Hull $X_{M_2}$ (`X_M2_escapes_H_theta`):**
   Unlike $H_\Theta$ (definable in bare $L_{\Theta_3}(V_{\lambda+3})$), $X_{M_2} := \{\alpha < \Theta_3 : \forall k \in P,\, J'_k(\alpha) = \alpha\}$ uses the external predicate $i \upharpoonright V_{\lambda+4}$ (equivalently $P$) and is unbounded in $\Theta_3$, ensuring $X_{M_2} \setminus H_\Theta \neq \emptyset$.

## 2. Twisted Self-Application Square `h^+(h) = k_0^+(k_0)` (`M2_disjoint_image_and_twin_section.md` Thm 3(1)(a))

For any non-$P$ witness $h$ satisfying $h^+(h) = k_1 := k_0^+(k_0)$ with lift $\ell = \ell_{h, \gamma}$ fixing $\gamma_*$ (`\ell(\ell \upharpoonright L_{\gamma_*}) = J'_{k_1} \upharpoonright L_{\gamma_*}`):

- **`self_app_fixity_iff` & `fix_ell_subset_fix_J1`:** $J'_{k_1}(\ell(x)) = \ell(x) \iff \ell(x) = x$, and $\mathrm{Fix}(\ell) \cap L_{\gamma_*}(V_{\lambda+3}) \subseteq \mathrm{Fix}(J'_{k_1})$.
- **`moved_ordinal_escapes_J0_W` & `not_in_P_forces_k1_not_in_ell_P`:** Since $J'_{k_0}(W) \subseteq \mathrm{Fix}(J'_{k_1})$, every ordinal $\alpha$ moved by $\ell$ satisfies $\ell(\alpha) \notin J'_{k_0}(W)$, and $h \notin P$ forces $k_1 \notin \ell(P)$.

## 3. Lean 4 Kernel Verification

All 7 theorems in `Wave37Gen26.Track2` ([`Wave37Gen26Cores.lean`](../../../lean/standalone_cores/Wave37Gen26Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
