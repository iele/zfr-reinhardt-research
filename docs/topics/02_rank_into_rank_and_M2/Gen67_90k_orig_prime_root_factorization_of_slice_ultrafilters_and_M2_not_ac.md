# Wave 37 Gen-67 Track 2 (`LW-210`): The Fundamental Prime-Root Factorization Theorem & `M_2 ⊨ ZF + λ-DC + ¬AC`

**Artifact:** `./Gen67Track2Cores.lean` (`namespace Wave37Gen67`, **595 lines**, Lean `v4.36.0`)  
**Verification:**
- Compiled cleanly with `lean -DwarningAsError=true -o Gen67Track2Cores.olean Gen67Track2Cores.lean` (exit `0`).
- Kernel-checked with `leanchecker Gen67Track2Cores` (`LEANCHECKER_OK`, exit `0`).
- Standalone `Lean.collectAxioms` audit over `env.constants.map₁` and `env.constants.map₂`: **39 `Wave37Gen67.*` constants checked (`map1=39`, `map2=0`), 0 failures (`[]` axioms for every constant)**.
- Hygiene: zero imports, zero incomplete proof placeholders, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `propext`, zero `Nat.add_left_cancel` / `Nat.sub_add_cancel`, zero `#print axioms`. All helpers prefixed `t2_`.

---

## 1. Main Results

Building directly on `LW-207`'s Rudin–Keisler harmonic shift law $(k_0^m)_*(U_{\ell, u}) = U_{\ell, (k_1^{(\ell)})^m(u)}$ and $\lambda\text{-}\mathrm{DC}$ transfer into $M_2 = L(V_{\lambda+3})[P_0]$, `LW-210` proves:

1. **The Fundamental Prime-Root Factorization Theorem** for every finite shell $\mathrm{Sh}_n$:
   $$U_{\ell, u}(\mathrm{Sh}_n) \iff u \in \operatorname{ran}\!\big((k_1^{(\ell)})^n\big) \setminus \operatorname{ran}\!\big((k_1^{(\ell)})^{n+1}\big) \iff \exists!\, u_0 \notin \operatorname{ran}(k_1^{(\ell)}),\ \Big(u = (k_1^{(\ell)})^n(u_0) \ \land\ U_{\ell, u} = (k_0^n)_*(U_{\ell, u_0})\Big).$$
2. **Exact Backward $k_1^{(\ell)}$-Divisibility Tower** for Core-Type measures ($K_\infty \in U_{\ell, u}$):
   $$U_{\ell, u}(K_\infty) \iff \forall n < \omega,\ \exists!\, v_n,\ \Big((k_1^{(\ell)})^n(v_n) = u \ \land\ k_1^{(\ell)}(v_{n+1}) = v_n \ \land\ K_\infty \in U_{\ell, v_n} \ \land\ U_{\ell, u} = (k_0^n)_*(U_{\ell, v_n})\Big).$$
3. **Sub-$\kappa_1$ Fixed Points Are Core-Type:** Every $k_1^{(\ell)}$-fixed seed (in particular every $\alpha < \kappa_1 = \operatorname{crit}(k_1^{(\ell)})$, including $\kappa_0$) concentrates on $K_\infty$ and on no finite shell $\mathrm{Sh}_n$.
4. **$\mathrm{Sh}_0$-Agreement Criterion:** Two lifts $\ell_1, \ell_2$ agree on $\mathrm{Sh}_0$-slice membership iff $\operatorname{ran}(k_1^{(\ell_1)}) = \operatorname{ran}(k_1^{(\ell_2)})$. Any $u_* \in \operatorname{ran}(k_1^{(\ell_1)}) \setminus \operatorname{ran}(k_1^{(\ell_2)})$ is separated immediately by $\mathrm{Sh}_0$.
5. **Internal Kunen Obstruction & Simultaneous Certification:** Inside $M_2$, no $\omega$-Jónsson function on $\lambda$ can exist alongside $k_0$, refuting $M_2 \models \mathrm{WO}(V_{\lambda+1})$ and hence $M_2 \models \neg\mathrm{AC}$, while `LW-207`'s flat coding preserves full $\lambda\text{-}\mathrm{DC}$ in $M_2$:
   $$M_2 \models \mathrm{ZF} + \lambda\text{-}\mathrm{DC} + \neg\mathrm{WO}(V_{\lambda+1}) \quad (\text{hence } M_2 \models \neg\mathrm{AC}).$$

---

## 2. Theorem-by-Theorem Summary (`LW-210`)

| # | Lean Theorem (`Wave37Gen67.*`) | Statement |
|---|---|---|
| 1 | `elementarity_of_lift_maps_nth_k0_range_to_nth_k1_ell_range_and_K_inf_to_infinite_k1_divisible_core` | $U_{\ell, u}(\mathrm{Sh}_n) \leftrightarrow \big(\exists v,\ (k_1^{(\ell)})^n(v) = u\big) \land \neg\big(\exists w,\ (k_1^{(\ell)})^{n+1}(w) = u\big)$, and $U_{\ell, u}(K_\infty) \leftrightarrow \forall n,\ \exists v,\ (k_1^{(\ell)})^n(v) = u$. |
| 2 | `primitive_Sh0_concentration_iff_omission_from_range_of_k1_ell` | $U_{\ell, u}(\mathrm{Sh}_0) \leftrightarrow \neg\big(\exists w,\ k_1^{(\ell)}(w) = u\big)$ (special case $n = 0$). |
| 3 | `unique_prime_root_factorization_of_every_shell_n_seed_and_rk_pushforward_representation` | Full biconditional prime-root factorization with uniqueness via `t2_iter_inj` and RK pushforward identity via `t2_iter_rk_shift`. |
| 4 | `core_type_slice_ultrafilter_admits_unique_infinite_backward_k1_divisibility_tower_of_core_measures` | Exact equivalence between $K_\infty \in U_{\ell, u}$ and a unique coherent inverse tower $(v_n)_{n<\omega}$ of Core-Type seeds with $U_{\ell, u} = (k_0^n)_*(U_{\ell, v_n})$. |
| 5 | `fixed_points_of_k1_ell_are_strictly_core_type_and_include_all_sub_kappa1_ordinals` | Any $k_1^{(\ell)}(u) = u$ (and hence every $\alpha < \kappa_1$, including $\kappa_0$) satisfies $U_{\ell, u}(K_\infty)$ and $\forall n,\ \neg U_{\ell, u}(\mathrm{Sh}_n)$. |
| 6 | `two_lifts_agree_on_Sh0_slice_classification_iff_k1_ranges_coincide` | $\mathrm{Sh}_0$-slice agreement $\iff \operatorname{ran}(k_1^{(\ell_1)}) = \operatorname{ran}(k_1^{(\ell_2)})$ (with explicit `h_dec1`, `h_dec2` to avoid classical double-negation elimination), plus direct separation at any $u_* \in \operatorname{ran}(k_1^{(\ell_1)}) \setminus \operatorname{ran}(k_1^{(\ell_2)})$. |
| 7 | `internal_kunen_omega_jonsson_obstruction_inside_M2_refutes_well_orderability_of_V_lambda_plus_1` | Constructive Kunen contradiction: $k_0(F(s)) = F(k_0 \circ s) = \kappa_0$ contradicts $\kappa_0 \notin \operatorname{ran}(k_0)$, refuting $\mathrm{WO}(V_{\lambda+1})$ and $\mathrm{AC}$ inside $M_2$. |
| 8 | `track2_with_lambda_dc_certifies_M2_satisfies_lambda_dc_and_not_ac_simultaneously` | Combines flat $V_{\lambda+3}$-coding + `λ-DC` transfer (`LW-207`) with Theorem 7 to certify both full $\lambda\text{-}\mathrm{DC}$ and $\neg\mathrm{WO}(V_{\lambda+1})$ ($\neg\mathrm{AC}$) in $M_2$ simultaneously. |

---

## 3. Helper Inventory (`t2_*`)

- `t2_iter`, `t2_iter_comm`, `t2_iter_succ_right`, `t2_iter_add`, `t2_iter_inj`, `t2_iter_fixed`
- `t2_sliceU`, `t2_iterRkPush`, `t2_iter_rk_shift`
- `t2_flat_coding_roundtrip`
- `t2_iff_of_not_iff_dec`

Every helper and theorem checks cleanly in Lean `4.36.0` with `[]` axioms and zero warnings.
