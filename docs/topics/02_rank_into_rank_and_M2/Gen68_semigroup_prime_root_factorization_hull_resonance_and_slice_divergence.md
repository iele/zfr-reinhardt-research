# Wave 37 Gen-68 Track 2 (`LW-213`): Universal Semigroup Prime-Root Factorization, Degree-`m` Supercompact Hull Resonance & Non-Commutative Slice Separation

**Artifact:** `./Gen68Track2Cores.lean` (`namespace Wave37Gen68`, **424 lines**, Lean `v4.36.0`)  
**Verification:**
- Compiled cleanly with `lean -DwarningAsError=true -o Gen68Track2Cores.olean Gen68Track2Cores.lean` (exit `0`, first try).
- Kernel-checked with `leanchecker Gen68Track2Cores` (`LEANCHECKER_OK`, exit `0`).
- Standalone `Lean.collectAxioms` audit over `env.constants.map₁` and `env.constants.map₂`: **36 `Wave37Gen68.*` constants checked (`map1=36`, `map2=0`), 0 failures (`[]` axioms for every constant)**.
- Hygiene: zero imports, zero incomplete proof placeholders, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `propext`, zero `Nat.add_left_cancel` / `Nat.sub_add_cancel`, zero `#print axioms`. All helpers prefixed `t2_`.

---

## 1. Mathematical Overview

`LW-213` generalizes the harmonic shift and prime-root factorization theory of `LW-207` and `LW-210` from a single lift $\ell \in F_3(k_0)$ to the **entire non-commutative composite fiber semigroup** $\bigcup_{m \ge 1} F_3(k_0^m)$ inside $M_2 = L(V_{\lambda+3})[P_0]$:

1. **Critical Point Growth:** For $W \in F_3(k_0^m)$, the induced embedding $k_W : V_{\lambda+2} \to V_{\lambda+2}$ has critical point $\kappa_m = k_0^m(\kappa_0)$, expanding the Core-Type fixed ordinal zone from $<\kappa_1$ to $<\kappa_m$.
2. **Universal Prime-Root Factorization:** Every shell-$n$ measure $U_{W, u}$ ($\mathrm{Sh}_n \in U_{W, u}$) factors uniquely as $U_{W, u} = (k_0^n)_*(U_{W, u_0})$ with $u = k_W^n(u_0)$ and $u_0 \notin \operatorname{ran}(k_W)$.
3. **Degree-$m$ Supercompact Hull Resonance:** The iterated hull $T_r = k_0^r(S_*) = k_0^{r+1}[V_{\lambda+1}]$ lies strictly in the ground shell $\mathrm{Sh}_r$, yet omits $\operatorname{ran}(k_W)$ for every $W \in F_3(k_0^{r+1})$ via $\min(T_r \cap [\kappa_0, \lambda)) = \kappa_{r+1} \notin \operatorname{ran}(k_W)$, concentrating $U_{W, T_r}$ on $\mathrm{Sh}_0$! Moreover, $k_W^d(T_r)$ shifts concentration to $\mathrm{Sh}_d$ with unique $W$-primitive root $T_r$.
4. **Non-Commutative Slice Separation:** Distinct lifts satisfy $\ell_1 \circ \ell_2 \neq \ell_2 \circ \ell_1$ and $\ell_1^m \neq \ell_2^m$, forcing pointwise divergence of the composite slice spectra $U_{\ell_1 \circ \ell_2, \bullet} \neq U_{\ell_2 \circ \ell_1, \bullet}$ and $U_{\ell_1^m, \bullet} \neq U_{\ell_2^m, \bullet}$.

---

## 2. Theorem-by-Theorem Summary (`LW-213`)

| # | Lean Theorem (`Wave37Gen68.*`) | Core Statement |
|---|---|---|
| 1 | `composite_word_in_F3_k0_power_m_induces_injective_V2_embedding_k_W_with_critical_point_kappa_m` | Proves $k_0^r(\kappa_0) = \kappa_r$, $k_W(\kappa_0) = \kappa_m$, $\operatorname{crit}(k_W) = \kappa_m$, and $(k_0^n)_*(U_{W, u}) = U_{W, k_W^n(u)}$ for all $n < \omega$. |
| 2 | `universal_prime_root_factorization_holds_for_every_composite_word_in_fiber_semigroup` | Full $\mathrm{Sh}_0$ omission characterization, unique prime-root factorization for every $\mathrm{Sh}_n$, and Core-Type status for all ordinal seeds $\alpha < \kappa_m$. |
| 3 | `mth_supercompact_hull_T_m_lies_in_ground_shell_m_minus_one` | Shows $T_r = k_0^r(S_*)$ lies strictly in $\mathrm{Sh}_r$ ($\exists a,\, k_0^r(a) = T_r$ and $\neg\exists b,\, k_0^{r+1}(b) = T_r$). |
| 4 | `mth_supercompact_hull_T_m_has_least_ordinal_at_or_above_kappa0_equal_to_kappa_m_plus_1_and_omits_k_W_range` | Shows $T_r \notin \operatorname{ran}(k_W)$ via preservation of `minGeKappa0` and $\kappa_{r+1} \notin \operatorname{ran}(k_W)$, giving $\mathrm{Sh}_0 \in U_{W, T_r}$. |
| 5 | `cross_degree_shell_shift_resonance_matrix_for_supercompact_hull_tower` | For every $d < \omega$, $k_W^d(T_r)$ concentrates $U_{W, k_W^d(T_r)}$ on $\mathrm{Sh}_d$ with $U_{W, k_W^d(T_r)} = (k_0^d)_*(U_{W, T_r})$ and unique $W$-primitive root $T_r$. |
| 6 | `composition_of_semigroup_words_transforms_slice_ultrafilters_by_inner_preimage` | $U_{W_1 \circ W_2, u}(X) \leftrightarrow U_{W_1, u}(W_2(X))$ and 3-word associativity. |
| 7 | `non_commutativity_of_distinct_lifts_forces_pointwise_slice_ultrafilter_divergence` | Extensionality refutes global coincidence of slice spectra for $\ell_1 \circ \ell_2$ vs. $\ell_2 \circ \ell_1$ and $\ell_1^m$ vs. $\ell_2^m$, and preserves any explicit separating witness $(u_*, X_*)$. |
| 8 | `two_composites_have_identical_Sh0_primitive_roots_iff_second_laver_iterates_share_range` | $W_{12}(\mathrm{Sh}_0) = W_{21}(\mathrm{Sh}_0) \iff \operatorname{ran}(k_2^{(1,2)}) = \operatorname{ran}(k_2^{(2,1)})$ (via explicit decidability hypotheses `h_dec12`, `h_dec21`), with direct separation at any $u_* \in \operatorname{ran}(k_2^{(1,2)}) \setminus \operatorname{ran}(k_2^{(2,1)})$. |

---

## 3. Helper Inventory (`t2_*`)

- `t2_iter`, `t2_iter_comm`, `t2_iter_succ_right`, `t2_iter_inj`, `t2_iter_fixed`
- `t2_sliceU`, `t2_iterRkPush`, `t2_iter_rk_shift`
- `t2_iter_kappa`
- `t2_iff_of_not_iff_dec`

Every constant in `Wave37Gen68.*` checks cleanly in Lean `4.36.0` with `[]` axioms.
