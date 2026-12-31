# Wave 37 Gen-66 Track 2 (`LW-207`): The Exact Rudin–Keisler Harmonic Shift Equation & Preservation of `λ-DC` in `M_2`

**Artifact:** `./Gen66Track2Cores.lean` (`namespace Wave37Gen66`, **581 lines**, Lean `v4.36.0`)  
**Verification:**
- Compiled cleanly with `lean -DwarningAsError=true -o Gen66Track2Cores.olean Gen66Track2Cores.lean` (exit `0`).
- Kernel-checked with `leanchecker Gen66Track2Cores` (`LEANCHECKER_OK`, exit `0`).
- Standalone `Lean.collectAxioms` audit over `env.constants.map₁` and `env.constants.map₂`: **40 `Wave37Gen66.*` constants checked (`map1=40`, `map2=0`), 0 failures (`[]` axioms for every constant)**.
- Hygiene: zero imports, zero unproven holes, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, zero `Nat.add_left_cancel` / `Nat.sub_add_cancel`, zero `#print axioms`. All helpers prefixed `t2_`.

---

## 1. Mathematical Overview

We formalize the interplay between:
1. The **harmonic shell-and-core decomposition** of $V_{\lambda+2}$ induced by $k_0 : V_{\lambda+2} \to V_{\lambda+2}$:
   $$V_{\lambda+2} = K_\infty \sqcup \bigsqcup_{n < \omega} \mathrm{Sh}_n, \qquad R^{(n)} = k_0^n[V_{\lambda+2}], \quad \mathrm{Sh}_n = R^{(n)} \setminus R^{(n+1)}, \quad K_\infty = \bigcap_{n < \omega} R^{(n)}.$$
2. The **slice ultrafilters** $U_{\ell, u}(X) \iff u \in \ell(X)$ for $\ell : V_{\lambda+3} \to V_{\lambda+3}$ and seeds $u \in V_{\lambda+2}$.
3. The **Rudin–Keisler pushforward** along $k_0$:
   $$(k_0)_*(U)(Y) \iff U(k_0^{-1}[Y]), \qquad (k_0^m)_*(U)(Y) \iff U(k_0^{-m}[Y]).$$
4. The **transfer of $\lambda\text{-}\mathrm{DC}$** from $V$ into $M_2 = L(V_{\lambda+3})[P_0]$ via flat pairing-based $\lambda$-coding on $V_{\lambda+3}$.

---

## 2. Summary of the 8 Formalized Theorems (`LW-207`)

| # | Lean Theorem (`Wave37Gen66.*`) | Core Statement |
|---|---|---|
| 1 | `rk_pushforward_of_slice_ultrafilter_along_k0_equals_slice_ultrafilter_at_k1_ell` | Exact shift law $(k_0)_*(U_{\ell,u})(Y) \leftrightarrow U_{\ell, k_1^{(\ell)}(u)}(Y)$ and its $m$-fold iterate $(k_0^m)_*(U_{\ell,u})(Y) \leftrightarrow U_{\ell, (k_1^{(\ell)})^m(u)}(Y)$ for all $m : \mathrm{Nat}, u \in V_{\lambda+2}, Y \in V_{\lambda+3}$. |
| 2 | `k0_preimage_shifts_harmonic_shells_down_by_one_annihilates_Sh0_and_fixes_K_inf` | For injective $k_0$: $k_0^{-1}[\mathrm{Sh}_0] = \emptyset$, $k_0^{-1}[\mathrm{Sh}_{n+1}] = \mathrm{Sh}_n$ for all $n < \omega$, and $k_0^{-1}[K_\infty] = K_\infty$. |
| 3 | `k1_ell_shifts_harmonic_shell_concentration_by_plus_one_and_preserves_core_concentration` | For every $u \in V_{\lambda+2}$: $\mathrm{Sh}_0 \notin U_{\ell, k_1^{(\ell)}(u)}$, $\mathrm{Sh}_{n+1} \in U_{\ell, k_1^{(\ell)}(u)} \leftrightarrow \mathrm{Sh}_n \in U_{\ell, u}$, and $K_\infty \in U_{\ell, k_1^{(\ell)}(u)} \leftrightarrow K_\infty \in U_{\ell, u}$. |
| 4 | `no_shell_concentrated_ultrafilter_can_be_rk_fixed_under_k0_pushforward` | Any proper filter $U$ respecting adjacent shell disjointness ($\neg (U(\mathrm{Sh}_n) \land U(\mathrm{Sh}_{n+1}))$) and fixed under $(k_0)_*$ satisfies $\forall n < \omega,\ \neg U(\mathrm{Sh}_n)$. |
| 5 | `omega_complete_harmonic_stratum_classification_dichotomy_for_every_slice_ultrafilter` | Every slice ultrafilter $U_{\ell,u}$ is either **Core-Type** ($K_\infty \in U_{\ell,u}$, no $\mathrm{Sh}_n \in U_{\ell,u}$) or **Unique Shell-$n$ Type** ($\mathrm{Sh}_n \in U_{\ell,u}$, $K_\infty \notin U_{\ell,u}$, no $\mathrm{Sh}_m \in U_{\ell,u}$ for $m \neq n$). Every $(k_0)_*$-fixed slice ultrafilter ($U_{\ell, k_1^{(\ell)}(u)} = U_{\ell, u}$) is **Core-Type**. |
| 6 | `divergent_k1_action_on_S_star_immediately_splits_two_lifts_on_agreed_first_shell_Sh1` | If $S_* \in \ell_1(\mathrm{Sh}_0)$, then $u_* := k_1^{(\ell_1)}(S_*) \in \ell_1(\mathrm{Sh}_1)$. If $U_{\ell_2, u_*}$ concentrates on some $\mathrm{Sh}_m$ ($m \neq 1$) or on $K_\infty$, then $\ell_1(\mathrm{Sh}_1) \neq \ell_2(\mathrm{Sh}_1)$ and consequently $\ell_1(\Gamma_{k_0}) \neq \ell_2(\Gamma_{k_0})$. |
| 7 | `flat_lambda_coding_on_V_lambda_plus_3_absorbs_all_lambda_sequences_into_V_lambda_plus_3_and_M2` | Via injective `boxPlus : V2 → V2 → V2` and `ordEmb : Idx → V2`, every sequence `seq : Idx → V3` packs to `pack3 seq : V3` inside $V_{\lambda+3} \subseteq M_2$ with exact recovery `unpack3 (pack3 seq) i = seq i` and injectivity of `pack3`. |
| 8 | `lambda_dc_in_V_transfers_full_lambda_dependent_choice_into_M2` | Combining `λ-DC` in $V$, flat $V_{\lambda+3}$-coding (Theorem 7), and the least-ordinal representation `π_{M2} : Ord → V3 → M2` of $M_2 = L(V_{\lambda+3})[P_0]$, any total $M_2$-definable binary relation $R$ admits a dependent-choice sequence coded inside $M_2$. |

---

## 3. Key Proof Mechanics

- **The Shift Equation (Theorem 1):** Using `t2_sliceU mem2 ell u X := mem2 u (ell X)` and `t2_rkPush pre_k0 U Y := U (pre_k0 Y)`, the one-step identity reduces directly to `h_shift Y u : mem2 u (ell (pre_k0 Y)) ↔ mem2 (k1_ell u) (ell Y)`. Iteration uses `t2_iter_comm` (`f^m (f x) = f (f^m x)`) by structural recursion on `m : Nat`.
- **Preimage Shift & Annihilation (Theorem 2):** The helper `t2_k0_mem_R_stage_succ` establishes $k_0(a) \in R^{(n+1)} \leftrightarrow a \in R^{(n)}$ from injectivity of $k_0$ alone. From this:
  - $k_0(a) \in \mathrm{Sh}_0$ contradicts $k_0(a) \in R^{(1)}$;
  - $k_0(a) \in \mathrm{Sh}_{n+1} \leftrightarrow (k_0(a) \in R^{(n+1)} \land k_0(a) \notin R^{(n+2)}) \leftrightarrow (a \in R^{(n)} \land a \notin R^{(n+1)}) \leftrightarrow a \in \mathrm{Sh}_n$;
  - $k_0(a) \in K_\infty \leftrightarrow a \in K_\infty$ (with $n = 0$ handled by `t2_mem_R_stage_zero`).
- **Impossibility of Fixed Shell Filters (Theorem 4):** Does not even require induction—just a single case split on `n`:
  - `n = 0`: `pre_k0 (Sh 0) = empty3`, so $U(\mathrm{Sh}_0) \implies U(\emptyset)$, contradiction.
  - `n = m + 1`: `pre_k0 (Sh (m + 1)) = Sh m`, so $U(\mathrm{Sh}_{m+1}) \implies U(\mathrm{Sh}_m) \land U(\mathrm{Sh}_{m+1})$, contradicting adjacent disjointness.
- **Backward Collision / Splitting (Theorem 6):** Because `k1_1 S_star ∈ ell1 (Sh 1)` holds automatically from `S_star ∈ ell1 (Sh 0)` and the shift law, any concentration of `U_{ell2, k1_1 S_star}` on `Sh m` ($m \neq 1$) or `K_inf` immediately separates `ell1 (Sh 1)` from `ell2 (Sh 1)` by disjointness, propagating to `ell1 Γ_{k_0} ≠ ell2 Γ_{k_0}` via the `LW-201` definability link `h_det_Sh1`.
- **Flat Coding & `λ-DC` Transfer (Theorems 7–8):** Extensionality (`h_ext3`) plus injectivity of `boxPlus` and `ordEmb` give exact round-trip decoding `unpack3 (pack3 seq) i = seq i`. Theorem 8 lifts a total relation `R` on `M2` to a total relation `R_rep` on `Ord × V3` via `h_least_rep`, applies `h_lambda_DC_V`, packs the `V3`-coordinates with `pack3`, and assembles the internal code `pack_M2 ξs (pack3 Xs) : M2` satisfying both the initial condition and the step relation along `eval_M2`.

---

## 4. Helper Inventory (`t2_*`)

- `t2_iter`, `t2_iter_comm`, `t2_iter_add`
- `t2_sliceU`, `t2_rkPush`, `t2_iterRkPush`
- `t2_mem2_iter_pre`, `t2_k0_mem_R_stage_succ`, `t2_mem_R_stage_zero`
- `t2_zero_ne_succ`, `t2_succ_ne_zero`, `t2_ne_symm`, `t2_eq_iff`
- `t2_iter_rk_shift`
- `t2_pre_Sh0_eq_empty3`, `t2_pre_Sh_succ_eq_Sh`, `t2_pre_K_inf_eq_K_inf`
- `t2_shells_disjoint`

All helper lemmas and theorems carry zero axioms (`[]`) in the Lean 4.36.0 kernel.
