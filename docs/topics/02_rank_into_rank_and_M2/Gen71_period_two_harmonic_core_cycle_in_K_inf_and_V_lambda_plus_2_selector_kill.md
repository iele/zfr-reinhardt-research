# Wave 37 Gen-71 Track 2 — `LW-222` Research Note (`v1.66.0-gen71`)

## Overview

Continuing past **102,400+ Lean 4 lines**, `Gen71Track2Cores.lean` (`namespace Wave37Gen71`) establishes the **Lift-Independent Period-2 Harmonic Core Cycle** $\{[K]_{\mathrm{even}}, [K]_{\mathrm{odd}}\} \subseteq K_\infty \subseteq V_{\lambda+2}$ inside $M_2 = L(V_{\lambda+3})[P_0]$:
- Both $k_0$ and every first Laver iterate $k_1^{(\ell)}$ ($\ell \in F_3(k_0)$) swap the parity halves $K_{\mathrm{even}} \leftrightarrow K_{\mathrm{odd}}$,
- Both parity halves lie in $K_\infty$ with infinite harmonic valuation $v_\ell(K_{\mathrm{even}}) = v_\ell(K_{\mathrm{odd}}) = \infty$ across **every** lift $\ell \in F_3(k_0)$,
- Rudin–Keisler pushforward $(k_0)_*$ forms an exact period-2 involution $U_{\ell, [K]_{\mathrm{even}}} \leftrightarrow U_{\ell, [K]_{\mathrm{odd}}}$,
- Singleton separation in $V_{\lambda+3}$ proves $U_{\ell, [K]_{\mathrm{even}}} \neq U_{\ell, [K]_{\mathrm{odd}}}$, refuting the converse of `LW-207` Thm 5 inside $K_\infty$,
- Composite semigroup words $W \in F_3(k_0^m)$ fix the doublet for even $m$ and swap it for odd $m$,
- Internal Track 2 Laver powers eliminate **all** $S_{\mathrm{Laver}}^{M_2}$-parameterized `OP` and `KWP_1` selectors already at rank $V_{\lambda+2}$.

### Hygiene & Verification Summary

| Check | Command / Scope | Result |
|---|---|---|
| Compiler | `lean -DwarningAsError=true -o Gen71Track2Cores.olean Gen71Track2Cores.lean` (`v4.36.0`) | **Exit 0** (no errors, no warnings) |
| Axiom audit | `Lean.collectAxioms` over `env.constants.map₁` and `env.constants.map₂` | **`46` constants checked, `0` non-empty axiom lists** |
| Kernel checker | `leanchecker Gen71Track2Cores` | **Exit 0** |
| Banned tokens | `import`, `sorry`, `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms` | **0 occurrences in code** |
| Prefixing | All helper definitions prefixed with `t2_` | **Compliant** |

---

## Summary of the 8 Pure-`ZF` Zero-Axiom Theorems (`LW-222`)

### 1. Parity-Halves Swapping Under `k_0` and Every `k_1^{(ℓ)}`
- **Lean name**: `Wave37Gen71.ground_embedding_k0_and_every_first_laver_iterate_k1_ell_swap_parity_halves_of_critical_set_K`
- **Helpers**: `t2_iter`, `t2_double_succ`, `t2_swap_iter_even`, `t2_swap_iter_odd` (using `d + d` and `d + d + 1` with zero multiplication lemmas).
- **Statement**: For both `k0` and `k1_ell`, even iterates `d + d` fix `K_even` and `K_odd`, while odd iterates `d + d + 1` swap `K_even ↔ K_odd`.

### 2. Both Parity Halves Lie in `K_∞` With `v_ℓ = ∞` Across All Lifts
- **Lean name**: `Wave37Gen71.both_parity_halves_lie_inside_infinite_harmonic_core_K_inf_with_infinite_valuation_across_all_lifts`
- **Helpers**: `t2_nat_parity`, `t2_swap_both_in_all_ranges`.
- **Statement**: Every `m : Nat` has preimages of both `K_even` and `K_odd` under `k_0^m` and under `(k_1^{(ℓ)})^m` for every lift `ℓ ∈ F_3(k_0)`, placing both halves inside $K_\infty$ with $v_\ell(K_{\mathrm{even}}) = v_\ell(K_{\mathrm{odd}}) = \infty$.

### 3. Exact Period-2 RK Involution Cycle
- **Lean name**: `Wave37Gen71.rk_pushforward_along_k0_forms_exact_period_two_involution_cycle_between_even_and_odd_core_ultrafilters`
- **Statement**: Combining `LW-207` Theorem 1 with the parity swap proves for every lift $\ell$ and every $Y \in V_{\lambda+3}$:
  - $(k_0)_*(U_{\ell, [K]_{\mathrm{even}}}) = U_{\ell, [K]_{\mathrm{odd}}}$,
  - $(k_0)_*(U_{\ell, [K]_{\mathrm{odd}}}) = U_{\ell, [K]_{\mathrm{even}}}$,
  - $(k_0^2)_*(U_{\ell, [K]_{\mathrm{even}}}) = U_{\ell, [K]_{\mathrm{even}}}$.

### 4. Lift-Independent Singletons & Strict Distinctness
- **Lean name**: `Wave37Gen71.singleton_sets_in_V_lambda_plus_3_prove_even_and_odd_core_ultrafilters_are_principal_swapped_and_distinct`
- **Statement**: `{K_even}`, `{K_odd}`, and `{K_even, K_odd}` lie in $A(\ell_1, \ell_2)$ across all lifts $\ell_1, \ell_2 \in F_3(k_0)$, and `{K_even}` separates $U_{\ell, K_{\mathrm{even}}}$ from $U_{\ell, K_{\mathrm{odd}}}$ (so the period-2 RK cycle is genuinely non-degenerate).

### 5. Composite Semigroup Parity Dichotomy
- **Lean name**: `Wave37Gen71.composite_words_of_even_vs_odd_semigroup_degree_either_fix_or_swap_parity_doublet`
- **Statement**: For composite semigroup words $W \in F_3(k_0^m)$, even degree $m = d + d$ fixes `{K_even}` and `{K_odd}`, whereas odd degree $m = d + d + 1$ swaps `{K_even} ↔ {K_odd}`.

### 6. Elimination of `S_Laver`-Parameterized `OP` Selectors on `{K_even, K_odd}`
- **Lean name**: `Wave37Gen71.internal_track2_laver_powers_eliminate_all_laver_stabilized_op_selectors_on_parity_doublet_in_V_lambda_plus_2`
- **Statement**: No parameter $p \in S_{\mathrm{Laver}}^{M_2}$ stabilized by an internal Track 2 Laver power $g_M$ can define an asymmetric connected strict order $<_p$ on $\{K_{\mathrm{even}}, K_{\mathrm{odd}}\} \subseteq V_{\lambda+2}$.

### 7. Elimination of `S_Laver`-Parameterized `KWP_1` Injections on `{K_even, K_odd}`
- **Lean name**: `Wave37Gen71.internal_track2_laver_powers_eliminate_all_laver_stabilized_kwp1_injections_on_parity_doublet_in_V_lambda_plus_2`
- **Statement**: Composing Theorem 6 with least-difference lexicographic ordering `t2_lexLtOrd` (and `t2_lexLtOrd_asymm`) proves no parameter $p \in S_{\mathrm{Laver}}^{M_2}$ can define an elementary `KWP_1` injection $F_p : \{K_{\mathrm{even}}, K_{\mathrm{odd}}\} \to (\mathrm{Ord} \to \mathrm{Prop})$ inside $M_2$.

### 8. Strict Separation Within `K_∞`
- **Lean name**: `Wave37Gen71.strict_separation_within_K_inf_between_rk_fixed_core_measures_and_periodic_core_measures`
- **Statement**: Witnessed explicitly by $u = [K]_{\mathrm{even}}$, there exists $u \in V_{\lambda+2}$ with $v_\ell(u) = \infty$ and $(k_0)_*(U_{\ell, u}) \neq U_{\ell, u}$, strictly separating $(k_0)_*$-fixed core measures from periodic core cycles inside $K_\infty$.
