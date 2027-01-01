# Wave 49 Gen-149 — Role A Deep-Drill Round 2 (`LW-455`, `v2.44.0-gen149`)

**Campaign 2 Phase 2:** Finite-Tuple Prefix-Aware `PrefSmallRecord`, Automatic `PrefSmallRowGood` Admissibility, Exact `(N → N - 1)` Seed-to-Ultrafilter Lift Law, Pure-`ZF` Strict Climb ($x_1 < x_2 < \dots < x_N < x_{N+1} < \dots < x_\infty < \kappa$), & Finite-Stabilization Refutation ($x_m = x_N \vdash \mathrm{False}$)  
**Lean Module:** `lean/standalone_cores/Wave49Gen149Cores.lean` (`namespace Wave49Gen149T1`, prefix `t1_`, standalone zero imports)

## Verification Summary
- `lean -DwarningAsError=true -o Gen149RoleACores.olean Gen149RoleACores.lean`: `COMPILE_EXIT=0`
- `LEAN_PATH=".:$LEAN_PATH" leanchecker Gen149RoleACores`: `CHECKER_EXIT=0`
- `CoreM` `Lean.collectAxioms` audit (`Wave49Gen149T1` prefix): `map1: checked=11, bad=0`, `map2: checked=0, bad=0`, `AUDIT_EXIT=0`
- Non-comment forbidden-token `grep`: `NO_FORBIDDEN_TOKENS`
- Temporary `Gen149RoleACores.olean` and `_audit_gen149.lean` removed after audit.

## Verified Theorems (`Wave49Gen149T1`)
1. **Admissibility & Exact `(N → N - 1)` Seed-to-Ultrafilter Lift Law:**
   - `t1_PassPrefix`: finite-prefix pass predicate `∀ i < N, ¬ InU (D i) (moved t)`.
   - `t1_elem_fixes_pref_small_row`: any $q$ fixing $k$ and $D_0, \dots, D_{m-1}$ fixes `prefSmallRow k ⟨D_0, ..., D_{m-1}⟩`.
   - `t1_lift_fixes_seeds_and_ultrafilters`: for $N \ge 1$, if $t_N$ passes $D_0, \dots, D_{N-1}$, its lift $r_N = p(t_N)$ fixes all $N$ seeds $b_0, \dots, b_{N-1}$, fixes $\kappa = b_0$, and fixes all $N - 1$ ultrafilters $D_0, \dots, D_{N-2}$.
2. **Strict Climb $x_1 < x_2 < \dots < x_\infty < \kappa$ & Stabilization Refutation:**
   - `t1_witness_fixes_smaller_row`: for $1 \le m < N$, $r_N$ fixes $x_m$ by `PrefSmallRespects`, and agreement below $\kappa$ gives $t_N(x_m) = x_m$.
   - `t1_pref_row_ne`: $t_N(x_m) = x_m$ and $t_N(x_N) \neq x_N$ imply $x_m \neq x_N$.
   - `t1_pref_row_strict_climb`: prefix monotonicity $x_m \le x_N$ plus $x_m \neq x_N$ yields strict inequality $x_m < x_N$ for all $1 \le m < N$.
   - `t1_refute_stabilization`: derives `False` from $x_m = x_N$ for any $1 \le m < N$.
   - `t1_sup_strict_limit_below_kappa`: `cf(κ) > ω` plus strict climb yields $x_\infty := \sup_{k} x_{k+1} < \kappa$ and $\forall k,\ x_{k+1} < x_\infty$ (genuine limit ordinal strictly below $\kappa$).

## Abstraction Boundary
- **Kernel-verified in Lean 4 (`[]` axioms):** All polymorphic admissibility, lift-law, smaller-row fixity, strict-climb, stabilization-refutation, and strict-limit theorems hold unconditionally over arbitrary `Ord`, `Map`, `UF`, `Tuple`, `SetObj` satisfying their explicit hypotheses.
- **External `ZF + 1-ext(κ) + TR(κ)` set-theoretic inputs (NOT formalized in Lean):** Elementarity of $q : V_\kappa \prec V_\kappa$ implying `hTupleFix` and `hElemRow`; `hPassToSeed` (passing $D_i$ forces $r_N(b_i) = b_i$) and Ketonen rank injectivity (`hSeedToUF`); `PrefSmallRespects` for the lifted map $r_N$ (`hRespectsLift`); agreement $r_N \upharpoonright \kappa = t_N \upharpoonright \kappa$ (`hAgreeBelowKappa`); prefix monotonicity `hMono` and inhabitation `hBelowKappa`, `hWitness` (`LW-365`); and `oneExtendible_regular` (`cf(κ) = κ > ω`, `hCofGtOmega`).

## End-to-End First-Order `ZF` Closure (`OneExtendiblePrefixStrictClimb.lean`)
Remarkably, no modification to `OneExtendibleCliff.lean`'s `smallRecord` is even required! Padding any finite prefix $m \in \omega^V$ ($\emptyset \in m$) of $s = \mathrm{oneExtSeries}(\kappa, p)$ with $s(\emptyset) = D_0$ defines `padPrefixList m s ∈ ListAt κ` satisfying `smallRowMoves κ (smallRecord κ) (padPrefixList m s) = prefixSmallRowMoves κ (smallRecord κ) s m` identically. This closes every `UNVERIFIED / GAPS` item above **100% end-to-end across all first-order models `m : Bk.ModelsZFAxioms V` of `ZF`** in [`OneExtendiblePrefixStrictClimb.lean`](../../../lean/extendible_cliff/OneExtendiblePrefixStrictClimb.lean) (`Bk.ModelsZFAxioms.oneExtendible_prefix_least_move_strict_climb`), proving $0 < x_1 < x_2 < \dots < x_m < x_N < \dots < x_\infty < \kappa$ and certifying that $x_\infty < \kappa$ is a genuine non-zero limit ordinal ($\forall \xi,\, x_\infty \neq \mathrm{succ}(\xi)$) with **zero `AC` and zero `DC`**.

