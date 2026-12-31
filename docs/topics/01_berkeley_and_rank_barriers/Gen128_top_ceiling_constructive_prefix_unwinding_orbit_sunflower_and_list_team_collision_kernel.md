# Wave 45 Gen-128 (`LW-394`, `v2.23.0-gen128`) — Constructive Orbit-Sunflower & `List`-Team Multi-Iterate Collision Refutation Kernel

**Role**: C — Zero-Wrapper Constructive Kernel Verifier on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`)
**Kernel**: `lean/standalone_cores/Wave45Gen128Cores.lean` (`namespace Wave45Gen128`, zero imports, strictly `[]` axioms, zero toy wrappers)

## 1. Constructive Iteration, Prefix Unwinding & Single-Hit Pinning

- **`t3_iter` / `t3_iter_add` / `t3_iter_mono_le` / `t3_iter_fix_iff_step1_fix`**: Pure recursive `Nat`-iteration. Under inflationary monotonicity ($x \le f(x)$) and antisymmetry, any positive iterate fixes $x$ iff step 1 fixes $x$.
- **`t3_prefixSeq` / `t3_prefix_fixed_unwinds_all`**: From injectivity of `sPair` and $q$-preservation, fixing `t3_prefixSeq sPair p0 β k` unwinds downward to fix `p0`, every $\beta(j)$ ($j \le k$), and every prefix `t3_prefixSeq sPair p0 β j` ($j \le k$).
- **`t3_cross_iter_collision_pins_step1`**: For $r_1 < r_2$ and $\gamma(k) := \mathrm{block\_at}(\mathrm{t3\_prefixSeq}\ \mathrm{sPair}\ p_0\ \beta\ k, k)$, cancelling `t3_iter q r1` by injectivity and applying block single-hit pinning forces $k = l$, $q(\gamma(k)) = \gamma(k)$, $q^{r_1}(\gamma(k)) = \gamma(k)$, $q(p_0) = p_0$, and $\forall j \le k,\ q(\beta(j)) = \beta(j)$.

## 2. Constructive Forward-Orbit `Δ`-System (Sunflower) & Disjoint Petals

- **`t3_orbit_sunflower_root_eq`**: For $r_1 < r_2$, the intersection of the $r_1$- and $r_2$-iterate orbits of $\gamma$ equals the fixed-point root $\{\gamma(k) : q(\gamma(k)) = \gamma(k)\}$.
- **`t3_orbit_petals_disjoint`**: If $q(\gamma(k)) \ne \gamma(k)$ or $q(\gamma(l)) \ne \gamma(l)$, then $q^{r_1}(\gamma(k)) \ne q^{r_2}(\gamma(l))$.

## 3. Constructive `List`-Team Supremum Horizon & Collision Refutation

- **`t3_teamMaxHorizon` / `t3_teamMaxHorizon_ge`**: Structural `Nat` maximum over a finite witnessed team `teamWit : List ((Ord → Ord) × Nat)`.
- **`t3_team_orbit_collision_strictly_bounded`**: Every multi-member, multi-iterate orbit collision over `teamWit` lands at $\gamma(k)$ with $k < \mathrm{t3\_teamMaxHorizon}(\mathrm{teamWit})$.
- **`t3_team_orbit_collision_not_cofinal`**: Directly refutes cofinal multi-member, multi-iterate orbit collision by instantiating at $B := \mathrm{t3\_teamMaxHorizon}(\mathrm{teamWit})$.

## 4. Verification Summary

- Toolchain: Lean 4 `v4.36.0` (`-DwarningAsError=true`), `leanchecker`, and `MetaM` `Lean.collectAxioms` across `env.constants.map₁` & `map₂`.
- Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrappers.
- Temporary `.olean` and audit script removed after verification.
