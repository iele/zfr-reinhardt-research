# Wave 45 Gen-129 (`LW-397`, `v2.24.0-gen129`) — Free-Semigroup Word Evaluator, Infinite-Semigroup Orbit-Collision Refutation & Laver Preimage-Pinning Kernel

**Role**: C — Zero-Wrapper Constructive Kernel Verifier on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`)
**Kernel**: `lean/standalone_cores/Wave45Gen129Cores.lean` (`namespace Wave45Gen129`, zero imports, strictly `[]` axioms, zero toy wrappers)

## 1. Constructive Nonempty Semigroup Word Evaluator

- **`t3_AllInTeam` / `t3_evalWord`**: Represents nonempty semigroup words `(q0, qs)` over a finite witnessed team `teamWit : List ((Ord → Ord) × Nat)` and evaluates via `t3_evalWord q0 [] x = q0 x`, `t3_evalWord q0 (q :: qs) x = t3_evalWord q0 qs (q x)`.
- **`t3_evalWord_infl` & `t3_evalWord_inj`**: Inflationary monotonicity and injectivity lift cleanly to arbitrary nonempty words.
- **`t3_evalWord_fix_iff_all_fix`**: Under transitive, antisymmetric `le`, if `q0` and every `q ∈ qs` are inflationary, then
  $$\mathrm{t3\_evalWord}\ q_0\ qs\ x = x \iff \bigl(q_0(x) = x \land \forall q \in qs,\ q(x) = x\bigr).$$

## 2. Infinite-Semigroup Multi-Word, Multi-Iterate Collision Refutation

- **`t3_semigroup_orbit_collision_strictly_bounded`**: For any nonempty word $w := \mathrm{t3\_evalWord}\ q_0\ qs$ drawn from `teamWit` satisfying single-hit pinning and any $r_1 < r_2$, any collision $y = w^{r_1}(\gamma_k) = w^{r_2}(\gamma_l)$ forces $k = l$, $w(\gamma_k) = \gamma_k$, $y = \gamma_k$, $q_0(\gamma_k) = \gamma_k$, and $k < n_0 \le \mathrm{t3\_teamMaxHorizon}(\mathrm{teamWit})$ for the witness $(q_0, n_0) \in \mathrm{teamWit}$.
- **`t3_semigroup_orbit_collision_not_cofinal`**: Refutes cofinal multi-word, multi-iterate orbit collisions across the entire infinite composition semigroup $\langle \mathrm{teamWit} \rangle^+$.

## 3. Laver Left-Application Preimage Equivalence & Critical-Point Ejection

- **`t3_laver_fix_on_range_iff`**: From $\forall x,\ q_1(q_2(x)) = \mathrm{app}_{12}(q_1(x))$ and injectivity of $q_1$, $\mathrm{app}_{12}(q_1(\alpha)) = q_1(\alpha) \iff q_2(\alpha) = \alpha$.
- **`t3_laver_preimage_ejection_dichotomy`**: From $\delta < \gamma_k$, $q_1(\alpha) = \gamma_k$, $q_2(\alpha) = \alpha$, and (strict) monotonicity of $q_1$:
  1. $q_1(\delta) = \delta \implies \neg (\alpha \le \delta)$,
  2. $\alpha < \mathrm{crit}_2 \land \mathrm{crit}_{\mathrm{app}} = q_1(\mathrm{crit}_2) \implies \delta < \mathrm{crit}_{\mathrm{app}}$.

## 4. Verification Summary

- Toolchain: Lean 4 `v4.36.0` (`-DwarningAsError=true`), `leanchecker`, and `MetaM` `Lean.collectAxioms` across `env.constants.map₁` & `map₂`.
- Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrappers.
- Temporary `.olean` and audit script deleted after verification.
