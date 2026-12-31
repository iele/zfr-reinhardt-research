# Wave 46 Gen-131 (`LW-403`, `v2.26.0-gen131`) — Monogenic Laver `ran(q_0^r)` Omission, Discontinuity-Ceiling Limit/Cofinality Exclusion & `cantorBlock` Payload Equivalence

**Role**: C — Zero-Wrapper Constructive Kernel Verifier on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`)
**Kernel**: `lean/standalone_cores/Wave46Gen131Cores.lean` (`namespace Wave46Gen131`, zero imports, strictly `[]` axioms, zero toy wrappers)

## 1. Monogenic Laver Fixity Filtration & `ran(q_0^r)` Omission

- **`t3_monogenic_fix_monotone_step`**: From $L_0 = q_0$ and $q_0(L_r(x)) = L_{r+1}(q_0(x))$, $q_0$ maps $\operatorname{Fix}(L_r)$ into $\operatorname{Fix}(L_{r+1})$, and $\operatorname{Fix}(q_0) \subseteq \operatorname{Fix}(L_r)$ for every $r : \mathbb{N}$.
- **`t3_first_stabilization_step_off_range_zero`**: At $r = 0$, if $q_0$ is injective, $q_0(y) \ne y$, and $L_1(y) = y$, then $y \notin \operatorname{ran}(q_0)$.
- **`t3_monogenic_jump_omits_iter_range`**: For every $r : \mathbb{N}$, if $q_0$ is injective, $q_0(y) \ne y$, and $L_r(y) = y$, then $y \notin \operatorname{ran}(q_0^r)$ — so $\operatorname{Fix}(L_r) \setminus \operatorname{Fix}(q_0)$ is completely disjoint from $\operatorname{ran}(q_0^r)$.

## 2. Discontinuity-Ceiling Limit, Cofinal Fixed Points & Cofinality Exclusion

For a discontinuity ceiling $\Theta$ satisfying $y < q_0(\Theta)$ and $\forall \xi < \Theta,\ q_0(\xi) < y$:
- **`t3_ceiling_not_zero_nor_succ`**: $\Theta \ne 0$ and $\forall \xi,\ \Theta \ne \operatorname{succ}(\xi)$.
- **`t3_ceiling_no_fixed_cap`** (pure intuitionistic) & **`t3_ceiling_cofinal_fixed_and_kunen_jump`** (with explicit fixed-point boundedness decidability): $q_0$-fixed points are cofinal below $\Theta$, $\Theta \le y$, and $\Theta < q_0(\Theta)$.
- **`t3_ceiling_rejects_fixed_domain_cofinal_map`**: No $q_0$-continuous cofinal map $f : \mathrm{Idx} \to \Theta$ can exist.

## 3. `cantorBlock` Payload Jump Equivalence

- **`t3_cantor_block_jump_iff_payload_jump`**: For any injective `blk` commuting with $q_0$ and $L_r$,
  $$(q_0(\mathrm{blk}(\xi)) \ne \mathrm{blk}(\xi) \land L_r(\mathrm{blk}(\xi)) = \mathrm{blk}(\xi)) \iff (q_0(\xi) \ne \xi \land L_r(\xi) = \xi).$$

## 4. Verification Summary

- Toolchain: Lean 4 `v4.36.0` (`-DwarningAsError=true`), `leanchecker`, and `MetaM` `Lean.collectAxioms` across `env.constants.map₁` & `map₂`.
- Strictly standalone, zero imports, zero axioms (`[]`), zero toy wrappers.
- Temporary `.olean` and audit script deleted after verification.
