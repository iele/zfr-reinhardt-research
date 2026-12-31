# Wave 37 Gen-46 — Track 3 (`LW-148`) Research Note

**Scope:** Strictly plain `ZF + rBC(λ_min)` (zero `AC`, `DC`, `SR`, `TR`, `ZFR`).
**Lean Module:** `Gen46Track3Cores.lean` (`namespace Wave37Gen46`, Lean `v4.36.0`, zero imports, zero `structure`, zero `inductive`, zero `omega`, zero `by_cases`, zero `Nat.add_left_cancel`, zero `sorry`).
**Literature Calibration:** `ZF + DC + rBC(λ)` and `ZFR + λ-DC` remain **OPEN** in the literature.

## 1. Summary of Verified Theorems (8/8 Pure `ZF`, Zero Axioms)

1. **`zero_dc_omega_iterate_sup_is_fixed_point`**
   For any $\omega$-continuous embedding $h$ with $x \le h(x)$, the supremum $\gamma_\omega := \sup_{n < \omega} h^n(\gamma_0)$ of the deterministic primitive-recursive orbit is automatically fixed by $h$ ($h(\gamma_\omega) = \gamma_\omega$), requiring zero `DC`.
2. **`cf_gt_omega_forces_fix_unbounded_omega_club`** *(Destruction of Door A)*
   Whenever $h(\theta) = \theta$, $h$ is $\omega$-continuous and monotone with $x \le h(x)$, and $\operatorname{cf}(\theta) > \omega$, the fixed-point set $\operatorname{Fix}(h) \cap \theta$ is **unconditionally** unbounded and $\omega$-closed ($\omega$-club) in $\theta$ — eliminating Door A (`Bounded Fix Escape`) at all $\operatorname{cf}(\theta) > \omega$ fixed ordinals in pure `ZF`.
3. **`bounded_fix_below_fixed_theta_forces_cf_omega`** *(Gitik Singular-Universe Contrapositive)*
   If $\operatorname{Fix}(h) \cap \theta$ is bounded below an $h$-fixed $\theta$ by $\beta < \gamma_1 < \theta$, then the $\omega$-sequence $n \mapsto h^n(\gamma_1)$ has no supremum strictly below $\theta$, forcing $\operatorname{cf}(\theta) = \omega$.
4. **`below_crit_continuity_and_rho_club_closure`**
   General continuity below $\operatorname{crit}(h)$: any supremum of a fixed $I$-indexed family whose supremum is preserved by $h$ is itself fixed by $h$ ($\rho$-club closure of $\operatorname{Fix}(h)$ for $\rho < \operatorname{crit}(h)$).
5. **`mandatory_discontinuity_at_crit_cofinality`**
   For a strictly increasing $\kappa$-sequence $s : \kappa \to \operatorname{Fix}(h)$ at $\kappa = \operatorname{crit}(h)$ with supremum $\gamma$, elementarity yields $\gamma \le h(s)(\kappa) < h(\gamma)$, forcing $h(\gamma) \neq \gamma$ (mandatory discontinuity at cofinality $\kappa$).
6. **`fixed_ordinal_fixes_cofinality_excluding_moved_S_rho`** *(Cofinality-Fixity Exclusion Law)*
   From $\operatorname{cf}(h(\gamma)) = h(\operatorname{cf}(\gamma))$, every $h$-fixed ordinal has $h$-fixed cofinality ($h(\gamma) = \gamma \implies h(\operatorname{cf}(\gamma)) = \operatorname{cf}(\gamma)$). Consequently $\operatorname{Fix}(h) \cap S_\rho^\theta = \emptyset$ for every moved cofinality $\rho \notin \operatorname{Fix}(h)$.
7. **`cofinality_partition_evaded_above_crit_hit_below_crit`**
   Combines (4) and (6) to diagnose the parameter-free cofinality partition $\langle S_\rho^\theta : \rho \in \operatorname{Reg} \cap \lambda_0 \rangle$: moved cofinalities (including $\rho = \operatorname{crit}(h)$) completely evade $\operatorname{Fix}(h)$, whereas fixed cofinalities $\rho < \operatorname{crit}(h)$ admit $\rho$-closed $\operatorname{Fix}(h)$-suprema consistently.
8. **`zf_dc_rbc_unconditionally_kills_definable_solovay_splitting_at_lambda0_succ`**
   At $\theta = \lambda_0^+$ with $h(\lambda_0^+) = \lambda_0^+$ and $\operatorname{cf}(\lambda_0^+) > \omega$ (automatic under $\omega$-`DC`), $\operatorname{Fix}(h) \cap \lambda_0^+$ is an unbounded $\omega$-club and unconditionally refutes every $h$-equivariant pairwise disjoint family of $\omega$-stationary subsets of $\lambda_0^+$ indexed by $(\alpha, \lambda_0)$.

## 2. Exact Remaining Distance on Wall 3

- **Door A (`Bounded Fix Escape`):** **Closed** at every $h$-fixed ordinal $\theta$ with $\operatorname{cf}(\theta) > \omega$ (pure `ZF`, zero `DC`). Under `ZF + DC + rBC`, it is closed at every successor ordinal $\theta = \lambda_0^+$. The sole surviving Door A window in plain `ZF` is a singular $h$-fixed ordinal of cofinality $\omega$ ($\operatorname{cf}(\theta) = \omega$).
- **Parameter-free cofinality partition $\langle S_\rho^\theta \rangle$:** **Evades contradiction** at $\rho = \operatorname{crit}(h)$ (and all moved $\rho$) via the cofinality-fixity exclusion law `cf(h γ) = h(cf γ)`.
- **Remaining core obstacle (Wall 3):** Constructing an $h$-equivariant (e.g., parameter-free definable) Solovay splitting of $S_\omega^{\lambda_0^+}$ into $\lambda_0$ pairwise disjoint $\omega$-stationary pieces in `ZF + DC + rBC` **without** invoking `AC_{λ₀}` (or proving that no such definable splitting exists, e.g., under symmetric/choiceless forcings).
