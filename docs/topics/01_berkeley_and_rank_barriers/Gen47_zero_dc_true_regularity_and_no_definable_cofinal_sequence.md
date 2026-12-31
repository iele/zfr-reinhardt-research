# Wave 37 Gen-47 — Track 3 (`LW-151`) Research Note

**Scope:** Strictly plain `ZF + rBC(λ₀)` (zero `AC`, `DC`, `SR`, `TR`, `ZFR`).
**Lean Module:** `Gen47Track3Cores.lean` (`namespace Wave37Gen47`, Lean `v4.36.0`, zero imports, zero `structure`, zero `inductive`, zero `omega`, zero `by_cases`, zero `Classical`, zero `Nat.add_left_cancel`, zero `sorry`).
**Literature Calibration:** `ZF + DC + rBC(λ)` and `ZFR + λ-DC` remain **OPEN** in the literature.

## 1. Summary of Verified Theorems (8/8 Pure `ZF`, Zero Axioms)

1. **`crit_of_rank_elementary_gt_omega`**
   By induction from $h(0) = 0$ and elementarity of successor, $h$ fixes every finite ordinal $n < \omega$; fixing $\omega$ forces $\omega < \kappa = \operatorname{crit}(h)$.
2. **`crit_of_rank_elementary_is_true_V_regular`**
   Head-on backward collision in pure `ZF` (zero `DC`): if $f : \rho \to \kappa$ in $V$ ($\rho < \kappa$) were cofinal in $\kappa$, then $f \subseteq \rho \times \kappa \subseteq V_\kappa$ implies $f \in V_{\kappa+2} \subseteq M$. Elementarity forces $h(f)(\xi) = h(f)(h(\xi)) = h(f(\xi)) = f(\xi) < \kappa$ for all $\xi < \rho$, contradicting cofinality of $h(f) : \rho \to h(\kappa)$ at $\kappa < h(\kappa)$. Hence every rank-elementary critical point is a **true $V$-regular uncountable cardinal**.
3. **`rbc_stage_is_limit_of_true_V_regular_cardinals`**
   Under plain `ZF + rBC(λ₀)` (zero `DC`), $\operatorname{Reg}^V \cap \lambda_0$ is unconditionally cofinal in $\lambda_0$ — completely refuting Gitik's $\operatorname{Reg}^V = \{\omega\}$ below $\lambda_0$.
4. **`cf_lambda0_gt_omega_traps_crit_omega_limit_below_lambda0`** *(Case I: $\operatorname{cf}(\lambda_0) > \omega$)*
   For any `rBC(λ₀)` witness $h$ fixing $\lambda_0$ with $\kappa_0 = \operatorname{crit}(h) \in (\alpha, \lambda_0)$, its critical $\omega$-limit $\kappa_\omega(h) := \sup_{n<\omega} h^n(\kappa_0)$ satisfies $\alpha < \kappa_0 < \kappa_\omega(h) < \lambda_0$ and $h(\kappa_\omega(h)) = \kappa_\omega(h)$, making $\lambda_0$ an unbounded limit of sub-$\lambda_0$ rank-into-rank fixed points (zero `DC`).
5. **`cf_lambda0_gt_omega_kills_definable_solovay_on_lambda0_zero_dc`** *(Case I: $\operatorname{cf}(\lambda_0) > \omega$)*
   When $\operatorname{cf}(\lambda_0) > \omega$, $\operatorname{Fix}(h) \cap \lambda_0$ is unconditionally an unbounded $\omega$-club in $\lambda_0$, immediately refuting every $h$-equivariant pairwise disjoint family of $\omega$-stationary subsets of $\lambda_0$ indexed by $(\alpha, \lambda_0)$ with **zero `DC`** and no reference to $\lambda_0^+$.
6. **`fixed_omega_sequence_pointwise_fixed_when_nat_fixed`** *(Case II: $\operatorname{cf}(\lambda_0) = \omega$)*
   If $h$ fixes all finite ordinals and fixes an $\omega$-sequence $d : \omega \to \mathrm{Ord}$, then $h(d(n)) = d(n)$ for every $n < \omega$.
7. **`fixed_cofinal_omega_seq_traps_crit_omega_limits_below_lambda0`** *(Case II: $\operatorname{cf}(\lambda_0) = \omega$)*
   Any $h$-fixed cofinal $\omega$-sequence $d : \omega \to \lambda_0$ forces $\operatorname{Fix}(h) \cap \lambda_0$ to be unbounded in $\lambda_0$ and traps every critical orbit $h^m(\kappa_0) \le d(n) < \lambda_0$ strictly below $\lambda_0$. *(Note: $\omega$-clubs do NOT form a filter when $\operatorname{cf}(\lambda_0) = \omega$, so unlike Case I this does not by itself yield a Solovay-splitting refutation on $\lambda_0$.)*
8. **`bounded_fix_in_lambda0_forbids_definable_cofinal_omega_sequence`** *(Case II Contrapositive, Pure `ZF`)*
   If $\operatorname{Fix}(h) \cap \lambda_0$ is bounded below $\lambda_0$ (e.g., Schlutzenberg's $\kappa_\omega(h) = \lambda_0$), then even though $\operatorname{cf}(\lambda_0) = \omega$, **no** $h$-fixed (hence no 0-definable) cofinal $\omega$-sequence $d : \omega \to \lambda_0$ can exist in $V_\zeta$.

## 2. Exact Dichotomy & Remaining Distance

- **Below $\lambda_0$:** Gitik's $\operatorname{Reg}^V = \{\omega\}$ is **dead** in plain `ZF + rBC(λ₀)` (zero `DC`); $\operatorname{Reg}^V \cap \lambda_0$ is cofinal in $\lambda_0$.
- **At $\lambda_0$:**
  - **Case I ($\operatorname{cf}(\lambda_0) > \omega$):** $\lambda_0$ is a limit of sub-$\lambda_0$ rank-into-rank fixed points $\kappa_\omega(h) < \lambda_0$, and `rBC(λ₀)` unconditionally kills definable Solovay $\lambda_0$-splittings on $\lambda_0$ with zero `DC`.
  - **Case II ($\operatorname{cf}(\lambda_0) = \omega$):** Either every $h$-fixed cofinal $d : \omega \to \lambda_0$ traps all critical $\omega$-limits strictly below $\lambda_0$, OR (when $\operatorname{Fix}(h) \cap \lambda_0$ is bounded, as in $\kappa_\omega(h) = \lambda_0$) no 0-definable cofinal $\omega$-sequence in $\lambda_0$ can exist.
- **Remaining gap:** Obtaining an $h$-equivariant Solovay $\lambda_0$-splitting on $\lambda_0$ (Case I) or $\lambda_0^+$ (under `ZF + DC + rBC`) without `AC_{λ₀}`, or resolving Case II when $\operatorname{cf}(\lambda_0) = \omega$ with no 0-definable cofinal $\omega$-sequence.
