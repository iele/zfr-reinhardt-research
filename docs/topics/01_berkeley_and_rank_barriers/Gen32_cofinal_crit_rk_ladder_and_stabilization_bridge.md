# Wave 37 Gen-32 (Track 3 / `LW-106`): Closed-Form Cofinal Stabilizer Ladder `crit(r_k) = d₁^{k+1}(c*₁) ↗ λ(d₁)`, Least-`rBC` Cofinality, & Zero-Stabilization Level-Set Ascent

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen32Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. Closed-Form Interleaving & Cofinality of `crit(r_k)` Inside `Stab(W)` (`ZF + rBC(λ_min)`, Zero `DC`)

Computing the exact critical points of the Gen-31 (`LW-103`) conjugate stabilizer tower $r_0 := r,\ r_{k+1} := q_{d_1}(r_k) \in \mathrm{Stab}(W)$ whenever $r(W) = W \land q_{d_1}(W) = W$:
1. **Closed-Form Critical-Point Formula & Strict Interleaving (`d1_iter_interleaves_kappa`, `crit_rk_eq_d1_iter_cStar`, `crit_rk_interleaves_kappa_succ`):**
   Because $\kappa_0(d_1) < c^*_1 < \kappa_1(d_1) < \lambda(d_1) < \nu$ and $e_1 \upharpoonright V_\nu = d_1 \upharpoonright V_\nu$ with $q_{d_1}(e_1(y)) = e_1(d_1(y))$ for all $y < \lambda(d_1)$, induction on $k < \omega$ establishes the exact closed form
   $$\operatorname{crit}(r_k) = d_1^{k+1}(c^*_1) \qquad (\forall k < \omega),$$
   strictly interleaved between consecutive critical points of $d_1$:
   $$\kappa_{k+1}(d_1) < \operatorname{crit}(r_k) = d_1^{k+1}(c^*_1) < \kappa_{k+2}(d_1) \qquad (\forall k < \omega).$$
2. **Cofinality in $\lambda(d_1)$ & $\lambda(r_k)$ Constancy Criterion (`crit_rk_cofinal_in_lam`, `lambda_rk_constant_if_fixed`):**
   The sequences $\{\operatorname{crit}(r_k) : k < \omega\}$ and $\{\kappa_m(d_1) : m < \omega\}$ share the exact same upper bounds, proving **$\sup_{k<\omega} \operatorname{crit}(r_k) = \lambda(d_1)$** inside $\mathrm{Stab}(W)$; moreover, whenever $q_{d_1}(\lambda(r_0)) = \lambda(r_0)$ (such as $\lambda(r_0) \in \{\lambda(d_1), e_1(\lambda(d_1))\}$), $\lambda(r_k) = \lambda(r_0)$ is constant across all $k < \omega$.

## 2. Pure-`ZF` Least-`rBC` Cofinality & Level-Set Strict Ascent

1. **Least-`rBC` Identity $\operatorname{Fix}(j) \cap \delta_0 = \operatorname{crit}(j)$ & Unconditional $\kappa_\omega(j) = \delta_0$ (`rbc_least_fix_below_delta0`, `rbc_least_kappa_omega_eq_delta0`, `ordinal_no_berkeley_and_least_rbc_ladder.md` Thm R4-2(1)):**
   In pure `ZF` (zero `DC`), for the least rank-Berkeley cardinal $\delta_0$ and sufficiently large limit-of-limits $\eta$, every $j : V_\eta \prec V_\eta$ with $\operatorname{crit}(j) < \delta_0$ satisfies $\operatorname{Fix}(j) \cap \delta_0 = \operatorname{crit}(j)$ and $\kappa_\omega(j) = \delta_0$ (forcing $\operatorname{cf}(\delta_0) = \omega$ unconditionally in pure `ZF`).
2. **Zero-Stabilization Ketonen Level-Set Strict Ascent (`level_set_strict_ascent`, `no_berkeley_stabilization_bridge.md` Thm 1(2)):**
   Definability of Ketonen rank-level sets $\mathcal{M}_\beta := \{U \in \mathcal{W}_\theta : \rho_\theta(U) = \beta\}$ from $(\theta, \beta)$ alone yields strictly ascending minimal critical points $c_0 < c_1 < c_2 < \cdots < \kappa$ without any $\omega$-synchronization Choice assumption.
