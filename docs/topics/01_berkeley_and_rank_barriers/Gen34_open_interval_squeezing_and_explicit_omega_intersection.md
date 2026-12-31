# Wave 37 Gen-34 (Track 3 / `LW-112`): Open-Interval Squeezing Theorem Off the `κ_n(d₁)`-Ladder, Explicit Zero-`AC_ω` `ω`-Intersection `A_∞ ∈ W`, & Prikry/Reflection Cores

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen34Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. Open-Interval Squeezing Off the `κ_n(d₁)`-Ladder & Explicit `ω`-Intersection `A_∞ ∈ W` (`ZF + rBC(λ_min)`, Zero `DC`)

Evaluating the Gen-33 (`LW-109`) same-critical-point stabilizer tower $d_1^{(m)} := q_{d_1}^m(d_1 \upharpoonright V_{K_1})$ across the entire critical sequence $\langle \kappa_n(d_1) : n < \omega \rangle$:
1. **The Open-Interval Squeezing & Off-Ladder Theorem (`d1m_at_kappa_succ_eq_kappa_succ_succ`, `d1m_squeezes_all_intermediate_kappas`, `d1m_images_strictly_ordered_in_interval`, `d1m_kappa_j_not_in_kappa_ladder`):**
   Covariance $d_1^{(m+1)}(\kappa_{m+2}) = (q_{d_1}(d_1^{(m)}))(q_{d_1}(\kappa_{m+1})) = q_{d_1}(d_1^{(m)}(\kappa_{m+1}))$ gives $d_1^{(m)}(\kappa_{m+1}(d_1)) = \kappa_{m+2}(d_1)$ for all $m < \omega$. Combined with $d_1^{(m)}(\kappa_0(d_1)) = \kappa_{m+1}(d_1)$ and strict monotonicity of $d_1^{(m)}$, **all $m$ intermediate images** are squeezed strictly inside one single open interval:
   $$\kappa_{m+1}(d_1) = d_1^{(m)}(\kappa_0) < d_1^{(m)}(\kappa_1) < \cdots < d_1^{(m)}(\kappa_m) < d_1^{(m)}(\kappa_{m+1}) = \kappa_{m+2}(d_1),$$
   proving that **none of $d_1^{(m)}(\kappa_1), \dots, d_1^{(m)}(\kappa_m)$ belongs to the entire $\kappa_n(d_1)$-ladder** ($\forall 1 \le j \le m,\, \forall n < \omega,\, d_1^{(m)}(\kappa_j) \neq \kappa_n$).
2. **Explicit Zero-`AC_ω` `ω`-Intersection & Definable Joint Fixity (`omega_intersection_A_inf_mem`, `joint_fixed_definable_transfer`):**
   Because $m \mapsto d_1^{(m)}$ is primitive recursive on $\omega$, $m \mapsto \operatorname{Fix}_{\Gamma_1}(d_1^{(m)})$ is an explicit function with domain $\omega$ (requiring zero `AC_ω`), so $\omega_1$-completeness of $W$ yields
   $$A_\infty := \bigcap_{m < \omega} \operatorname{Fix}_{\Gamma_1}\big(d_1^{(m)}\big) \cap \operatorname{Fix}_{\Gamma_1}(q_{d_1}) \in W$$
   whenever $d_1(W) = W \land q_{d_1}(W) = W$, forcing every parameter-free definable $\eta = F(s)$ ($s \in A_\infty$) to be fixed simultaneously by $q_{d_1}$ and all $d_1^{(m)}$ ($m < \omega$).

## 2. Tensor Prikry Wall-2 & Universal Non-Fixity Cores

1. **Tensor Prikry Wall-2 Order-Type/Predicate Shift (`prikry_wall2_order_type_shift`, `prikry_lifting_and_rank_berkeley.md` §3):**
   For $|\Delta| \ge \lambda$, $\delta'_\kappa < \delta'_{k(\kappa)} = \delta_\kappa$ combined with $\delta' \upharpoonright \kappa = \delta \upharpoonright \kappa$ proves $\delta'_\kappa \notin S$ ($\forall \xi,\, \delta'_\kappa \neq \delta_\xi$).
2. **Universal Non-Fixity Core (`universal_non_fixity_core`, `structural_reflection_vopenka_and_cn_reinhardt.md` Thm 2.1):**
   Whenever $\operatorname{enum}_R(\theta) < j(\theta)$ while $j(\operatorname{enum}_R(\theta)) = \operatorname{enum}_{j(R)}(j(\theta)) \ge j(\theta)$, $j(\operatorname{enum}_R(\theta)) \neq \operatorname{enum}_R(\theta)$, proving $R \not\subseteq \operatorname{Fix}(j)$ for every unbounded definable class $R$.
