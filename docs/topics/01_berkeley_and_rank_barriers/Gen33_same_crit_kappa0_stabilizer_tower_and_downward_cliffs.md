# Wave 37 Gen-33 (Track 3 / `LW-109`): Same-Critical-Point (`crit ≡ κ₀(d₁)`) Cofinal Stabilizer Tower `d₁^{(m)} := q_{d₁}^m(d₁ ↾ V_{K₁})` & Downward Cliff-Edge Cores

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen33Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. Same-Critical-Point Cofinal Stabilizer Tower `d₁^{(m)} ∈ Stab(W)` (`ZF + rBC(λ_min)`, Zero `DC`)

Conjugating $d_{1, K_1} := d_1 \upharpoonright V_{K_1}$ directly by $q_{d_1} = e_1(d_1) \upharpoonright V_{K_1}$ via $d_1^{(0)} := d_{1, K_1},\ d_1^{(m+1)} := q_{d_1}(d_1^{(m)}) \in \mathcal{R}_{K_1}^{(1)}(\Gamma_1)$:
1. **Simultaneous Stabilization, Constant Lowest Critical Point, & Exact Cofinal Jump (`d1m_fixes_W`, `d1m_at_kappa0_eq_kappa_succ`, `d1m_crit_eq_kappa0`):**
   Whenever $d_1(W) = W \land q_{d_1}(W) = W$ (the closed-hull core $\mathcal{X}_{\mathrm{abs}}(\Gamma_1)$), **every** $d_1^{(m)}$ ($m < \omega$) fixes $W$ ($d_1^{(m)} \in \mathrm{Stab}(W)$). Moreover, because $\kappa_0(d_1) < \kappa_1(d_1) = \operatorname{crit}(q_{d_1})$, $q_{d_1}$ fixes every ordinal $\le \kappa_0(d_1)$ while shifting $\kappa_{n+1}(d_1) \mapsto \kappa_{n+2}(d_1)$, yielding for **all** $m < \omega$:
   $$\operatorname{crit}\big(d_1^{(m)}\big) = \kappa_0(d_1) \qquad \text{AND} \qquad d_1^{(m)}\big(\kappa_0(d_1)\big) = \kappa_{m+1}(d_1) \nearrow \lambda(d_1).$$
2. **Zero-`LW-01` Pairwise Distinctness & Cofinality (`d1m_pairwise_distinct_at_kappa0`, `d1m_cofinal_at_kappa0`):**
   Pure evaluation at $\kappa_0(d_1)$ proves $j < k \implies d_1^{(j)}(\kappa_0(d_1)) = \kappa_{j+1}(d_1) < \kappa_{k+1}(d_1) = d_1^{(k)}(\kappa_0(d_1))$, hence $d_1^{(j)} \neq d_1^{(k)}$ inside $\mathrm{Stab}(W)$ without any appeal to `LW-01`, with $\sup_{m<\omega} d_1^{(m)}(\kappa_0(d_1)) = \lambda(d_1)$.

## 2. Pure-`ZF` Downward Cliff-Edge & Least-`rBC` Reflection Cores

1. **No Extendible Cardinal $\lambda \le \delta_0$ Below/At Least `rBC` (`no_extendible_le_least_rbc`, `ordinal_no_berkeley_and_least_rbc_ladder.md` Thm R4-6(2)):**
   While $C^{(n)}$-weakly extendible cardinals are unbounded below every rank-Berkeley cardinal $\delta$ (positively resolving Duncan–Karagila–Osinski Q. 4.4 from `ZF + rBC`), full extendibility reflects rank-Berkeleyness strictly downward, refuting any extendible $\lambda \le \delta_0$.
2. **Infinite Aperiodic `twinSeries` Orbits & 1-Extendible Empty-Pass Cliff (`twinSeries_infinite_aperiodic_orbit_core`, `cliff_1ext_empty_pass_core`, `downward_no_berkeley_cliff_edges.md` Thm 3B' & Thm 4):**
   Any injective operator $q$ with no positive period at $s$ generates an infinite pairwise-distinct forward orbit $\{q^k(s) : k < \omega\}$; and at every 1-extendible / Reinhardt cliff, every nontrivial $q : V_\kappa \prec V_\kappa$ must have its moved set hit some $s(n)$ ($n < \omega$).
