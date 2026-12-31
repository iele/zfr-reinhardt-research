# Wave 37 Gen-36 (Track 1 / `LW-116`): Global `ZFR` Rigidity Obstructions, Commuting `n`-th Roots, Anti-Absorption, & Mutual Self-Fixing No-Go

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen36Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. Global `ZFR` Rigidity & Regressive Tail Bound (`global_ZFR_rigidity_obstructions.md`)

1. **Hull Escape Strict Ascent (`hull_escape_gamma_strict_ascent`, Candidate 2):**
   Whenever $j_0[\mathrm{Ord}] \subseteq H_\varepsilon(j_0)$ and $\gamma := \min(\mathrm{Ord} \setminus H_\varepsilon(j_0)) \notin H_\varepsilon(j_0)$ satisfies $\gamma \le j_0(\gamma)$, $\gamma = j_0(\gamma)$ is impossible, forcing $\gamma < j_0(\gamma)$.
2. **Regressive Tail Bound Disarming Fodor (`c_theta_regressive_tail_bound`, Candidate 3):**
   When $C_\Theta^{>\lambda_{\min}} \cap \mathrm{Reg} = \emptyset$, the regressive witness $r(\delta) := \min\{\alpha < \delta : \Theta(V_\alpha) \ge \delta\}$ satisfies $r(\mu) \le r(\delta)$ for every $\mu \in (r(\delta), \delta)$, disarming Fodor's lemma on the tail.

## 2. Commuting `n`-th Roots, Power Anti-Absorption, & Mutual Self-Fixing No-Go

1. **Commuting `n`-th Root Ordinal Rigidity & Fixed-Point Transfer (`commuting_nth_root_ord_eq`, `commuting_separation_e1_fix`, `global_embedding_roots_hulls_and_anti_absorption.md` Thms 1.2–1.3):**
   Any two commuting strictly monotone $(k+1)$-st roots ($r_1^{k+1} = r_2^{k+1}$, $r_1 \circ r_2 = r_2 \circ r_1$) agree pointwise across all of $\mathrm{Ord}$, and $k \circ j = j \circ k$ with $k(e) = e$ forces $k(j(e)) = j(e)$.
2. **Power Anti-Absorption & Left-Factor Descent Stabilization (`power_anti_absorption_kill`, `left_factor_descent_stabilizes`, Thms 2.1–2.2):**
   No inflationary $k$ with $a < k(a)$ and strictly monotone $i$ satisfies $(i \circ k)^{m+1}(a) = i^{m+1}(a)$; and in any factorization chain $f_n = f_{n+1} \circ k_n$ with $f_{n+1}(\alpha) \le f_n(\alpha)$ and $\alpha \le k_n(\alpha)$, `Acc` well-foundedness forces finite stabilization $f_{m+1}(\alpha) = f_m(\alpha) \land k_m(\alpha) = \alpha$.
3. **Mutual Self-Fixing Trichotomy Refutation & Bounded-Parameter Barrier (`no_mutual_self_fixing_trichotomy`, `sr_bounded_param_definability_barrier`, `commuting_and_fixed_embedding_nogo.md` Cor 6A-1a & Prop 6A-4):**
   Ordinal trichotomy on $(\mu, \delta) = (\operatorname{crit}(k), \operatorname{crit}(j))$ refutes mutual self-fixing $k^+(j) = j \land j^+(k) = k$ in pure `ZF`, and $q(p) = p$ preserves every $p$-definable class.
