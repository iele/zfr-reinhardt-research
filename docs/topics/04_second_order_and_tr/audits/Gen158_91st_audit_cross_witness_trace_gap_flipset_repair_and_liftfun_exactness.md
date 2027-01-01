# 91st Structural Audit Report (`LW-483` — Wave 51 Gen-158, Role B): Cross-Witness `trace(p₁)` vs. `trace(p₀)` Divergence Gap in Baseline Theorem 3A, Dual `p₀`/Series-Fixing Flip-Set Repair, & Exact `liftFun` Cofinal-Cut Identity

- **Release:** `v2.53.0-gen158` (91st Structural Audit Report)
- **Zero-Axiom Core Namespace:** `Wave51Gen158T2` in [`Wave51Gen158Cores.lean`](../../../../lean/standalone_cores/Wave51Gen158Cores.lean) (`[]` axioms across `map₁` & `map₂`, `leanchecker` PASS)
- **Companion First-Order `ZF` Module:** [`OneExtendibleGlobalHODReflectionCliff.lean`](../../../../lean/extendible_cliff/OneExtendibleGlobalHODReflectionCliff.lean) (63-module `leanchecker --fresh` PASS)

## Audit 1 — Cross-Witness Gap in Baseline `one_extendible_totally_reinhardt_boundaries.md` Line 70

- In `docs/topics/04_second_order_and_tr/one_extendible_totally_reinhardt_boundaries.md` line 70, reflecting only $\vec{\beta}(p_0) = \mathrm{oneExtSeed}(\kappa, p_0)$ via a fresh higher 1-extendible witness $p_1 : V_{\kappa+1} \prec V_{H_1+1}$ ($H_1 > \tau > H_0$) produces $s = p_1(q_N)$ fixing $\beta_i(p_0)$ for all $i \in \omega^V$.
- Because $s = p_1(q_N)$ is pushed through **$p_1$** rather than **$p_0$**, $s(\beta_i(p_0)) = \beta_i(p_0)$ is equivalent to $\mathrm{movedSet}(q_N, \kappa) \notin \mathrm{trace}(p_1, \kappa, \beta_i(p_0))$, **not** $\mathrm{movedSet}(q_N, \kappa) \notin \mathrm{trace}(p_0, \kappa, \beta_i(p_0))$ (and $s \upharpoonright V_{H_0}$ need not map $V_{H_0}$ into $V_{H_0}$ unless $s(H_0) = H_0$, nor does $s(\beta_i(p_0)) = \beta_i(p_0)$ alone relate $p_1$ to $p_0$).
- Constructively verified in `Wave51Gen158T2.cross_witness_trace_divergence` and `pass_fails_across_divergent_traces`: two distinct traces `trace₁` ($p_1$) and `trace₀` ($p_0$) at the same ordinal seed $\beta$ can satisfy $\mathrm{movedSet} \notin \mathrm{trace}_1(\beta)$ (`pass₁` holds) while $\mathrm{movedSet} \in \mathrm{trace}_0(\beta)$ (`pass₀` fails).

## Audit 2 — Dual Repair via Series Reflection (`∈ V_{κ+5}`) or Direct `p₀` Witness Reflection + `flipSet` Annihilation

- **Series Reflection (`oneExtSeries κ p₀ ∈ V_{κ+5}`):** Reflecting $\mathrm{oneExtSeries}(\kappa, p_0)$ directly fixes $D_i(p_0) = \mathrm{trace}(p_0, \kappa, \beta_i(p_0))$ under $s = p_1(q_N)$ for every $i \in \omega^V$, and proves $V_{\kappa+5} \not\subseteq \mathrm{OD}(V_{\kappa+1})$.
- **Direct Witness Reflection (`p₀` itself):** Reflecting $p_0$ and stabilizing $(H_0 + 2, \kappa)$ under $s = p_1(q_N)$ gives $s(p_0) = p_0$, $s(\kappa) = \kappa$, and $s(V_{H_0+2}) = V_{H_0+2}$, so $s$ fixes every seed $\beta_i(p_0)$ and every ultrafilter $D_i(p_0)$ by `omega_induction` (`IsTraceIn` + `SmallTests κ s`).
- In both repairs, $s(D_i(p_0)) = D_i(p_0)$ implies $\forall Z \subseteq \kappa,\ Z \in D_i(p_0) \iff s(Z) \in D_i(p_0)$. Combined with $A_{q_N} \triangle \mathrm{liftFun}(\kappa, q_N, A_{q_N}) = \mathrm{movedSet}(q_N, \kappa)$ (`flipSet_symDiff_eq_movedSet_selfLiftFixed`) and `Wave51Gen158T2.flipset_annihilates_moved_mem`, this forces $\mathrm{movedSet}(q_N, \kappa) \notin D_i(p_0)$ for all $i \in \omega^V$, triggering `no_1extendible_singleSeq_pass` (`⊢ False`).

## Audit 3 — Exact `app (app p₁ q_N) Z = liftFun κ q_N Z` Verification (Zero Continuity Assumption)

- Inspected `OneExtendibleCliff.lean` line 886: `liftFun κ q A := un (repl κ (fun ξ => app q (cap A ξ)))`.
- When $s := p_1(q_N)$ satisfies $s(\kappa) = \kappa$, for every $Z \subseteq \kappa$:
  - $s(Z) \subseteq s(\kappa) = \kappa$; for any $x \in s(Z)$, $\xi := \mathrm{succ}(x) \in \kappa$ (as $\kappa$ is limit) and $x \in \mathrm{succ}(x) \subseteq q_N(\mathrm{succ}(x)) = s(\mathrm{succ}(x))$, so `cap`-preservation yields $x \in s(Z) \cap s(\mathrm{succ}(x)) = s(Z \cap \mathrm{succ}(x)) = q_N(Z \cap \mathrm{succ}(x))$.
  - Conversely, $x \in q_N(Z \cap \xi) = s(Z \cap \xi) \subseteq s(Z)$.
- Formalized in `Wave51Gen158T2.app_s_eq_liftFun_pointwise` and `Bk.pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa`: matches `liftFun κ q_N Z` **100% identically** with **zero** extra continuity hypothesis.
