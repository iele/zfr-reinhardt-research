# 61st Adversarial Audit Report (`LW-393`, Wave 45 Gen-128, `v2.23.0-gen128`)

**Role B:** Adversarial Prosecutor & Countermodeler (Campaign 4 Round 1 — Top-Ceiling C: `ZF + rBC(λ) + DC_ω`)  
**Target:** Dual sub-ceiling false-refutation traps attempting to extract a single Call #2 witness $q_* \in E_\tau(\delta)$ fixing $A_s^* = \{\gamma_k : k < \omega\}$ from the `DC_ω` countable team $\langle q_m : m < \omega \rangle$.  
**Verdict:** **Dual False-Refutation Trap REFUTED** — neither pointwise limits nor $\omega$-ultraproducts yield a single standard endomorphism $q_* : V_\tau \prec V_\tau$ fixing $A_s^*$.

---

## 1. Autopsy (A): Pointwise-Limit / Ascending-Crit Identity-Collapse Dichotomy at $\delta = \lambda_{\min}$ ($\operatorname{cf}(\lambda_{\min}) = \omega$)

**Deceptive claim:**  
Since `DC_ω` selects $\langle q_m : m < \omega \rangle \in E_\tau(\delta)^\omega$ with $q_m(\gamma_k) = \gamma_k$ for all $m \ge k$, taking a pointwise limit $q_\infty$ allegedly yields a nontrivial embedding with $\operatorname{crit}(q_\infty) < \delta$ fixing all of $A_s^*$.

**Exact dichotomy & refutation:**
- **(A1) Ascending-Crit Regime ($\operatorname{crit}(q_m) \to \infty$, modeling $\operatorname{crit}(q_m) \nearrow \lambda_{\min}$):**  
  For our explicit strictly increasing family `t2_ascMap m x` ($\operatorname{crit} = m$, fixing $[0, m)$ and shifting $x \ge m$ by $+1$), every $x$ satisfies `t2_ascMap m x = x` for all $m \ge x + 1$. Thus the pointwise limit collapses identically to $\operatorname{id}$ below $\delta$ (`t2_ascMap_pointwise_id_collapse`, `t2_ascMap_no_nontrivial_pointwise_limit`), losing $\operatorname{crit} < \delta$.
- **(A2) Bounded-Crit Regime ($\operatorname{crit}(q_m) = c_0$ fixed while horizon $N(q_m) > m$ grows):**  
  Whenever $q_m(c_0)$ must climb cofinally to evade expanding prefix constraints (`∀ m, m < q m c_0`, modeled by `t2_bndMap c0 m`), `m ↦ q m c_0` has **no** eventually constant value (`t2_cofinal_no_pointwise_limit`, `t2_bndMap_no_pointwise_limit`), destroying pointwise convergence at $c_0$.

---

## 2. Autopsy (B): The $\omega$-Ultraproduct $\omega$-Nonstandardness / Ill-Foundedness Barrier

**Deceptive claim:**  
Taking $q_D := \prod_{m<\omega} q_m / D$ modulo a cofinite-extending filter/ultrafilter $D$ on $\omega$ ensures $[m \mapsto q_m(\gamma_k)]_D = \gamma_k$ for every standard $k < \omega$ while $[m \mapsto \operatorname{crit}(q_m)]_D < [m \mapsto \delta]_D$, allegedly firing Call #2.

**Autopsy (Pure-`ZF` Ill-Foundedness Proof):**  
For **any** upward-closed filter $D$ on $\mathbb{N}$ containing all cofinite tails $[k, \infty)$:
1. $D$ agrees on every standard target (`t2_filter_agrees_on_standard_targets`).
2. The diagonal class $[\operatorname{id}]_D$ strictly dominates every standard $[\operatorname{const}_n]_D$ (`t2_diag_dominates_all_standard`).
3. The sequence $f_r(m) := m - r$ (`t2_descChain r m = t2_sub m r`) forms an **infinite strictly $D$-descending chain**: $\forall r,\ D(\{m : f_{r+1}(m) < f_r(m)\})$ (`t2_diag_infinite_descending_chain`).
4. Standard $\mathbb{N}$ admits no infinite strictly descending chain (`t2_no_standard_desc_chain`), so the target $\omega$-sort of the $D$-ultraproduct is strictly **$\omega$-nonstandard / ill-founded**—it is not isomorphic to standard $V_\tau$ and cannot feed `TwoMaps.localWitness`.

---

## 3. Constructive Zero-Axiom Kernel (`Wave45Gen128`)

In `lean/standalone_cores/Wave45Gen128Cores.lean` (zero imports, zero axioms `[]`, all declarations `t2_`-prefixed):

| Component | Key Declarations | Role in Autopsy |
|---|---|---|
| Structural `Nat` helpers | `t2_pred`, `t2_sub`, `t2_ltB`, `t2_ltB_irrefl`, `t2_ltB_of_lt`, `t2_ltB_false_of_le`, `t2_sub_add_cancel`, `t2_sub_succ_lt` | Zero `Nat.sub`/`Nat.mod`/`propext` |
| (A1) Ascending-crit collapse | `t2_ascMap`, `t2_ascMap_nontrivial`, `t2_ascMap_fixes_below`, `t2_ascMap_shifts_ge`, `t2_ascMap_strictMono`, `t2_ascMap_pointwise_id_collapse`, `t2_ascMap_no_nontrivial_pointwise_limit` | Proves pointwise limit is `id` |
| (A2) Bounded-crit escape | `t2_bndMap`, `t2_bndMap_fixes_below`, `t2_bndMap_cofinal_at_crit`, `t2_cofinal_no_pointwise_limit`, `t2_bndMap_no_pointwise_limit` | Proves no pointwise limit at `c_0` |
| (B) Ultraproduct ill-foundedness | `t2_filter_agrees_on_standard_targets`, `t2_diag_dominates_all_standard`, `t2_descChain`, `t2_diag_infinite_descending_chain`, `t2_no_standard_desc_chain`, `t2_gen128_roleB_master_synthesis` | Proves strict $\omega$-nonstandardness & infinite descent |

---

## 4. Verification Contract

- Checked with `lean -DwarningAsError=true`, `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` (`bad=0`), and `leanchecker`.
- Temporary `_audit_gen128.lean` and `Gen128RoleBCores.olean` deleted after verification.
