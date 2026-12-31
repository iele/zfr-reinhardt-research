# 62nd Adversarial Audit Report (`LW-396`, Wave 45 Gen-129, `v2.24.0-gen129`)

**Role B:** Adversarial Prosecutor & Countermodeler (Campaign 4 Round 2 — Top-Ceiling C: `ZF + rBC(λ) + DC_ω`)  
**Target:** Naive Laver horizon bound $N(q_1 \cdot q_2) \le \max(N(q_1), N(q_2))$ vs. composition semigroup bound $N(q_2 \circ q_1) = \min(N_1, N_2)$.  
**Verdict:** **Naive Laver Bound REFUTED** — Laver left-application `q_1 · q_2` can **strictly jump** $N(q_1 \cdot q_2) > \max(N_1, N_2)$, **even while staying strictly inside $E_\tau(\delta)$**. Per-word finiteness ($N(w) < \omega$ for each individual word $w \in \langle F \rangle_{(\circ, \cdot)} \cap E_\tau(\delta)$) still holds.

---

## 1. Autopsy (A): Explicit `Nat` Laver Horizon-Jump Witness

On `Nat` with target sequence `t2_gamma k := k + 3` (`γ_0 = 3`, `γ_1 = 4`):
- `t2_q1`: fixes `0`, shifts `x ≥ 1` by `+1` ($\operatorname{crit} = 1$, $q_1(3) = 4 \neq 3 \implies N(q_1) = 0$).
- `t2_q2`: fixes `0, 1, 2`, shifts `x ≥ 3` by `+1` ($\operatorname{crit} = 3$, $q_2(3) = 4 \neq 3 \implies N(q_2) = 0$).
- `t2_app12`: fixes `0, 1, 2, 3`, shifts `x ≥ 4` by `+1` ($\operatorname{crit} = 4$, $q_1 \cdot q_2(3) = 3$ and $q_1 \cdot q_2(4) = 5 \neq 4 \implies N(q_1 \cdot q_2) = 1$).

All three maps are strictly increasing and inflationary, satisfy the exact Laver identity
$$\forall x \in \mathbb{N},\quad q_1(q_2(x)) = (q_1 \cdot q_2)(q_1(x)),$$
and satisfy $N(q_1 \cdot q_2) = 1 > 0 = \max(N(q_1), N(q_2))$. Notice $\operatorname{crit}(q_1 \cdot q_2) = 4 = q_1(3) > 3 = \gamma_0$ (critical-point ejection when $\delta = 2 < \gamma_0$).

---

## 2. Autopsy (B): `Nat × Nat` ($\omega \cdot 2$) Horizon Jump Strictly Inside $E_\tau(\delta)$

Using lexicographic order `t2_lexLt` on `Nat × Nat` with $\delta := (1, 0)$, $\alpha := (1, 1) \in (\delta, \gamma_0)$, and $\gamma_k := (1, k + 2)$:
- `t2_Q1`: shifts $(0, n) \mapsto (0, n+1)$, fixes $\delta = (1, 0)$, shifts $(1, n+1) \mapsto (1, n+2)$ ($\operatorname{crit}(Q_1) = (0, 0) < \delta$, $Q_1(\alpha) = \gamma_0$, $N(Q_1) = 0$).
- `t2_Q2`: shifts $(0, n) \mapsto (0, n+1)$, fixes $\delta = (1, 0)$ and $\alpha = (1, 1)$, shifts $(1, n+2) \mapsto (1, n+3)$ ($\operatorname{crit}(Q_2) = (0, 0) < \delta$, $N(Q_2) = 0$).
- `t2_App12`: fixes $(0, 0)$, shifts $(0, n+1) \mapsto (0, n+2)$, fixes $\delta = (1, 0)$, $(1, 1)$, and $\gamma_0 = (1, 2)$, shifts $(1, n+3) \mapsto (1, n+4)$ ($\operatorname{crit}(Q_1 \cdot Q_2) = (0, 1) < \delta$, $N(Q_1 \cdot Q_2) = 1$).

All three maps are strictly increasing under `t2_lexLt`, stay strictly inside $E_\tau(\delta)$ (`crit < δ` and `f(δ) = δ`), satisfy $\forall p,\ Q_1(Q_2(p)) = (Q_1 \cdot Q_2)(Q_1(p))$, and prove:
1. $N(Q_1 \cdot Q_2) = 1 > 0 = \max(N(Q_1), N(Q_2))$ (`t2_naive_laver_bound_refuted`).
2. Contrast with composition: $(Q_2 \circ Q_1)(\gamma_0) = (1, 4) \neq \gamma_0$, confirming $N(Q_2 \circ Q_1) = 0 = \min(N_1, N_2)$ (`t2_comp_misses_gamma2_0`).
3. Per-word finiteness remains intact: if every individual word $w \in \langle F \rangle_{(\circ, \cdot)} \cap E_\tau(\delta)$ has finite survival horizon, no single word fixes all $\gamma_k$ (`t2_single_word_finite_horizon_safe`).

---

## 3. Constructive Zero-Axiom Kernel (`Wave45Gen129`)

In `lean/standalone_cores/Wave45Gen129Cores.lean` (zero imports, zero axioms `[]`, all declarations `t2_`-prefixed):

| Component | Key Declarations | Role in Autopsy |
|---|---|---|
| (A) `Nat` Laver jump | `t2_gamma`, `t2_q1`, `t2_q2`, `t2_app12`, `t2_q1_infl`/`t2_q2_infl`/`t2_app12_infl`, `t2_q1_strictMono`/`t2_q2_strictMono`/`t2_app12_strictMono`, `t2_laver_nat`, `t2_q1_misses_gamma0`, `t2_q2_misses_gamma0`, `t2_app12_fixes_gamma0`, `t2_app12_misses_gamma1`, `t2_app12_crit_ejection` | Shows $N(q_1 \cdot q_2) = 1 > 0 = \max(N_1, N_2)$ with crit ejection |
| (B) `Nat × Nat` ($\omega \cdot 2$) jump in $E_\tau(\delta)$ | `t2_lexLt`, `t2_delta`, `t2_gamma2`, `t2_alpha`, `t2_Q1`, `t2_Q2`, `t2_App12`, `t2_laver_omega2`, `t2_Q1_strictMono`/`t2_Q2_strictMono`/`t2_App12_strictMono`, `t2_Q1_in_E`/`t2_Q2_in_E`/`t2_App12_in_E`, `t2_horizon_jump_mechanism` | Shows horizon jump persists even when $Q_1, Q_2, Q_1 \cdot Q_2 \in E_\tau(\delta)$ |
| Composition contrast & synthesis | `t2_comp_misses_gamma2_0`, `t2_naive_laver_bound_refuted`, `t2_single_word_finite_horizon_safe`, `t2_gen129_roleB_master_synthesis` | Contrasts $N(Q_2 \circ Q_1) = 0$ with $N(Q_1 \cdot Q_2) = 1$ |

---

## 4. Verification Contract

- Checked with `lean -DwarningAsError=true`, `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` (`bad=0`), and `leanchecker`.
- Temporary `_audit_gen129.lean` and `Gen129RoleBCores.olean` deleted after verification.
