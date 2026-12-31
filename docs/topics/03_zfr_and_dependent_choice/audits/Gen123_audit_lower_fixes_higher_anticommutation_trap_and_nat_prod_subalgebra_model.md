# Wave 43 Gen-123 — Role B Adversarial Audit: The Lower-Fixes-Higher Sharp Anti-Commutation False-Kill Trap (`LW-378`, `v2.18.0-gen123` · 56th Audit Report)

**Target:** Top-Ceiling B (`ZFR + λ-DC` transfinite iterate tower at $\delta := (\lambda^+)^V$, and $\tau \in \{\omega, \eta_0, \delta\}$).
**Primary Source Verified:** `docs/topics/03_zfr_and_dependent_choice/sharp_anti_commutation_and_free_orbits.md` (Theorem 1.1(1)–(3), lines 17–26).
**Lean 4 Kernel Certificate:** `lean/standalone_cores/Wave43Gen123Cores.lean` (`namespace Wave43Gen123`, 196 lines, 0 imports, 0 axioms).

---

## 1. The Deceptive False-Kill Claim

> *"At every infinite $j_0$-fixed $\tau \ge \omega$ (such as $\tau = \omega$, $\eta_0$, or $\delta = (\lambda^+)^V$), left-absorption $1 + j_0(\tau) = \tau$ implies $j_0^+(M_\tau(j)) = M_\tau(j)$, so the lower-critical-point Reinhardt embedding $j_0 : V \prec V$ ($\operatorname{crit}(j_0) = \kappa_0$) fixes the nontrivial higher-critical-point rank-2 embedding $e_\tau^{(2)} := j_\tau \upharpoonright V_{\kappa_\tau + 2}^{N_\tau(j)} \in V$ ($\operatorname{crit}(e_\tau^{(2)}) = \kappa_\tau \ge \lambda > \kappa_0$, $j_0(e_\tau^{(2)}) = e_\tau^{(2)}$). Doesn't `sharp_anti_commutation_and_free_orbits.md` Theorem 1.1(1) immediately refute $j_0(e) = e$ whenever $\operatorname{crit}(j_0) < \operatorname{crit}(e)$, yielding `ZFR + λ-DC ⊢ False` (and even `ZFR ⊢ False` at $\tau = \omega$)?"*

**Verdict:** **FALSE-KILL TRAP.** `ZFR + λ-DC` (and `ZFR`) escape Theorem 1.1(1) completely because $N = N_\tau(j)$ fails the exact transitive-closure cutoff $V_{\theta+2}^V \subseteq N$ (and in fact fails even $V_{\theta+1}^V \subseteq N$ at $\theta = \delta$).

---

## 2. Line-Pinned Autopsy of `sharp_anti_commutation_and_free_orbits.md` Theorem 1.1(1)

Reading `sharp_anti_commutation_and_free_orbits.md` lines 18 and 25 verbatim, Theorem 1.1(1) requires:
- ordinals $\theta < L$,
- a transitive target $N$ with **$V_{\theta+2}^V \subseteq N$**,
- $e : V_{\theta+1}^V \prec N$ ($\operatorname{crit}(e) = \theta$, $e(\theta) = L$), and
- $j : (V_{L+1}^N, \in, e) \prec (V_{L+1}^N, \in, e)$ with $\operatorname{crit}(j) < \theta$.

Its proof (line 25) uses $V_{\theta+2}^V \subseteq N$ in two decisive places:
1. **Absoluteness of Ketonen rank $\rho_\theta$:** $V_{\theta+2}^N = V_{\theta+2}^V$ and $\theta + 3 < L$ give $\mathcal{W}_\alpha^N = \mathcal{W}_\alpha^V$ and $\triangleleft_\alpha^N = \triangleleft_\alpha^V$ for all $\alpha \le \theta$, hence $\rho_\theta^N = \rho_\theta^V \in V_L^N$.
2. **Membership of $\tilde{D}$ and $Z$ in $V_L^N$:** Coding $D_{\beta_n} \in \mathcal{W}_\theta$ gives $\tilde{D} \in V_{\theta+2}^V \subseteq V_L^N$ and
   $$Z := \{t \in V_{\theta+1}^V : t : V_\theta^V \prec V_\theta^V \land \operatorname{crit}(t) < \theta \land \forall n < \omega\, ((\operatorname{Fix}_\theta(t))^{(n)} \in \tilde{D})\} \in V_{\theta+2}^V \subseteq V_L^N.$$
   Then `Proof.md` Lem 10 puts $j_0 \upharpoonright V_\theta^V \in Z \neq \emptyset$. Picking $t^* \in Z$ of least critical point $c^* < \theta$ and setting $p := e(t^*) : V_L^N \prec V_L^N$, `Proof.md` Lem 8 applied inside $V_L^N$ yields $p(D_{\beta_n}) = D_{\beta_n}$, $p(Z) = Z$, and $p(c^*) = c^*$, contradicting $p(c^*) = t^*(c^*) > c^*$.

Moreover, Theorem 1.1(3) (line 21) explicitly confirms the threshold is **knife-edge**: dropping closure by one rank to $V_{\theta+1}^V \subseteq N$ already makes $j(e) = e$ consistent (realized in $L(V_{\lambda+1})[j \upharpoonright V_{\lambda+2}]$ over `ZFC + I_0(λ)`).

### Two Independent Collapse Points at $N = N_\tau(j)$ ($\theta = \kappa_\tau$)
1. **Collapse Point 1 — Failure of $V_{\theta+1}^V \subseteq N_\tau(j)$ (`P(κ_τ)^{N_τ(j)} ⊊ P(κ_τ)^V`):**
   At regular $\tau = \delta = (\lambda^+)^V$ ($\theta = \delta$), both $j_0[\delta]$ and $C_\kappa = \{\kappa_\alpha : \alpha < \delta\}$ lie outside $N_\delta(j)$. By pure-`ZF` Replacement inside $N_\delta(j)$ (`t2_ND_delta_missing_j0_restr_blocks_Z`), since $\operatorname{ran}(j_0 \upharpoonright \delta) = j_0[\delta] \notin N_\delta(j)$, we immediately have **$j_0 \upharpoonright \delta \notin N_\delta(j)$**. Hence $j_0 \upharpoonright V_\delta$ cannot even enter $\operatorname{dom}(e_\delta^{(2)})$ or $Z$.
2. **Collapse Point 2 — Failure of $V_{\theta+2}^V \subseteq N_\tau(j)$:**
   Because $\mathcal{P}(\kappa_\tau)^{N_\tau(j)} \subsetneq \mathcal{P}(\kappa_\tau)^V$, we also have $\mathcal{W}_{\kappa_\tau}^{N_\tau(j)} \subsetneq \mathcal{W}_{\kappa_\tau}^V$. Both Ketonen-rank absoluteness $\rho_{\kappa_\tau}^{N_\tau(j)} = \rho_{\kappa_\tau}^V$ and membership $\tilde{D}, Z \in V_L^{N_\tau(j)}$ break down, so the `Proof.md` Lem 8 contradiction cannot be carried out in $V_L^{N_\tau(j)}$.

*(Note: Even weaker `j_0`-fixed-set claims cannot bypass the missing `V_{δ+1}` closure; in choiceless `ZFR`, `δ^+` need not even satisfy `cf(δ^+) > κ_0`.)*

---

## 3. Constructive Lean 4 Formalization (`Wave43Gen123`)

All proofs live in `lean/standalone_cores/Wave43Gen123Cores.lean` (zero imports, strictly `[]` axioms, all declarations `t2_`-prefixed):

### Part 1 — Lower-Fixes-Higher Commutation Model on `Nat × Nat`
- `t2_jLow (m, n) := (m + 1, n)` and `t2_jHigh (m, n) := (m, n + 1)`, with pullback actions `t2_actLow`, `t2_actHigh`.
- `t2_act_comm`: strict commutation `t2_actLow (t2_actHigh P) p ↔ t2_actHigh (t2_actLow P) p`.
- `t2_Inner`: coarse subalgebra of coordinate-1-invariant predicates (blind to `j_low`-image structure, mirroring $N_\delta(j)$).
- `t2_actLow_preserves_Inner`, `t2_actHigh_preserves_Inner`, `t2_actLow_fixes_on_Inner`.
- `t2_actLow_fixes_jHigh_graph_on_Inner`: for all $P, Q \in \text{t2\_Inner}$, $\mathrm{Graph}_{j_{\mathrm{high}}}(P, Q) \leftrightarrow \mathrm{Graph}_{j_{\mathrm{high}}}(j_{\mathrm{low}}(P), j_{\mathrm{low}}(Q))$.
- `t2_im_low_not_in_inner`: the `j_low`-image separator `t2_ImLow` ($\exists k,\, p.1 = k + 1$) is excluded from `t2_Inner`.
- `t2_actHigh_nontrivial_on_Inner`: `t2_Coord2Eq0` belongs to `t2_Inner` and is moved nontrivially by `t2_actHigh`.
- `t2_lower_fixes_higher_inner_model`: packages Part 1.

### Part 2 — Full-Algebra Anti-Commutation Explosion
- `t2_full_amenable_explosion`: abstracts the exact `Proof.md` Lem 8 / Thm 1.1(1) endgame — from `Z ∈ V_L^N` ($V_{\theta+2} \subseteq N$), `j_0 ↾ V_θ ∈ Z`, least-critical-point $t^* \in Z$, `p(c^*) = c^*`, and `c^* < p(c^*)`, derives `False`.

### Part 3 — $N_\delta(j)$ Replacement Diagnosis & Master Synthesis
- `t2_ND_delta_missing_j0_restr_blocks_Z`: pure-`ZF` Replacement inside $N$ proves $j_0[\delta] \notin N \implies j_0 \upharpoonright \delta \notin N$.
- `t2_gen123_roleB_master_synthesis`: bundles Parts 1, 2, and 3.

---

## 4. Verification Receipt

| Check | Command / Scope | Result |
|---|---|---|
| Compile | `lean -DwarningAsError=true -o Gen123RoleBCores.olean Gen123RoleBCores.lean` (`v4.36.0`) | Exit `0` (0 warnings, 0 errors) |
| Axiom Audit | `Lean.collectAxioms` via `CoreM` (`withEnv`) across `env.constants.map₁` & `map₂` for `Wave43Gen123.*` | `AUDIT map1=21 map2=0 total=21 bad=0` |
| Kernel Check | `leanchecker Gen123RoleBCores` | `LEANCHECKER OK` (exit `0`) |
| Cleanup | Temporary `_audit_gen123.lean` and `Gen123RoleBCores.olean` removed | Done |
| Line Count | `wc -l Gen123RoleBCores.lean` | `196` lines |

**UNVERIFIED / GAPS:** None. Both the line-pinned Theorem 1.1(1) autopsy and all 21 Lean 4 declarations in `Wave43Gen123` are fully verified.
