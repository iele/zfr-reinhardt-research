# Wave 42 Gen-120 — Role B Adversarial Prosecutor: The 1-Step Lag Barrier & Non-Surjective Boolean-Ultrafilter Countermodel (`LW-369`, `v2.15.0-gen120` · 53rd Adversarial Audit Report)

**Target:** Layer 3 of `ZF + 1-ext(κ) + TR(κ)` — prosecuting the false-kill trap $s(\beta_{N+1}) = \beta_{N+1} \implies? s(D_{N+1}) = D_{N+1}$.
**Lean 4 Kernel Certificate:** `Gen120RoleBCores.lean` (`namespace Wave42Gen120`, 202 lines, 0 imports, 0 axioms).

---

## Summary of the False-Kill Trap (The 1-Step Lag Barrier)

When $s = p(q_{M_N}) : V_H \prec V_H$ fixes $\beta_{N+1} = p(g)(\beta_0, \dots, \beta_N)$, the algebraic identity $p(s(A)) = s^+(p(A))$ combined with elementarity of $s$ on $D_{N+1}$ proves:
$$\forall A \subseteq \kappa,\qquad s(A) \in s(D_{N+1}) \;\Longleftrightarrow\; s(A) \in D_{N+1}.$$
**Why this does NOT imply $s(D_{N+1}) = D_{N+1}$:** Since $\operatorname{crit}(s) < \kappa$, the endomorphism $s \upharpoonright \mathcal{P}(\kappa) : \mathcal{P}(\kappa) \to \mathcal{P}(\kappa)$ is **injective but NOT surjective**. Agreement on $\operatorname{ran}(s \upharpoonright \mathcal{P}(\kappa)) \subsetneq \mathcal{P}(\kappa)$ only gives $D_{N+1} \le_{KW} s(D_{N+1})$, allowing $\beta_{N+2} = \rho_\kappa(D_{N+1}) < \rho_\kappa(s(D_{N+1})) = s(\beta_{N+2})$ and $s(D_{N+1}) \neq D_{N+1}$.

---

## Three Formalized Parts (`Wave42Gen120`)

### Part 1 — Genuine Algebraic Subalgebra-Agreement (`t2_fixed_seed_forces_image_subalgebra_agreement`)
From `p_act (s_set A) = s_top (p_act A)`, elementarity of `s`, and `s_ord β = β`, proves:
1. $\forall A \subseteq \kappa,\; A \in D \leftrightarrow s(A) \in D$ (invariance under $s_{\mathrm{set}}$, i.e. $\mathrm{Fix}_\kappa(s) \in D$), and
2. $\forall A \subseteq \kappa,\; s(A) \in s(D) \leftrightarrow s(A) \in D$ (exact agreement on $\operatorname{ran}(s_{\mathrm{set}})$).

### Part 2 — Constructive Boolean-Ultrafilter Countermodel (`t2_boolean_ultrafilter_subalgebra_agreement_countermodel`)
Built from scratch on `Nat` with zero `Classical`, zero `funext`, zero `propext`:
- `t2_half` / `t2_double` with right-inverse `t2_half_double : ∀ k, t2_half (t2_double k) = k`.
- `t2_sigma A n := A (t2_half n)` is a pointwise-injective (`t2_sigma_inj_pointwise`) Boolean-algebra homomorphism preserving `False`, `True`, `∧`, `∨`, and `→ False` (`t2_sigma_false`, `t2_sigma_true`, `t2_sigma_inter`, `t2_sigma_union`, `t2_sigma_compl`), yet **NOT surjective** (`t2_sigma_not_surj`, missed by `t2_E0 := fun n => n = 0`).
- `t2_uf0` and `t2_uf1` are both proper constructive Boolean ultrafilters (`t2_is_boolean_uf`, `t2_uf0_is_boolean_uf`, `t2_uf1_is_boolean_uf`).
- They agree identically on all of $\operatorname{ran}(t2\_sigma)$ (`∀ A, t2_uf1 (t2_sigma A) ↔ t2_uf0 (t2_sigma A)`), **yet disagree on `t2_E0`** (`t2_uf0 t2_E0` holds while `t2_uf1 t2_E0 → False`), refuting equality of ultrafilters.

### Part 3 — Exact 1-Step Lag Criterion (`t2_one_step_lag_rank_eq_criterion`)
Under $D \le_{KW} s(D)$, $\rho(s(D)) = s_{\mathrm{ord}}(\rho(D))$, and Ketonen rank uniqueness:
$$s(D) = D \;\Longleftrightarrow\; s_{\mathrm{ord}}(\rho(D)) = \rho(D) \quad\big(\text{i.e. } s(\beta_{N+2}) = \beta_{N+2}\big).$$

---

## Verification Receipt (`Gen120RoleBCores.lean`)

| Check | Command / Scope | Result |
|---|---|---|
| Compile | `lean -DwarningAsError=true -o Gen120RoleBCores.olean Gen120RoleBCores.lean` (`v4.36.0`) | Exit `0` (0 warnings, 0 errors) |
| Axiom Audit | `Lean.collectAxioms` via `CoreM` (`withEnv`) across `env.constants.map₁` & `map₂` for `Wave42Gen120.*` | `AUDIT map1=32 map2=0 total=32 bad=0` |
| Kernel Check | `leanchecker Gen120RoleBCores` | `LEANCHECKER OK` (exit `0`) |
| Cleanup | Temporary `_audit_gen120.lean` and `Gen120RoleBCores.olean` removed | Done |
| Line Count | `wc -l Gen120RoleBCores.lean` | `202` lines |

**UNVERIFIED / GAPS:** None. All 32 declarations in `Wave42Gen120` are kernel-verified with zero axioms.
