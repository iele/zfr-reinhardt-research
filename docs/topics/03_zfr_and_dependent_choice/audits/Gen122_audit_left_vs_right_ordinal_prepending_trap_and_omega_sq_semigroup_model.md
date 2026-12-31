# Wave 43 Gen-122 — Role B Adversarial Prosecutor: Left-vs-Right Ordinal-Prepending Trap ($1 + \alpha$ vs. $\alpha + 1$) & Constructive $(\omega^2, +)$ Model (`LW-375`, `v2.17.0-gen122` · 55th Adversarial Audit Report)

**Target:** Top-Ceiling B (`ZFR + λ-DC`) — prosecuting the bogus "3-line disproof of `ZFR`" claiming $j_0(\kappa_\alpha) = \kappa_{j_0(\alpha) + 1}$.
**Lean 4 Kernel Certificate:** `Gen122RoleBCores.lean` (`namespace Wave43Gen122`, 148 lines, 0 imports, 0 axioms).

---

## Summary of the False-Kill Trap

1. At finite stages $n < \omega$, $j_0(\kappa_n) = \kappa_{n+1}$.
2. **False inference:** *"Extending by elementarity gives $j_0(\kappa_\alpha) = \kappa_{j_0(\alpha) + 1}$; setting $\alpha = \omega$ yields $\lambda = j_0(\kappa_\omega) = \kappa_{\omega + 1} > \kappa_\omega = \lambda \implies \mathrm{False}$."*
3. **True law:** $j_0 : (V, j_0) \prec (V, j_1)$ takes `1` step first ($M_0 \to M_1$) and then $\beta = j_0(\alpha)$ steps ($M_1 \to M_{1 + \beta}$), which is **left ordinal addition** $j_0(\kappa_\alpha) = \kappa_{1 + j_0(\alpha)}$. On finite $n < \omega$, $1 + n = n + 1$ hides the non-commutativity; at $\beta = \omega$ (and every $\beta \ge \omega$), $1 + \omega = \omega$ absorbs on the left while $\omega < \omega + 1$, so $j_0(\kappa_\omega) = \kappa_{1 + \omega} = \kappa_\omega = \lambda$ is completely consistent.

---

## Formalized Results (`Wave43Gen122`)

Built from scratch on the closed exact ordinal carrier `t2_OrdSq` ($\omega^2$, `mk a b` $= \omega \cdot a + b$) using only pure recursive `Nat` helpers (`t2_nat_add_assoc`, `t2_nat_one_add`, `t2_nat_zero_add`):

1. **`t2_addSq_assoc`:** Exact semigroup associativity of non-commutative ordinal addition on all of $\omega^2$.
2. **`t2_one_add_fin_eq_fin_add_one`:** On finite ordinals $n < \omega$, $1 + n = n + 1$ (explaining why finite stages mask left-vs-right).
3. **`t2_one_add_inf_absorbs` & `t2_one_add_omega`:** Left absorption $1 + (\omega(c+1) + b) = \omega(c+1) + b$; in particular $1 + \omega = \omega$.
4. **`t2_inf_add_one_strict` & `t2_one_add_omega_ne_omega_add_one`:** Right strictness $\omega(c+1) + b < (\omega(c+1) + b) + 1$; hence $1 + \omega \neq \omega + 1$.
5. **`t2_tower_shift_law_consistent_vs_right_append_contra`:** For any strictly increasing $\kappa$ and $j_0$ fixing $\omega$ and $\kappa(\omega)$, the left-prepended law $j_0(\kappa(\omega)) = \kappa(1 + j_0(\omega))$ holds cleanly, whereas the right-appended law $j_0(\kappa(\omega)) = \kappa(j_0(\omega) + 1)$ yields `False`.
6. **`t2_gen122_roleB_master_synthesis`:** Master bundle of Theorems 1–5.

---

## Verification Receipt (`Gen122RoleBCores.lean`)

| Check | Command / Scope | Result |
|---|---|---|
| Compile | `lean -DwarningAsError=true -o Gen122RoleBCores.olean Gen122RoleBCores.lean` (`v4.36.0`) | Exit `0` (0 warnings, 0 errors) |
| Axiom Audit | `Lean.collectAxioms` via `CoreM` (`withEnv`) across `env.constants.map₁` & `map₂` for `Wave43Gen122.*` | `AUDIT map1=40 map2=0 total=40 bad=0` |
| Kernel Check | `leanchecker Gen122RoleBCores` | `LEANCHECKER OK` (exit `0`) |
| Cleanup | Temporary `_audit_gen122.lean` and `Gen122RoleBCores.olean` removed | Done |
| Line Count | `wc -l Gen122RoleBCores.lean` | `148` lines |

**UNVERIFIED / GAPS:** None. All 40 declarations in `Wave43Gen122` are kernel-verified with zero axioms.
