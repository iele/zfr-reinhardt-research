# Wave 37 Gen-92 — Track 3 (`LW-286`, `v1.87.0-gen92`)

**Mode:** Fast-Track Zero-Axiom Mode (`极速攻坚模式`) + Backward Contradiction Targeting (`反向反证已知纯ZF定理制造矛盾`)  
**Formalization:** `Gen92Track3Cores.lean` (standalone Lean 4 `v4.36.0`, zero imports, `namespace Wave37Gen92`, all identifiers `t3_`-prefixed, `[]` axioms across `total=64, bad=0`).

---

## 1. Unconditional Zero-`DC` Regularity `cf^{HOD(V_{λ_min})}(λ_min) = λ_min`

In pure `ZF + 0-proto-rBC` (with **no** `DC` and **no** cofinal-tower assumption):

Let $\lambda_{\min}$ be the least $0$-proto rank-Berkeley cardinal. By `LW-283`, $\lambda_{\min}$ is automatically a limit ordinal and satisfies full cofinal-critical-point $\mathrm{rBC}(\lambda_{\min})$ in zero `DC`.

### 6-Line Failure-Rank Replacement + Reflection Proof

Fix any ordinal $\theta < \lambda_{\min}$ and parameter $u \in V_{\lambda_{\min}}$ with $\beta_u := \mathrm{rk}(u) < \lambda_{\min}$. Suppose for contradiction that there exists a cofinal map $\pi^* : \theta \to \lambda_{\min}$ lying in $\mathrm{OD}_u$ (take the $<_{\mathrm{OD}(u)}$-least such $\pi^*$, which is $0$-definable from $(u, \theta)$ since $\lambda_{\min}$ is $0$-definable).

1. **Least failure rank below $\lambda_{\min}$:** For every $\xi < \theta$, $\pi^*(\xi) < \lambda_{\min}$. By minimality of $\lambda_{\min}$, $\pi^*(\xi)$ is not $0$-proto-rBC, so it has a canonically $0$-definable least failure rank $\alpha^*(\xi) > \pi^*(\xi)$ admitting no elementary embedding $j : V_{\alpha^*(\xi)} \prec V_{\alpha^*(\xi)}$ with $\mathrm{crit}(j) < \pi^*(\xi)$.
2. **Pure-`ZF` Replacement:** Applying Replacement to $\xi \mapsto \alpha^*(\xi)$ on $\theta$, the supremum $\eta_0 := \sup_{\xi < \theta} \alpha^*(\xi)$ exists.
3. **Reflection rank:** Pick a reflected rank $\eta > \max(\lambda_{\min}, \eta_0)$ so that $\lambda_{\min} < \eta$ and $\alpha^*(\xi) < \eta$ for all $\xi < \theta$.
4. **Full `rBC` embedding above $\max(\beta_u, \theta)$:** Since $\lambda_{\min}$ is a limit ordinal, $\beta_* := \max(\beta_u, \theta) < \lambda_{\min}$. By `LW-283`, there exists $k : V_\eta \prec V_\eta$ with $\max(\beta_u, \theta) < \mathrm{crit}(k) < \lambda_{\min}$.
5. **Pointwise fixing by elementarity:** Since $\mathrm{crit}(k) > \max(\beta_u, \theta)$, $k(u) = u$, $k(\theta) = \theta$, and $k(\xi) = \xi$ for every $\xi < \theta$. By elementarity, $k(\lambda_{\min}) = \lambda_{\min}$, $k(\pi^*) = \pi^*$, and $k(\alpha^*) = \alpha^*$; hence $k(\pi^*(\xi)) = \pi^*(\xi)$ and $k(\alpha^*(\xi)) = \alpha^*(\xi)$ for all $\xi < \theta$.
6. **Restriction contradiction:** By cofinality of $\pi^*$ at $\mathrm{crit}(k) < \lambda_{\min}$, pick $\xi_* < \theta$ with $\mathrm{crit}(k) < \pi^*(\xi_*) < \lambda_{\min}$. Restricting $k$ to $V_{\alpha^*(\xi_*)}$ (using $\alpha^*(\xi_*) < \eta$ and $k(\alpha^*(\xi_*)) = \alpha^*(\xi_*)$) gives an elementary embedding on $V_{\alpha^*(\xi_*)}$ with critical point $\mathrm{crit}(k) < \pi^*(\xi_*)$, contradicting the definition of $\alpha^*(\xi_*)$.

### Immediate Zero-`DC` Corollaries
- `cf^{HOD(V_{λ_min})}(λ_min) = λ_min` unconditionally in `ZF + 0-proto-rBC`.
- `ZF + 0-proto-rBC + (cf(λ_min) < λ_min) + (V = HOD(V_{λ_min}) ∨ V = L(V_{λ_min})) ⊢ False`.

---

## 2. Local Powerset-Rank Expulsion Drop (`V_{λ̃+2} → P(λ̃) ⊆ V_{λ̃+1}`) & Local Regularity

For any single `rBC` embedding $h_0$ with critical-tower supremum $\tilde{\lambda} = \sup_n \kappa_n(h_0) \le \lambda_{\min}$ and Laver iterates $h_0^{(d)}$ (with $\mathrm{crit}(h_0^{(d)}) = \kappa_d$ and $h_0^{(d)}(\kappa_d) = \kappa_{d+1}$):

- **(a) Tail-set expulsion down to $\mathcal{P}(\tilde{\lambda}) \subseteq V_{\tilde{\lambda}+1}$:**
  - For every $S \in [K_{h_0}]_{\mathrm{fin}} \subseteq \mathcal{P}(\tilde{\lambda})$ (so $\exists N_S, \forall d \ge N_S, \kappa_d \in S$), we have $\kappa_d \in S \setminus h_0^{(d)}(S)$ for all $d \ge N_S$.
  - If $S \in \mathrm{OD}_{\tilde{\lambda}, [K_{h_0}]_{\mathrm{fin}}}(V_{\tilde{\lambda}})$, then $h_0^{(d)}(S) = S$ for all sufficiently large $d$, contradicting $\kappa_d \in S \setminus h_0^{(d)}(S)$.
  - Hence $[K_{h_0}]_{\mathrm{fin}} \cap \mathrm{OD}_{\tilde{\lambda}, [K_{h_0}]_{\mathrm{fin}}}(V_{\tilde{\lambda}}) = \emptyset$, $K_{h_0} \notin \mathrm{OD}_{\tilde{\lambda}}(V_{\tilde{\lambda}})$, and $\mathcal{P}(\tilde{\lambda}) \nsubseteq \mathrm{OD}_{\tilde{\lambda}}(V_{\tilde{\lambda}})$, dropping `LW-280`'s expulsion rank from $V_{\tilde{\lambda}+2}$ down to $\mathcal{P}(\tilde{\lambda}) \subseteq V_{\tilde{\lambda}+1}$.

- **(b) Local $\mathrm{OD}_{\tilde{\lambda}}(V_{\tilde{\lambda}})$ regularity vs. $\omega$-cofinality in $V$:**
  - For every $\theta < \tilde{\lambda}$ and $u \in V_{\tilde{\lambda}}$, if $\pi : \theta \to \tilde{\lambda}$ is cofinal and in $\mathrm{OD}_{\tilde{\lambda}, u}(V_{\tilde{\lambda}})$, pick $n_0$ with $\max(\mathrm{rk}(u), \theta) < \kappa_{n_0} < \tilde{\lambda}$.
  - By cofinality of $\pi$ at $\kappa_{n_0}$, choose $\xi_* < \theta$ with $\kappa_{n_0} < \pi(\xi_*) < \tilde{\lambda}$.
  - Since $(\kappa_n)$ is cofinal in $\tilde{\lambda}$, pick $d \ge n_0$ with $\kappa_d \le \pi(\xi_*) < \kappa_{d+1}$.
  - Because $d \ge n_0$, $\max(\mathrm{rk}(u), \theta) < \kappa_d$, so $h_0^{(d)}$ fixes $\pi$ and $\xi_*$ pointwise while $\pi(\xi_*)$ lies in the critical gap $[\kappa_d, \kappa_{d+1})$ — contradiction.
  - Therefore $\forall \theta < \tilde{\lambda}, C_\theta(\tilde{\lambda}) \cap \mathrm{OD}_{\tilde{\lambda}}(V_{\tilde{\lambda}}) = \emptyset$, giving $\mathrm{cf}^{\mathrm{HOD}_{\tilde{\lambda}}(V_{\tilde{\lambda}})}(\tilde{\lambda}) = \tilde{\lambda}$ while $\mathrm{cf}^V(\tilde{\lambda}) = \omega$ (witnessed by $\kappa : \mathbb{N} \to \tilde{\lambda}$).

---

## 3. Lean 4 Public Theorems (`Gen92Track3Cores.lean`)

| # | Lean Identifier | Statement / Role |
|---|---|---|
| 1 | `Wave37Gen92.t3_no_cofinal_map_in_OD_u` | No cofinal `π : θ → λ_min` (`θ < λ_min`) lies in `OD_u` for `u ∈ V_{λ_min}` |
| 2 | `Wave37Gen92.t3_cf_HOD_V_lam_min_eq_lam_min` | `cf^{HOD(V_{λ_min})}(λ_min) = λ_min` (zero `DC`, no tower hypothesis) |
| 3 | `Wave37Gen92.t3_refute_singular_lam_min_under_HOD_or_L` | `ZF + 0-proto-rBC + (cf(λ_min) < λ_min) + (V = HOD(V_{λ_min}) ∨ V = L(V_{λ_min})) ⊢ False` |
| 4 | `Wave37Gen92.t3_tail_set_disjoint_from_OD` | `κ_d ∈ S \ h_0^{(d)}(S)` for `d ≥ N_S`, hence `[K_{h_0}]_fin ∩ OD_{λ̃, [K_{h_0}]_fin}(V_{λ̃}) = ∅` |
| 5 | `Wave37Gen92.t3_K_h0_not_in_OD` | `K_{h_0} ∉ OD_{λ̃}(V_{λ̃})` |
| 6 | `Wave37Gen92.t3_powerset_not_subset_OD` | `P(λ̃) ⊈ OD_{λ̃}(V_{λ̃})` (rank drop from `V_{λ̃+2}` to `P(λ̃) ⊆ V_{λ̃+1}`) |
| 7 | `Wave37Gen92.t3_no_cofinal_map_in_OD_lam_tilde` | `∀ θ < λ̃, C_θ(λ̃) ∩ OD_{λ̃}(V_{λ̃}) = ∅` |
| 8 | `Wave37Gen92.t3_local_regularity_and_omega_cf_dichotomy` | `cf^{HOD_{λ̃}(V_{λ̃})}(λ̃) = λ̃` alongside `cf^V(λ̃) = ω` |

---

## 4. Verification Summary

- `lean -DwarningAsError=true -o Gen92Track3Cores.olean Gen92Track3Cores.lean`: exit `0` (`LEAN_OK`, zero warnings, zero errors)
- `leanchecker Gen92Track3Cores`: exit `0` (`LEANCHECKER_OK`)
- `Lean.collectAxioms` audit over both `env.constants.map₁` and `env.constants.map₂`: `SUMMARY: total=64 bad=0` (every declaration in `Wave37Gen92` has axiom list `[]`)
- Hygiene: standalone file, zero imports, zero `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `#print axioms`, or forbidden `Nat` lemmas; `set_option genInjectivity false in` placed immediately above both `inductive` declarations.
