# Wave 37 Gen-95 — Track 3 (`LW-295`, `v1.90.0-gen95`)

**Milestone:** Sextuple Grand Jubilee (`LW-295`: 295th Structural Lemma, 445th Research Note, 95th Gen, `v1.90.0`)  
**Mode:** Fast-Track Zero-Axiom Mode (`极速攻坚模式`) + Backward Contradiction Targeting (`反向反证已知纯ZF定理制造矛盾`)  
**Formalization:** `Gen95Track3Cores.lean` (standalone Lean 4 `v4.36.0`, zero imports, `namespace Wave37Gen95`, all identifiers `t3_`-prefixed, `[]` axioms across `total=59, bad=0`).

---

## 1. Pure `Acc.rec` Transfinite Hyper-`Θ`-Mahlo Hierarchy Up to Diagonal Degree `ξ = κ`

We define the transfinite hyper-`Θ`-Mahlo hierarchy by well-founded recursion on `Acc ltOrd ξ` (pure `Acc.rec` in `Prop`, zero nested inductives, zero axioms):
$$\mathrm{TransMahlo}(\xi, \alpha) \iff \mathrm{ThetaInacc}(\alpha) \;\land\; \forall \zeta < \xi,\; \forall C \in \mathrm{Club}^V(\alpha),\; \exists \nu < \alpha,\; \nu \in C \land \mathrm{TransMahlo}(\zeta, \nu).$$

Its unfolding equality `t3_trans_mahlo_aux_unfold` holds definitionally by `rfl` on `Acc.intro`.
- At any minimal ordinal $z$ ($\forall \zeta, \neg(\zeta < z)$), $\mathrm{TransMahlo}(z, \alpha) \iff \mathrm{ThetaInacc}(\alpha)$.
- Under transitivity of $<$, $\zeta < \xi \implies \mathrm{TransMahlo}(\xi, \alpha) \implies \mathrm{TransMahlo}(\zeta, \alpha)$.

For any `rBC` embedding $k : V_\alpha \prec V_\alpha$ with critical point $\kappa := \mathrm{crit}(k) < \lambda_{\min}$:
- **(a) Transfinite induction below $\kappa$ (`Acc.rec`):**
  Assume inductively that $\mathrm{TransMahlo}(\zeta, \kappa)$ holds for all $\zeta < y < \kappa$. For any club $C \subseteq \kappa$ in $V$, `LW-292` yields $\kappa \in k(C)$. Because $\zeta < \kappa = \mathrm{crit}(k)$, $k$ fixes $\zeta$, so backward elementarity of $k$ on $\mathrm{TransMahlo}(\zeta, \kappa)$ and $\kappa \in k(C)$ gives $\exists \nu < \kappa,\, \nu \in C \land \mathrm{TransMahlo}(\zeta, \nu)$. Hence $\forall \xi < \kappa,\, \mathrm{TransMahlo}(\xi, \kappa)$.
- **(b) Diagonal degree $\xi = \kappa$:**
  Define $\mathrm{DiagMahlo}(\alpha) := \mathrm{TransMahlo}(\alpha, \alpha)$. Since $\kappa$ is a limit ordinal, for any $\zeta < \kappa$ we have $\zeta + 1 < \kappa$, so `(a)` yields $\mathrm{TransMahlo}(\zeta + 1, \kappa)$. Unfolding at $\zeta < \zeta + 1$ shows every club $C \subseteq \kappa$ in $V$ hits $\mathrm{TransMahlo}(\zeta, -)$. Hence $\mathrm{TransMahlo}(\kappa, \kappa)$ holds in $V$ (zero `DC`, zero `AC`).

---

## 2. Diagonal Stationary Reflection & Unconditional `HOD(V_{λ_min})` Limit Theorem

Because $\mathrm{DiagMahlo}(\alpha) := \mathrm{TransMahlo}(\alpha, \alpha)$ is a **$0$-definable unary predicate** (no moved ordinal parameter $\zeta$), applying the unary backward reflection schema at $\kappa$ gives:
- **(a) Diagonal stationary reflection:** For every club $C \subseteq \kappa$ in $V$, $\exists \nu < \kappa,\, \nu \in C \land \mathrm{TransMahlo}(\nu, \nu)$.
- **(b) $m$-iterated diagonal hyper-$\Theta$-Mahlo hierarchy:** By induction on $m \in \mathbb{N}$:
  - $\mathrm{IterDiagMahlo}(0, \alpha) := \mathrm{DiagMahlo}(\alpha)$,
  - $\mathrm{IterDiagMahlo}(m + 1, \alpha) := \mathrm{DiagMahlo}(\alpha) \land \mathrm{StatReflect}(\mathrm{IterDiagMahlo}(m, -), \alpha)$.
  Every `rBC` critical point $\kappa = \mathrm{crit}(k) < \lambda_{\min}$ satisfies $\mathrm{IterDiagMahlo}(m, \kappa)$ for all $m \in \mathbb{N}$.
- **(c) Unconditional `HOD(V_{λ_min})` limit theorem:** Combining with `LW-283` and `LW-289`, pure `ZF + 0-proto-rBC` (zero `DC`, zero `UA`, zero cofinal-tower assumption) proves:
  $$\mathrm{StronglyInaccessible}^{\mathrm{HOD}(V_{\lambda_{\min}})}(\lambda_{\min}) \;\land\; \forall m \in \mathbb{N},\; \forall \beta < \lambda_{\min},\; \exists \kappa \in (\beta, \lambda_{\min}),\; \mathrm{IterDiagMahlo}^V(m, \kappa).$$

---

## 3. Lean 4 Public Theorems (`Gen95Track3Cores.lean`)

| # | Lean Identifier | Statement / Role |
|---|---|---|
| 1 | `Wave37Gen95.t3_trans_mahlo_zero_iff` | `t3_TransMahlo z α ↔ thetaInacc α` at minimal `z` |
| 2 | `Wave37Gen95.t3_trans_mahlo_mono` | `ζ < ξ → t3_TransMahlo ξ α → t3_TransMahlo ζ α` |
| 3 | `Wave37Gen95.t3_crit_mem_k_club` | `∀ C ∈ Club(crit), kPred C crit` |
| 4 | `Wave37Gen95.t3_crit_trans_mahlo_below` | `Acc.rec` proof: `∀ ξ < crit, t3_TransMahlo ξ crit` |
| 5 | `Wave37Gen95.t3_crit_diag_mahlo` | Diagonal degree: `t3_DiagMahlo crit` (`t3_TransMahlo crit crit`) |
| 6 | `Wave37Gen95.t3_crit_diag_mahlo_reflects` | `∀ C ∈ Club(crit), ∃ ν < crit, C ν ∧ t3_DiagMahlo ν` |
| 7 | `Wave37Gen95.t3_crit_all_iter_diag_mahlo` | `∀ m : Nat, t3_IterDiagMahlo m crit` |
| 8 | `Wave37Gen95.t3_lam_min_HOD_inacc_limit_of_iter_diag` | `StronglyInaccessible^{HOD(V_{λ_min})}(λ_min)` + cofinal `m`-iterated diagonal hyper-`Θ`-Mahlos below `λ_min` |

*(Plus helper unfolding theorem `Wave37Gen95.t3_trans_mahlo_aux_unfold`.)*

---

## 4. Verification Summary

- `lean -DwarningAsError=true -o Gen95Track3Cores.olean Gen95Track3Cores.lean`: exit `0` (`LEAN_OK`, zero warnings, zero errors)
- `leanchecker Gen95Track3Cores`: exit `0` (`LEANCHECKER_OK`)
- `Lean.collectAxioms` audit over both `env.constants.map₁` and `env.constants.map₂`: `SUMMARY: total=59 bad=0` (every declaration in `Wave37Gen95` has axiom list `[]`)
- Hygiene: standalone file, zero imports, `set_option genInjectivity false in` above both `inductive` declarations, zero forbidden tactics/axioms/lemmas.
