# End-to-End First-Order `ZF` Kunen `${}^\omega\lambda$-Jónsson Theorem (`I_1(λ) + WO(V_{λ+1}) ⊢ False`) & Theorem 3D Choice Cliff (`Wave 52 Gen-161` Role A, `LW-491`)

- **Wave / Generation:** `Wave 52 Gen-161` (`v2.56.0-gen161`, Campaign 2 Phase 3 Round 8, Role A + End-to-End First-Order `ZF` Closure)
- **Live Weapon ID:** `LW-491`
- **Primary Lean 4 Formalizations:**
  - [`lean/extendible_cliff/OneExtendibleChoiceCliffKunenVk.lean`](../../../lean/extendible_cliff/OneExtendibleChoiceCliffKunenVk.lean) (**19th `extendible_cliff/` end-to-end first-order `ZF` module**, `1,401` lines, `28/28` public targets clean under standard Lean metatheory, **66-module `leanchecker --fresh` PASS**)
  - [`lean/standalone_cores/Wave52Gen161Cores.lean`](../../../lean/standalone_cores/Wave52Gen161Cores.lean) (`Wave52Gen161T1`, strictly zero-axiom `[]`, `leanchecker` PASS)
- **Strict 3-Layer Attribution:**
  1. **Global Open Frontier (`+0` unconditional global `⊢ False` breakthrough):** $\mathsf{ZF} + (V_{\lambda+3} \prec V_{\lambda+3})$, $\mathsf{ZF} + \mathrm{rBC}(\lambda)\ (+\,\mathsf{DC}_\omega)$, $\mathsf{ZFR} + \lambda\text{-}\mathsf{DC}$, $\mathsf{KM} + \mathrm{TR}$, and $\mathsf{ZF} + 1\text{-ext}(\kappa) + \mathrm{TR}(\kappa)$ remain **OPEN**.
  2. **Literature & Initial `v1.0.0` Baseline Upper Bounds (Not Newly Discovered Here):** Kunen (1971) / Bagaria–Koellner–Woodin (*BSL* 25(3), 2019) established $I_1(\lambda) + \mathrm{WO}(V_{\lambda+1}) \vdash \bot$ via `${}^\omega\lambda$-Jónsson functions, and Theorem 3D of baseline prose note `one_extendible_totally_reinhardt_boundaries.md` (lines 68, 76, 93) sketched the 1-extendible Choice cliff via Ulam matrices and stationary sets on $\lambda^+$.
  3. **New Machine-Verified Pure-`ZF` Increment in This Session (`LW-491`):** First end-to-end first-order `ZF` (`Bk.ModelsZFAxioms V`) machine formalization of $I_1(\lambda) + \mathrm{WO}(V_{\lambda+1}) \vdash \mathrm{False}$ (`no_i1_rankSup_wellOrder_vRank_succ`) and Theorem 3D (`no_closedRank_elem_rankSup_lt_wellOrder_vRank_succ`, `no_1extendible_elem_vRank_wellOrder_vRank_succ_lambda`, `no_1extendible_firstOrderTR0_wellOrder_vRank`), completely bypassing Ulam matrices, club filters, and the rank-$V_{\lambda+2}$ `AC_λ` scope gap exposed by the 94th Audit (`LW-492`).

## 1. Mathematical Architecture of the First-Order `ZF` `${}^\omega\lambda$-Jónsson Proof

Let $j : V_{\lambda+2} \prec V_{\lambda+2}$ be elementary with $\operatorname{crit}(j) = \kappa_0 < \lambda$ and $\lambda = \operatorname{rankSup}(j, \kappa_0) = \sup_{n < \omega} \kappa_n$, and assume $\mathrm{WellOrderable}(V_{\lambda+1})$, witnessed by an ordinal $\theta_0$ and a surjection $W : \theta_0 \twoheadrightarrow V_{\lambda+1}$.

### Step 1: Outer-Iteration Critical Movers `Mover3` (`J_m : V_λ → V_λ` with `crit(J_m) = κ_m`)
Rather than composing $j$ with itself ($j^{\circ m}$ keeps $\operatorname{crit}(j^{\circ m}) = \kappa_0$), we iterate application inside $M_2 := V_{\lambda+2}$ on the truncated map $j_0 := j \upharpoonright V_\lambda \in V_{\lambda+1} \in M_2$:
$$J_0 := j_0, \qquad J_{m+1} := j(J_m) \in V_{\lambda+1} \subseteq M_2.$$
Define the `SubTransSet`-bounded predicate `Mover3 M₂ vL f κ` (`UP.mover3`) expressing inside $M_2$ that $f : V_\lambda \to V_\lambda$ fixes every $x \in V_\alpha$ ($\forall \alpha < \kappa$), strictly moves $\kappa < f(\kappa)$, fixes every $\alpha < \kappa$, preserves `Onto h S κ` for $h \in V_\lambda$, and preserves ordered-pair membership $(x, y) \in h$ across $V_\lambda$. By `omega_induction` and `UP.emb3 (UP.mover3 ...)`, $\forall m \in \omega^V$, `Mover3 M₂ V_λ J_m κ_m` holds with $\kappa_m = \operatorname{app}(\operatorname{iterOrdSeq}(j, \kappa_0), m)$.

### Step 2: Fixed-Domain No-Surjection & Shift-`+1` Slice Injection $\mathcal{P}(\lambda) \times \lambda \hookrightarrow {}^\omega\lambda$
For each $n \in \omega^V$, $\mathcal{P}(\kappa_n) \in V_\lambda$ has rank $\kappa_n + 1 < \kappa_{n+1} = \operatorname{crit}(J_{n+1})$, so $J_{n+1}$ fixes $\mathcal{P}(\kappa_n)$ and every $A \in \mathcal{P}(\kappa_n)$ pointwise while moving $\kappa_{n+1}$. By `no_onto_of_fixed_dom_mover`, no $g \in V_\lambda$ (hence no set-function $g$ at all, since every $g : \mathcal{P}(\kappa_n) \to \kappa_{n+1}$ has graph in $V_\lambda$) surjects $\mathcal{P}(\kappa_n)$ onto $\kappa_{n+1}$. Applying `onto_ord_induces_collapse` to $W : \theta_0 \twoheadrightarrow V_{\lambda+1} \supseteq \mathcal{P}(\kappa_n)$ produces an injection $\operatorname{rkSlice}_n : \mathcal{P}(\kappa_n) \hookrightarrow \gamma_n < \kappa_{n+1} < \lambda$.

Because $\lambda = \bigcup_{n \in \omega^V} \kappa_n$, the shift-`+1` sequence map
$$\operatorname{encSeq}(A, \gamma)(0) := \gamma, \qquad \operatorname{encSeq}(A, \gamma)(n + 1) := \operatorname{rkSlice}_n(A \cap \kappa_n)$$
injects $\mathcal{P}(\lambda) \times \lambda \hookrightarrow S_\omega := \operatorname{funcs}(\omega^V, \lambda) \subseteq V_{\lambda+1}$.

### Step 3: Initial-Cardinal Transfinite Recursion & Flat-Coded `V_{λ+2}` Jónsson Graph
Collapsing $S_\omega \subseteq V_{\lambda+1}$ via $W$ yields an ordinal $\gamma_\omega \le \theta_0$ bijective with $S_\omega$. Taking the minimum ordinal $\theta \le \gamma_\omega$ admitting a bijection $B_\theta : S_\omega \xrightarrow{\sim} \theta$ (`oγω.succ.minimal`) guarantees:
1. Every $A \subseteq \lambda$ with a bijection $b : \lambda \xrightarrow{\sim} A$ satisfies $|\operatorname{funcs}(\omega^V, A)| = \theta$ (`hfuncsA_bij_θ`) and $\forall \xi \in \theta,\ \forall h,\ \neg\operatorname{Onto}(h, \xi, \theta)$ (`hθ_no_surj_lt`).
2. Decoding each $\xi \in \theta$ into a target pair $(A_\xi, \gamma_\xi)$ (surjective on all `(HasBijLam A, γ ∈ λ)` via $B_\theta \circ \operatorname{encSeq}$), `recGraph θ (· ∈ ·) stepSeq` selects at stage $\xi \in \theta$ the $W$-least sequence $s_\xi \in \operatorname{funcs}(\omega^V, A_\xi) \setminus \{s_\eta : \eta \in \xi\}$ (nonempty because $\xi$ cannot surject onto $\theta \cong \operatorname{funcs}(\omega^V, A_\xi)$!).
3. Flat-pair coding $\operatorname{flatPair}(s, \gamma) := (\{0\} \times s) \cup (\{1\} \times \gamma) \in V_{\lambda+1}$ packages $F(s_\xi) := \gamma_\xi$ into a single subset $F_{\mathrm{flat}} \subseteq V_{\lambda+1}$, hence **$F_{\mathrm{flat}} \in V_{\lambda+2} = M_2$**!

### Step 4: Pointwise-`ω` Pullback & Critical-Point Non-Attainment Contradiction
Pushing `JonssonFlatM M₂ 0 1 ω λ F_flat` (`UP.jonssonFlatM`) along $j : M_2 \prec M_2$ fixes $(0, 1, \omega, \lambda)$ and shows $j(F_{\mathrm{flat}})$ hits $\gamma = \kappa_0$ on $A := j[\lambda] \in M_2$ (bijective with $\lambda$ via $b_j := j \upharpoonright \lambda \in M_2$). Thus some $s : \omega^V \to j[\lambda]$ satisfies $(s, \kappa_0) \in_{\mathrm{flat}} j(F_{\mathrm{flat}})$. Defining $t(n) := j^{-1}(s(n)) \in \lambda$ gives $t \in S_\omega$ with **$j(t) = s$** (since $j(n) = n$ for all $n \in \omega^V$). Pushing $(t, \delta := F(t)) \in_{\mathrm{flat}} F_{\mathrm{flat}}$ along $j$ yields $(s, j(\delta)) \in_{\mathrm{flat}} j(F_{\mathrm{flat}})$, so single-valuedness of $j(F_{\mathrm{flat}})$ forces **$j(\delta) = \kappa_0$**, contradicting $\operatorname{crit}(j) = \kappa_0$ (`⊢ False`).

## 2. Verified First-Order `ZF` Theorems in `OneExtendibleChoiceCliffKunenVk.lean`

| Declaration | Mathematical Content | Verification |
| :--- | :--- | :--- |
| `Bk.no_onto_of_fixed_dom_mover` | Fixed-domain critical mover $f : V_\lambda \to V_\lambda$ fixing $S$ pointwise and moving $\kappa$ forbids any $g \in V_\lambda$ with $\operatorname{Onto}(g, S, \kappa)$. | `leanchecker --fresh` **PASS** |
| `Bk.onto_ord_induces_collapse` | Any surjection $W : \theta \twoheadrightarrow M \supseteq X$ induces an explicit collapse $\operatorname{collapseRank}(W, \theta, X) : X \xrightarrow{\sim} \gamma \le \theta$ with $\gamma < \kappa$ whenever $X \not\twoheadrightarrow \kappa$. | `leanchecker --fresh` **PASS** |
| `Bk.no_i1_rankSup_wellOrder_vRank_succ` | **First-Order `ZF` Kunen / BKW Theorem:** $j : V_{\lambda+2} \prec V_{\lambda+2}$ ($\operatorname{crit}(j) = \kappa_0 < \lambda = \operatorname{rankSup}(j, \kappa_0)$) $+$ $\mathrm{WellOrderable}(V_{\lambda+1}) \vdash \mathrm{False}$. | `leanchecker --fresh` **PASS** |
| `Bk.no_closedRank_elem_rankSup_lt_wellOrder_vRank_succ` | **Sharp $\lambda(q) < \kappa$ Guarded Cliff:** `ClosedRank κ` $+$ $q : V_\kappa \prec V_\kappa$ ($\lambda := \operatorname{rankSup}(q, \kappa_0) \in \kappa$, $q(\lambda) = \lambda$) $+$ $\mathrm{WellOrderable}(V_{\lambda+1}) \vdash \mathrm{False}$. | `leanchecker --fresh` **PASS** |
| `Bk.no_1extendible_elem_vRank_wellOrder_vRank_succ_lambda` | **Theorem 3D (`WO(V_{λ+1})` Form):** `OneExtendible κ` $+$ any single $q : V_\kappa \prec V_\kappa$ ($\operatorname{crit}(q) < \kappa$) forces $\lambda(q) < \kappa$ and refutes $\mathrm{WellOrderable}(V_{\lambda+1})$. | `leanchecker --fresh` **PASS** |
| `Bk.no_1extendible_firstOrderTR0_wellOrder_vRank` | **Theorem 3D (`WO(V_κ)` Form):** `OneExtendible κ` $+$ `FirstOrderTR0 κ` $+$ $\mathrm{WellOrderable}(V_\kappa) \vdash \mathrm{False}$ (lifted to `Bk.ModelsZFAxioms.*`). | `leanchecker --fresh` **PASS** |
