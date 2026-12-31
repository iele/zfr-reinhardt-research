# Wave 37 Gen-6 (Track B / Crack 2): Post-P4 Backward Preimage Core `Y_\infty`, Set-vs.-Pointwise Image Separation, & Generalized Case-3 `\lambda_{\min}`-Cofinality Stabilization

## 1. Scope & Provenance
- **Target Theory:** Strictly **plain `ZF + rBC(\lambda)`** (zero `AC`, zero `DC`, zero `SR`/`TR`/`ZFR`), feeding `LW-24`(5) / `LeastRankBerkeley.lean` (Theorem P4: $\lambda(j) \ge \lambda_{\min}$, $\operatorname{Fix}_{\mathrm{Ord}}(j) \cap [\operatorname{crit}(j), \lambda_{\min}) = \emptyset$, $\operatorname{cf}(\lambda_{\min}) = \omega$) back into `LW-20`(4) and `LW-24`(3)(c).
- **Lean 4 Verification:** All 5 transfinite-ordinal abstract cores verified with **zero axioms** (zero `Classical.choice`, zero `propext`, zero `Quot.sound`, zero `sorry`) in [`Wave37Gen6Cores.lean`](../../../lean/standalone_cores/Wave37Gen6Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` exit `0`).

---

## 2. Theorem G6-3A — Pointwise-Fixed Preimage Core `Y_\infty`, P4 Collapse Below `\kappa_0`, & Unconditional Empty Tail Intersection

**Theorem G6-3A (Plain `ZF + rBC(\lambda_{\min})`, anchor `h > \max(\beta^*_{\min}, \lambda_{\min})`).**
*At `LW-20`(4)'s Locked Patch-2 minimal witness $(d_0, e_0, \Gamma, L)$ ($\kappa_0 := \operatorname{crit}(d_0) < \lambda_{\min}$), define by $\omega$-recursion in pure `ZF` $Y_0 := Z_{\mathrm{ext}}^+(\Gamma)$, $Y_{m+1} := d_0[Y_m] = \{d_0(t) : t \in Y_m\} \subseteq Y_m$, and $Y_\infty := \bigcap_{m < \omega} Y_m \subseteq Z_{\mathrm{ext}}^+(\Gamma)$. Then:*
1. *(Zero Set-Fixed Nonempty Subsets):* No nonempty subset $Y \subseteq Z_{\mathrm{ext}}^+(\Gamma)$ (definable or non-definable) satisfies set-image fixity $d_0(Y) = Y$.
2. *(Exact Pointwise Fixity & Collapse Below $\kappa_0$):* $d_0[Y_\infty] = Y_\infty$ (`Wave37Gen6Cores.yInf_pointwise_fixed`), and
   $$Y_\infty \;\subseteq\; Z_{<\kappa_0} := \big\{t \in Z_{\mathrm{ext}}^+(\Gamma) : \operatorname{crit}(t) < \kappa_0\big\} \qquad (\text{`Wave37Gen6Cores.backward_chain_below_crit`}).$$
3. *(Unconditional Empty Tail Intersection):* On $Z_{\ge \kappa_0} := \{t \in Z_{\mathrm{ext}}^+(\Gamma) : \operatorname{crit}(t) \ge \kappa_0\}$, $d_0[Z_{\ge \kappa_0}] \subseteq Z_{\ge \kappa_0}$ and
   $$\bigcap_{m < \omega} d_0^m[Z_{\ge \kappa_0}] = \emptyset \qquad (\text{`Wave37Gen6Cores.tail_slice_yInf_empty`}).$$
   *(At arbitrary rank-Berkeley $\lambda$, $\bigcap_{m < \omega} d_0^m[\{t \in Z_{\mathrm{ext}}^+(\Gamma) : \operatorname{crit}(t) \in [\kappa_0, \lambda(d_0))\}] = \emptyset$.)*
4. *(Strict Pointwise-vs.-Set-Image Separation & Free $\mathbb{Z}$-Orbits):* If $Y_\infty \neq \emptyset$, then **$d_0[Y_\infty] = Y_\infty \subsetneq d_0(Y_\infty)$ strictly** (`Wave37Gen6Cores.set_image_strict_superset_of_no_fixed`), and $Y_\infty = \bigsqcup_{c < \kappa_0} \bigcap_{m < \omega} d_0^m[Z_c]$ decomposes into $d_0$-invariant critical-point fibers on each of which $d_0$ induces a complete free $\mathbb{Z}$-action.

*Proof.*
1. By Theorem P4, $\lambda(d_0) = \lambda_{\min}$; by `LW-20`(4)(c), any nonempty $Y \subseteq Z_{\mathrm{ext}}^+(\Gamma)$ with $d_0(Y) = Y$ satisfies $\min\operatorname{crit}[Y] > \lambda(d_0) = \lambda_{\min}$, impossible since $\operatorname{crit}(t) < \lambda_{\min}$ for all $t \in Z_{\mathrm{ext}}^+(\Gamma)$.
2. Since $d_0 : V_{F^+(\Gamma)} \prec V_{F^+(L)}$ is a single injective set function and $d_0[Y_0] \subseteq Y_0$ (`LW-20`(4)(c)), any $u \in Y_\infty$ has a unique preimage $t_m \in Y_m$ with $d_0(t_m) = u$ for each $m < \omega$; injectivity forces $t_m = d_0^{-1}(u)$ independent of $m$ (zero `AC`/`DC`), so $d_0^{-1}(u) \in Y_\infty$ and $d_0[Y_\infty] = Y_\infty$. Iterating $t_0 := t \in Y_\infty$, $t_{m+1} := d_0^{-1}(t_m) \in Y_\infty$ gives $d_0(\operatorname{crit}(t_{m+1})) = \operatorname{crit}(t_m)$ (as $d_0(h) = h$). Well-foundedness of $\mathrm{Ord}$ + $\xi \le d_0(\xi)$ forces $\operatorname{crit}(t_{m_0}) \in \operatorname{Fix}_{\lambda_{\min}}(d_0) = \kappa_0$ (by P4), and since $d_0 \upharpoonright \kappa_0 = \mathrm{id}$, $\operatorname{crit}(t) = \operatorname{crit}(t_{m_0}) < \kappa_0$.
3. Immediate from (2) applied to $Z_{\ge \kappa_0}$ (or directly from $\operatorname{crit}(d_0^m(t)) \ge \kappa_m(d_0) \uparrow \lambda_{\min}$).
4. Because $Y_\infty \in V_{h+2} \subset \operatorname{dom}(d_0)$, $d_0[Y_\infty] \subseteq d_0(Y_\infty)$ always; if $Y_\infty \neq \emptyset$ and $d_0(Y_\infty) = Y_\infty$, (1) is contradicted. Freeness on each $Z_c$ ($c < \kappa_0$) follows from `LW-01` ($d_0^p(t) \neq t$ for all $p \ge 1$). $\blacksquare$

---

## 3. Theorem G6-3B — Generalized Case-3 Cofinality Criterion & Full `\lambda_{\min}`-Stabilization

**Theorem G6-3B (Plain `ZF + rBC(\lambda)`).**
*In `LW-24`(3)(c) open Case 3 ($\Gamma < \alpha^* := \rho_\Gamma^{(K)}(U_{e_0}) < \Theta(V_{\Gamma+3}) < K$, $\alpha^* \notin d_0[K]$), suppose $\gamma_0 := \min\{\beta < K : d_0(\beta) > \alpha^*\} = \alpha^*$ (equivalently $d_0[\alpha^*] \subseteq \alpha^*$). Then:*
1. **$d_{(m)}[\alpha^*] \subseteq \alpha^*$ for EVERY $m < \omega$** (`Wave37Gen6Cores.case3_iter_closed_ord`).
2. For every $m \ge 1$, **$\operatorname{cf}(\alpha^*) < \kappa_m = \operatorname{crit}(d_{(m)}) \implies \forall k \ge m\,\big(d_{(k)}(\alpha^*) = \alpha^* \land d_{(k)}(U_{e_0}) = U_{e_0}\big)$**.
3. At $\lambda = \lambda_{\min}, h > \beta^*_{\min}$ ($\sup_{m < \omega} \kappa_m = \lambda_{\min}$):
   $$\operatorname{cf}(\alpha^*) < \lambda_{\min} \;\Longrightarrow\; \exists m_0 \ge 1\,\forall m \ge m_0\;\big(d_{(m)}(\alpha^*) = \alpha^* \land d_{(m)}(U_{e_0}) = U_{e_0}\big).$$
   Contrapositively, non-stabilization ($\forall m \ge 1,\, d_{(m)}(U_{e_0}) \neq U_{e_0}$) at $\gamma_0 = \alpha^*$ forces **$\operatorname{cf}(\alpha^*) \ge \lambda_{\min}$**.
4. In Subcase (3ii) at $\beta_0^* = \Gamma$ ($\Gamma < \alpha^* < L$), whenever $m_0^{(n)}(\alpha^*) \ge \kappa_0$, $D_{\alpha^*} := \{A \subseteq \Gamma : \alpha^* \in e_0(A)\} \in \mathcal{W}_\Gamma^{(K)}$ concentrates on $\{\beta \in (\nu, \Gamma) : m_0^{(n)}(\beta) \ge \kappa_0\}$, disjoint from $U_{e_0}$'s set $\{\beta \in (\nu, \Gamma) : m_0^{(n)}(\beta) < \kappa_0\}$, forcing **$D_{\alpha^*} \neq U_{e_0}$** (while for $m_0^{(n)}(\alpha^*) < \kappa_0$, $(m_0^{(n)})_*(D_{\alpha^*})$ is principal at $m_0^{(n)}(\alpha^*)$ whereas $(m_0^{(n)})_*(U_{e_0}) = U_{e_0, \kappa_0}$ is non-principal).

*Proof.*
1. Base $m = 0$ is $\gamma_0 = \alpha^*$. Assuming $d_{(m)}[\alpha^*] \subseteq \alpha^*$, left-distributivity $d_{(m+1)} = d_0^+(d_{(m)})$ on $V_K$ and $\xi \le d_0(\xi) < \alpha^*$ ($\forall \xi < \alpha^*$) yield $d_{(m+1)}(\xi) \le d_{(m+1)}(d_0(\xi)) = d_0(d_{(m)}(\xi)) < \alpha^*$.
2. If $\operatorname{cf}(\alpha^*) < \kappa_m = \operatorname{crit}(d_{(m)})$, any cofinal $g : \operatorname{cf}(\alpha^*) \to \alpha^*$ satisfies $d_{(m)}(g)(\delta) = d_{(m)}(g(\delta)) < \alpha^*$ by (1) and is cofinal in $d_{(m)}(\alpha^*)$, forcing $d_{(m)}(\alpha^*) \le \alpha^* \le d_{(m)}(\alpha^*)$, hence $d_{(m)}(\alpha^*) = \alpha^*$. By the contrapositive of `No-Berkeley.md` Lemma 3 (`LW-17` Lemma 0(c); mechanized in [`Gen7_interleaved_semigroup_and_trapped_orbit.md`](Gen7_interleaved_semigroup_and_trapped_orbit.md) Theorem G7-3A & `Wave37Gen7Cores.fix_rank_iff_fix_uf`), $d_{(m)}(\alpha^*) = \alpha^* \iff d_{(m)}(U_{e_0}) = U_{e_0}$ for all $m \ge 1$, and taking $t := d_{(k)} \upharpoonright V_{\Gamma+3} \in V_K$ propagates $d_{(k)}(U_{e_0}) = U_{e_0} \implies d_{(k+1)}(U_{e_0}) = U_{e_0}$ for all $k \ge m$ (`Wave37Gen7Cores.fix_uf_forward`).
3. Immediate from (2) since $\sup_m \kappa_m = \lambda(d_0) = \lambda_{\min}$.
4. By `LW-20`(1), $(m_0^{(n)})_*(U_{e_0}) = U_{e_0, \kappa_0}$ is a normal $\kappa_0$-complete non-principal ultrafilter on $\kappa_0$, separating $U_{e_0}$ from $D_{\alpha^*}$ across **both** $m_0^{(n)}(\alpha^*) \ge \kappa_0$ and $m_0^{(n)}(\alpha^*) < \kappa_0$. $\blacksquare$
