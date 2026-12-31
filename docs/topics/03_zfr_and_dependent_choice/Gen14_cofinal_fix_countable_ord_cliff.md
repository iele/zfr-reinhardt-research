# Wave 37 Gen-14 (Re-Targeted Track 1 / `LW-50`): Pushing `CountableOrdBCP` Downward to the Razor-Edge Pure-`ZF` Refutation `ZF ⊢ ¬CofinalFixCountableOrd(\delta)` via Gödel Square Prefix-Tuple Coding

## 1. Scope & Provenance
- **Target Theory:** Pure first-order `ZF` (zero `AC`, zero `DC_\omega`, zero `KM`), directly sharpening the inconsistency cliff above `ZFR ⊢ BCP_rank([Ord]^{<ω})` and below [`CountableOrdBCP.lean`](../../../lean/proto_berkeley_cliff/CountableOrdBCP.lean) (`¬BCP_rank([Ord]^ω)` and `¬PredRankBerkeleyCountableOrd(δ)`).
- **Lean 4 Verification:** All 8 algebraic/order cores (`gLt_irrefl`, `gLt_trans`, `gLt_trichotomy`, `beta_fixed_downward`, `cofinalFix_fixes_all`, `moved_upward_closed`, `no_cofinalFix_detonation`, `implication_chain`) verified with **strictly zero axioms** (`axioms = []`) in [`Wave37Gen14Cores.lean`](../../../lean/standalone_cores/Wave37Gen14Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` **PASS**).

## 2. Strategic Self-Correction & The `CofinalFixCountableOrd` Cliff

Under `ZFR`, for every *finite* set of ordinals $F \in [\mathrm{Ord}]^{<\omega}$ and every `ClosedLimit τ`, choosing $r \ge \max_{\xi \in F} f_j(\xi)$ yields $j_r \upharpoonright V_\tau : V_\tau \prec V_\tau$ with $\operatorname{crit}(j_r) = \kappa_r(j) < \lambda(j)$ fixing $F$ pointwise (`ZFR ⊢ BCP_rank([Ord]^{<ω})`). Previously, `CountableOrdBCP.lean` refuted fixing (or preserving as a predicate) an entire countably infinite set $A \in [\mathrm{Ord}]^\omega$. We push this pure-`ZF` refutation all the way down to **cofinal (infinitely many) point-fixes** along $\omega$-sequences of ordinals:

$$\mathrm{BoundedCritCountableOrd}(\delta) \implies \mathrm{PredRankBerkeleyCountableOrd}(\delta) \implies \mathrm{EventualFixCountableOrd}(\delta) \implies \mathrm{CofinalFixCountableOrd}(\delta) \implies \bot,$$

where $\mathrm{CofinalFixCountableOrd}(\delta)$ asserts that for every `ClosedLimit τ` ($\delta \in \tau$) and every sequence $\beta : \omega^V \to \tau$, there exists $q : V_\tau \prec V_\tau$ with $\operatorname{crit}(q) < \delta$ fixing $\beta_n$ for **cofinally many** $n \in \omega^V$ ($\forall k \in \omega^V,\, \exists n \ge k,\, q(\beta_n) = \beta_n$).

## 3. Theorems 14.1A-1, 14.1A-2, & 14.1B-1 — Gödel Square Prefix-Tuple Unwinding

*(Prosecutor Guard on Ordinal Arithmetic:* Polynomial formulas such as $(x+y)^2 + x$ fail injectivity on infinite ordinals because $1 + \omega = \omega = 0 + \omega$. Instead we use **Gödel's parameter-free canonical square well-ordering** $<_{\mathrm{G}}$ on $\mathrm{Ord} \times \mathrm{Ord}$, whose rank function $\mathrm{gPair}(x, y) \in \mathrm{Ord}$ is parameter-free, injective, preserved by every $q : V_\tau \prec V_\tau$, and bounded inside every `ClosedLimit τ` via `ClosedLimit.bound_closed` + `Height.pointRank_lt` in `VHierarchy.lean`.)*

1. **Theorem 14.1A-1 (`gLt_irrefl`, `gLt_trans`, `gLt_trichotomy`, Pure `ZF`, 0 axioms):**
   $(\xi_1, \eta_1) <_{\mathrm{G}} (\xi_2, \eta_2)$ (ordered by $\max(\xi, \eta)$, then $\xi$, then $\eta$) is a strict linear well-order on $\mathrm{Ord} \times \mathrm{Ord}$.
2. **Theorem 14.1A-2 (`beta_fixed_downward`, `cofinalFix_fixes_all`, `moved_upward_closed`, Pure `ZF`, 0 axioms):**
   For $\beta_0 := \mathrm{gPair}(\mu, \alpha_0)$ and $\beta_{n+1} := \mathrm{gPair}(\beta_n, \alpha_{n+1})$:
   - Fixing $\beta_n$ at **one single index** $n$ unwinds downward via injectivity and $q$-equivariance of $\mathrm{gPair}$ to force $q(\mu) = \mu$ and $\forall m \le n,\, (q(\beta_m) = \beta_m \land q(\alpha_m) = \alpha_m)$.
   - Consequently, $\{n \in \omega^V : q(\beta_n) = \beta_n\}$ is an **initial segment** of $\omega^V$ (`moved_upward_closed`), and fixing $\beta_n$ for **cofinally many** $n \in \omega^V$ forces $q(\mu) = \mu$ and $\forall k \in \omega^V,\, q(\alpha_k) = \alpha_k$ (`cofinalFix_fixes_all`).
3. **Theorem 14.1B-1 (`no_cofinalFix_detonation`, `implication_chain`, Pure `ZF`, 0 axioms):**
   Applying $\mathrm{CofinalFixCountableOrd}(\delta)$ to Call #1 ($\beta_n := \delta \implies q(\delta) = \delta \implies \text{twin maps } (d, e)$) and Call #2 ($\mu := h'$, $\alpha_0 := h$, $\alpha_{k+1} := \operatorname{kRank}(h, h)(s_k)$ for the `build_series` test sequence $s$) forces $q(h') = h'$, $q(h) = h$, and $q(s) = s$, detonating the `No-Berkeley` contradiction in pure `ZF`. In particular, under `ZFR` or `ZF + rBC(δ)`, there exists an explicit definable sequence $\beta : \omega \to \mathrm{Ord}$ on which **every** $q : V_\tau \prec V_\tau$ with $\operatorname{crit}(q) < \delta$ fixes at most a bounded finite prefix of $\omega^V$.
