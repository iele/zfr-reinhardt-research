# Wave 37 Gen-15 (Re-Targeted Track 1 / `LW-53`): End-to-End First-Order `ZF` Refutation of `CofinalFixCountableOrd` (`ModelsZFAxioms.no_cofinalFixCountableOrd`) & Finite-Exception `runSet` Preservation Cliff

## 1. Scope & Provenance
- **Target Theory:** Pure first-order `ZF` (`[ZF V]` and `Bk.ModelsZFAxioms V`, zero `AC`/`DC`/`KM`, including nonstandard models of `ZF`), descending along the `CountableOrdBCP` inconsistency cliff immediately above `ZFR ⊢ BCP_rank([Ord]^{<ω})`.
- **Lean 4 Verification:**
  1. **End-to-End First-Order `ZF` Module [`CofinalFixCountableOrd.lean`](../../../lean/proto_berkeley_cliff/CofinalFixCountableOrd.lean)** (850 lines, importing `OrdOmegaProtoBerkeley`): compiled with `-DwarningAsError=true`, zero `sorry`, only standard Lean metatheory axioms `[propext, Classical.choice, Quot.sound]`, and replayed across the full 39-module transitive DAG via `leanchecker --fresh CofinalFixCountableOrd` (**PASS**).
  2. **Zero-Axiom Finite-Exception Cores [`Wave37Gen15Cores.lean`](../../../lean/standalone_cores/Wave37Gen15Cores.lean) (Section 1)**: all 7 theorems (`lt_listBound_of_mem`, `list_has_upper_bound`, `clean_run_same_index`, `finite_exception_forces_eventual_fix`, `beta_fixed_downward`, `finite_exception_unwinds_all`, `finite_exception_detonation`) verified with **strictly zero axioms** (`axioms = []`) and `leanchecker --fresh` **PASS**.

## 2. Theorem 15.1A — End-to-End First-Order `ZF` Refutation `ZF ⊢ ¬CofinalFixCountableOrd(\delta)`

1. **Parameter-Free Gödel Canonical Square Pairing (`gPair`, `wfOn_gLt`, `rank_gLt_indep`, `gPair_inj`, `Elementary.gPair_map`):**
   Inside any model `[ZF V]`, define `gDom a := a × a ⊆ 𝒫(𝒫(a))` and Gödel's canonical square relation `<_G` (`gLt`) on ordered pairs of ordinals:
   $$(x_1, y_1) <_{\mathrm{G}} (x_2, y_2) \iff \max(x_1, y_1) \in \max(x_2, y_2) \lor \big(\max(x_1, y_1) = \max(x_2, y_2) \land (x_1 \in x_2 \lor (x_1 = x_2 \land y_1 \in y_2))\big).$$
   - Three nested applications of `foundation` establish `WFOn (gDom α) gLt` for every ordinal $\alpha \in V$ (`wfOn_gLt`).
   - Every `<_G`-predecessor in `gDom β` of a pair $(x, y) \in \mathrm{gDom}(\alpha)$ already lies in `gDom α` (`gLt_pred_mem_gDom`), proving domain independence of `rank (gDom α) gLt` (`rank_gLt_indep`) and ordinal injectivity of `gPair x y := app (rank (gDom (succ (bin x y))) gLt) (op x y)` (`gPair_inj`).
   - By `ClosedLimit.rank_mem_wf` and `MT.rank_mt`, every `ClosedLimit ζ` is closed under `gPair` (`gPair_mem_closedLimit`), and every elementary $j : V_\zeta \prec V_\zeta$ satisfies $j(\mathrm{gPair}(x, y)) = \mathrm{gPair}(j(x), j(y))$ (`Elementary.gPair_map`).
2. **End-to-End First-Order `ZF` Lifts (`Bk.ModelsZFAxioms.no_cofinalFixCountableOrd`):**
   Encoding $(h', h, \langle \operatorname{rk}_h(s_k) : k \in \omega^V \rangle)$ into `betaVal h' fSeq` via $\beta_0 = \mathrm{gPair}(h', h)$ and $\beta_{n+1} = \mathrm{gPair}(\beta_n, \operatorname{rk}_h(s_n))$ unwinds fixity of cofinally many $\beta_n$ downward (`betaVal_fixed_downward`) to fix $h'$, $h$, and every $\operatorname{rk}_h(s_k)$ ($k \in \omega^V$), proving across every first-order model `m : ModelsZFAxioms V` of `ZF`:
   $$\mathrm{AllFixCountableOrd}(\delta) \implies \mathrm{EventualFixCountableOrd}(\delta) \implies \mathrm{CofinalFixCountableOrd}(\delta) \implies \bot.$$

## 3. Theorem 15.1B — Finite-Exception `runSet` Predicate-Preservation Cliff (`Wave37Gen15Cores.lean`)

**Theorem 15.1B (`finite_exception_forces_eventual_fix`, `finite_exception_unwinds_all`, `finite_exception_detonation`, Pure `ZF`, 0 axioms).**
Let $\beta_n := \mathrm{betaRec}(P, \mu, \mathrm{seq})(n)$ with injective `P` preserved by $q$. If $q$ preserves membership $y \in \mathrm{runSet}(\beta) \iff q(y) \in \mathrm{runSet}(\beta)$ outside any **finite exception set** $F$ (so only a finite list `bad` of run indices intersect $F \cup q^{-1}[F]$), then for every $n \ge N_0 := \mathrm{listBound}(\mathrm{bad})$, the clean maximal consecutive run of length $n + 1$ maps to a maximal consecutive run of the exact same length $n + 1$, forcing $q(\beta_n) = \beta_n$ for all $n \ge N_0$ (`EventualFix`), unwinding downward to fix $\mu$ and every $\mathrm{seq}_k$ ($k < \omega$), and detonating $\perp$.
