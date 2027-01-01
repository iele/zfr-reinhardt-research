# Wave 59 Gen-169 (`LW-515`, Role A — Rung 4 & Breakthrough Discovery I): End-to-End First-Order `ZF` Canonical Ketonen Filter $\mathcal{F}_{\mathrm{can}}(\kappa) \in V_{\kappa+2}$ Unconditional Auto-Invariance & Transfinite Hartogs-`DC` Cliff (`OneExtendibleCanonicalFilterAndTransfiniteDCCliff.lean`)

## 1. Motivation & Dual Architectural Target

In `Wave 53 Gen-163` (`LW-498`, 96th Audit), classical single-witness Ketonen trace tracking hit the **4th Wall**: for any parameter-dependent witness $p_0 : V_{\kappa+1} \prec V_{H_0+1}$, its seed trace $D_0(p_0) = \mathrm{trace}(p_0, \kappa, \kappa) \in \mathrm{KW}(\kappa, \kappa)$ shifts to $D_0(s(p_0))$ whenever the pushed `selfLiftFixed` map $s := p_1(q_N)$ moves $p_0$. Meanwhile, **Rung 4** of the Top-Down Strength-Descent Roadmap (`docs/overview/roadmap.md`) asks where transfinite Dependent Choice ($\alpha\text{-}\mathsf{DC}$) bridges the gap between `+ DC_ω` (4th Wall survival) and `+ WO(V_κ) ⊢ False` (`OneExtendibleChoiceCliffKunenVk.lean`, `LW-491`).

The 23rd `extendible_cliff/` module [`OneExtendibleCanonicalFilterAndTransfiniteDCCliff.lean`](../../../lean/extendible_cliff/OneExtendibleCanonicalFilterAndTransfiniteDCCliff.lean) (`1,570` lines, full-DAG `leanchecker --fresh` PASS) resolves **both** targets directly inside end-to-end first-order `ZF` (`[ZF V]` and `Bk.ModelsZFAxioms`):

1. **Breakthrough Discovery I (Witness-Free Canonical Ketonen Filter $\mathcal{F}_{\mathrm{can}}(\kappa) \in V_{\kappa+2}$):** Eliminates the witness parameter $p_0$ completely by intersecting the entire minimal-rank fiber of cobounded Ketonen ultrafilters on $\kappa$, proving **100% unconditional single-witness `selfLiftFixed` invariance** under `liftFun κ (selfLiftFixed κ q N)` and a sharp **Corona-vs.-Avoidance Dichotomy**.
2. **Rung 4 (Exact Hartogs Ordinal $\aleph(X)$ & Transfinite Injective-Tree `DC` Cliff):** Formalizes $\aleph(X) = \mathrm{hartogs}(X)$ in pure `ZF` (zero `AC`/`DC`), proves that $\neg\mathrm{WO}(X)$ automatically forces $\mathrm{hartogs}(X)$ to be a **nonzero limit ordinal**, deduces $\mathrm{TransfiniteTreeDC}(\mathrm{hartogs}(X)) \implies \mathrm{WO}(X)$, and proves both `no_i1_rankSup_transfiniteTreeDC_hartogs` and `no_1extendible_firstOrderTR0_transfiniteTreeDC_hartogs` (`⊢ False`), while proving $\lambda_0 < \kappa \in \mathrm{hartogs}(V_\kappa)$ unconditionally in pure `ZF`.

## 2. Section 1 — Witness-Free Canonical Ketonen Filter & Unconditional Single-Witness Dichotomy

### 2.1 Why Excluding Principal Ultrafilters Is Essential (`nonprincipalKW κ`)

Because $\mathrm{KW}(\kappa, \kappa)$ includes principal ultrafilters $\mathrm{prin}(\kappa, \alpha)$ ($\alpha \in \kappa$) of Ketonen rank $0$, intersecting the minimal-rank fiber of bare $\mathrm{KW}(\kappa, \kappa)$ would collapse to the Fréchet/principal intersection rather than capturing 1-extendible critical traces. We isolate the cobounded Ketonen pool:
$$\mathrm{nonprincipalKW}(\kappa) := \{u \in \mathrm{KW}(\kappa, \kappa) : \forall \alpha \in \kappa,\ \kappa \setminus \mathrm{succ}(\alpha) \in u\},$$
and define:
- $\rho_{\min}(\kappa) = \mathrm{minKetonenRank}(\kappa) := \min\{\mathrm{kRank}(\kappa,\kappa)(u) : u \in \mathrm{nonprincipalKW}(\kappa)\}$,
- $\mathcal{M}_0(\kappa) = \mathrm{minKetonenFiber}(\kappa) := \{u \in \mathrm{nonprincipalKW}(\kappa) : \mathrm{kRank}(\kappa,\kappa)(u) = \rho_{\min}(\kappa)\}$,
- $\mathcal{F}_{\mathrm{can}}(\kappa) = \mathrm{canonicalKetonenFilter}(\kappa) := \{A \in \mathcal{P}(\kappa) : \forall u \in \mathcal{M}_0(\kappa),\ A \in u\} \in V_{\kappa+2}$,
- $\mathcal{I}_{\mathrm{can}}(\kappa) = \mathrm{canonicalKetonenIdeal}(\kappa) := \{A \in \mathcal{P}(\kappa) : \kappa \setminus A \in \mathcal{F}_{\mathrm{can}}(\kappa)\} \in V_{\kappa+2}$.

Under **any single** 1-extendible witness $(\kappa, H, p)$ (`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`), we prove:
1. `Bk.oneExtendible_trace_mem_nonprincipalKW`: $\mathrm{trace}(p, \kappa, \kappa) \in \mathrm{nonprincipalKW}(\kappa)$ (since $p(\kappa \setminus \mathrm{succ}(\alpha)) = H \setminus \mathrm{succ}(\alpha) \ni \kappa$ for every $\alpha \in \kappa$).
2. `Bk.oneExtendible_minKetonenFiber_nonempty` & `Bk.thin_minKetonenFiber_nonempty`: $\mathrm{Ord}(\rho_{\min}(\kappa))$ and $\mathcal{M}_0(\kappa) \neq \emptyset$ via pure-`ZF` well-foundedness $\mathrm{WFOn}(\mathrm{KW}(\kappa,\kappa), \mathrm{KRel}(\kappa,\kappa))$.
3. `Bk.canonicalKetonenFilter_mem_vRank_succ_succ` & `Bk.oneExtendible_canonicalKetonenFilter_proper_omegaComplete_cobounded`: $\mathcal{F}_{\mathrm{can}}(\kappa), \mathcal{I}_{\mathrm{can}}(\kappa) \in V_{\kappa+2}$, $\emptyset \notin \mathcal{F}_{\mathrm{can}}(\kappa)$, $\kappa \in \mathcal{F}_{\mathrm{can}}(\kappa)$, binary `cap` and upward closure, **full countable completeness** `OmegaComplete κ (canonicalKetonenFilter κ)` (inherited from `kw_omega_complete` across all $u \in \mathcal{M}_0(\kappa)$ with zero Choice!), and coboundedness $\forall \alpha \in \kappa,\ \kappa \setminus \mathrm{succ}(\alpha) \in \mathcal{F}_{\mathrm{can}}(\kappa)$.

### 2.2 Universal `Elementary` Fixity & Unconditional `selfLiftFixed` Auto-Invariance

First, `Bk.closedRank_elem_fixes_canonicalKetonenFilter` proves that for **every** `Elementary (vRank H) s` fixing $\kappa$ ($\mathrm{app}(s,\kappa) = \kappa$), $s$ simultaneously fixes $\mathrm{KW}(\kappa,\kappa)$, $\mathrm{kRank}(\kappa,\kappa)$, $\mathrm{nonprincipalKW}(\kappa)$, $\rho_{\min}(\kappa)$, $\mathcal{M}_0(\kappa)$, $\mathcal{F}_{\mathrm{can}}(\kappa)$, and $\mathcal{I}_{\mathrm{can}}(\kappa)$.

Second, to eliminate even the requirement that $s := p_1(\mathrm{selfLiftFixed}(\kappa, q, N))$ be globally elementary on $V_{H_1}$, Section 1.6 compiles the entire defining hierarchy into a single two-variable `UP IsVModel` predicate `IsCanonicalFilterRelM M a F` (`Bk.isCanonicalFilterRelM_iff`) and transfers `DiffHomMapM` and `CanFilterRelMapM` across all $q$-fixed cuts $\eta \in \mathrm{qFixedCuts}(\kappa, q)$ via `up3_step_iter_holds` (`Bk.selfLiftFixed_diff_and_canFilter_hom`). Pushing through **one single** 1-extendible witness $p_1 : V_{\kappa+1} \prec V_{H_1+1}$ yields our flagship unconditional theorem:

- **`Bk.oneExtendible_unconditional_selfLiftFixed_preserves_canonicalKetonenFilter_and_dichotomy`** (and its `Bk.ModelsZFAxioms` lift):
  For **any single** 1-extendible witness $(\kappa, H_1, p_1)$ and **any** $q : V_\kappa \prec V_\kappa$ with $\operatorname{crit}(q) = c \in \kappa$, there exists $M \in \omega^V$ such that for **every** $N \in \omega^V$ with $M \subseteq N$, setting $q_N := \mathrm{selfLiftFixed}(\kappa, q, N)$ and $s := p_1(q_N)$:
  1. $s(\kappa) = \kappa$ and **$s(\mathcal{F}_{\mathrm{can}}(\kappa)) = \mathcal{F}_{\mathrm{can}}(\kappa)$** (**zero** witness drift!);
  2. $\forall Z \subseteq \kappa,\ (Z \in \mathcal{F}_{\mathrm{can}}(\kappa) \iff \mathrm{liftFun}(\kappa, q_N, Z) \in \mathcal{F}_{\mathrm{can}}(\kappa))$;
  3. $\forall Z \subseteq \kappa,\ (Z \in \mathcal{I}_{\mathrm{can}}(\kappa) \iff \mathrm{liftFun}(\kappa, q_N, Z) \in \mathcal{I}_{\mathrm{can}}(\kappa))$;
  4. **Sharp Corona-vs.-Avoidance Dichotomy:**
     $$\bigl(\mathrm{flipSet}(\kappa, q_N) \notin \mathcal{F}_{\mathrm{can}}(\kappa) \land \mathrm{flipSet}(\kappa, q_N) \notin \mathcal{I}_{\mathrm{can}}(\kappa) \land \exists u_1 \neq u_2 \in \mathcal{M}_0(\kappa)\bigr) \;\lor\; \mathrm{movedSet}(q_N, \kappa) \in \mathcal{I}_{\mathrm{can}}(\kappa).$$

## 3. Section 2 — Rung 4: Hartogs Nonzero-Limit Theorem & Transfinite Injective-Tree `DC` Cliff

Using `Height.onto_bound` from the upstream `ZF` base, every injection $f : \beta \hookrightarrow X$ ($\mathrm{Ord}(\beta)$) induces a surjection $\mathrm{ran}(f) \twoheadrightarrow \beta$ from a subset of $X$, bounding $\beta \subseteq \mathrm{Height.bound}(X)$ without Choice. Hence:
$$\mathrm{hartogs}(X) := \{\beta \in \mathrm{succ}(\mathrm{Height.bound}(X)) : \mathrm{Ord}(\beta) \land \exists f,\ \mathrm{IsInjFun}(f, \beta, X)\}$$
satisfies `mem_hartogs_iff`, `ord_hartogs`, `not_injFun_hartogs`, and **`ord_mem_hartogs_vRank` ($\kappa \in \mathrm{hartogs}(V_\kappa)$ for every ordinal $\kappa$)**.

The key structural shortcut eliminating successor-ordinal case splits is **`Bk.hartogs_limit_of_not_wellOrderable`**:
- Whenever $\neg\mathrm{WellOrderable}(X)$, $X \neq \emptyset$ (so $\emptyset \in \mathrm{hartogs}(X)$), and for every $\delta \in \mathrm{hartogs}(X)$ with $f : \delta \hookrightarrow X$, $X \setminus \mathrm{ran}(f) \neq \emptyset$ (otherwise $f$ would be a bijection $\delta \xrightarrow{\sim} X$, well-ordering $X$!). Picking one $x_0 \in X \setminus \mathrm{ran}(f)$ extends $f$ to $\mathrm{succ}(\delta) \hookrightarrow X$, proving $\forall \delta \in \mathrm{hartogs}(X),\ \mathrm{succ}(\delta) \in \mathrm{hartogs}(X)$.
- Consequently, applying `TransfiniteTreeDC α` (for any nonzero limit ordinal $\alpha$, and in particular $\alpha = \mathrm{hartogs}(X)$ whenever $\neg\mathrm{WO}(X)$) to the `< α`-closed pruned tree $T_{\mathrm{inj}}(\alpha, X)$ of injective sequences $\xi \hookrightarrow X$ ($\xi \in \alpha$) produces a full branch $F : \alpha \to X$ whose proper prefixes $F \upharpoonright \mathrm{succ}(\max(x, y)) \in T_{\mathrm{inj}}$ are all injective—forcing $F : \alpha \hookrightarrow X$ (`Bk.transfiniteTreeDC_wellOrderable_or_inj`) and contradicting `not_injFun_hartogs` at $\alpha = \mathrm{hartogs}(X)$ (`Bk.transfiniteTreeDC_hartogs_imp_wellOrderable`)!

Combining `transfiniteTreeDC_hartogs_imp_wellOrderable` with our `Gen-161` Kunen cliffs immediately refutes:
- `Bk.ModelsZFAxioms.no_i1_rankSup_transfiniteTreeDC_hartogs`: $I_1(\lambda) + \mathrm{TransfiniteTreeDC}(\aleph(V_{\lambda+1})) \vdash \mathrm{False}$;
- `Bk.ModelsZFAxioms.no_1extendible_firstOrderTR0_transfiniteTreeDC_hartogs`: $\mathrm{OneExtendible}(\kappa) + \mathrm{FirstOrderTR0}(\kappa) + \mathrm{TransfiniteTreeDC}(\aleph(V_\kappa)) \vdash \mathrm{False}$.

## 4. Verification Ledger

- **First-Order `ZF` Module:** [`lean/extendible_cliff/OneExtendibleCanonicalFilterAndTransfiniteDCCliff.lean`](../../../lean/extendible_cliff/OneExtendibleCanonicalFilterAndTransfiniteDCCliff.lean) (`1,570` lines, `24/24` public theorems clean under `[propext, Classical.choice, Quot.sound]`, full-DAG `leanchecker --fresh` **PASS**).
- **Standalone Zero-Axiom Core:** `Wave59Gen169T1` in [`lean/standalone_cores/Wave59Gen169Cores.lean`](../../../lean/standalone_cores/Wave59Gen169Cores.lean) (`collectAxioms = []`, `leanchecker` **PASS**).
