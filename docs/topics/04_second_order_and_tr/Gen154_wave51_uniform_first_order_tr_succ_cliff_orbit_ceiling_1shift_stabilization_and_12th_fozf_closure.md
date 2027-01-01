# Wave 51 Gen-154 — Role A Deep-Drill Campaign 2 Phase 3 Round 1 (`LW-470`, `v2.49.0-gen154` · 470th Structural Lemma Milestone & 12th `extendible_cliff/` First-Order `ZF` Module)

- **End-to-End First-Order `ZF` Module**: `lean/extendible_cliff/OneExtendibleFirstOrderTRCliffs.lean` (`791` lines, `23/23` declarations standard-metatheory clean, **59-module `leanchecker --fresh` PASS**)
- **Standalone Zero-Axiom Core**: `lean/standalone_cores/Wave51Gen154Cores.lean` (`namespace Wave51Gen154T1`, `42/42` theorems and `125/125` total declarations across `Wave51Gen154.*` strictly `collectAxioms = []`, `leanchecker` PASS)

## 1. Uniform First-Order `FirstOrderTR` / `FirstOrderTR0` Hierarchy & Zero-Extra-Hypothesis `+1` / `+2` Cliffs

Define uniformly for every ordinal $\alpha \in V$ in `[ZF V]`:
- `FirstOrderTR α`: $\forall A \subseteq V_\alpha,\ \exists q : V_\alpha \prec V_\alpha,\ \exists c \in \alpha,\ \mathrm{CriticalAt}(q, c) \land \forall x \in V_\alpha,\ (x \in A \leftrightarrow q(x) \in A)$ (so `FirstOrderTR κ` is $(V_\kappa, V_{\kappa+1}, \in) \models \mathsf{KM} + \mathrm{TR}$).
- `FirstOrderTR0 α`: $\forall z \in V_\alpha,\ \exists q : V_\alpha \prec V_\alpha,\ \exists c \in \alpha,\ \mathrm{CriticalAt}(q, c) \land q(z) = z$.

### Verified Pure-`ZF` Theorems (`OneExtendibleFirstOrderTRCliffs.lean`)
1. **`formula_relativize_exists` & `elementary_restrict_submodel`**: Any elementary self-embedding $q : N \prec N$ on a transitive set $N$ fixing an internal transitive submodel $M \in N$ restricts to $\mathrm{graph}(M, q) : M \prec M$.
2. **`elem_vRank_succ_fixes_vRank_ord` & `elem_vRank_succ_fixes_ord_and_crit_lt`**: For **every** ordinal $\beta$ (`Ord β`), any $q : V_{\beta+1} \prec V_{\beta+1}$ **automatically** fixes $V_\beta$ (the unique $\subseteq$-maximum set in $V_{\beta+1}$) and fixes $\beta$ (the unique $\subseteq$-maximum ordinal in $V_{\beta+1}$), forcing every critical point $c \in \beta + 1$ strictly below $\beta$ ($c \in \beta$).
3. **`firstOrderTR_imp_firstOrderTR0` & `firstOrderTR0_succ_imp_firstOrderTR`**: For every ordinal $\beta$, $\mathrm{FirstOrderTR}_0(\beta+1) \to \mathrm{FirstOrderTR}(\beta) \to \mathrm{FirstOrderTR}_0(\beta)$ with **zero** auxiliary $q(\beta) = \beta$ or $c < \beta$ premises.
4. **`firstOrderTR_succ_to_TR2Minus`, `no_1extendible_firstOrderTR_succ`, & `no_1extendible_firstOrderTR0_succ_succ`** (plus `ModelsZFAxioms` lifts):
   $$\mathrm{FirstOrderTR}_0(\kappa+2) \;\longrightarrow\; \mathrm{FirstOrderTR}(\kappa+1) \;\longrightarrow\; \mathrm{TR}_2^-(\kappa) \;\xrightarrow{\text{1-ext}(\kappa)}\; \bot,$$
   sharply separating the refuted $+1 / +2$ rank tiers from the open tier $\mathrm{FirstOrderTR}_0(\kappa+1) \to \mathrm{FirstOrderTR}(\kappa) \to \mathrm{FirstOrderTR}_0(\kappa)$.

## 2. Exact Bare-Push Stretching Equivalence & `orbitCeiling` 1-Shift Minimal-Element Stabilization

- **`oneExtendible_bare_push_fixes_seed_iff` & `oneExtendible_bare_push_fixes_kappa_iff`**: For any 1-extendible witness $(\kappa, H, p)$ and `SmallRowGood κ (smallRecord κ) t`, $r := p(t)$ fixes $b_n = \mathrm{oneExtSeed}(\kappa, p)(n)$ iff $\mathrm{movedSet}(t, \kappa) \notin s(n) = \mathrm{oneExtSeries}(\kappa, p)(n)$, and stretches $\kappa$ strictly upward ($\kappa \in r(\kappa)$) iff $\mathrm{movedSet}(t, \kappa) \in D_0 = s(0)$.
- **`oneExtendible_orbitCeiling_shift_stabilizes`** (and `ModelsZFAxioms` lift): For any $t : V_H \prec V_H$ and $\beta \in H$, at the $t$-fixed cut $\eta := \mathrm{orbitCeiling}(t, \beta) \in H$ ($t(\eta) = \eta$), $u_\eta := t \upharpoonright V_\eta : V_\eta \to V_\eta$ generates $g_\eta := \mathrm{iterOrdSeq}(t, u_\eta) \in V_H$ satisfying $t(g_\eta)(n) = g_\eta(n+1)$ across all $n \in \omega^V$ (including nonstandard $\omega^V$), forcing $I_\eta = \mathrm{cofinalMovedInCut}(t, \eta) = \emptyset$ via $t(\mathrm{first}\,I_\eta) = \mathrm{first}\,I_\eta$, so $\forall \alpha \in \eta,\ \exists N \in \omega^V,\ \forall n \ge N,\ g_\eta(n)(\alpha) = \alpha$ with **zero `AC` and zero `DC`**.
