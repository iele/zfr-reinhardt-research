# Gen-173 (`LW-527`, Stage 1 / Direction B): Pure-`ZF` Ketonen Rigidity Elimination of Escape Door B, Strict Ketonen-Rank Ascent, and Forced Second Critical Point $\gamma \in (\kappa, H)$

- **Module**: [`lean/extendible_cliff/OneExtendibleKetonenRigidityAndSecondCritCliff.lean`](../../../lean/extendible_cliff/OneExtendibleKetonenRigidityAndSecondCritCliff.lean) (`1,353` lines, 26th `extendible_cliff/` module; `-DwarningAsError=true`, `8/8` public theorems audited strictly within `[propext, Classical.choice, Quot.sound]`, full-DAG `leanchecker --fresh` PASS)
- **Companion Zero-Axiom Core**: `Wave63Gen173T1` in [`lean/standalone_cores/Wave63Gen173Cores.lean`](../../../lean/standalone_cores/Wave63Gen173Cores.lean) (183rd standalone core; strictly `[]` axioms across `map₁` and `map₂`, `leanchecker` PASS)
- **Honest Global Status**: `+0` global open-axiom breakthroughs. Bare `1-ext(κ) + IsIntElem(V_κ, q)` and `1-ext(κ) + TR(κ)` remain **open** via the two surviving doors calibrated in the 106th Audit (`LW-528`).

## 1. Main Verified First-Order `ZF` Theorems (`Bk.ModelsZFAxioms`)

Plugging upstream `Ketonen.lean`'s rigidity (`moved_KRel`, `kRank_lt`) directly into `Gen-172`'s unconditional trace-shift theorem (`OneExtendibleTraceShiftAndDefinabilityCliff.lean`), this module **unconditionally kills Escape Door B (same-rank twin swap)** in pure `ZF` (zero `UA`, zero `AC`, zero `DC`, zero `TR`):

1. **Pure-`ZF` `MoveLaws` for Elementary Embeddings Fixing $\kappa$ (`ModelsZFAxioms.elementary_moveLaws_of_fix_kappa`)**:
   For `ClosedRank κ`, `ClosedRank H`, $\kappa \in H$, `Elementary (vRank H) r` with $r(\kappa) = \kappa$, and $D \in \mathrm{KW}(\kappa, \kappa)$, proves `MoveLaws r κ D` and $r(D) \in \mathrm{KW}(\kappa, \kappa)$.
2. **Unconditional Strict Ketonen Ascent (`ModelsZFAxioms.oneExtendible_intI3_forces_strict_ketonen_ascent`)**:
   For ANY 1-extendible witness $(\kappa, H, p)$ and ANY single non-trivial `IsIntElem (vRank κ) q` (`CriticalAt q c`, $c \in \kappa$), yields $t_0$ (`Elementary (vRank κ) t₀`) such that $r_0 := p(t_0)$ and $u := \mathrm{trace}(p, \kappa, \kappa)$ satisfy:
   - $r_0(\kappa) = \kappa$, $u \in \mathrm{KW}(\kappa, \kappa)$, $r_0(u) \in \mathrm{KW}(\kappa, \kappa)$,
   - **`KRel κ κ u (app r₀ u)`**, and
   - **`app (kRank κ κ) u ∈ app (kRank κ κ) (app r₀ u)`** — unconditionally eliminating same-rank twin swap (`Escape Door B`) in pure `ZF`!
3. **Forced Second Critical Point Above $\kappa$ (`ModelsZFAxioms.oneExtendible_intI3_forces_second_crit_above_kappa`)**:
   Whenever $\rho_p := \mathrm{kRank}_\kappa(\mathrm{trace}(p, \kappa, \kappa)) \in H$, proves $\rho_p \in r_0(\rho_p)$ and extracts a **second critical point** $\gamma \in (\kappa, H)$ with $\kappa \in \gamma \subseteq \rho_p$, $\gamma \in r_0(\gamma)$, and $\forall \alpha \in (\kappa, \gamma),\, r_0(\alpha) = \alpha$.
4. **Pure-`ZF` No-Second-Crit Refutation (`ModelsZFAxioms.no_1extendible_intI3_with_fixed_trace_kRank`, `⊢ False`)**:
   If $\mathrm{kRank}_\kappa(\mathrm{trace}(p, \kappa, \kappa)) \in H$ and every `Elementary (vRank H) r` fixing $\kappa$ also fixes $\mathrm{kRank}_\kappa(\mathrm{trace}(p, \kappa, \kappa))$ (in particular, if there is no second critical point in $(\kappa, H)$), then **`⊢ False`**.
