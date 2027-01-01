# Wave 58 Gen-168 (`LW-512`, Role A — Rung 3 Cross-Axis Mutual Exclusion): Unconditional `RankBerkeley ↔ IntRankBerkeley`, Choiceless Full `Extendible(κ)` $\Sigma_2$-Reflection, & Pure-`ZF` Refutation of `Extendible(κ) ∧ κ ≤ λ_min` (`ExtendibleVsLeastRankBerkeley.lean`)

## 1. Cross-Axis Breakthrough & Zero-Choice Proof Architecture

The 17th end-to-end `first_order_zf/` module [`ExtendibleVsLeastRankBerkeley.lean`](../../../lean/first_order_zf/ExtendibleVsLeastRankBerkeley.lean) (`1,444` lines, full DAG `leanchecker --fresh` PASS) connects `extendible_cliff/` directly to `LeastRankBerkeley.lean` across **every** first-order model `m : ModelsZFAxioms V` of `ZF` (**zero `AC`, zero `DC`**), extending Bagaria–Koellner–Woodin's least-Berkeley exclusion (2019) and Blue–Goldberg's cover-exacting exclusion (July 2026 Theorem 3.6) to the **least rank-Berkeley cardinal $\lambda_{\min}$ in pure choiceless `ZF`**.

## 2. Main Machine-Verified First-Order `ZF` Theorems (`Bk.ModelsZFAxioms`)

1. **Unconditional Meta-vs.-Internal Rank-Berkeley Equivalence (`rankBerkeley_iff_intRankBerkeley`, `RankBerkeley.not_failAt`):**
   Generalizes top-5 rank ordinal-addition pinning $b := \chi + (\beta + 1)$ inside $V_{b+5}$ (where $\chi > \max(\lambda, \beta + 1)$ is a `ClosedLimit` with `NoSurj χ`) so that for **every** ordinal $\beta \ge \lambda$, `RankBerkeley λ` produces an embedding fixing $\beta$ inside $V_\chi$, restricting via `Elementary.restrictV_intElementary` to an **internally elementary** `IntElementary (vRank β)` witness (even in externally nonstandard models of `ZF`). Consequently `RankBerkeley λ ↔ IntRankBerkeley λ` and `∀ β, Ord β → ¬ FailAt λ β`.
2. **Uniform `ClosedLimit` Formula Compilation (`UT_CL`/`UP_CL`), `choicelessExtendible_reflects_sigma2`, & Cross-Axis Mutual Exclusion (`no_choicelessExtendible_le_leastRankBerkeley`, `choicelessExtendible_rankBerkeley_reflects_below`):**
   - Compiles uniform `ClosedLimit` predicates (`UP_CL.FailAt_up`) to a **single** `Bk.Formula` valid across all `ClosedLimit` ranks, transferring `FailAt` across `ElemEmbV (vRank α) (vRank θ) p`.
   - Proves general zero-Choice $\Sigma_2$ downward reflection `choicelessExtendible_reflects_sigma2` via `leastOrd` + `repl`.
   - Proves **`no_choicelessExtendible_le_leastRankBerkeley` (`⊢ False`)**: no choiceless extendible cardinal $\kappa$ can sit at or below the least rank-Berkeley cardinal $\lambda_{\min}$ ($\kappa \subseteq \lambda_{\min}$); equivalently, **`choicelessExtendible_rankBerkeley_reflects_below`**: `ChoicelessExtendible κ ∧ RankBerkeley λ → ∃ λ₀ ∈ κ, LeastRankBerkeley λ₀`.
3. **Sub-Critical Fixed-Surjection Obstruction (`leastRankBerkeley_no_fixed_surj_onto_pow_lam_sub_crit`):**
   Proves in `[ZF V]` that no $j$-fixed function $W \in V_\tau$ can surject any $j$-fixed domain (in particular any $\theta_0 \subseteq \kappa$) onto $\mathcal{P}(\lambda_{\min})$ because moved singletons $\{\gamma\}$ ($j(\gamma) \neq \gamma$) are omitted.
