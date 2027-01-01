# 88th Structural Audit Report (`LW-474` — Wave 51 Gen-155, Role B): `cf(orbitCeiling q ξ) = ω^V` Non-`ClosedRank` Vacuity, Mandatory Unbounded Stabilization Clock, & Choice-Free Finite Prefix Maximum

- **Release:** `v2.50.0-gen155` (Historic `v2.50.0` & **240th Lean 4 Module** Milestone)
- **Zero-Axiom Standalone Formalization:** [`lean/standalone_cores/Wave51Gen155Cores.lean`](../../../../lean/standalone_cores/Wave51Gen155Cores.lean) (`Wave51Gen155T2`, standalone, zero imports, zero `inductive` wrappers, **`[]` zero axioms** across `map₁` & `map₂`, `leanchecker` PASS)
- **First-Order `ZF` Companion Integration:** [`lean/extendible_cliff/OneExtendibleSelfLiftFixedAperiodicity.lean`](../../../../lean/extendible_cliff/OneExtendibleSelfLiftFixedAperiodicity.lean) (`CutSmallGoodM`, `oneExtendible_i3_prefix_seed_stabilizes`, `oneExtendible_i3_unbounded_stabilization_clock`, 60-module `leanchecker --fresh` PASS)

## Audit 1 — The `cf(orbitCeiling q ξ) = ω^V` Non-`ClosedRank` Vacuity Trap

- In `OneExtendibleCliff.lean` line 42, `SmallRowGood h G t` guards its third clause by:
  $$\mathrm{ClosedRank}(h) \longrightarrow \forall k \in h,\ \mathrm{app}(t, k) = k \longrightarrow \mathrm{SmallTests}(k, t) \land \mathrm{SmallRespects}(G, k, t).$$
- For every `ξ ≥ c = crit(q)`, both `orbitCeiling q ξ = sup_{m ∈ ω^V} q^m(succ ξ)` and `limitOrbitCeiling q ξ = sup_{m ∈ ω^V} h_m` admit a cofinal `ω^V`-sequence strictly below `η`, so `cf^V(η) = ω^V` and **`ClosedRank η` ALWAYS fails**!
- Formalized constructively in `Wave51Gen155T2.orbit_refutes_closedRank` (`¬ NoCofinalOmega η`) and `Wave51Gen155T2.vacuous_closedRank_imp` (`NoCofinalOmega η → P` is vacuously true for every `P`).
- **Resolution Verified in `OneExtendibleSelfLiftFixedAperiodicity.lean`:** One **cannot** deduce `SmallRowGood κ (smallRecord κ) (selfLiftFixed κ q n)` from `SmallRowGood η (smallRecord η) (q ↾ V_η)`. Instead, for every `q`-fixed **limit** ordinal `η > ω^V` (`limitOrbitCeiling q …`), `vRank_limit_closed` holds **without `ClosedRank η`** (`k ∈ V_η`, `KW(k, k) ∈ V_η`, `funcs (ω^V) (pow (pow k)) ∈ V_η`, and `smallMakeRow k G ∈ V_η`), allowing unguarded `CutSmallGoodM (vRank κ) η (smallRecord η) w_n` to be transferred directly inside `M = vRank κ` (where `ClosedRank κ` holds by `OneExtendible.props`).

## Audit 2 — Mandatory Unbounded Stabilization Clock (`sup_{i ∈ ω^V} N_i = ω^V`) & Choiceless Calibration

- Even though every seed `b_i = app (oneExtSeed κ p) i` eventually stabilizes at some `N_i ∈ ω^V` (`∀ n ≥ N_i, r_n(b_i) = b_i`), the stabilization thresholds `N_i` **cannot** be bounded by any single `N_* ∈ ω^V`:
  - If `∃ N_* ∈ ω^V, ∀ i ∈ ω^V, r_{N_*}(b_i) = b_i`, then `q_{N_*} := selfLiftFixed κ q N_*` satisfies `Pass κ (oneExtSeries κ p) q_{N_*}` while moving `q^{N_*}(c) < λ(q) < κ`, colliding head-on with `no_1extendible_singleSeq_pass` (`⊢ False`).
- Formalized both in `Wave51Gen155T2.no_uniform_stab_bound` / `stab_clock_unbounded` (`[]` zero axioms) and end-to-end over `ModelsZFAxioms` in `Bk.ModelsZFAxioms.oneExtendible_i3_unbounded_stabilization_clock`.
- **Calibration Note (`ZFC` vs. Choiceless `1-ext(κ) + (V_κ ≺ V_κ)`):** Note that `q : V_κ ≺ V_κ` (`crit(q) = c ∈ κ`) is itself a **choiceless** rank-into-rank hypothesis below `κ`: because `κ` is inaccessible (`ClosedRank κ`) and `λ(q) < κ`, we have `λ(q) + 2 < κ`, so `q ↾ V_{λ(q)+2} : V_{λ(q)+2} ≺ V_{λ(q)+2}` already refutes `AC_{λ(q)^+}` (Kunen's theorem), whereas `ZFC + I_3(λ)` only gives `j : V_{λ+1} ≺ V_{λ+1}` (`crit(j) < λ`, not `V_κ ≺ V_κ` for inaccessible `κ > λ`). Thus `OneExtendible κ ∧ ∃ q c, Elementary (vRank κ) q ∧ CriticalAt q c ∧ c ∈ κ` (`1-ext(κ)` above a Reinhardt rank `V_κ`) is a strictly weaker choiceless fragment of `1-ext(κ) + FirstOrderTR κ`.

## Audit 3 — Choice-Free Finite Prefix Threshold Maximum Over Nonstandard `N ∈ omega V`

- **Verdict: ZERO `AC_ω` required.** Pure internal `omega_induction` on `N ∈ omega V` constructs the uniform prefix threshold `M_N` without `AC_ω` or even `repl`:
  - Base `N = ∅`: `M = ∅`.
  - Step `N ↦ succ N`: `M := bin M_N M_{\text{last}}` (since `bin α β = α ∪ β = max(α, β)` for ordinals `α, β ∈ ω^V`).
- Formalized constructively in `Wave51Gen155T2.uniform_prefix_bound_no_ac` and end-to-end in `Bk.oneExtendible_i3_prefix_seed_stabilizes`.
