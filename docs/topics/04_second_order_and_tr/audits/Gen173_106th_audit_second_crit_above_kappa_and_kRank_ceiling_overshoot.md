# 106th Structural Audit (`Gen-173`, `LW-528`, Stage 1 / Direction B): After Killing Escape Door B — Exact Exhaustive Calibration of the Only Two Surviving Doors

- **Audit Core**: `Wave63Gen173T2` in [`lean/standalone_cores/Wave63Gen173Cores.lean`](../../../../lean/standalone_cores/Wave63Gen173Cores.lean) (183rd standalone core; strictly `[]` axioms across `map₁` and `map₂`, `leanchecker` PASS)
- **Audit Verdict**: **Escape Door B (same-rank twin swap) is 100% DEAD in pure `ZF`** (`ketonen_rigidity_kills_same_rank_swap`). Bare `1-ext(κ) + IsIntElem(V_κ, q)` and `1-ext(κ) + TR(κ)` remain **open (`+0`)** through an **exhaustively proved dichotomy** (`surviving_doors_exhaustive`) of exactly two surviving doors:

1. **Surviving Door 1 — Second Critical Point $\gamma \in (\kappa, H)$ (`second_crit_above_kappa_escapes_fix_kRank`, `map₁`)**:
   $r_0$ moves $c_0 < \kappa$, fixes $[\kappa, \gamma)$ pointwise, and jumps at a second critical point $\gamma \in (\kappa, H)$ with $\mathrm{kRank}(u) = \gamma < r_0(\gamma) = \mathrm{kRank}(r_0(u))$.
2. **Surviving Door 2 — `kRank(trace) ≥ H` Ceiling Overshoot (`kRank_overshoots_H_escapes_second_crit_in_H`, `map₂`)**:
   $r_0$ has NO second critical point inside $(\kappa, H)$ (fixing $[\kappa, H)$ pointwise), while $\mathrm{kRank}(u) \ge H$ lies outside $V_H$, so strict Ketonen ascent occurs above $H$ without contradicting $r_0 \upharpoonright [\kappa, H) = \mathrm{id}$.
