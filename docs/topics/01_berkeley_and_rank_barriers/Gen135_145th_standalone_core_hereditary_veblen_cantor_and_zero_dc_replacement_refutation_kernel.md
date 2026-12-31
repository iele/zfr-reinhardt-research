# Wave 47 Gen-135 — Role C (`LW-415`, `v2.30.0-gen135`) — 145th Standalone Core

## Scope
Standalone, zero-import, zero-axiom (`[]`) constructive Lean 4 kernel (`lean/standalone_cores/Wave47Gen135Cores.lean`, `namespace Wave47Gen135`, `t3_*` declarations) on Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)`) launching Campaign 4 Phase 3 — **145th Standalone Zero-Axiom Core Milestone** — unifying:
1. Constructive Hereditary Veblen-`ε`-Cantor expression trees (`t3_VCTree`, `t3_evalVC`, `t3_vcAnchors`, `t3_vcSubLeaves`) with zero-`DC_ω` `maxOp` bounding under `cf^V(δ) > ω` and `rBC(δ)` finite-anchor-hull refutation (`⊢ False`).
2. Zero-`DC_ω`, zero-choice functional-relation Least-Rank Replacement refutation for arbitrary non-uniform `Def(V_θ, F_ord ∪ V_δ)` (`t3_least_witness_unique`, `t3_pointwise_def_replacement_refutation`, `⊢ False`).

## Key Theorems Verified
- `t3_mem_append`, `t3_foldMax_lt_delta`, `t3_le_foldMax_of_mem`: Pure structural list membership and `maxOp` supremum fold lemmas.
- `t3_evalVC_fixed_of_anchors_and_subLeaves_fixed`: Structural induction proving any map commuting with both `cb` and `vb` that fixes all `anchor` and `subDelta` leaves fixes `t3_evalVC cb vb t`.
- `t3_cfGtOmega_rBC_hereditary_veblen_cantor_refutation`: Pure-`ZF` refutation (`⊢ False`, zero `DC_ω`) even for infinitely many distinct `ε`-numbers and nested Veblen points over a finite anchor set `F_anchors`.
- `t3_least_witness_unique`: Strict uniqueness of least witness on any strict linear order `(α, lt)`.
- `t3_pointwise_def_replacement_refutation`: Pure-`ZF` refutation (`⊢ False`, zero `DC_ω`, zero `Classical.choice`) from pointwise non-uniform sub-`δ` definability via functional least-rank relation + `CofGtOmegaRel` + `rBC_pin`.
- `t3_lw415_145th_core_master_kernel`: Unified zero-axiom synthesis packaging both refutations.

## Verification
- Toolchain: Lean `v4.36.0` (`-DwarningAsError=true`).
- Kernel checks: `leanchecker Gen135RoleCCores`, `Lean.collectAxioms` across both `env.constants.map₁` and `env.constants.map₂` (`bad=0`).
- Temporary `.olean` and `_audit_gen135.lean` cleaned up post-verification.
