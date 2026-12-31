# Wave 47 Gen-136 — Role C (`LW-418`, `v2.31.0-gen136`)

## Scope
Standalone, zero-import, zero-axiom (`[]`) constructive Lean 4 kernel (`lean/standalone_cores/Wave47Gen136Cores.lean`, `namespace Wave47Gen136`, `t3_*` declarations) on Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)`) unifying:
1. Small-order-type cofinal set non-fixity at least-`rBC` `λ_min` (`t3_small_ot_cofinal_nonfix`) and aperiodic orbit persistence across ALL positive iterates `f^{d+1}` (`t3_iter_succ_strict_gap`, `t3_small_ot_cofinal_aperiodic_orbit`).
2. Zero-`CofGtOmega`, zero-`DC_ω` singular `λ_min` whole-sequence hereditary Veblen-`ε`-Cantor refutation (`t3_singular_least_rBC_whole_seq_vc_refutation`, `⊢ False`) via the cofinal-vs.-bounded dichotomy on the Mostowski enumeration `(ot_D, pi_D)`.

## Key Theorems Verified
- `t3_small_ot_cofinal_nonfix`: Derives `ot < crit` directly from `f ot = ot` and the zero-fixity gap on `[crit, lamMin)`, then contradicts the gap at a cofinal image `pi ξ > crit` with `f ξ = ξ`.
- `t3_iter_succ_strict_gap`: By induction on `d : Nat`, every positive iterate `t3_iter f (Nat.succ d)` preserves pointwise fixity below `crit` and strict inflation on `[crit, lamMin)` into `lamMin`.
- `t3_small_ot_cofinal_aperiodic_orbit`: For all `m1 < m2`, derives `actSet m1 ≠ actSet m2` from `t3_iter_succ_strict_gap` + `t3_small_ot_cofinal_nonfix`.
- `t3_VCTree`, `t3_evalVC`, `t3_vcAnchors`, `t3_vcSubLeaves`, `t3_evalVC_fixed_of_anchors_and_subLeaves_fixed`: Hereditary Veblen-`ε`-Cantor expression tree and structural fixity theorem.
- `t3_singular_least_rBC_whole_seq_vc_refutation`: Both the cofinal and bounded branches on `pi_D` derive `False` with zero `CofGtOmega` and zero `DC_ω`.
- `t3_lw418_gen136_master_kernel`: Unified zero-axiom synthesis packaging all results.

## Verification
- Toolchain: Lean `v4.36.0` (`-DwarningAsError=true`).
- Kernel checks: `leanchecker Gen136RoleCCores`, `Lean.collectAxioms` across both `env.constants.map₁` and `env.constants.map₂` (`bad=0`).
- Temporary `.olean` and `_audit_gen136.lean` cleaned up post-verification.
