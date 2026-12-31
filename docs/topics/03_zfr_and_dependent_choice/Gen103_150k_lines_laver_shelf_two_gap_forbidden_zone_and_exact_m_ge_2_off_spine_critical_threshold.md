# Wave 38 Gen-103 — Track 1 (`LW-317`, `v1.98.0-gen103`)

**Milestone:** 150,000+ Total Zero-Axiom Lines & 140th Original Module Milestone (Fast-Track Zero-Axiom Mode `[]` + Backward Contradiction Targeting).

## Mathematical Target

The Free Laver Shelf Two-Gap Forbidden Zone and Exact `m ≥ 2` Off-Spine Critical-Point Threshold in `ZFR` (modeled cleanly over an abstract ordinal-like shelf `t1_OrdShelfModel`):

1. **Two-Gap Forbidden Zone:**
   $$\mathrm{Crit}(\langle \mathcal{A}_j, \star, \circ \rangle^+) \cap \bigl((\kappa_0, \kappa_1) \cup (\kappa_1, \kappa_2)\bigr) = \varnothing.$$
2. **Exact `m ≥ 2` Off-Spine Critical-Point Threshold:**
   $$\bigl(\exists t \in \mathcal{A}_j,\; \kappa_m < \mathrm{crit}(t) < \kappa_{m+1}\bigr) \iff m \ge 2.$$

## Standalone Lean 4 Module

- **File:** `/working_dir/c_6705a5668959e9be/Gen103Track1Cores.lean`
- **Namespace:** `Wave38Gen103`
- **Imports:** None (standalone zero-axiom Lean 4 `v4.36.0`)
- **Inductives:** `t1_ShelfTerm`, `t1_OrdShelfModel` (both annotated with `set_option genInjectivity false in`)

### 8 Required Public `t1_`-Prefixed Theorems

| # | Theorem | Statement Summary |
|---|---|---|
| 1 | `t1_shelf_preserves_safe_zone` | For every `t : t1_ShelfTerm`, `crit t ∈ S` and `∀ x ∈ S, eval t x ∈ S`, where `S := {κ_0, κ_1} ∪ [κ_2, ∞)` (proved via unpacked helper `t1_shelf_preserves_safe_zone_aux`). |
| 2 | `t1_crit_gap0_empty` | `∀ t : t1_ShelfTerm, ¬ (κ 0 < crit t ∧ crit t < κ 1)`. |
| 3 | `t1_crit_gap1_empty` | `∀ t : t1_ShelfTerm, ¬ (κ 1 < crit t ∧ crit t < κ 2)`. |
| 4 | `t1_comp_preserves_safe_zone` | Every composition `w : List t1_ShelfTerm` keeps `t1_critComp M w ∈ S` and preserves `S` under `t1_evalComp M w`. |
| 5 | `t1_e0_off_spine` | Minimal 4-leaf witness `t1_E0 := app t1_L2 t1_L1` satisfies `crit t1_E0 = eval t1_L2 (κ 1)` and `κ 2 < crit t1_E0 < κ 3`. |
| 6 | `t1_off_spine_seq_in_interval` | Recursive sequence `t1_offSpineSeq k` satisfies `κ (k + 2) < crit (t1_offSpineSeq k) < κ (k + 3)` for every `k : Nat`. |
| 7 | `t1_off_spine_crit_threshold` | `(∃ t : t1_ShelfTerm, κ m < crit t ∧ crit t < κ (m + 1)) ↔ 2 ≤ m`. |
| 8 | `t1_comp_no_gap_escape` | No composition `w : List t1_ShelfTerm` maps any `x ∈ S` into `(κ 0, κ 1) ∪ (κ 1, κ 2)`. |

### Key Implementation Notes

- Extracted `t1_shelf_preserves_safe_zone_aux` taking unpacked fields of `t1_OrdShelfModel` so the induction over `t1_ShelfTerm` never encounters unreduced `t1_kap`/`t1_eval`/`t1_crit` projections.
- Rewrote `t1_critComp` with non-overlapping constructor matches (`[]`, `t :: []`, `t :: u :: us`) to eliminate `propext` that Lean 4's equation compiler generated on overlapping patterns (`[t]` vs. `t :: ts`).
- Zero-axiom arithmetic helpers (`t1_le_of_lt`, `t1_lt_or_ge`, `t1_kap_step`, `t1_safe_ge_kap0`, `t1_safe_gt_kap0_ge_kap1`, `t1_safe_gt_kap1_ge_kap2`, `t1_eval_le_mono`, `t1_safe_not_gap0`, `t1_safe_not_gap1`, `t1_safe_min`) avoid `Classical`, `propext`, `funext`, `omega`, and forbidden `Nat` lemmas.

## Verification Results

- **Toolchain:** `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- `lean -DwarningAsError=true Gen103Track1Cores.lean`: **exit `0`**
- `lean -DwarningAsError=true -o Gen103Track1Cores.olean Gen103Track1Cores.lean`: **exit `0`**
- `leanchecker Gen103Track1Cores`: **exit `0`**
- `Lean.collectAxioms` audit (via `CoreM` over all `Wave38Gen103.*` declarations):
  - `map1: checked=94, bad=0`
  - `map2: checked=0, bad=0`
  - `EXIT_AXIOMS=0`
- Forbidden-token `grep`: clean of code matches (only line 55 comment mentioning avoided tactics/axioms).

## Scope & Abstraction Boundary

- The Lean module proves the theorems in full generality for any `t1_OrdShelfModel` (strictly monotone, non-decreasing, fixing below `crit`, strictly moving `crit`, with `crit (u ⋆ v) = u(crit v)` and the left-distributive application law `(u ⋆ v)(u(x)) = u(v(x))`) instantiated over `Nat`.
- Connecting `t1_OrdShelfModel` to a transfinite ordinal rank `λ` and elementary embeddings `j : V_λ ≺ V_λ` in `ZFR` is a metatheoretic instantiation outside the standalone zero-import Lean file.
