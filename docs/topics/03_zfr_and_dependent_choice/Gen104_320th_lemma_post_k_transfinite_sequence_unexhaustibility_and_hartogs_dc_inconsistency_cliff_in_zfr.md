# Wave 38 Gen-104 — Track 1 (`LW-320`, `v1.99.0-gen104`)

**Milestone:** 320th Structural Lemma & 180th Total Module Milestone — Direct Assault on the Post-`K` Final Wall (Fast-Track Zero-Axiom Mode `[]` + Backward Contradiction Targeting).

## Mathematical Target

1. **Post-`K` Transfinite Sequence Unexhaustibility:**
   $$\forall \Theta \in \mathrm{Ord},\; \forall \vec{X} \in \mathcal{P}(\lambda)^\Theta,\; \mathcal{P}(\lambda) \setminus \mathrm{OD}(\{K, \vec{X}\}) \neq \varnothing.$$
2. **Exact Hartogs–`DC` Inconsistency Cliff:**
   - `ZFR + DC_{ℵ(P(λ))} ⊢ False` (collides with Hartogs' theorem `¬(ℵ(P(λ)) ↪ P(λ))`).
   - `λ-DC` stops strictly below `λ^+ ≤ ℵ(P(λ))` without triggering Hartogs' contradiction (OPEN boundary).

## Standalone Lean 4 Module

- **File:** `/working_dir/c_6705a5668959e9be/Gen104Track1Cores.lean`
- **Namespace:** `Wave38Gen104`
- **Imports:** None (standalone zero-axiom Lean 4 `v4.36.0`)
- **Inductives:** `t1_ODWitness`, `t1_PostKKunenModel`, `t1_HartogsDCModel` (all annotated with `set_option genInjectivity false in`)

### 8 Required Public `t1_`-Prefixed Theorems

| # | Theorem | Statement Summary |
|---|---|---|
| 1 | `t1_od_code_injection` | Canonical least-code map `t1_odCode` on `t1_ODWitness` is injective into `Code` (`t1_odCode w1 = t1_odCode w2 → t1_odVal w1 = t1_odVal w2`). |
| 2 | `t1_od_well_order` | Pulling back `codeLt` along `t1_odCode` induces a constructive well-ordering `t1_isWO` on `OD({A})`. |
| 3 | `t1_omega_jonsson_contradiction` | Abstract `ω`-Jonsson fixed-image contradiction: if `jImg` is closed under `F`, misses `kap0`, and `F` hits `kap0` on a sequence in `jImg`, then `False`. |
| 4 | `t1_post_k_unexhaustible` | For every parameter `A`, `¬ ∀ Y : Subset, t1_isOD evalOD A Y`. |
| 5 | `t1_post_k_seq_unexhaustible` | Specialization to `A = pair K Xseq` for every `K : Subset` and `Xseq : OrdIdx → Subset`. |
| 6 | `t1_hartogs_dc_inconsistency` | Combines `t1_not_wo_not_covered` (constructive non-coverage of any non-well-orderable `Z` by an `< α`-indexed injection) with `dc_ext` and `hartogs` to derive `False`. |
| 7 | `t1_finite_pigeonhole_hartogs` | Constructive finite-rank Hartogs/pigeonhole theorem on `Nat`: `(∀ i ≤ B, f i < B) → ¬ t1_InjOnLe B f` (zero `omega`, zero `Classical`). |
| 8 | `t1_post_k_cliff_summary` | Combined dichotomy packaging `t1_post_k_seq_unexhaustible`, `t1_hartogs_dc_inconsistency`, and `t1_below_hartogs_no_collision` (`Θ < B`). |

### Supporting Helpers

- `t1_pullback_wo`, `t1_not_wo_not_covered`, `t1_below_hartogs_no_collision`, `t1_le_of_lt_nat`, `t1_lt_or_eq_or_gt`, `t1_lt_of_le_ne`, `t1_exists_eq_on_le`.
- All unexhaustibility conclusions are stated constructively as `¬ ∀ Y, t1_isOD evalOD A Y` to avoid `Classical.not_forall`.

## Verification Results

- **Toolchain:** `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- `lean -DwarningAsError=true Gen104Track1Cores.lean`: **exit `0`**
- `lean -DwarningAsError=true -o Gen104Track1Cores.olean Gen104Track1Cores.lean`: **exit `0`**
- `leanchecker Gen104Track1Cores`: **exit `0`**
- `Lean.collectAxioms` audit (via `CoreM` over all `Wave38Gen104.*` declarations):
  - `map1: checked=74, bad=0`
  - `map2: checked=0, bad=0`
  - `EXIT_AXIOMS=0`
- Forbidden-token `grep`: clean of code matches (only line 232 comment mentioning avoided tactics).

## Scope & Abstraction Boundary

- The standalone Lean 4 module proves the algebraic/order-theoretic core of the Post-`K` Final Wall constructively over abstract `t1_PostKKunenModel`, `t1_HartogsDCModel`, and finite-rank `Nat` prototypes.
- Discharging the model fields (`notWO` via `L[C_◁, C_{j_1}] ⊨ ZFC` + Kunen's `ω`-Jonsson obstruction, Hartogs' theorem in full `ZF`, and `DC_{ℵ(P(λ))}` transfinite recursion) inside `ZFR` is a metatheoretic instantiation outside the zero-import Lean module.
