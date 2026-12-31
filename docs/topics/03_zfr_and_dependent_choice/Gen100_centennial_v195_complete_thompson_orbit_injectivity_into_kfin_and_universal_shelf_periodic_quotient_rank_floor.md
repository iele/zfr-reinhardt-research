# Wave 37 Gen-100 (CENTENNIAL!) — Track 1 (`LW-308`, `v1.95.0-gen100`)

**Milestone:** Octuple Jubilee — 100th Gen Centennial, `v1.95.0`, 110th Standalone Core, 310th Lemma, 460th Note & 140,000+ Original Lines  
**Core Formalization:** `/working_dir/c_6705a5668959e9be/Gen100Track1Cores.lean` (namespace `Wave37Gen100`)  
**Mode:** Fast-Track Zero-Axiom (`[]`), Standalone Lean 4 (`v4.36.0`), Zero Imports, Zero `Classical` / `DC` / `AC` / `propext` / `funext`

## 1. Mathematical Target

1. **Pure-Arithmetic Range Injectivity & Complete `F^+` Orbit Injectivity Into `[K]_fin` (`xs(K) = ys(K) ↔ xs = ys`, Even Across Same-Length Words)**:
   - Any two strictly increasing maps `f, g : Nat → Nat` with the exact same range are pointwise equal (`∀ n, f n = g n`), proved by strong/fuel induction on `n` with zero `Classical` and zero `propext`.
   - Every Thompson generator `t1_step a` and therefore every word `t1_evalOuter w` is strictly increasing on `Nat`.
   - Combining range injectivity, strict monotonicity, and ascending normal-form uniqueness (`LW-305`), for any two ascending words `xs, ys : List Nat` (even when `xs.length = ys.length`), `(∀ y, t1_imgK xs y ↔ t1_imgK ys y) ↔ xs = ys`, where `t1_imgK w y := ∃ n, t1_evalOuter w n = y`.

2. **Universal Shelf Periodic-Quotient Rank Dichotomy & Minimal Rank Floor `rk(Q) ≥ λ + 2`**:
   - Modeled via `set_option genInjectivity false in inductive t1_ShelfModel` (zero `structure`) combining:
     - `Acc.rec` rank-rigidity below `crit(e)`: `rk(x) < crit → eSet x = x`;
     - `LW-302` zero-fixed-ordinal rigidity on `[crit(e), λ)`: `crit ≤ γ < λ → γ < eOrd γ`, `γ < λ → eOrd γ < λ`, `crit ≤ γ → crit ≤ eOrd γ`;
     - Rank elementarity `rk (eSet x) = eOrd (rk x)` and membership rank monotonicity `mem x y → rk x < rk y`;
     - Ghost-core erasure at `λ`: `rk y = λ → (∀ m, ∃ z, Nat.repeat eSet m z = y) → eSet y = y`.
   - Any non-fixed (`eSet y ≠ y`) periodic (`∃ p, t1_SetIter eSet (p + 1) y = y`) and infinitely divisible (`∀ m, ∃ z, Nat.repeat eSet m z = y`) set `y` must satisfy `rk y ≥ λ + 1`.
   - Consequently, every `e`-invariant set `Q` (`eSet Q = Q`) containing such a `y ∈ Q` satisfies `rk(Q) ≥ λ + 2` (`Q ∉ V_{λ+2}`), pinning `V_{λ+3} \ V_{λ+2}` as the minimal periodic-quotient rank across the entire shelf `A_j`.

## 2. Public `t1_`-Prefixed Theorems (8 Required Core Results)

1. `t1_strict_mono_range_eq` — Range injectivity of strictly increasing maps `Nat → Nat`.
2. `t1_step_strict_mono` — `x < y → t1_step a x < t1_step a y`.
3. `t1_evalOuter_strict_mono` — `∀ (w : List Nat) (x y : Nat), x < y → t1_evalOuter w x < t1_evalOuter w y`.
4. `t1_asc_normal_form_unique` — Ascending normal-form uniqueness of `F^+` on `Nat` (`LW-305`).
5. `t1_thompson_orbit_injective` — `(∀ y : Nat, t1_imgK xs y ↔ t1_imgK ys y) ↔ xs = ys` for ascending `xs, ys`.
6. `t1_thompson_orbit_same_len_distinct` — Distinct same-length ascending words have distinct `[K]_fin` orbits.
7. `t1_shelf_rank_fix_below_lambda` — Non-fixed periodic & infinitely divisible `y` has `succOrd lam ≤ rk y`.
8. `t1_shelf_periodic_quotient_rank_floor` — Any `e`-invariant `Q` containing such a `y ∈ Q` has `succOrd (succOrd lam) ≤ rk Q`.

## 3. Pure Zero-Axiom Helper Layer

Self-contained helpers (no `Classical`, `propext`, `funext`, `omega`, `Quot.sound`):
`t1_le_of_lt`, `t1_lt_or_ge`, `t1_strict_mono_of_step`, `t1_strict_mono_le`, `t1_le_antisymm`, `t1_step_lt`, `t1_step_ge`, `t1_step_ge_self`, `t1_evalOuter_fix_below`, `t1_evalOuter_ge_self`, `t1_evalOuter_moves_head`, `t1_OrdIter`, `t1_SetIter`, `t1_rk_iter`, and `t1_eOrd_iter_lt_lam`.

## 4. Verification Results

- **Compiler check:** `lean -DwarningAsError=true Gen100Track1Cores.lean` → exit `0`
- **Object build:** `lean -DwarningAsError=true -o Gen100Track1Cores.olean Gen100Track1Cores.lean` → exit `0`
- **External checker:** `leanchecker Gen100Track1Cores` (with `LEAN_PATH=".:$(lean --print-libdir)"`) → exit `0`
- **Axiom audit (`Lean.collectAxioms`):**
  - `AUDIT map1: checked=78, bad=0`
  - `AUDIT map2: checked=0, bad=0`
- **Forbidden-token grep:** zero code matches (only line 22 comment `-- Pure zero-axiom arithmetic helpers (zero Classical, propext, funext, omega)`).

## 5. Scope & Abstraction Boundary

Part 1 formalizes the exact combinatorial action of `F^+` on `Nat` (modeling the critical spine `K = {κ_n : n ∈ ℕ}`) and its injective orbit map into subsets of `Nat` (`t1_imgK`). Part 2 formalizes the rank-floor deduction from an explicit `t1_ShelfModel` capturing rank elementarity, `Acc.rec` rank-rigidity below `crit(e)`, `LW-302` zero-fixed-ordinal rigidity on `[crit(e), λ)`, and Ghost-Core erasure at `λ`. Deriving those interface laws directly inside `ZFR` from an elementary embedding `j : V_λ → V_λ` is outside the scope of this standalone zero-import Lean 4 kernel module.
