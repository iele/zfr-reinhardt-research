# Wave 47 Gen-141 — Role A (`LW-431`, `v2.36.0-gen141`)

**Campaign 4 Phase 3 Round 7 · Top-Ceiling C (`ZF + rBC(δ) + UA_wf` — Critical-Point `Φ^*`-Closure & `ω²` Floor)**
**Lean Module:** `lean/standalone_cores/Wave47Gen141Cores.lean` (`namespace Wave47Gen141T1`, standalone zero imports, `274` lines, `12,093` B)
**Verification:** `lean -DwarningAsError=true` exit `0`, `leanchecker` exit `0`, `Lean.collectAxioms` `map1: checked=18, bad=0`, `map2: checked=0, bad=0`, `AUDIT_EXIT=0`, `NO_FORBIDDEN_TOKENS`

## 1. Main Theorems Proved (`t1_*`)

### 1.1 Universal Critical-Point `Φ^*`-Closure & Exact Normal Fixed-Point Law
- `t1_crit_phi_strict_closure`: For any `(h, localRecord(h^+), δ, s^*)`-fixing elementary response `j` with `κ = crit(j) < δ` and any `η < κ`, `j` fixes `η` and commutes with `Φ^*`, so `j(Φ^*(η)) = Φ^*(η)`. Since `j ↾ arena(h^+)` moves `κ`, minimality gives `Φ^*(η) ≤ κ`, and `j(κ) ≠ κ` upgrades this to strict closure: `η + ω ≤ Φ^*(η) < κ` and `j(Φ^*(η)) = Φ^*(η)`.
- `t1_tower_below_crit_and_fixed`: Pure `Acc lt` transfinite induction shows `∀ α < κ, ξ_α < κ ∧ j(ξ_α) = ξ_α`.
- `t1_crit_is_normal_fixed_point`: `ξ_κ = κ` (exact normal fixed point of the phantom tower `⟨ξ_α⟩`).

### 1.2 Additive `ω²`-Closure & Small-Critical-Point Refutations
- `t1_iter_add_omega`, `t1_add_omega_mul_lt_crit`: Induction on `m : Nat` gives `∀ α < κ, ∀ m : Nat, α + ω · m < κ`.
- `t1_add_omega_sq_le_crit`: `∀ α < κ, α + ω² ≤ κ` (additive `ω²`-closure of every `(h, δ, s^*)`-fixing critical point).
- `t1_refute_crit_le_phi_zero`, `t1_refute_crit_below_omega_sq`, `t1_omega_sq_lt_delta`: Refutes `κ ≤ Φ^*(0)` and `κ ≤ ω · m` (`False`), and proves `ω² < δ`.

### 1.3 Transfinite Minimal-Witness-Pool Disjointness
- `t1_MinAllPassPool` & `t1_transfinite_all_pass_pool_disjoint`: Whenever `Φ^*(ξ_α) ≤ ξ_β`, `W^*_∞(ξ_α) ∩ W^*_∞(ξ_β) = ∅`.
- `t1_all_pass_disjoint_from_fin_prefix_pool`: Whenever `xFin M (ξ_α) < Φ^*(ξ_α) ≤ ξ_β`, `W^*_∞(ξ_β) ∩ W_M(ξ_α, s^*) = ∅`.

## 2. Abstraction Boundary & Unverified Hypotheses

- **Kernel-verified in Lean 4 (`[]`):** Strict closure under `crit(j)`, `Acc lt` tower induction, normal fixed-point identity `ξ_κ = κ`, `α + ω · m < κ` and `α + ω² ≤ κ`, small-critical-point refutations, and pairwise disjointness of minimal witness pools over abstract `(Ord, Map, lt, le, act, Φ, addOmega, addOmegaSq, ξ)`.
- **External `ZF` / set-theoretic inputs (not formalized in this standalone file):**
  1. Realization of `Φ^*(η) = x_∞(η, s^*)` and verification that `j ↾ arena(h^+)` is a valid `LocalGood` all-pass witness fixing `[0, η]` and moving `κ`.
  2. Commutation `j(Φ^*(η)) = Φ^*(j(η))` from `j` fixing `(h, localRecord(h^+), δ, s^*)`.
  3. Gen-140 lower bound `η + ω ≤ Φ^*(η)` and limit-supremum properties `hLimLe`, `hLimGe`, `hOmegaSqLub`.
