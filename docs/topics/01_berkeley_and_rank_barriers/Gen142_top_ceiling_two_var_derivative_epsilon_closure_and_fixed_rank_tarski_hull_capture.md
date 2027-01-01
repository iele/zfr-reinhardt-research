# Wave 47 Gen-142 — Role A (`LW-434`, `v2.37.0-gen142`)

**Campaign 4 Phase 3 Round 8 · Top-Ceiling C (`ZF + rBC(δ) + UA_wf` — 2-Variable Phantom Derivative Closure & Tarski-Hull Capture)**
**Lean Module:** `lean/standalone_cores/Wave47Gen142Cores.lean` (`namespace Wave47Gen142T1`, standalone zero imports, `234` lines, `10,320` B)
**Verification:** `lean -DwarningAsError=true` exit `0`, `leanchecker` exit `0`, `Lean.collectAxioms` `map1: checked=14, bad=0`, `map2: checked=0, bad=0`, `AUDIT_EXIT=0`, `NO_FORBIDDEN_TOKENS`

## 1. Main Theorems Proved (`t1_*`)

### 1.1 2-Variable Transfinite Phantom Derivative Closure
- `t1_iter`, `t1_iter_lt_crit`: Finite-iteration closure under any `κ`-preserving operator `f`.
- `t1_two_var_psi_fixed_and_lt_crit`: Nested `Acc lt` transfinite induction over `γ < κ` proves that for every `γ < κ` and `η < κ`, `Ψ γ η < κ ∧ act j (Ψ γ η) = Ψ γ η`, handling base (`γ = 0`), successor-step (`sup_n (Ψ_β)^n(η)`), and limit (`sup_{β < γ} Ψ_β(η)`) cases uniformly.

### 1.2 Exponential `ε`-Number Absorption & Diagonal `ε_0`-Closure
- `t1_exp_omega_absorption_at_crit`: From `∀ α < κ, expOmega α ≤ ψ0 α < κ` and limit-supremum rules, proves `∀ α < κ, expOmega α < κ` and `expOmega κ = κ` (`ω^κ = κ`).
- `t1_diagonal_epsilon_zero_lt_crit`: Iterates the diagonal operator `Δ^*(α) := Ψ_α(α)` to prove `(∀ n, (Δ^*)^n(0) < κ)`, `ε_0^* < κ`, `ε_0 ≤ ε_0^*`, `ε_0 < κ`, and `ε_0 < δ`.
- `t1_refute_crit_le_epsilon_zero`: Refutes `κ ≤ ε_0` (`False`).

### 1.3 Fixed-Rank Tarski-Hull Sub-Critical Capture
- `t1_tarski_hull_elem_lt_crit`: Under the `LeastRankBerkeley` zero-fixity gap `∀ z, κ ≤ z < δ → j(z) ≠ z`, every `j`-fixed ordinal `z < δ` in `D^*(χ)` satisfies `z < κ`.
- `t1_tarski_hull_sup_lt_crit`: Its `j`-fixed supremum `Θ^*(χ) ≤ κ` upgrades to strict capture `Θ^*(χ) < κ < δ`.
- `t1_refute_tarski_hull_sup_eq_delta`: Refutes `Θ^*(χ) = δ` (`False`).

## 2. Abstraction Boundary & Unverified Hypotheses

- **Kernel-verified in Lean 4 (`[]`):** Nested `Acc lt` induction for 2-variable `Ψ`, `ω^κ = κ`, diagonal `ε_0`-closure, `κ ≤ ε_0` refutation, Tarski-hull sub-critical capture, and `Θ^*(χ) = δ` refutation over abstract `(Ord, Map, lt, le, act, Ψ, expOmega)`.
- **External `ZF` / set-theoretic inputs (not formalized in this standalone file):**
  1. Realization of the 2-variable `OD({h, δ})` table `Ψ_γ(η)` with `j(Ψ_γ(η)) = Ψ_{j(γ)}(j(η))` and Gen-141 base case `Ψ_0(η) < κ`.
  2. Power bound `ω^α ≤ Ψ_0(α)` / `ε_0 ≤ ε_0^*` and limit-supremum rules for `ω^κ` and `ε_0^*`.
  3. `LeastRankBerkeley.lean:20` zero-fixity gap and fixity of `D^*(χ)` / `Θ^*(χ)` under `j : V_τ ≺ V_τ`.
