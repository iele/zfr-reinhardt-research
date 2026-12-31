# Wave 42 Gen-119 — Role A Top-Ceiling Deep-Drill Round 2 (`LW-365`, `v2.14.0-gen119`)

- **Target**: Layer 2 of `1-ext(κ) + TR(κ) (+ λ_0-DC)` and `oneExtSeries(κ, p) = ⟨D_i : i < ω⟩` (`p : V_{κ+1} ≺ V_{H+1}`, `β_0 = κ`, `D_i = {A ⊆ κ : β_i ∈ p(A)}`, `β_{i+1} = ρ_κ(D_i) < Θ(V_{κ+1})`).
- **Companion Lean Kernel**: `Gen119RoleACores.lean` (`namespace Wave42Gen119`, zero imports, strictly `[]` axioms, **zero `inductive` wrapper types** — pure polymorphic constructive theorems).

## 1. Identity `p(q_m) = t_m` & Finite-Prefix Pass Theorem
- For any nontrivial `q : V_κ ≺ V_κ` (`crit(q) < κ`), its `m`-th self-application iterate `q_m := ⋃_{ξ < κ} q^m(q ↾ V_ξ) ∈ V_{κ+1}` pushes forward under `p : V_{κ+1} ≺ V_{H+1}` to `p(q_m) = t_m : V_H ≺ V_H` (`t = p(q)`).
- Hence `Fix_κ(q_m) ∈ D_i ↔ β_i ∈ p(Fix_κ(q_m)) = Fix_H(t_m) ↔ t_m(β_i) = β_i`.
- Under stabilization `∀ i m, m_q(i) ≤ m → t_m(β_i) = β_i`, setting `M_N := t1_prefixMax m_q N` (`∀ i ≤ N, m_q(i) ≤ M_N`) yields `t_{M_N}(β_i) = β_i` and `Fix_κ(q_{M_N}) ∈ ⋂_{i ≤ N} D_i` for every finite `N < ω` (`t1_finite_prefix_pass_iff_lifted_fix`, `t1_exists_finite_prefix_pass`).

## 2. Unbounded Stabilization Clock (`sup_i m_q(i) = ω`, Pure `ZF`)
- Colliding (1) against the Empty-Pass Obstruction (`∀ m, (∀ i, Fix_κ(q_m) ∈ D_i) → False`):
  - No single iterate `t_m` fixes the full seed `⟨β_i : i < ω⟩`, so `vec{β} ∉ HEF(p(q)) = ⋃_{m<ω} Fix(t_m)` (`t1_seed_vec_not_in_HEF`).
  - No finite `M < ω` bounds `m_q(i)` for all `i < ω` (`∀ M, (∀ i, m_q i ≤ M) → False`), proving `sup_{i<ω} m_q(i) = ω` simultaneously for every nontrivial `q : V_κ ≺ V_κ` (`t1_unbounded_stabilization_clock_sup_omega`).

## 3. Exact `K_H` Seed Dichotomy Under `μ-DC` (`ω ≤ μ ≤ λ_0`)
- From `K_H ≤ sup_{i<ω} β_i` (every upper bound `α` of `beta` satisfies `K_H ≤ α`):
  - **Constructive cofinality refutation (`t1_KH_seed_dichotomy_under_mu_DC`)**: No `α < K_H` can bound `⟨β_i : i < ω⟩` (`∀ α < K_H, ¬(∀ i, β_i ≤ α)`).
  - **Branch I (Finite-Step Escape, `t1_finite_step_escape_persists`)**: If `K_H ≤ β_{i_0}` for some `i_0 < ω` and `beta` is weakly increasing, then `∀ i ≥ i_0, K_H ≤ β_i`.
  - **Branch II (Cofinal `ω`-Approach)**: If `sup_i β_i = K_H` with `K_H ∉ N_H` while `N_H` is `sup`-closed, then `⟨β_i : i < ω⟩ ∉ N_H` (`(N_H)^ω ⊈ N_H`) even under `λ_0-DC`.

## 4. Lean 4 Zero-Axiom Verification (`Gen119RoleACores.lean`)
| # | Declaration | Role |
|---|---|---|
| 1 | `t1_max`, `t1_le_max_left`, `t1_le_max_right` | Pure recursive `Nat` maximum (no `Decidable`/banned lemmas) |
| 2 | `t1_prefixMax`, `t1_le_prefixMax` | Prefix max satisfying `∀ i ≤ N, f i ≤ t1_prefixMax f N` |
| 3 | `t1_finite_prefix_pass_iff_lifted_fix` | Bridge equivalence + finite-prefix stabilization at `M_N` |
| 4 | `t1_exists_finite_prefix_pass` | `∀ N, ∃ M, ∀ i ≤ N, inD i (q_iter M)` |
| 5 | `t1_seed_vec_not_in_HEF` | `vec{β} ∉ HEF(p(q))` from Empty-Pass Obstruction |
| 6 | `t1_unbounded_stabilization_clock_sup_omega` | `∀ M, ¬(∀ i, m_q i ≤ M)` (`sup_i m_q(i) = ω`) |
| 7 | `t1_KH_seed_dichotomy_under_mu_DC` | Refutes any bound `α < K_H` and derives `⟨β_i⟩ ∉ N_H` |
| 8 | `t1_finite_step_escape_persists` | `K_H ≤ β_{i_0} → ∀ i ≥ i_0, K_H ≤ β_i` |
| 9 | `t1_gen119_lw365_master_synthesis` | Master synthesis bundling (4), (6), and (7) |

| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen119RoleACores.olean Gen119RoleACores.lean` | `COMPILE_EXIT=0` |
| `leanchecker Gen119RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`map₁` / `map₂` for `Wave42Gen119.*`) | `map1: checked=27, bad=0` · `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |
