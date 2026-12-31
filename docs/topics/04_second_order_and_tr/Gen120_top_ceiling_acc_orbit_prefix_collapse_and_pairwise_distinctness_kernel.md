# Wave 42 Gen-120 — Role C (`LW-370`, `v2.15.0-gen120`)

## 370th Structural Lemma Milestone: Constructive Dynamical Orbit-Compression & `Acc`-Founded Prefix-Reduction

**Workspace**: `/working_dir/c_89a755aba91342b5`  
**Module**: `Gen120RoleCCores.lean` (`namespace Wave42Gen120`, zero imports, strictly `[]` axioms)  
**Toolchain**: Lean 4 `v4.36.0` (`-DwarningAsError=true` + `leanchecker` + `Lean.collectAxioms`)

---

## Mathematical Summary (Zero Toy Wrappers)

1. **Part 1 — Deterministic Orbit & Tail-Shift Periodicity**:
   - `t3_orbit step x₀`: `0 ↦ x₀`, `n + 1 ↦ step (orbit n)`.
   - `t3_orbit_shift_eq`: structural induction on `d` proving `orbit i = orbit j → orbit (i + d) = orbit (j + d)`.

2. **Part 2 — Genuine `Acc.rec` Orbit Prefix-Collapse**:
   - `t3_split_ge`: recursive witness `j ≤ n → ∃ d, n = j + d`.
   - `t3_lt_add_of_lt`: `i < j → ∀ d, i + d < j + d`.
   - `t3_acc_lt`: inductive proof of `∀ n : Nat, Acc (fun a b => a < b) n`.
   - `t3_orbit_collision_collapses_to_prefix`: pure `Acc.rec` descent showing `i < j ∧ orbit i = orbit j` collapses every `n : Nat` to some `r < j` with `orbit n = orbit r`.

3. **Part 3 — Strict Orbit Aperiodicity & Pairwise Distinctness**:
   - `t3_finite_prefix_fix_and_no_global_fix_forces_injective_orbit`: chains Theorem 2 with finite-prefix simultaneous fixing (at `N := j`) and global no-seed-fixing to refute any collision `i < j`.
   - `t3_orbit_pairwise_distinct`: symmetric corollary via recursive `t3_trichotomy`.

---

## Verification Table (`Gen120RoleCCores.lean`)

| # | Declaration | Proof Method | Axioms |
|---|-------------|--------------|--------|
| 1 | `t3_split_ge` | Recursion on `j, n` | `[]` |
| 2 | `t3_lt_add_of_lt` | Induction on `d` | `[]` |
| 3 | `t3_acc_lt` | Induction on `n` + `t3_trichotomy` | `[]` |
| 4 | `t3_orbit_shift_eq` | Induction on `d` | `[]` |
| 5 | `t3_orbit_collision_collapses_to_prefix` | Genuine `Acc.rec` descent on `t3_acc_lt` | `[]` |
| 6 | `t3_finite_prefix_fix_and_no_global_fix_forces_injective_orbit` | Prefix fixing at `j` + (5) | `[]` |
| 7 | `t3_orbit_pairwise_distinct` | `t3_trichotomy` + (6) | `[]` |
