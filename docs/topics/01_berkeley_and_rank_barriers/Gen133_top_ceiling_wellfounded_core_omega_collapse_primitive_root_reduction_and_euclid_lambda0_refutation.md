# Wave 46 Gen-133 — Role A (`LW-407`, `v2.28.0-gen133`)

**Campaign 4 Phase 2 Round 3 · Top-Ceiling C (`ZF + rBC(λ) + DC_ω`)**
**Lean Module:** `lean/standalone_cores/Wave46Gen133Cores.lean` (`namespace Wave46Gen133`, standalone zero imports, `438` lines, `16,612` B)
**Verification:** `lean -DwarningAsError=true` exit `0`, `leanchecker` exit `0`, `Lean.collectAxioms` `map1: checked=42, bad=0`, `map2: checked=0, bad=0`, `AUDIT_EXIT=0`, `NO_FORBIDDEN_TOKENS`

## 1. Main Theorems Proved (`t1_*`)

### 1.1 Unconditional Well-Founded `Core_ω(q_0) = Fix(q_0)` Collapse (Zero `DC_ω`)
- `t1_inj_of_strict_mono`: Strict monotonicity + trichotomy + irreflexivity imply injectivity.
- `t1_preimage_step_lt`: If `q_0(w) = y` and `y < q_0(y)`, then `w < q_0(w)` and `w < y`.
- `t1_in_core_omega_preimage`: If `q_0(w) = y` and `y ∈ Core_ω(q_0)`, then `w ∈ Core_ω(q_0)` (by injectivity of `q_0` on `hCore (r + 1)`).
- `t1_acc_moved_not_in_core_omega`: Pure `Acc lt` induction (Foundation in `ZF`, zero `DC_ω`) shows `y < q_0(y) ⇒ y ∉ Core_ω(q_0)`.
- `t1_wellfounded_core_omega_eq_fix`: Under `∀ y, Acc lt y` and non-decreasingness `x < q_0(x) ∨ q_0(x) = x`, `y ∈ Core_ω(q_0) ↔ q_0(y) = y`.
- `t1_acc_primitive_root_decomposition`: Under `Acc lt y`, `y < q_0(y)`, and range-splitting `∀ z, (∃ w, q_0 w = z) ∨ (∀ w, q_0 w ≠ z)`, there exist `d : Nat` and `y_root : Ord` such that `q_0^d(y_root) = y`, `y_root ∉ ran(q_0)`, and `y_root < q_0(y_root)`.

### 1.2 General Partial Laver-Conjugation & Depth-`0` Jump Reduction
- `t1_partial_laver_conj`: For `L_0 := q_0`, `L_{r+1} := q_0 · L_r` under `(q_0 · e)(q_0(u)) = q_0(e(u))`,
  `L_{d+m}(q_0^d(u)) = q_0^d(L_m(u))` for all `d, m : Nat` and `u : Ord`.
- `t1_laver_eq_q0_at_le_depth` / `t1_laver_nonfix_at_le_depth`: For all `r ≤ d`, `L_r(q_0^d(y_root)) = q_0(q_0^d(y_root))`, so `L_r` cannot fix `y = q_0^d(y_root)` at or below its divisibility depth `d`.
- `t1_laver_depth_jump_iff_root_jump`: For all `m : Nat`,
  `L_{d+m}(q_0^d(y_root)) = q_0^d(y_root) ↔ L_m(y_root) = y_root`.

### 1.3 Kunen `λ_0(q_0)` Tower Invariance, Base-`λ_0` Euclidean Fixity & Pure-`ZF` Refutation
- `t1_iter_kappa_shift` / `t1_tower_crit_shift` / `t1_tower_crit_orbit_shift`: Given `κ (n + 1) = q_0(κ n)`, for all `m ≥ r`, `L_r(κ m) = κ (m + 1)`, and for all `n : Nat`, `L_r^n(κ r) = κ (r + n)`. Thus every `L_r` shares the exact same cofinal `ω`-critical tower tail `{κ_{r+n} : n < ω}` and supremum `lam0 = λ_0(q_0)`.
- `t1_moves_tail_below_lam0`: If `κ_m ≤ ζ < κ_{m+1}` (`m ≥ r`) and `L_r` is monotone, then `ζ < L_r(ζ)`.
- `t1_euclid_lambda0_fix_iff`: For `ζ < lam0` under abstract base-`lam0` Euclidean combination `combine : Ord → Ord → Ord` (`(Q, ζ) ↦ lam0 · Q + ζ`),
  `L_r(combine Q ζ) = combine Q ζ ↔ (L_r(Q) = Q ∧ ζ < κ_r)`.
- `t1_quotient_fixed_bounded_remainder_refutation`: Even with arbitrarily large/unbounded quotients `Q k` (zero definability assumption on `Q k`!), if `∀ k, q_0(Q k) = Q k` (lifting to `L_r(Q k) = Q k`) and remainders `ζ k < lam0` are uniformly bounded by some `η_star < lam0`, then picking `R` with `η_star < κ_R` forces `L_R(combine (Q k) (ζ k)) = combine (Q k) (ζ k)` for all `k : Nat`, contradicting `∀ r, ∃ K, L_r(γ K) ≠ γ K` and yielding `False` (zero `DC`).

## 2. Abstraction Boundary & Unverified Hypotheses

- **Kernel-verified in Lean 4 (`[]`):** All well-founded `Acc lt` inductions, partial Laver conjugation, critical-orbit shift, Euclidean fixity equivalence, and the bounded-remainder refutation over abstract `(Ord, lt, le, app, q0, combine)`.
- **External `ZF` / set-theoretic inputs (not formalized in this standalone file):**
  1. Realization of `app` satisfying `(q_0 · e)(q_0(u)) = q_0(e(u))` on elementary embeddings `V_τ ≺ V_τ`.
  2. Realization of base-`λ_0(q_0)` ordinal Euclidean division `(Q, ζ) ↦ λ_0 · Q + ζ` and its injectivity/commutation with `L_r`.
  3. Cofinality of `κ_r` in `λ_0(q_0)` and the interval cover `∀ ζ < λ_0, ζ ≥ κ_r → ∃ m ≥ r, κ_m ≤ ζ < κ_{m+1}`.
  4. The finite-survival-horizon barrier (`twoMaps_no_rank_seq_fixing`) for each `L_r ∈ E_τ(λ_0)`.
