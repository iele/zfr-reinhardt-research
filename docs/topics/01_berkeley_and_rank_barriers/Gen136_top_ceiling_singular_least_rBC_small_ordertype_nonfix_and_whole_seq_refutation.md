# Wave 47 Gen-136 — Role A (`LW-416`, `v2.31.0-gen136`)

**Campaign 4 Phase 3 Round 2 · Top-Ceiling C — Singular Least Rank-Berkeley `λ_min`**
**Lean Module:** `lean/standalone_cores/Wave47Gen136Cores.lean` (`namespace Wave47Gen136`, standalone zero imports, `244` lines, `10,983` B)
**Verification:** `lean -DwarningAsError=true` exit `0`, `leanchecker` exit `0`, `Lean.collectAxioms` `map1: checked=11, bad=0`, `map2: checked=0, bad=0`, `AUDIT_EXIT=0`, `NO_FORBIDDEN_TOKENS`

## 1. Main Theorems Proved (`t1_*`)

### 1.1 Universal Small-Order-Type Cofinal Subset Non-Fixity & `Def(V_θ, F_ord ∪ V_{η_0})` Regularity of Singular `λ_min`
- `t1_small_ordertype_cofinal_nonfix`: Under the `LeastRankBerkeley` zero-fixity gap `Fix_Ord(q) ∩ [crit(q), λ_min) = ∅` and sub-critical fixity `∀ ξ < crit(q), q(ξ) = ξ`, no embedding `q` with `crit(q) < λ_min` can fix the order-type `ot < λ_min` and commute with the Mostowski enumeration `pi : ot → λ_min` of any cofinal subset `W ⊆ λ_min`:
  - **Case `crit(q) ≤ ot`**: `ot ∈ [crit(q), λ_min)` is fixed by `q`, contradicting the zero-fixity gap.
  - **Case `ot < crit(q)`**: every `ξ < ot` is fixed by `q`, so `q(pi(ξ)) = pi(ξ)` for all `ξ < ot`; picking `ξ < ot` with `crit(q) < pi(ξ) < λ_min` contradicts the zero-fixity gap at `pi(ξ)`.
- `t1_least_rBC_no_definable_small_cofinal_seq`: Even though `cf^V(λ_min) = ω`, no cofinal map `pi : ot → λ_min` with `ot < λ_min` can be definable from `F_ord ∪ V_{η_0}` for any finite `F_ord : List Ord` and any `η_0 < λ_min` (zero `CofGtOmega`, zero `DC_ω`).

### 1.2 Whole-Sequence `Def(V_θ, F_ord ∪ V_{η_0})` Call #2 Refutation at Singular `λ_min`
- `t1_bounded_digit_set_kills_seq`: If `D_star` is bounded by `η_bnd < λ_min`, setting `η_tot := maxOp η_0 η_bnd < λ_min` and pinning `F_ord` above `η_tot` fixes the entire sequence `r_k`, contradicting `twoMaps_no_rank_seq_fixing`.
- `t1_singular_least_rBC_whole_seq_def_refutation`: Applies the cofinal-vs.-bounded dichotomy to `D_star ⊆ λ_min` (with `ot_D < λ_min`):
  - **Cofinal branch** → killed by `t1_small_ordertype_cofinal_nonfix`.
  - **Bounded branch** → killed by `t1_bounded_digit_set_kills_seq`.
  Both branches yield `False` with **zero `CofGtOmega`** and **zero `DC_ω`**.
- `t1_singular_least_rBC_no_whole_seq_def_over_F_plus_Veta0`: Contrapositive form refuting embedding-invariance of `(ot_D, pi_D)` for every `q` fixing `F_ord` with `η_0 < crit(q)`.

## 2. Abstraction Boundary & Unverified Hypotheses

- **Kernel-verified in Lean 4 (`[]`):** All two-case zero-fixity gap arguments, `maxOp` bound lifting, the cofinal-vs.-bounded dichotomy refutation, and its contrapositive.
- **External `ZF` / set-theoretic inputs (not formalized in this standalone file):**
  1. `LeastRankBerkeley` zero-fixity gap `Fix_Ord(q) ∩ [crit(q), λ_min) = ∅` for `q : V_θ ≺ V_θ` with `crit(q) < λ_min` and `q(λ_min) = λ_min`.
  2. `rBC(λ_min)` finite-ordinal-tuple pinning above any `η < λ_min` and `0`-definability of `(ot, pi)` from `W`.
  3. The `twoMaps_no_rank_seq_fixing` barrier and reconstruction of `r_k` from `F_ord`, `V_{η_0}`, and `D_star` in the bounded branch.
