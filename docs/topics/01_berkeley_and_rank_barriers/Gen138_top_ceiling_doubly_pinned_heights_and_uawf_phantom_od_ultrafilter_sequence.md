# Wave 47 Gen-138 — Role A (`LW-422`, `v2.33.0-gen138`)

**Campaign 4 Phase 3 Round 4 · Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)` — Two-Stage Height Freezing & `UA_wf` Phantom Ultrafilter Limit)**
**Lean Module:** `lean/standalone_cores/Wave47Gen138Cores.lean` (`namespace Wave47Gen138`, standalone zero imports, `308` lines, `13,652` B)
**Verification:** `lean -DwarningAsError=true` exit `0`, `leanchecker` exit `0`, `Lean.collectAxioms` `map1: checked=27, bad=0`, `map2: checked=0, bad=0`, `AUDIT_EXIT=0`, `NO_FORBIDDEN_TOKENS`

## 1. Main Theorems Proved (`t1_*`)

### 1.1 Two-Stage `OD({h, δ})` Height Freezing `(D_*, H_*)` & Interleaved `(Seed, Rank)` Greedy Stem Invariance
- `t1_DoublyPinned` & `t1_doubly_pinned_heights_fixed`: Minimizing `heightE` to `H_star` and then `heightD` over `{w | ValidFork w ∧ heightE w = H_star}` to `D_star` freezes both heights (`act q H_star = H_star ∧ act q D_star = D_star`) for every inflationary `q` transferring elementary lower bounds, leaving `F^{**}_{h, δ} := t1_DoublyPinned ...` nonempty (zero `DC_ω`).
- `t1_ForkGreedyLayer`, `t1_fork_greedy_layer_mem_inF`, `t1_fork_greedy_layer_prefix`, `t1_fork_greedy_layer_nonempty`, `t1_fork_greedy_stem_fixed_all_n`: Every finite greedy prefix over `InF` is attained and every `q` transferring slice lower bounds fixes `zStar m` for all `m : Nat`.
- `t1_interleaved_seed_rank_stem_fixed`: Over `F^{**}_{h, δ}` with frozen ceiling `H_star`, proves `act q0 H_star = H_star`, `act q0 D_star = D_star`, `∀ m, act q0 (zStar m) = zStar m`, `∀ m, zStar m < H_star`, and non-realizability `¬ ∃ w ∈ F^{**}_{h, δ}, ∀ m, z w m = zStar m`.

### 1.2 `UA_wf` Phantom `OD({h, δ})` Limit Ultrafilter Sequence & Finite-Modulus Refutation
- `t1_uawf_layer_unique_ultrafilter`: Under `UA_wf` (`kRank` injectivity), any two forks `w1, w2` in greedy layer `n + 1` share the exact same ultrafilter `forkUltra w1 n = forkUltra w2 n`.
- `t1_uawf_phantom_od_ultrafilter_sequence`: Under `UA_wf` and equivariance `kRank (actUltra q u) = act q (kRank u)`, any sequence `sStar : Nat → Ultra` with `kRank (sStar n) = zStar n` is pointwise fixed by every `q ∈ E_θ(h, δ)` (`∀ q n, actUltra q (sStar n) = sStar n`), yet is a phantom limit (`¬ ∃ w ∈ InF, ∀ n, forkUltra w n = sStar n`).
- `t1_finite_modulus_profile_fork_refutation`: Any finite-horizon / modulus-compact invariant subfamily of `DoublyPinned` yields `False`.

## 2. Abstraction Boundary & Unverified Hypotheses

- **Kernel-verified in Lean 4 (`[]`):** Two-stage height-freezing, fork-layer greedy invariance, boundedness below `H_star`, non-realizability of `zStar`, `UA_wf` unique layer ultrafilters, phantom `OD({h, δ})` limit ultrafilter fixity/non-realizability, and the compactness refutation.
- **External `ZF` / set-theoretic inputs (not formalized in this standalone file):**
  1. Realization of `ValidFork`, `heightD`, `heightE`, `z w` inside `TwoMaps.lean` / `Forks(h, δ)` with all `z w m < H_star`.
  2. Elementary transfer hypotheses `hTransferH`, `hTransferD`, `hTransfer` from `OD({h, δ})`-definability of `(D_*, H_*)` and `F^{**}_{h, δ}`.
  3. `UA_wf` (`kRank` injectivity and equivariance) and `twoMaps_no_rank_seq_fixing`.
