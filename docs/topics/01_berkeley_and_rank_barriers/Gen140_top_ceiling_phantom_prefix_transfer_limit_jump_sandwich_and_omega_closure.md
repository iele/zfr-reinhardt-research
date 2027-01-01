# Wave 47 Gen-140 — Role A (`LW-428`, `v2.35.0-gen140`)

**Campaign 4 Phase 3 Round 6 · Top-Ceiling C (`ZF + rBC(δ) + UA_wf` — Phantom `OD({h, δ})` Limit-Jump & Prefix-Transfer Sandwich)**
**Lean Module:** `lean/standalone_cores/Wave47Gen140Cores.lean` (`namespace Wave47Gen140T1`, standalone zero imports, `242` lines, `10,750` B)
**Verification:** `lean -DwarningAsError=true` exit `0`, `leanchecker` exit `0`, `Lean.collectAxioms` `map1: checked=14, bad=0`, `map2: checked=0, bad=0`, `AUDIT_EXIT=0`, `NO_FORBIDDEN_TOKENS`

## 1. Main Theorems Proved (`t1_*`)

### 1.1 Prefix-Transfer Strict Escalation & Full Limit Sandwich
- `t1_prefix_transfer_strict_step` & `t1_prefix_transfer_strict_escalation`: Because `xFin N s` depends only on `s ↾ N` and each prefix `s^* ↾ (N + 1)` is realized by an actual doubly-pinned fork `wSeq (N + 1) ∈ R^{**}_{N+1}`, Gen-139's `+1`-shift strict step transfers directly to `s^*`: `∀ N ≥ 1, xFin N s^* < xFin (N + 1) s^*`, and `∀ 1 ≤ M < K, xFin M s^* < xFin K s^*`.
- `t1_eta_plus_nat_le_xFin`: Induction on `N ≥ 1` gives `η + N ≤ xFin N s^*` (`t1_iter_succ succ N η`).
- `t1_phantom_all_pass_ladder_sandwich`: Couples `s^*`'s `OD({h, δ, η})` all-pass witness `t^*` (moving `x_inf ∈ (η, δ)`) with the transferred ladder to prove simultaneously:
  1. `∀ N ≥ 1, xFin N s^* < xFin (N + 1) s^*`,
  2. `∀ N ≥ 1, η + N ≤ xFin N s^*`,
  3. `∀ N ≥ 1, xFin N s^* < x_inf`,
  4. `η < xSup ∧ xSup ≤ x_inf ∧ x_inf < δ`.

### 1.2 Constructive First-Collision Extraction & Additive `ω`-Closure Cliff
- `t1_phantom_witness_collides_real_fork`: Since `t^*` passes every `s^*(n)` while failing on every real fork `w ∈ R^{**}_N` (which agrees with `s^*` below `N`), extracts the least collision index `m ≥ N` with `movedIn t^* (forkSeq w) m` and `¬ movedIn t^* s^* m`, constructively certifying `s_w(m) ≠ s^*(m)` from `movedSet(t^*, h)` alone.
- `t1_finite_interval_refutation`: Any finite bound `x_inf ≤ η + B` yields `False`.
- `t1_additive_omega_closure_bound`: `η + ω ≤ xSup ∧ xSup ≤ x_inf ∧ η + ω ≤ x_inf`.

## 2. Abstraction Boundary & Unverified Hypotheses

- **Kernel-verified in Lean 4 (`[]`):** Prefix-transfer escalation, successor-iteration lower bounds, full sandwich theorem, least-collision extraction, finite-interval refutation, and `ω`-closure bound over abstract `(Ord, Map, Seq, Fork, lt, le, succ, act, FinGood, PassFin, PrefEq, xFin, movedIn)`.
- **External `ZF` / set-theoretic inputs (not formalized in this standalone file):**
  1. Existence of the `OD({h, δ})` phantom limit sequence `s^*` (Gen-138 `LW-422`) and realization of `s^* ↾ (N + 1)` by actual forks `w_{N+1} ∈ R^{**}_{N+1}`.
  2. Application of `rBC(δ)` to `{h, δ, η, s^*}` yielding the all-pass witness `t^*(η)` moving `x_inf = row(h, η, s^*) < δ`.
  3. Prefix-dependence of `x_N(η, s)`, `+1`-shift protection transferred to `s^*`, and failure of `Pass(h, s_w, t^*(η))` on every real fork (`TwoMaps.lean:105`).
