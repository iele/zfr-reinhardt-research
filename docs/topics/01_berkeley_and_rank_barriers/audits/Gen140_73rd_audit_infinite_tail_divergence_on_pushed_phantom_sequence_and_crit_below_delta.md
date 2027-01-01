# 73rd Adversarial Audit Report (`LW-429` · Wave 47 Gen-140 · Role B)

- **Campaign / Wave:** Campaign 4 Phase 3 Round 6 — Top-Ceiling C (`ZF + rBC(δ) + UA_wf` vs. `No-Berkeley` Call #2 / `LocalRows.lean` + `TwoMaps.lean`)
- **Module:** `lean/standalone_cores/Wave47Gen140Cores.lean` (`298` lines, `namespace Wave47Gen140T2`, zero imports)
- **Verification:** `lean -DwarningAsError=true` → `COMPILE OK`; `Lean.collectAxioms` (`env.constants.map₁` & `map₂`) → `AUDIT map1=60 map2=0 total=60 bad=0`; `leanchecker Gen140RoleBCores` → `LEANCHECKER OK`

---

## Prosecuted False `⊥`-Claim

> *"Since `s^*` is `OD({h, δ})`, `rBC(δ)` gives an all-pass `t^*(η) ∈ FinGood(h, η)` moving `x_∞ := row(h, η, s^*) < δ`. Pick `w_2 = (d_2, e_2) ∈ R^{**}_2` with `s_{w_2} ↾ 2 = s^* ↾ 2`. Pushing `t^*(η)` along `w_2` to `e_2(t^*(η))` at height `k = d_2(h)` forces `e_2(t^*(η))` to respect `(k, d_2(η), d_2(s^*))` and fix `d_2(x_∞) = x_∞`, contradicting `t^*(η)(x_∞) ≠ x_∞`."*

- **Verdict:** **FALSE — TWO FATAL BUGS IDENTIFIED & PROSECUTED.**

---

## Fatal Bug 1 — Infinite-Tail Divergence on `d_{N+1}(s^*)` (Irreducible Obstruction)

- Factoring `d_{N+1}(row(h, η, s^*)) = row(d_{N+1}(h), d_{N+1}(η), d_{N+1}(s^*))` requires `LocalRespects` (`LocalRows.lean`): `e_{N+1}(t^*)(d_{N+1}(s^*)) = d_{N+1}(s^*)`.
- For the finite truncation `s^* ↾ N = s_{w_{N+1}} ↾ N`, `TwinSeries` links `b_{n+1}` to `s_{w_{N+1}}(n) = s^*(n)` for `0 ≤ n ≤ N`, so `e_{N+1}(t^*)` fixes `b_1, ..., b_{N+1}` and fixes `d_{N+1}(s^* ↾ N)` and `x_N`.
- At the mandatory tail collision index `m_{N+1} ≥ N + 1` where `movedSet(t^*, h) ∈ s_{w_{N+1}}(m_{N+1}) \ s^*(m_{N+1})`, `s^*(m_{N+1}) ≠ s_{w_{N+1}}(m_{N+1})`, so `e_{N+1}(t^*)` moves `b_{m_{N+1}+1}` and `d_{N+1}(s^*)(m_{N+1})`, breaking `LocalRespects` on the infinite row `x_∞(η, s^*)` while preserving it on every finite row `x_N(η, s^*)`.

## Fatal Bug 2 — Critical-Point Placement Below `δ` (`crit(d) < δ`)

- In `LeastRankBerkeley`, maps `d ∈ E_θ(h, δ)` fix `h` and `δ` (`d(δ) = δ`) with **`crit(d) < δ`**, NOT `δ ≤ crit(d)`. Thus `d(x_∞) = x_∞` is false whenever `x_∞ ≥ crit(d)`.
- Note why `TwoMaps.lean:100` never needed `d(x) = x`: it pushed `t(x) ≠ x` by elementarity of `d` to `d(t)(d(x)) ≠ d(x)` and factored `d(t)` through `e(t)` via `TwinSeries`. Hence **Fatal Bug 1** is the true irreducible obstruction.

---

## Constructive Zero-Axiom `ω²` Model (`Wave47Gen140T2`)

- **Well-Founded Domain:** `Dom := Nat × Nat` below `delta := (2, 0)` with zero-axiom `lexLt_acc`.
- **Sequences & Local Rows:**
  - Phantom limit `sStar n = (0, n)` vs. real forks `sFork N n = if n < N then (0, n) else (1, n)`: exact prefix match (`sFork_prefix_eq`) and tail divergence at `m = N + 1` (`sFork_tail_lt`, `sFork_tail_ne`, `sFork_tail_at_succ`).
  - Finite rows `xFin N = (0, N)` (`xFin_strict_mono`).
  - Variant A (exact supremum): `xInf = (1, 0) < delta` (`xInf_below_delta`, `xFin_lt_xInf`, `xInf_is_lub_xFin`).
  - Variant B (strict gap): `xInfGap = (1, 1) < delta` (`xInf_lt_xInfGap`, `xInfGap_below_delta`).
- **Witness `t^*` & Pushed Action `ePush N`:**
  - `tStar` passes all of `sStar` (`tStar_passes_sStar`), fixes `delta` (`tStar_fixes_delta`), and moves `xInf` and `xInfGap` (`tStar_moves_xInf`, `tStar_moves_xInfGap`).
  - `ePush N` fixes `delta` (`ePush_fixes_delta`), fixes `sStar ↾ (N + 1)` (`ePush_fixes_sStar_prefix`), fixes `xFin N` (`ePush_fixes_xFin`), **yet moves `sStar` at exact tail coordinate `m = N + 1`** (`ePush_moves_sStar_tail`), and moves both `xInf` and `xInfGap` (`ePush_moves_xInf`, `ePush_moves_xInfGap`).
- **Fatal Bug 2 Witness (`dMap c`):** Fixes `delta` (`dMap_fixes_delta`), fixes `[0, (0, c))` (`dMap_fixes_below_crit`), moves `(0, c) < delta` (`dMap_moves_crit`), and moves `xInf` (`dMap_moves_xInf`).
- **Master Synthesis:** `gen140_roleB_master_synthesis` bundles all eight core assertions with zero axioms.
