# 67th Adversarial Audit Report (`LW-411` · Wave 46 Gen-134 · Role B)

- **Campaign / Wave:** Campaign 4 Phase 2 Round 4 — Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)`) at `VerifyProtoBerkeley` Call #2's Ketonen rank sequence `r_k` / `A_s^* = {γ_k : k < ω}`
- **Module:** `lean/standalone_cores/Wave46Gen134Cores.lean` (`299` lines, `namespace Wave46Gen134`, zero imports, all `t2_`-prefixed)
- **Verification:** `lean -DwarningAsError=true` → `COMPILE OK`; `Lean.collectAxioms` (`env.constants.map₁` & `map₂`) → `AUDIT map1=76 map2=0 total=76 bad=0`; `leanchecker Gen134RoleBCores` → `LEANCHECKER OK`

---

## Audit Target 1 — Sharpness of `cf^V(δ) > ω` (Singular Escape Inside `[h, h + δ) ⊆ [h, ε_1(h))`)

- **Prosecuted Over-Claim:** *"Because `rBC(δ)` Hessenberg finite-tuple pinning pins `h`, `δ`, and arbitrarily large critical points `c < δ`, `[h, ε_1(h))` (using only `F_eps = [h]`) should be refuted even when `cf^V(δ) = ω` (as at `δ = λ = κ_ω(j)` in `ZFR`)."*
- **Verdict:** **FALSE (refuted constructively).** `cf^V(δ) > ω` is strictly non-removable in `LW-410`, protecting `ZFR` / `I_0(λ)` from false refutation.
- **Constructive `rBC` Test Family (`t2_SingDom = Nat × Nat`, `δ = ω`, `h = (1, 0)`, `γ_k = (1, k)`):**
  - `t2_pinQuot F a := t2_shiftNat (t2_listMax F + 2) a` fixes `0` (`t2_pinQuot_fixes_zero`), `1` (`t2_pinQuot_fixes_one`), and every `q ∈ F` (`t2_pinQuot_fixes_mem`).
  - `t2_singEmb c F (a, b) := (t2_pinQuot F a, t2_shiftNat c b)` is strictly monotone (`t2_singEmb_strictMono`) and inflationary (`t2_singEmb_inflationary`).
  - Critical point below `δ = (1, 0)` is `c`: fixes `[0, (0, c))` pointwise (`t2_singEmb_fixes_below_crit`) and strictly moves `(0, c)` (`t2_singEmb_moves_crit`).
  - For every `c > 0`, `t2_singEmb c F` pins `h = (1, 0)` (`t2_singEmb_fixes_h`) and every `(q, 0)` with `q ∈ F` (`t2_singEmb_fixes_mem`). *(Note: `c = 0` moves `(1, 0) ↦ (1, 1)`, so pinning `h = (1, 0)` requires `0 < c`, which holds cofinally below `δ = ω`.)*
  - **Exact Finite Horizon `N = c < ω`:** On `t2_singGamma k = (1, k)` (`F_eps = [1]`), every `(c, F)` fixes all `k < c` and strictly moves all `k ≥ c` (`t2_singEmb_exact_horizon`), obeying `twoMaps_no_rank_seq_fixing` with zero contradiction.

---

## Audit Target 2 — Sharpness of Finite `ε`-Anchor Spectrum When `cf^V(δ) > ω`

- **Prosecuted Over-Claim:** *"When `cf^V(δ) > ω`, all hereditary sub-`δ` digits are bounded by `η_** < δ`; surely `rBC(δ)` finite-tuple pinning also kills arbitrary sequences above `h`."*
- **Verdict:** **FALSE (refuted constructively).** Uniformly bounded sub-`δ` digits do not force a finite horizon when the `ε`-anchor sequence is infinite.
- **Constructive `rBC` Test Family (`t2_RegDom = Nat × Nat`, `h = (1, 0)`, `t2_regGamma k = (k + 2, 0)`):**
  - Every `t2_regGamma k` has sub-`δ` digit identically `0` (`t2_regGamma_digit_zero`, modeling `η_** = 0 < δ`).
  - `t2_regEmb c F (a, b) := (t2_shiftNat (t2_listMax F + 2) a, t2_shiftNat (c + 1) b)` is strictly monotone (`t2_regEmb_strictMono`) and inflationary (`t2_regEmb_inflationary`).
  - Fixes all sub-`δ` digits `d ≤ c` (including `0`, `t2_regEmb_fixes_digit_le`), always fixes `h = (1, 0)` (`t2_regEmb_fixes_h`), and always fixes every `(a, 0)` with `a ∈ F` (`t2_regEmb_fixes_mem`).
  - **Exact Finite Horizon `N(c, F) = t2_listMax F < ω`:** Fixes all `k < t2_listMax F` and strictly moves all `k ≥ t2_listMax F` (`t2_regEmb_exact_horizon`).
  - **Escape From Every Finite Pin:** `∀ F : List Nat, ∃ K : Nat, ¬ List.Mem (K + 2) F` (`t2_infinite_anchor_escapes_every_finite_pin`), modeling why `ZF + 1-ext(κ) + TR(κ)` (`OD(V_{κ+1})`-Club-Berkeley) escapes `LW-410` via an infinite sequence of `ε`-anchors.
- **Master Synthesis:** `t2_gen134_roleB_master_synthesis` packages both exact-horizon families and the finite-pin escape with zero axioms.
