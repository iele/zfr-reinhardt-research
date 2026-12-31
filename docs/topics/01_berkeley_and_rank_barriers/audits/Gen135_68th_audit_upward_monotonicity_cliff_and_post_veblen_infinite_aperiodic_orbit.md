# 68th Adversarial Audit Report (`LW-414` · Wave 47 Gen-135 · Role B)

- **Campaign / Wave:** Campaign 4 Phase 3 Round 1 — Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)`) at `VerifyProtoBerkeley` Call #2's `r_k = kRank_{h,h}(s(k))`
- **Module:** `lean/standalone_cores/Wave47Gen135Cores.lean` (`354` lines, `namespace Wave47Gen135`, zero imports, all `t2_`-prefixed)
- **Verification:** `lean -DwarningAsError=true` → `COMPILE OK`; `Lean.collectAxioms` (`env.constants.map₁` & `map₂`) → `AUDIT map1=87 map2=0 total=87 bad=0`; `leanchecker Gen135RoleBCores` → `LEANCHECKER OK`

---

## Audit Target 1 — Indispensability of Upward Rank Monotonicity (`V_ρ ⊆ V_{η_*}`)

- **Prosecuted Silent Bug:** Defining `Support(x, η)` via a non-monotone exact-stratum predicate without enforcing `ρ ≤ η_* → Support(x, ρ) → Support(x, η_*)`.
- **Constructive Countermodel (`t2_ExactStratumSupport x η := η = 0 ∨ x < η`):**
  - Every `γ_k = k` has unique minimum witness `ρ_k = 0 ≤ 0 = η_*` (`t2_exact_support_min_zero`).
  - Upward monotonicity strictly fails at `0 ≤ 1`, `x = 1` (`t2_exact_support_not_monotone`).
  - Despite the uniform bound `ρ_k = 0 ≤ η_*`, every map `t2_shiftNat c` still moves every `k ≥ c` strictly upward (`t2_exact_support_escapes_every_map`), yielding finite horizon `N(q_c) = c < ω`.
- **Positive Contrast (`t2_CumSupport x η := x < η`):** Restoring upward cumulative monotonicity immediately forces simultaneous fixity `∀ k, t2_shiftNat η_star k = k` (`t2_cum_support_forces_simultaneous_fix`).

---

## Audit Target 2 — `Def(V_θ, F_ord ∪ V_δ)` vs. Adjoining One `ω`-Sequence Parameter `E_seq ∈ θ^ω`

- **Well-Founded 3-Tier Veblen-Anchor Domain (`t2_VDom = Nat × Nat × Nat`):**
  - Coordinates: `(PostVeblenAnchor, VeblenDeg, SubDeltaIdx)` with strict lexicographic order `t2_vLexLt`.
  - Genuine zero-axiom well-foundedness: `∀ x : t2_VDom, Acc t2_vLexLt x` (`t2_vLexLt_acc`) via triple structural recursion (`t2_vLexLt_acc_tier3`, `t2_vLexLt_acc_tier2`, `go1`).
  - Multi-embedding `rBC` family `t2_vEmb c F (a, α, β) := (t2_shiftNat (t2_listMax F + 2) a, t2_shiftNat (c + 1) α, t2_shiftNat (c + 1) β)`, strictly monotone (`t2_vEmb_strictMono`).
- **2(a) Sub-`δ` Veblen Sequence Collapse (Confirming `LW-413`):**
  - For any `t2_subVeblenSeq α_seq β_seq k = (1, α_seq k, β_seq k)` bounded by `B` (`∀ k, α_seq k ≤ B ∧ β_seq k ≤ B`), the single map `t2_vEmb B []` fixes every term simultaneously (`t2_subVeblenSeq_uniform_fix`).
- **2(b) Post-Veblen `ω`-Sequence Escape & Infinite Aperiodic Orbit (`E_seq k = (k + 2, 0, 0)`):**
  - Exact finite survival horizon `N(c, F) = t2_listMax F < ω` on `t2_postVeblenSeq` (`t2_vEmb_exact_horizon`).
  - First-coordinate iteration formula above `t2_listMax F + 2`: `(t2_iter (t2_vEmb c F) m x).1 = x.1 + m` (`t2_vEmb_iter_fst_of_ge`).
  - **Infinite Aperiodic Orbit (zero `funext`):** For every `(c, F)` and every `m1 < m2 : Nat`, the `m1`-th and `m2`-th iterates of `t2_postVeblenSeq` disagree at explicit index `K := t2_listMax F` (`t2_postVeblen_infinite_aperiodic_orbit`), so no positive iterate ever fixes `E_seq` (`t2_postVeblen_no_periodic_fix`).
- **Master Synthesis:** `t2_gen135_roleB_master_synthesis` bundles all six core theorems with zero axioms.
