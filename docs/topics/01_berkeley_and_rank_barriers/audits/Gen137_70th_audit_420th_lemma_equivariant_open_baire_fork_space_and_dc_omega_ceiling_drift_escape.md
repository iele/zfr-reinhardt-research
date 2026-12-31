# 70th Adversarial Audit Report (`LW-420` · Wave 47 Gen-137 · Role B — 420th Structural Lemma Milestone!)

- **Campaign / Wave:** Campaign 4 Phase 3 Round 3 — Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)`) at `VerifyProtoBerkeley` Call #2
- **Module:** `lean/standalone_cores/Wave47Gen137Cores.lean` (`250` lines, `namespace Wave47Gen137`, zero imports, all `t2_`-prefixed)
- **Verification:** `lean -DwarningAsError=true` → `COMPILE OK`; `Lean.collectAxioms` (`env.constants.map₁` & `map₂`) → `AUDIT map1=50 map2=0 total=50 bad=0`; `leanchecker Gen137RoleBCores` → `LEANCHECKER OK`

---

## Prosecuted `#1 DC_ω` False-Proof Trap

- **Deceptive Claim:** *"Because every greedy prefix layer `R_N` is nonempty and `R_{N+1} ⊆ R_N`, `DC_ω` yields a chain `⟨w_N ∈ R_N : N < ω⟩` whose pointwise/Baire limit `r^*` must belong to `R`, colliding with `twoMaps_no_rank_seq_fixing` (`⊢ False`)."*
- **Verdict:** **FALSE (refuted constructively).** Even when `R` is fully `rBC`-equivariant, every individual `u ∈ R` has finite horizon under every `rBC` map, every `R_N` is inhabited, and the exact pointwise limit `lim_{N → ∞} w_N = r^*` exists explicitly, `r^* ∉ R` (`⋂_{N < ω} R_N = ∅`) because the internal ceiling witnesses `M_N = N → ∞` drift past every ordinal ceiling.

---

## Audit Target 1 — Constructive Open-Baire Equivariant Fork Space (`t2_InR`)

- **Shift Family (`crit = c + 1 ≥ 1`):** `t2_shift c x := if x < c + 1 then x else x + 1` — fixes `0` (`t2_shift_zero`), inflationary (`t2_shift_le_self`), strictly monotone (`t2_shift_strictMono`).
- **Fork Space:** `t2_InR u := ∃ M, (∀ k < M, u k = 0) ∧ (∀ k ≥ M, k + 1 ≤ u k ∧ u k < u (k + 1))`.
- **Key Witnesses:**
  1. **Full `rBC`-Equivariance:** `t2_InR u → t2_InR (fun k => t2_shift c (u k))` (`t2_InR_preserved_by_shift`).
  2. **Individual Finite Horizon:** Every `u ∈ t2_InR` is strictly moved by every `t2_shift c` at `K = M + c` (`t2_InR_finite_horizon`).
  3. **Greedy Infimum Stem:** `t2_rStar k := 0`, fixed coordinatewise by every `t2_shift c` (`t2_rStar_fixed_by_all_shifts`).
  4. **Explicit `DC_ω` Witness Chain:** `t2_wSeq N k := if k < N then 0 else k + 1` satisfies `t2_wSeq_inR`, `t2_greedy_layer_nested`, `t2_wSeq_in_greedy_layer`, and attains the exact minimum at every layer (`t2_greedy_layer_min_attained`).
  5. **Pointwise Limit Escape (`⋂ R_N = ∅`):** `t2_wSeq N k = t2_rStar k` for all `N > k` (`t2_wSeq_pointwise_limit`), yet `¬ t2_InR t2_rStar` (`t2_pointwise_limit_evades_InR`) and `¬ ∃ u, ∀ N, t2_GreedyLayer t2_InR t2_rStar N u` (`t2_greedy_layer_intersection_empty`).

---

## Audit Target 2 — Mandatory Infinite Binary Splitting Tree Inside `t2_InR`

- **`t2_InR_infinite_splitting_witness`:** For every depth `N` and every `u ∈ R_N` (with ceiling witness `M`), setting `m := t2_max N M` and `v := t2_wSeq (m + 1)` yields `N ≤ m`, `v ∈ R_{m+1}`, `∀ k < N, v k = u k`, and `v m = 0 < m + 1 ≤ u m`.
- **Master Synthesis:** `t2_gen137_roleB_master_synthesis` bundles all seven core results with zero axioms.
