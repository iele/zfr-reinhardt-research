# Wave 37 Gen-91 — Track 2 (`LW-282`, `v1.86.0-gen91`)

## Scope & Milestone
- **Module**: `Gen91Track2Cores.lean` (namespace `Wave37Gen91`, 666 lines, zero imports, zero axioms `[]`)
- **Milestone**: `LW-282` (130,000+ Original Zero-Axiom Lean 4 Lines Milestone, `v1.86.0-gen91`)
- **Lean Toolchain**: `4.36.0` (`leanprover/lean4:v4.36.0`)

## Summary of Results

### Part 1: Pure `AC_2(D_λ)` -> `BFA(P(λ))` -> `Sh_0(ℓ)` -> 2D `(ℕ × ℕ)` Multi-Shell Lattice
- Synthesized the zero-`UF(ω)`, zero-`OP`, zero-`DC` constructive pipeline:
  1. Any doubleton selector `F` choosing coherently on toggle-pairs `{S, toggle S n}` yields a global bit-flip-anticoherent parity character `t2_isBFA F` (`t2_thm1_ac2_to_bfa_character`).
  2. Twisting `χ` along a toggle-invariant corona predicate `onCorona` yields `t2_coronaTwist onCorona χ ∈ BFA(P(λ))` such that `¬(t2_inRan lift χ ∧ t2_inRan lift (t2_coronaTwist onCorona χ))`, guaranteeing a `Sh_0` witness (`t2_thm2_corona_twist_sh0_dichotomy`).
  3. Any injective `lift` with pairwise distinct `Sh_0` seeds `seed : Nat → α` generates an injective 2D `Nat × Nat` multi-shell lattice `(d, b) ↦ t2_iter lift d (seed b)` with exact shell valuation `d` and direct RK shift `lift^r (lift^d (seed b)) = lift^{r + d} (seed b)` (`t2_thm3_sh0_seed_2d_lattice`).

### Part 2: Exact `(k + 2)`-Cycle Order & `(ℓ_2^{(d)})`-Aperiodicity of `ACF(P_fin(V_{λ+2}))`
- Proved constructively with zero `Nat.mod`, zero `funext`, and zero `propext` that for every `k, r : Nat` with `r ≤ k + 1`, `t2_iter (t2_modPred (k + 1)) (k + 2) r = r` and `t2_iter (t2_modPred (k + 1)) (k + 1) r = t2_modSucc (k + 1) r ≠ r` (`t2_thm4_modPred_order_exact`).
- Showed that every valid global `ACF`-selector `F` (`∀ k, F k ≤ k + 1`) is completely aperiodic under every Laver iterate `ℓ_2^{(d)}`: for every `m < n`, evaluating at `k := n - m` gives `t2_iter (t2_laverShiftSel d) m F k ≠ t2_iter (t2_laverShiftSel d) n F k` (`t2_thm5_acf_aperiodic_under_laver`).

### Part 3: `[K]_fin`-Free `V_λ`-Definable Expulsion of `AC_2` and `ACF`
- For every parameter `u ∈ V_λ` (at rank `rk`), `t2_laverActParam rk u = u` while `t2_laverActA2 rk` swaps `A_2^* = Bool` with zero fixed points (`t2_thm6_laver_fixes_Vlam_shifts_A2`).
- Without `[K]_fin` in the parameter list, decidable `t2_isMin` uniqueness collapse rules out every global `AC_2`-selector witness `t2_inWuAC2 rk b` inside `W_u = Def((V_{λ+4}, ∈), {u} ∪ (λ + 4))` (`t2_thm7_no_ac2_selector_in_Vlam_def`) and, by restriction to `k = 0` (`A_2^*`), rules out every global `ACF`-selector on `P_fin(V_{λ+2})` (`t2_thm8_no_acf_selector_in_Vlam_def`).

## Public Theorems (`Wave37Gen91`, all `t2_`-prefixed)
1. `t2_thm1_ac2_to_bfa_character` (line 150) — Doubleton selector `AC_2(D_λ)` yields `BFA(P(λ))`.
2. `t2_thm2_corona_twist_sh0_dichotomy` (line 175) — Corona twisting dichotomy guaranteeing `BFA(P(λ)) ∩ Sh_0(ℓ) ≠ ∅`.
3. `t2_thm3_sh0_seed_2d_lattice` (line 212) — `Sh_0` seed generates injective 2D `Nat × Nat` multi-shell lattice with RK shift.
4. `t2_thm4_modPred_order_exact` (line 329) — Exact `(k + 2)`-cycle and `(k + 1)`-step `t2_modSucc` identity.
5. `t2_thm5_acf_aperiodic_under_laver` (line 521) — Complete `(ℓ_2^{(d)})`-aperiodicity of every global `ACF`-selector.
6. `t2_thm6_laver_fixes_Vlam_shifts_A2` (line 598) — `ℓ_2^{(rk)}` fixes `u ∈ V_{κ_rk}` and swaps `A_2^*` without fixed points.
7. `t2_thm7_no_ac2_selector_in_Vlam_def` (line 637) — `[K]_fin`-free expulsion of `AC_2(P_2(V_{λ+2}))` from `⋃_{u ∈ V_λ} W_u`.
8. `t2_thm8_no_acf_selector_in_Vlam_def` (line 653) — `[K]_fin`-free expulsion of `ACF(P_fin(V_{λ+2}))` from `⋃_{u ∈ V_λ} W_u`.

## Verification
- **Compile**: `lean -DwarningAsError=true -o Gen91Track2Cores.olean Gen91Track2Cores.lean` -> `COMPILE_OK` (exit `0`, zero warnings).
- **Kernel checker**: `leanchecker Gen91Track2Cores` -> `LEANCHECKER_OK` (exit `0`).
- **Axiom audit** (`Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂`): `AUDIT_DONE total=87 bad=0` (`[]` on every `Wave37Gen91.*` declaration).
- **Hygiene fix applied**: Replaced `cases hle : hr` on `Nat.le` and `Nat.sub_le` inside `t2_thm4_modPred_order_exact` with pure `Nat` inductions, removing the single `propext` dependency (`bad=1 -> bad=0`).
