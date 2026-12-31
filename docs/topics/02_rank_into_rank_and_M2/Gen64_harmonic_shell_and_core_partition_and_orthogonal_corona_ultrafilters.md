# Wave 37 Gen-64 — Track 2 Research Note (`LW-201`, 200-Lemma Wave & 140th Module Milestone!)

**Title:** Harmonic Shell-and-Core Partition `V_{λ+2} = K_∞ ⊔ ⨆_{n < ω} Sh_n` Inside `M_2 = L(V_{λ+3})[P_0]`: Infinite Core Concentration of `U_{ℓ, κ_0}`, Non-Range Corona Seeds `u_n^{(ℓ)} = (k_1^{(ℓ)})^n(S_*)`, Exact Shell Isolation `Sh_n ∈ U_{ℓ, u_n}`, Mutual Singularity, & Strict Incomparability of `R^{(n)}` and `ℓ(R^{(n)})`  
**Lean 4 Artifact:** `./Gen64Track2Cores.lean` (`namespace Wave37Gen64`, zero imports, zero axioms)  
**Verification:** `lean -DwarningAsError=true` (exit 0), `Lean.collectAxioms` (`TOTAL=19 BAD=0`, all `[]`), `leanchecker Gen64Track2Cores` (exit 0), `HYGIENE=CLEAN`

---

## 1. The `(ω + 1)`-Stratum Harmonic Shell-and-Core Decomposition of `V_{λ+2}`

Extending `LW-198` (`R_0 ∈ U_{ℓ, κ_0}` vs. `C_0 ∈ U_{ℓ, S_*}`), the iterated range filtration `R^{(n)} := k_0^n[V_{λ+2}] ∈ V_{λ+3}` induces a pairwise-disjoint `(ω + 1)`-stratum partition of `V_{λ+2}`:

- **Shells:** `Sh_n := R^{(n)} \ R^{(n+1)} ∈ V_{λ+3}` (`n < ω`), inhabited by `k_0^n(a_0)` for every non-range seed `a_0` (such as `κ_0` or `S_*`).
- **Infinite core:** `K_∞ := ⋂_{n < ω} R^{(n)} ∈ V_{λ+3}`, inhabited by every `k_0`-fixed point (`∅`, `λ`, ...).

For **every** fiber lift `ℓ ∈ F_3(k_0)`:
- **Normal measure lives on the infinite core:** `(k_1^{(ℓ)})^n(κ_0) = κ_0` for all `n < ω`, so `K_∞ ∈ U_{ℓ, κ_0}` and `Sh_n ∉ U_{ℓ, κ_0}` for every `n < ω`.
- **Corona seeds isolate each shell:** `u_n^{(ℓ)} := (k_1^{(ℓ)})^n(S_*)` has first gap `δ_1 = κ_0`, lies strictly inside `C_0 = V_{λ+2} \ k_0[V_{λ+2}]`, and satisfies `Sh_n ∈ U_{ℓ, u_n}` while avoiding every `Sh_m` (`m ≠ n`) and `K_∞`.
- **Mutual singularity:** `{U_{ℓ, u_n}}_{n < ω} ∪ {U_{ℓ, κ_0}}` are pairwise orthogonal across the single 0-from-`Γ_{k_0}` partition `{Sh_n}_{n < ω} ∪ {K_∞}`.
- **Strict incomparability at all positive degrees:** For every `n ≥ 1`, `κ_0 ∈ ℓ(R^{(n)}) \ R^{(n)}` and `k_0^n(S_*) ∈ R^{(n)} \ ℓ(R^{(n)})`.

---

## 2. Summary of the 8 Pure-`ZF` Zero-Axiom Theorems

All 8 theorems are formalized inside `namespace Wave37Gen64` in `Gen64Track2Cores.lean` using only `t2_`-prefixed helpers:

| # | Theorem | Core Content |
|---|---------|--------------|
| 1 | `descending_k0_power_ranges_and_pairwise_disjoint_inhabited_shells_in_V3` | `R^{(n+1)} ⊆ R^{(n)}`, `Sh_{n_1} ∩ Sh_{n_2} = ∅` for `n_1 < n_2`, and `Sh_n ∩ K_∞ = ∅`. |
| 2 | `every_shell_Sh_n_is_inhabited_by_kappa_n_and_T_n_plus_1_while_K_inf_is_inhabited_by_fixed_points` | `k_0^n(a_0) ∈ Sh_n` for all `n < ω`, and `z_fix ∈ K_∞` for every `k_0`-fixed point. |
| 3 | `normal_measure_at_kappa0_concentrates_on_infinite_core_K_inf_for_every_fiber_lift` | `K_∞ ∈ U_{ℓ, κ_0}` and `Sh_n ∉ U_{ℓ, κ_0}` for all `n < ω`. |
| 4 | `iterated_k1_orbit_of_S_star_stays_inside_nonrange_corona_C0_for_all_n` | Every `u_n^{(ℓ)} = (k_1^{(ℓ)})^n(S_*)` has `gapOf = κ_0` and lies in `C_0 = V_{λ+2} \ k_0[V_{λ+2}]`. |
| 5 | `nth_nonrange_corona_seed_u_n_concentrates_precisely_on_nth_shell_Sh_n` | `Sh_n ∈ U_{ℓ, u_n}`, `Sh_m ∉ U_{ℓ, u_n}` (`m ≠ n`), and `K_∞ ∉ U_{ℓ, u_n}`. |
| 6 | `pairwise_orthogonality_of_all_omega_plus_one_harmonic_corona_ultrafilters` | The `(ω + 1)` corona seeds `{u_n} ∪ {κ_0}` are pairwise distinct and mutually singular across `{Sh_n} ∪ {K_∞}`. |
| 7 | `agreement_on_Gamma_k0_forces_agreement_on_entire_harmonic_shell_and_core_partition` | `ℓ_1(Γ_{k_0}) = ℓ_2(Γ_{k_0})` places every `R^{(n)}`, every `Sh_n`, and `K_∞` into `A(ℓ_1, ℓ_2)`. |
| 8 | `r_stage_n_and_ell_r_stage_n_are_strictly_incomparable_across_all_positive_degrees` | `R^{(n)}` and `ℓ(R^{(n)})` are strictly incomparable under `⊆` for every `n ≥ 1`. |

---

## 3. Verification Log

- **Compile:** `/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true -o Gen64Track2Cores.olean Gen64Track2Cores.lean` → exit 0, no warnings/errors.
- **Axiom Audit (`map₁` + `map₂`):** `Lean.collectAxioms` over all 19 `Wave37Gen64.*` constants → `TOTAL=19 BAD=0` (every constant reports `[]`).
- **Kernel Check:** `PATH=/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH LEAN_PATH=$(pwd) /home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker Gen64Track2Cores` → exit 0.
- **Hygiene Grep:** `HYGIENE=CLEAN`.
