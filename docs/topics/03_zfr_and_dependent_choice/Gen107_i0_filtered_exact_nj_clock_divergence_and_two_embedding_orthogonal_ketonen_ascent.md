# Wave 39 Gen-107 — Track 1 (`LW-329`, `v2.2.0-gen107`)

**Milestone:** Strict `$I_0`-Filtered / Double-`ZFC`-Escape Mode (Fast-Track Zero-Axiom Mode `[]` + Backward Contradiction Targeting).

- **Passes `$I_0$ Filter`:** Fails strictly in `ZFC + I_0(λ)`, `M_0 = L(V_{λ+1})[j ↾ V_{λ+2}]`, and all `ZFC-2` extender models.

## Mathematical Target

1. **Exact `n_j`-Clock Divergence & Prosecutor Theorem P-1 (`LW-16`(2) / `LW-18`):**
   - `j(W) = W → n_j(W) = 0`, `n_j(j(W)) = 0 → j(W) = W`, and `j(W) ≠ W → n_j(j(W)) = n_j(W) + 1`.
   - For moved `W`, `n_j(j^s(W)) = n_j(W) + s` and `j^s(W) ≠ j^t(W)` for all `s < t`.
   - On any `j`-invariant family `𝒳`, boundedness of `n_j` (`TBL-3A`) is equivalent to `∀ W ∈ 𝒳, j(W) = W`.
2. **Two-Embedding Orthogonal Clocks (`k^+(j) = j`, `λ(j) < crit(k) < Γ'`) & Mandatory Infinite Ketonen Ascent:**
   - Along the `k`-orbit of `V_0`: `j(k^s(V_0)) = k^s(V_0)` and `n_j(k^s(V_0)) = 0` (frozen!).
   - Simultaneously `n_k(k^s(V_0)) = n_k(V_0) + s → ∞` (divergent!).
   - `s < t → k^s(V_0) <_{\mathrm{Ket}} k^t(V_0)` (strictly ascending infinite Ketonen chain).
   - Collides with `Acc (fun a b => ltKet b a) V_0` to derive `False`: no `k`-closed maximal Ketonen layer exists.

## Standalone Lean 4 Module

- **File:** `/working_dir/c_6705a5668959e9be/Gen107Track1Cores.lean`
- **Namespace:** `Wave39Gen107`
- **Imports:** None (standalone zero-axiom Lean 4 `v4.36.0`)
- **Inductives:** `t1_ClockModel`, `t1_OrthogonalClockModel` (both annotated with `set_option genInjectivity false in`)

### 8 Required Public `t1_`-Prefixed Theorems

| # | Theorem | Statement Summary |
|---|---|---|
| 1 | `t1_clock_iter_moved` | `j_uf W ≠ W → ∀ s, n_j (t1_iter j_uf s W) = n_j W + s ∧ j_uf (t1_iter j_uf s W) ≠ t1_iter j_uf s W`. |
| 2 | `t1_clock_aperiodic` | `j_uf W ≠ W → ∀ s t, s < t → t1_iter j_uf s W ≠ t1_iter j_uf t W`. |
| 3 | `t1_clock_bounded_iff_all_fixed` | Constructive Prosecutor Theorem P-1: `(∀ W, X W → j_uf W = W) ↔ (∃ B, ∀ W, X W → n_j W ≤ B)`. |
| 4 | `t1_orth_j_frozen` | `j_uf V0 = V0 → ∀ s, j_uf (t1_iter k_uf s V0) = t1_iter k_uf s V0 ∧ n_j (t1_iter k_uf s V0) = 0`. |
| 5 | `t1_orth_k_diverges` | `k_uf V0 ≠ V0 → ∀ s, n_k (t1_iter k_uf s V0) = n_k V0 + s ∧ k_uf (t1_iter k_uf s V0) ≠ t1_iter k_uf s V0`. |
| 6 | `t1_orth_ketonen_ascent` | `ltKet V0 (k_uf V0) → ∀ s t, s < t → ltKet (t1_iter k_uf s V0) (t1_iter k_uf t V0)`. |
| 7 | `t1_no_noetherian_ketonen_ceiling` | `ltKet V0 (k_uf V0) → ¬ Acc (fun a b => ltKet b a) V0` (proved by `Acc.rec`). |
| 8 | `t1_double_clock_summary` | Combined theorem packaging frozen `n_j = 0`, divergent `n_k = n_k V0 + s`, Ketonen ascent, and ceiling refutation. |

## Verification Results

- **Toolchain:** `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- `lean -DwarningAsError=true Gen107Track1Cores.lean`: **exit `0`**
- `lean -DwarningAsError=true -o Gen107Track1Cores.olean Gen107Track1Cores.lean`: **exit `0`**
- `leanchecker Gen107Track1Cores`: **exit `0`**
- `Lean.collectAxioms` audit (via `CoreM` over all `Wave39Gen107.*` declarations):
  - `map1: checked=54, bad=0`
  - `map2: checked=0, bad=0`
  - `EXIT_AXIOMS=0`
- Forbidden-token `grep`: clean of code matches (only line 104 comment mentioning avoided `Classical`).

## Scope & Abstraction Boundary

- The standalone Lean 4 module formalizes the single- and two-embedding clock laws, strict aperiodicity, Prosecutor Theorem P-1, Ketonen ascent, and `Acc`-ceiling refutation constructively over `t1_ClockModel` and `t1_OrthogonalClockModel`.
- Realizing `UF`, `n_j = min {n : Fix(j_n) ∈ W}`, `k^+(j) = j`, and the Ketonen order `<_{\mathrm{Ket}}` on `ω_1`-complete normal ultrafilters inside `ZFR` / `ZF_2 + TR` is a metatheoretic instantiation outside the zero-import Lean module.
