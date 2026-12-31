# Wave 43 Gen-123 — Role C (`LW-379`, `v2.18.0-gen123`)

## Campaign 3 Round 3 on Top-Ceiling B (`ZFR + λ-DC`): Direct-Limit Tail-Shift Commutation & Successor-Gap Order-Type Escape Kernel

**Workspace**: `zfr-reinhardt-research`  
**Lean Module**: `lean/standalone_cores/Wave43Gen123Cores.lean` (`namespace Wave43Gen123`, zero imports, strictly `[]` axioms)  
**Toolchain**: Lean 4 `v4.36.0` (`-DwarningAsError=true` + `leanchecker` + `Lean.collectAxioms`)

---

## 1. Part I — Direct-Limit Left-Prepended Shift & External-Internal Commutation

- `t3_castElem` and `t3_cast_i_map`: kernel-pure dependent transport along stage equalities (`Eq.rec`).
- `t3_ext_int_commute`: proves pointwise commutation
  $$j_{\mathrm{ext},\tau}(j_{\mathrm{int},\tau}(i_{\alpha,\tau}(x))) = j_{\mathrm{int},\tau}(j_{\mathrm{ext},\tau}(i_{\alpha,\tau}(x)))$$
  directly from directed-system coherence under left-prepended stage shift `stage_shift α = one_plus (f α)` and fixed stage `one_plus (f τ) = τ` — **not assumed as a field**.
- `t3_rank_graph_invariant`: deduces strict `j_ext_τ`-invariance of the rank-restricted graph
  $$G_n(x, y) := (\mathrm{rk}(x) < \mathrm{rk}_{\tau+n}) \land (y = j_{\mathrm{int},\tau}(x))$$
  from commutation, injectivity of `j_ext_τ`, and rank-bound preservation.

## 2. Part II — Zero-Choice Successor-Gap Order-Type Escape Theorem

- **Master Escape Theorem (`t3_successor_gap_escapes_N_delta`)**:
  If `otp(A) = δ` and for every `α₀ < δ` there exists `β ∈ [α₀, δ)` such that `otp(A ∩ κ β) < κ β`, then `A ∉ N_δ`. Any representation `A = i_{α₀, δ}(X₀)` descends to `X_β ∈ N_β` with `A = i_{β, δ}(X_β)` and `otp(X_β) < κ β = crit(i_{β, δ})`, forcing:
  $$\delta = \mathrm{otp}(A) = \mathrm{otp}(i_{\beta,\delta}(X_\beta)) = i_{\beta,\delta}(\mathrm{otp}(X_\beta)) = \mathrm{otp}(X_\beta) < \kappa(\beta) < \delta \implies \mathrm{False}.$$
- **Three Canonical Instantiations**:
  1. `t3_C_kappa_not_in_N_delta`: at unbounded `η ∈ F_κ`, `β = succ η` gives `otp(C_κ ∩ κ(succ η)) ≤ succ η < κ(succ η)`, so `C_κ ∉ N_δ`.
  2. `t3_F_kappa_not_in_N_delta`: via increasing enumeration `η_enum` of `F_κ \ ω`, `β = succ (η_enum α₀)` gives `otp((F_κ \ ω) ∩ κ β) ≤ succ α₀ ≤ succ (η_enum α₀) < κ β`, so `F_κ \ ω ∉ N_δ`.
  3. `t3_j_image_not_in_N_delta`: for every external `j_m` commuting with `η_enum`, `β = succ (η_enum ξ)` yields `otp(j_m[δ] ∩ κ β) ≤ η_enum ξ < succ (η_enum ξ) < κ β`, so `j_m[δ] ∉ N_δ`.

## 3. Lean 4 Verification Table (`Wave43Gen123Cores.lean`)

| # | Declaration | Proof Method | Axioms |
|---|-------------|--------------|--------|
| 1 | `t3_ext_int_commute` | Left-prepended coherence + `t3_cast_i_map` | `[]` |
| 2 | `t3_rank_graph_invariant` | Commutation + injectivity + rank preservation | `[]` |
| 3 | `t3_successor_gap_escapes_N_delta` | Master `otp` critical-point contradiction | `[]` |
| 4 | `t3_C_kappa_not_in_N_delta` | Instantiation of (3) on `C_κ` | `[]` |
| 5 | `t3_F_kappa_not_in_N_delta` | Instantiation of (3) on `F_κ \ ω` | `[]` |
| 6 | `t3_j_image_not_in_N_delta` | Instantiation of (3) on `j_m[δ]` | `[]` |
