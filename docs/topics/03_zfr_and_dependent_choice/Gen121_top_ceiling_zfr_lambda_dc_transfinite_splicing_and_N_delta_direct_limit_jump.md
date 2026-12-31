# Wave 43 Gen-121 — Role A Deep-Drill on Top-Ceiling B: `ZFR + λ-DC` (`LW-371`, `v2.16.0-gen121`)

- **Target**: Transfinite Schlutzenberg iterate tower `⟨N_α(j) : α ≤ δ⟩` at `δ := (λ^+)^V` in **`ZFR + λ-DC`** (`j = j_0 : V ≺ V`, `κ_0 = crit(j)`, `λ = κ_ω(j) = sup_{n<ω} κ_n`, `i_{α,β} : N_α ≺ N_β`, `κ_α := crit(j_α) = i_{0,α}(κ_0)`).
- **Companion Lean Kernel**: `Gen121RoleACores.lean` (`namespace Wave43Gen121`, zero imports, strictly `[]` axioms, **zero `inductive` wrappers** — pure polymorphic theorems + kernel `Acc.rec`).

## 1. Singular-Cofinality `(<λ^+)-DC` Splicing Spectrum
- **Strict cofinality drop (`t1_singular_limit_strict_cofinality_drop`, `t1_cofinality_below_some_kappa_n`)**:
  - Because `λ = κ_ω(j)` is singular (`cf(λ) = ω < λ`), any limit ordinal `γ < δ = (λ^+)^V` has regular cofinality `cf^V(γ) ≤ λ`, which forces **`cf^V(γ) < λ` strictly** (else `cf^V(γ) = λ` would make `λ` regular, contradiction). Hence `∃ n < ω, cf^V(γ) < κ_n`.
- **Transfinite `Acc.rec` splicing (`t1_acc_transfinite_dc_upward`)**:
  - Using pure kernel `Acc.rec` on `lt` (zero `Classical`, zero `DC_ω`), if `DC` holds at `0`, closes under `+1`, holds below `λ` (from `λ-DC`), and splices across any limit `γ < δ` using `DC (cf γ)` and `∀ β < γ, DC β`, then **`∀ γ < δ, DC γ`** holds (covering `γ = (λ^+)^{N_ω} > λ`, `γ = λ_1 = i_{0,ω}(λ) > λ`, and `γ = κ_{ω·α}` for all `α < δ`).

## 2. Fixed-Point Persistence Below `δ` vs. Discontinuous Direct-Limit Jump at `α = δ`
- **Below `δ` (`1 ≤ α < δ`, `t1_fixed_point_below_delta`)**:
  - Finite-support representation in `N_{ω·α}(j)` gives `|κ_{ω·α}|^V = λ < δ`, so `((i_{0,α}(λ))^+)^{N_α} ≤ δ`. Combined with `δ ≤ i_{0,α}(δ) = ((i_{0,α}(λ))^+)^{N_α}`, antisymmetry fixes **`i_{0,α}(δ) = δ`** for all `α < δ`.
- **At `α = δ` (`t1_direct_limit_jump_at_delta`)**:
  - Since `δ ≤ κ_δ = i_{0,δ}(κ_0)` and `κ_0 < λ < δ`, strict monotonicity of `i_{0,δ}` gives:
    $$\delta \;\le\; \kappa_\delta \;=\; i_{0,\delta}(\kappa_0) \;<\; i_{0,\delta}(\lambda) \;<\; i_{0,\delta}(\delta).$$
  - Thus `δ < i_{0,δ}(δ)` strictly, **refuting naive direct-limit continuity** `i_{0,δ}(δ) = sup_{α < δ} i_{0,α}(δ) = δ` (`False`).

## 3. Lean 4 Zero-Axiom Verification (`Gen121RoleACores.lean`)
| # | Theorem | Role |
|---|---|---|
| 1 | `t1_singular_limit_strict_cofinality_drop` | `cf(γ) ≤ λ ∧ isReg (cf γ) ∧ ¬isReg λ → cf(γ) < λ` |
| 2 | `t1_acc_transfinite_dc_upward` | `Acc.rec` transfinite induction proving `∀ γ < δ, DC γ` |
| 3 | `t1_fixed_point_below_delta` | Cardinal squeeze `i_α(δ) = δ` below `δ` |
| 4 | `t1_direct_limit_jump_at_delta` | `δ < i_δ(δ)` and refutation of naive continuity at `δ` |
| 5 | `t1_cofinality_below_some_kappa_n` | `cf(γ) < λ → ∃ n, cf(γ) < κ_n` |
| 6 | `t1_gen121_lw371_master_synthesis` | Master synthesis bundling (1), (3), and (4) |

| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen121RoleACores.olean Gen121RoleACores.lean` | `COMPILE_EXIT=0` |
| `leanchecker Gen121RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`map₁` / `map₂` for `Wave43Gen121.*`) | `map1: checked=7, bad=0` · `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |
