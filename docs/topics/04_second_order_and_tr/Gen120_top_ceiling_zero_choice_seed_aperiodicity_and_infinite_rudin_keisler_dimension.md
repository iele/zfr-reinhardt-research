# Wave 42 Gen-120 — Role A Top-Ceiling Deep-Drill Round 3 (`LW-368`, `v2.15.0-gen120` · 130th Standalone Core File & 370th Lemma)

- **Target**: Layer 3 of `1-ext(κ) + TR(κ) (+ λ_0-DC)` — zero-choice strict aperiodicity of `oneExtSeed` / `oneExtSeries`, and strictly infinite ultrapower-hull / Rudin–Keisler dimension (`∀ N < ω, {β_n : n < ω} ⊈ Σ_N^*`).
- **Companion Lean Kernel**: `Gen120RoleACores.lean` (`namespace Wave42Gen120`, zero imports, strictly `[]` axioms, **zero `inductive` wrappers** — pure polymorphic constructive theorems).

## 1. Pure-`ZF` Zero-Choice Aperiodicity of `oneExtSeed` & `oneExtSeries`
- **Orbit collapse lemma (`t1_orbit_collision_in_prefix`)**: For any deterministic sequence `β_{n+1} = F(β_n)` (without assuming monotonicity or any Choice), if `β_i = β_j` for some `i < j < ω`, then induction on `n` yields `∀ n, ∃ r ≤ j, β_n = β_r` (no `Nat.mod`, no `Nat.sub`).
- **Strict aperiodicity (`t1_oneExtSeed_and_Series_strict_aperiodicity`)**:
  - If `β_i = β_j` (`i < j`), then setting `M := t1_prefixMax m_q j`, the lifted iterate `t_M` fixes `β_0, …, β_j` and therefore fixes `β_n` for **all** `n < ω`, contradicting `hNoFix M` (`oneExtendible_no_seed_fixing`). Hence `∀ i < j, β_i ≠ β_j`.
  - If `D_i = D_j` (`i < j`), then `β_{i+1} = ρ_κ(D_i) = ρ_κ(D_j) = β_{j+1}` with `i + 1 < j + 1`, immediately reducing to the seed inequality. Hence `∀ i < j, D_i ≠ D_j`.

## 2. Infinite Ultrapower-Hull / Rudin–Keisler Dimension (`{β_n} ⊈ Σ_N^*`)
- Define the `N`-seed ultrapower span `Σ_N^* := {p(g)(β_0, …, β_N) : g : κ^{N+1} → κ} ⊆ H`.
- **Escape theorem (`t1_infinite_ultrapower_hull_RK_escape_contra`)**: Under `AC_ω(V_{κ+1})` (hence `DC_ω` or `λ_0-DC`), if `∀ n, β_n = p(g_n)(β_0, …, β_N)`, packing `⟨g_n : n < ω⟩` into a single `G^* ∈ V_{κ+1}` and choosing `q : (V_κ, G^*) ≺ (V_κ, G^*)` gives a lifted iterate `t_{M_N}` (`M_N := t1_prefixMax m_q N`) that fixes every `p(g_n)` AND every `β_i` for `i ≤ N`, hence fixes `β_n` for **all** `n < ω`, contradicting `hNoFix M_N` (`False`).
- **Rudin–Keisler characterization at `N = 0` (`t1_Sigma0_iff_RK_pushforward`)**: For `β = p(f)(κ)`, the pullback equivalence `β ∈ p(A) ↔ κ ∈ p(f⁻¹[A])` constructively proves `∀ A ⊆ κ, A ∈ D_β ↔ f⁻¹[A] ∈ D_0` (`D_β = f_*(D_0)`). Thus `{D_n : n < ω}` cannot all be Rudin–Keisler reducible to `D_0`.

## 3. Lean 4 Zero-Axiom Verification (`Gen120RoleACores.lean`)
| # | Declaration | Role |
|---|---|---|
| 1 | `t1_max`, `t1_le_max_left`, `t1_le_max_right` | Pure recursive `Nat` max |
| 2 | `t1_prefixMax`, `t1_le_prefixMax` | Prefix max satisfying `∀ i ≤ N, f i ≤ t1_prefixMax f N` |
| 3 | `t1_orbit_collision_in_prefix` | Collision `β_i = β_j` (`i < j`) collapses orbit into `{β_0, …, β_j}` |
| 4 | `t1_oneExtSeed_and_Series_strict_aperiodicity` | `∀ i < j, β_i ≠ β_j` and `∀ i < j, D_i ≠ D_j` |
| 5 | `t1_infinite_ultrapower_hull_RK_escape_contra` | Refutes `{β_n : n < ω} ⊆ Σ_N^*` under `AC_ω(V_{κ+1})` (`False`) |
| 6 | `t1_Sigma0_iff_RK_pushforward` | `D_β = f_*(D_0)` for `β = p(f)(κ)` |
| 7 | `t1_gen120_lw368_master_synthesis` | Master synthesis bundling (4) and (5) |

| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen120RoleACores.olean Gen120RoleACores.lean` | `COMPILE_EXIT=0` |
| `leanchecker Gen120RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`map₁` / `map₂` for `Wave42Gen120.*`) | `map1: checked=25, bad=0` · `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |
