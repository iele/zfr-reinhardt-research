# Wave 42 Gen-118 — Role A Top-Ceiling Deep-Drill (`LW-362`, `v2.13.0-gen118`)

- **Target**: Top-ceiling theories `ZF + 1-ext(κ) + TR(κ) + μ-DC` (`ω_1 ≤ μ ≤ λ_0 < κ`) and `KM + TR` vs. countable-ordinal anti-overlap sets (`InfiniteOverlapCountableOrd`).
- **Companion Lean Kernel**: `Gen118RoleACores.lean` (`namespace Wave42Gen118`, zero imports, strictly `[]` axioms).

## 1. `1-ext(κ) + TR(κ) + μ-DC`: Choice Window & `(N_H)^ω` Ordinal-Parameter Audit
1. **Exact surviving choice window (`t1_one_ext_tr_choice_cutoff`)**:
   - Since `(V_κ, V_{κ+1}) ⊨ KM + TR` produces a least rank-Berkeley / `V_{λ_0+2} ≺ V_{λ_0+2}` limit `λ_0 < κ` with `λ_0^+ < Θ(V_{λ_0+1}) < κ`, `λ_0^+-DC` (and hence `κ-DC`) is refuted in pure `ZF` (`Thm 3D`).
   - By downward monotonicity of `μ-DC`, any surviving `μ-DC` is strictly confined to **`μ ≤ λ_0`** (i.e., `μ < λ_0^+`).
2. **Audit of `N_H ⊨ T + DC_ω` (Ordinal-Parameter Obstruction, `t1_NH_omega_not_closed_if_sup_eq_KH`)**:
   - `one_extendible_totally_reinhardt_boundaries.md` line 84 claimed that packing any `ω`-sequence of covers `⟨A_n : n < ω⟩` into `A^* ∈ V_{κ+1} = X` yields `N_H ⊨ T + DC_ω`.
   - **Gap identified**: Each element `z_n ∈ N_H` is covered by an `OD_X(V_H)` partial surjection defined from a triple `(φ_n, η_n, A_n) ∈ ω × H^{<ω} × X`. While `⟨φ_n⟩` and `⟨A_n⟩` pack into `X = V_{κ+1}`, the ordinal parameters `⟨η_n : n < ω⟩ ∈ H^ω` do **not** pack into `X`, and Lifting Property `(★)` only fixes **finitely many** ordinals `η⃗ ∈ [H]^{<ω}` (not `ω`- or `μ`-sequences in `H`).
   - **Sharp consequence**: If `oneExtSeed(κ, p) = ⟨β_n : n < ω⟩` satisfies `∀ n, β_n < K_H` (`β_n ∈ N_H`) while `sup_{n<ω} β_n = K_H`, then (i) `cf^V(K_H) = ω` even under `λ_0-DC`, and (ii) `⟨β_n : n < ω⟩ ∉ N_H` (since `sup`-closure of `N_H` would force `K_H ∈ N_H`, contradicting `K_H = N_H ∩ Ord`). Hence `(N_H)^ω ⊈ N_H`. (By contrast, if `β_1 = ρ_κ(D_0) ≥ K_H`, then already `K_H ≤ β_1`.)

## 2. `KM + TR`: Unbounded Countable-Set Critical Spectrum & Class-Selector Refutation
1. **Bijection-on-`ω` rigidity (`t1_strict_mono_surj_nat_id`, `t1_strict_mono_ord_enum_fix`)**:
   - Purely constructively (zero `Classical`, zero banned `Nat` lemmas): any strictly increasing surjection `f : Nat → Nat` with right inverse `g` satisfies `f m = m` for all `m`. Lifting to any strictly increasing `enum : Nat → Ord` preserved setwise by `j` proves pointwise fixity `∀ k, j (enum k) = enum k` (hence infinite overlap).
2. **Unbounded countable-set critical spectrum (`t1_km_tr_countable_ord_crit_unbounded_contra`, `t1_km_tr_no_uniform_crit_ceiling`)**:
   - Combining pointwise fixity with `anti_overlap_exists δ` yields, for every `δ`, a countable ordinal set `A_δ` such that every `j` fixing `A_δ` satisfies `¬(crit(j) < δ)` and `δ ≤ crit(j)`.
   - Consequently, no uniform ceiling `B` bounds `crit(j)` over all `A ∈ [Ord]^ω` fixed by `j` (given `B < δ`, `crit(j) ≤ B` yields `False`).
3. **Class-selector refutation (`t1_km_tr_no_class_anti_overlap_selector_contra`)**:
   - If a class function `sel : Ord → CountableOrdSet` selects an anti-overlap set for every `δ`, then any `j` fixing `sel` with `j(δ) = δ` and `crit(j) < δ` (e.g. `δ := λ(j)`) fixes `sel(δ)`, giving infinite overlap below `δ` → `False`.

## 3. Lean 4 Zero-Axiom Verification (`Gen118RoleACores.lean`)
| # | Theorem | Role |
|---|---|---|
| 1 | `t1_strict_mono_ge_id` | `k ≤ f k` for strictly increasing `f : Nat → Nat` |
| 2 | `t1_strict_mono_le_mono` | Weak monotonicity of strictly increasing `f` |
| 3 | `t1_strict_mono_surj_nat_id` | Strictly increasing surjection `Nat → Nat` is `id` |
| 4 | `t1_strict_mono_ord_enum_fix` | Setwise `j`-invariance on `ω`-enumeration forces pointwise fixity |
| 5 | `t1_km_tr_countable_ord_crit_unbounded_contra` | `∀ δ, ∃ A_δ, ∀ j, j(A_δ) = A_δ → δ ≤ crit(j)` |
| 6 | `t1_km_tr_no_uniform_crit_ceiling` | Refutes any uniform ceiling `B` on `crit(j)` |
| 7 | `t1_km_tr_no_class_anti_overlap_selector_contra` | Refutes `j`-invariant selector `δ ↦ A_δ` (`False`) |
| 8 | `t1_one_ext_tr_choice_cutoff` | Surviving `μ-DC` obeys `μ < λ_0^+` |
| 9 | `t1_NH_omega_not_closed_if_sup_eq_KH` | `sup_n β_n = K_H → ⟨β_n⟩ ∉ N_H` |
| 10 | `t1_gen118_top_ceiling_synthesis` | Master synthesis bundling the unboundedness + rigidity theorems |

| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen118RoleACores.olean Gen118RoleACores.lean` | `COMPILE_EXIT=0` |
| `leanchecker Gen118RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`map₁` / `map₂` for `Wave42Gen118.*`) | `map1: checked=28, bad=0` · `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |
