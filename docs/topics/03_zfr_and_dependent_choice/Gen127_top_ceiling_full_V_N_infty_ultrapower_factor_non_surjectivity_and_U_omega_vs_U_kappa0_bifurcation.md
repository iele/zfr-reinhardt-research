# Wave 44 Gen-127 — Full-`V` `N_∞(j)` Ultrapower Łoś Bypass, Next-Critical Factor Non-Surjectivity & `U_ω`-vs.-`U_{κ_0}` Bifurcation (`LW-389`, `v2.22.0-gen127`)

**Milestones:** 390th Structural Lemma & 60th Audit — Campaign 3 Phase 2 Round 3 Culmination on Top-Ceiling B (`ZFR + λ-DC`, `δ := (λ^+)^V`).
**Builds on:** `LW-383`..`LW-388` (`Gen-125`–`Gen-126`: `U_ρ ∩ N_δ(j) = W_δ = Club^V(δ) ∩ N_δ(j)` and `V_{λ_δ}^{N_δ(j)} = V_{λ_δ}^{N_∞(j)} ⊨ ZFC`).
**Bypasses:** `BANNED-71` (`zfr_lambda_dc_fpf_and_ultrapower_gap.md` Thm 1.1, where `Ult_V(M, U_ρ)` fails `Σ_0`-Łoś for `M ∈ {V, L(V_{λ+1}), HOD_{V_{λ+1}}}`).

---

## 1. Global Choice-Free Full-`V` Łoś Theorem on `Ult_V(N_∞(j), U)`

Under `ZFR + λ-DC`, `|V_λ|^V = λ` fixes one well-ordering `<_0` of `V_λ` in `V`. Canonical Finite-Support Decomposition (`x = Φ_{s, α}(z)` for `s ∈ [Ord]^{<ω}` and `z ∈ V_λ`) endows the **entire inner model `N_∞(j)`** with a global class well-ordering `≺_*` definable in `V` from `(R_0, <_0)` alone.

### Theorem 1.1 (Choice-Free Łoś & Well-Foundedness — `t1_choice_free_los_existential_step`, `t1_ult_well_founded_and_crit`)
For every `ω_1`-complete ultrafilter `U` on any set `X` in `V` (in particular every `U_ρ` on `δ = (λ^+)^V`):
- **Existential Łoś step:** Whenever `A := {x ∈ X : N_∞(j) ⊨ ∃ y, φ(x, y)} ∈ U`, defining `g(x)` in `V` as the `≺_*`-least witness `y ∈ N_∞(j)` yields `A ⊆ {x ∈ X : N_∞(j) ⊨ φ(x, g(x))}`, hence `{x ∈ X : N_∞(j) ⊨ φ(x, g(x))} ∈ U` by upward closure — with **zero Choice and zero `V_{λ+1}`-closure**.
- **Well-foundedness & critical point:** By `ω_1`-completeness of `U_ρ`, `Ult_V(N_∞(j), U_ρ)` is well-founded, yielding `j_{U_ρ}^V : N_∞(j) ≺ M_{U_ρ} := Ult_V(N_∞(j), U_ρ) ⊨ ZFC`. By `δ`-completeness and normality of `U_ρ` in `V`, `[id]_{U_ρ} = δ` and `crit(j_{U_ρ}^V) = δ = (λ^+)^V`.

---

## 2. Next-Critical Bounding & Strict Factor Non-Surjectivity

Because `U_ρ ∩ N_∞(j) = U_ρ ∩ N_δ(j) = W_δ` (`LW-383`), the map `k_ρ([g]_{W_δ}) := [g]_{U_ρ}` is an elementary **factor embedding**
$$k_\rho : \mathrm{Ult}_{N_\infty(j)}(N_\infty(j), W_\delta) \;\prec\; \mathrm{Ult}_V(N_\infty(j), U_\rho)$$
satisfying `j_{U_ρ}^V = k_ρ ∘ j_{W_δ}^{N_∞(j)}`.

### Theorem 2.1 (Internal-Function Domination — `t1_internal_fn_bounded_by_fnext`)
Every internal function `g : δ → δ` in `N_∞(j)` (`g ∈ V_{δ+2}^{N_∞(j)} = V_{δ+2}^{N_δ(j)}`) has a direct-limit representation `g = i_{β_0, δ}(g_0)` (`β_0 < δ`, `g_0 : κ_{β_0} → κ_{β_0}` in `N_{β_0}(j)`). For every `η ∈ F_κ \ β_0`, writing `g_η := i_{β_0, η}(g_0) : η → η`:
$$g(\eta) \;=\; i_{\eta+1, \delta}(j_\eta(g_\eta))(\eta) \;=\; j_\eta(g_\eta)(\eta) \;<\; j_\eta(\eta) \;=\; \kappa_{\eta+1} \;=:\; f_{\mathrm{next}}(\eta) \;<\; \delta.$$

### Corollary 2.2 (Strict Factor Non-Surjectivity — `t1_factor_non_surjectivity`)
For every `ρ ∈ Reg^V ∩ λ`, Łoś's theorem gives:
$$\sup k_\rho\!\left[j_{W_\delta}(δ)\right] \;\le\; [f_{\mathrm{next}}]_{U_\rho} \;<\; j_{U_\rho}^V(\delta).$$
In particular, `[f_next]_{U_ρ} ∈ j_{U_ρ}^V(δ) \ ran(k_ρ)`, so `k_ρ` is **strictly non-surjective below `j_{U_ρ}^V(δ)`** (with `crit(k_ρ) ≤ j_{W_δ}(δ)`).

---

## 3. Sharp `U_ω`-vs.-`U_{κ_0}` Ultrapower Bifurcation on `[j_0 ↾ δ]`

### Theorem 3.1 (Behavior at `ρ = ω < κ_0`)
Because `C_0 ∩ S_ω^δ ∈ U_ω` (every `η` in this set satisfies `j_0(η) = η`):
$$[j_0 \upharpoonright \delta]_{U_\omega} \;=\; [\mathrm{id}]_{U_\omega} \;=\; \delta \;<\; [f_{\mathrm{next}}]_{U_\omega}.$$

### Theorem 3.2 (Behavior at `ρ = κ_0` — `t1_j0_moves_S_kappa0`, `t1_j0_dominates_fnext_on_E_S_kappa0`)
1. **No fixed points in `S_{κ_0}^δ`:** For any `α ∈ S_{κ_0}^δ`, pick a strictly increasing cofinal `c : κ_0 → α`. Then `j_0(c) : κ_1 → j_0(α)` satisfies `α = sup_{ζ < κ_0} c(ζ) ≤ sup_{ζ < κ_0} j_0(c)(ζ) ≤ j_0(c)(κ_0) < j_0(α)`. Hence `C_0 ∩ S_{κ_0}^δ = ∅` and `α + 1 ≤ j_0(α) < δ`.
2. **Strict leap above `[f_next]_{U_{κ_0}}`:** Let `E := {ξ < δ : η_ξ = ξ}` be the fixed-point `V`-club of the normal enumeration `ξ ↦ η_ξ` of `F_κ \ ω` (`j_0(η_ξ) = η_{j_0(ξ)}`). For every `η ∈ E ∩ S_{κ_0}^δ ∈ U_{κ_0}`:
   $$f_{\mathrm{next}}(\eta) \;=\; \kappa_{\eta+1} \;<\; \kappa_{\eta_{\eta+1}} \;=\; \eta_{\eta+1} \;\le\; \eta_{j_0(\eta)} \;=\; j_0(\eta_\eta) \;=\; j_0(\eta) \;<\; \delta.$$

### Corollary 3.3 (Bifurcation Despite Identical Internal Trace — `t1_U_omega_vs_U_kappa0_bifurcation`)
Although `U_ω ∩ N_∞(j) = W_δ = U_{κ_0} ∩ N_∞(j)`:
- In `Ult_V(N_∞(j), U_ω)`: `[j_0 ↾ δ]_{U_ω} = δ < [f_next]_{U_ω}`.
- In `Ult_V(N_∞(j), U_{κ_0})`: `δ < sup k_{κ_0}[j_{W_δ}(δ)] ≤ [f_next]_{U_{κ_0}} < [j_0 ↾ δ]_{U_{κ_0}} < j_{U_{κ_0}}^V(δ)`.

---

## 4. Verification Ledger (`Wave44Gen127Cores.lean`, Lean 4.36.0)
| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen127RoleACores.olean Gen127RoleACores.lean` | `COMPILE_EXIT=0` |
| `LEAN_PATH=".:$LEAN_PATH" leanchecker Gen127RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`CoreM`, `Wave44Gen127.*`) | `map1: checked=8, bad=0`, `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |

### Abstraction Boundary
- `Wave44Gen127Cores.lean` formalizes the pure polymorphic choice-free existential selection step, factor non-surjectivity, `S_{κ_0}^δ` movement, `f_next < j_0` domination, and `U_ω`-vs.-`U_{κ_0}` bifurcation skeletons with zero imports and strictly `[]` axioms.
- The concrete `ZFR + λ-DC` model, definable class well-ordering `≺_*` on `N_∞(j)` from `<_0` on `V_λ`, `ω_1`-completeness / normality of `U_ρ`, direct-limit representation `g = i_{β_0, δ}(g_0)`, and `E ∩ S_{κ_0}^δ ∈ U_{κ_0}` remain external to this standalone zero-import Lean kernel file.
