# Wave 44 Gen-126 — Local `ZFC` Choice-Oasis & Successor-Cardinal Cofinality Phase Transition at `δ = (λ^+)^V` (`LW-386`, `v2.21.0-gen126`)

**Campaign:** Campaign 3 Phase 2 Round 2 on Top-Ceiling B (`ZFR + λ-DC`, `δ := (λ^+)^V`).
**Builds on:** `LW-383`..`LW-385` (`Gen-125`: Prikry-tail characterization of `W_δ` and Universal Club-Trace Collapse `U ∩ N_δ(j) = W_δ = Club^V(δ) ∩ N_δ(j)`) and `ord_iterate_intersections_N_infty.md` Thms 1.1–1.2 (`N_∞(j) = ⋂_{α ∈ Ord} N_α(j) ⊨ ZFC`).

---

## 1. Local `ZFC` Choice-Oasis Inside `N_δ(j)` Below `λ_δ := κ_{δ+ω}`

Under `ZFR + λ-DC`, `V_{κ_0}^V ⊨ ZFC` and the elementary chain `V_{κ_0}^V ≺ V_{κ_α}^{N_α(j)} ≺ N_∞(j)` yields `N_∞(j) ⊨ ZFC`.

### Theorem 1.1 (Rank Agreement & Oasis Transfer — `t1_oasis_rank_agreement`, `t1_oasis_zfc_and_well_ordering`)
For every `n < ω`, `N_{δ+n}(j) = N_δ(j)` and `crit(i_{δ+n, β}) = κ_{δ+n} = j_δ^n(δ)` for all `β ≥ δ + n`. Therefore:
$$V_{\kappa_{\delta+n}}^{N_\delta(j)} \;=\; V_{\kappa_{\delta+n}}^{N_{\delta+n}(j)} \;=\; V_{\kappa_{\delta+n}}^{N_\infty(j)} \qquad (\forall n < \omega).$$
Taking the union over `n < ω` with `λ_δ := κ_{δ+ω} = sup_{n < ω} j_δ^n(δ) > κ_{δ+1} = j_δ(δ) > δ`:
$$V_{\lambda_\delta}^{N_\delta(j)} \;=\; V_{\lambda_\delta}^{N_\infty(j)} \;\models\; \mathsf{ZFC}.$$
Consequently, even though `V ⊨ ¬WO(𝒫(λ))` (`ℵ(𝒫(λ))^V = δ`) and `N_δ(j) ⊨ ¬WO(𝒫(λ_δ))`:
- **both `𝒫(δ)^{N_δ(j)}` and `𝒫(𝒫(δ))^{N_δ(j)}` are well-ordered inside `N_δ(j)`** (and hence well-orderable in `V`), and
- `W_δ ∈ V_{δ+2}^{N_δ(j)} = V_{δ+2}^{N_∞(j)}` witnesses that **`δ = (λ^+)^V` is a `ZFC` measurable cardinal inside `N_∞(j) ⊨ ZFC`**.

---

## 2. Exact Cardinality Collapse `|𝒫(δ)^{N_δ(j)}|^V = |θ_δ|^V = δ`

Put `θ_δ := (δ^+)^{N_δ(j)} = (δ^+)^{N_∞(j)}` and `θ_α := (κ_α^+)^{N_α(j)} = (κ_α^+)^{N_∞(j)}` (`α < δ`).

### Theorem 2.1 (Choice-Free `V`-Size Collapse — `t1_exact_cardinality_collapse`)
Fix one well-ordering `<_0` of `V_λ` of order-type `λ` in `V` (`|V_λ|^V = λ < δ`). Canonical finite-support decomposition `x = Φ_{s, δ+1}(z)` for `(s, z) ∈ [δ+1]^{<ω} × V_λ` injects `V_{κ_{δ+1}}^{N_δ(j)}` (hence both `𝒫(δ)^{N_δ(j)}` and `θ_δ`) into `[δ+1]^{<ω} × V_λ` with **zero extra Choice**. Because `|[δ+1]^{<ω} × V_λ|^V = δ`, Cantor–Schröder–Bernstein (with the obvious lower bounds `δ ≤ |𝒫(δ)^{N_δ(j)}|^V` and `δ ≤ |θ_δ|^V`) yields:
$$\big|\mathcal{P}(\delta)^{N_\delta(j)}\big|^V \;=\; |\theta_\delta|^V \;=\; \delta \;=\; (\lambda^+)^V \;<\; (\delta^+)^V \;=\; (\lambda^{++})^V.$$

---

## 3. Choice-Free Strictly Increasing Cofinal `δ`-Sequence in `θ_δ` & Cofinality Phase Transition

For every `α < δ`, inside the local `ZFC` oasis `V_{λ_α}^{N_α(j)} ⊨ ZFC`, `j_α` (`crit(j_α) = κ_α`) is **discontinuous at `θ_α = (κ_α^+)^{N_α(j)}`**:
$$\xi_\alpha := \sup j_\alpha[\theta_\alpha] \;<\; j_\alpha(\theta_\alpha) \;=\; \theta_{\alpha+1}.$$
Define in `V` (with **zero Choice**) `γ_α := sup i_{α, δ}[θ_α]` for `α < δ`.

### Theorem 3.1 (Strict Monotonicity Step — `t1_gamma_strictly_increasing_step`)
Using the factorization `i_{α, δ} = i_{α+1, δ} ∘ j_α` and `i_{α+1, δ}(θ_{α+1}) = θ_δ`:
- Every `i_{α, δ}(ζ) = i_{α+1, δ}(j_α(ζ)) ≤ i_{α+1, δ}(ξ_α)` (`ζ < θ_α`), so `γ_α ≤ i_{α+1, δ}(ξ_α)`.
- By strict elementarity of `i_{α+1, δ}` on `ξ_α < ξ_α + 1 < θ_{α+1}`:
  $$\gamma_\alpha \;\le\; i_{\alpha+1, \delta}(\xi_\alpha) \;<\; i_{\alpha+1, \delta}(\xi_\alpha + 1) \;\le\; \gamma_{\alpha+1} \;<\; \theta_\delta.$$

### Theorem 3.2 (Cofinality & `j_m`-Invariance — `t1_gamma_cofinal_in_theta_delta`, `t1_cf_theta_delta_eq_delta`)
Because `N_δ(j) = ⋃_{α < δ} ran(i_{α, δ})`, every `ζ < θ_δ` satisfies `ζ = i_{α, δ}(ζ̄)` for some `α < δ` and `ζ̄ < θ_α`, so `ζ ≤ γ_α`. Hence `⟨γ_α : α < δ⟩` is strictly increasing and cofinal in `θ_δ`. Since `δ = (λ^+)^V` is **regular in `V`**:
$$\mathrm{cf}^V\!\bigl((\delta^+)^{N_\delta(j)}\bigr) \;=\; \mathrm{cf}^V(\delta) \;=\; \delta \;=\; (\lambda^+)^V,$$
while `j_m(θ_δ) = θ_δ` holds for **every** `m < ω` — contrasting sharply with `N_ω(j)`, where `cf^V((λ^+)^{N_ω(j)}) = ω`.

---

## 4. Verification Ledger (`Wave44Gen126Cores.lean`, Lean 4.36.0)
| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen126RoleACores.olean Gen126RoleACores.lean` | `COMPILE_EXIT=0` |
| `LEAN_PATH=".:$LEAN_PATH" leanchecker Gen126RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`CoreM`, `Wave44Gen126.*`) | `map1: checked=8, bad=0`, `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |

### Abstraction Boundary
- `Wave44Gen126Cores.lean` formalizes the pure polymorphic rank-agreement, Cantor–Schröder–Bernstein cardinality collapse, strict-monotonicity step, cofinality, and master synthesis skeletons with zero imports and strictly `[]` axioms.
- The concrete `ZFR + λ-DC` model, Schlutzenberg's tower `⟨M_α(j) : α ≤ δ⟩`, `N_∞(j) ⊨ ZFC`, finite-support decomposition `Φ_{s, δ+1}`, Kunen ultrapower discontinuity `ξ_α < θ_{α+1}`, and regularity `cf^V(δ) = δ` remain external to this standalone zero-import Lean kernel file.
