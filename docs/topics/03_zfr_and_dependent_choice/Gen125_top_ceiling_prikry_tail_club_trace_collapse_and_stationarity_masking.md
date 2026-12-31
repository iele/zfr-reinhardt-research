# Wave 44 Gen-125 — External Ultrafilter Trace Collapse & Stationarity Masking at `δ = (λ^+)^V` (`LW-383`, `v2.20.0-gen125`)

**Campaign:** Campaign 3 Phase 2 Round 1 on Top-Ceiling B (`ZFR + λ-DC`, `δ := (λ^+)^V`).
**Builds on:** `LW-371`..`LW-382` (`Gen-121`–`Gen-124`): `j_m(κ_α) = κ_{j_m(α)}` (`α ≥ ω`), `C_κ, F_κ, j_m[δ], C_m ∉ N_δ(j)`, `j_m(W_δ) = W_δ`, and two-sided Bernstein splitting of `j_m`-fixed `ω`-closed sets in `W_δ`.
**Contrast target:** `zfr_lambda_dc_fpf_uniformization_obstructions.md` Thm 3(2) at `N_ω(j)` (where `⟨U_ρ ∩ N_ω(j) : ρ ∈ Reg^V ∩ λ⟩` remain `λ`-many **distinct** pairwise disjoint ultrafilters in `N_ω(j)`).

---

## 1. External Prikry/Critical-Tail Characterization of `W_δ`

Let `X ∈ 𝒫(δ)^{N_δ(j)}`. By direct-limit representation `N_δ(j) = dirlim_{α < δ} N_α(j)`, there exist `α_0 < δ` and `X_0 ∈ 𝒫(κ_{α_0})^{N_{α_0}(j)}` such that `X = i_{α_0, δ}(X_0)`. For every `η ∈ [α_0, δ)`, put `X_η := i_{α_0, η}(X_0) = X ∩ κ_η ∈ N_η(j)`. Because `i_{η, η+1} = j_η` and `crit(i_{η+1, δ}) = κ_{η+1} > κ_η`:
$$\kappa_\eta \in X \iff \kappa_\eta \in X \cap \kappa_{\eta+1} = X_{\eta+1} = j_\eta(X_\eta) \iff M_\eta(j) \models \kappa_\eta \in j_\eta(X_\eta) \iff M_\delta(j) \models \delta \in j_\delta(X) \iff X \in W_\delta.$$

### Theorem 1.1 (Prikry-Tail Dichotomy — `t1_prikry_tail_step_equiv`, `t1_prikry_tail_characterization`)
For every `X ∈ 𝒫(δ)^{N_δ(j)}`:
$$X \in W_\delta \iff \exists \alpha_0 < \delta,\; C_\kappa \setminus \kappa_{\alpha_0} \subseteq X \iff \exists \alpha_0 < \delta,\; F_\kappa \setminus \alpha_0 \subseteq X.$$
Hence `X` obeys the sharp dichotomy:
- **Either** `X ∈ W_δ` and `X` contains a final tail `C_κ \ κ_{α_0}` (hence `F_κ \ α_0 ⊆ X`),
- **Or** `X ∉ W_δ` (`δ \ X ∈ W_δ`) and `X` is disjoint from a final tail `C_κ \ κ_{α_0}` (hence `X ∩ (F_κ \ α_0) = ∅`),

even though `C_κ, F_κ ∉ N_δ(j)` (`LW-377`, `LW-380`).

---

## 2. Universal External Club-Trace Collapse

Because `F_κ` is a **club in `δ` in `V`**, every final tail `F_κ \ α_0` belongs to `Club^V(δ)`.

### Theorem 2.1 (Single-Filter Trace Collapse — `t1_club_trace_collapse`)
For **every** proper filter/ultrafilter `U` on `δ` in `V` extending `Club^V(δ)` (`Club^V(δ) ⊆ U`):
$$U \cap N_\delta(j) \;=\; W_\delta \;=\; \mathrm{Club}^V(\delta) \cap N_\delta(j) \;\in\; N_\delta(j).$$
- *Proof:* If `X ∈ W_δ`, then `F_κ \ α_0 ⊆ X` for some `α_0 < δ`, so `X ∈ Club^V(δ) ⊆ U`. If `X ∉ W_δ`, then `X` is disjoint from `F_κ \ α_0 ∈ Club^V(δ)`, so `X ∉ U` (hence `X ∉ Club^V(δ)`).

### Corollary 2.2 (Total Collapse of `⟨U_ρ : ρ ∈ Reg^V ∩ λ⟩` — `t1_pairwise_disjoint_family_collapse`)
Applying Theorem 2.1 to every `U_ρ := Club^V(δ) ↾ S_ρ^δ` (`ρ ∈ Reg^V ∩ λ`) and every Ketonen-higher club-extending ultrafilter on `δ`:
$$\forall \rho_1, \rho_2 \in \mathrm{Reg}^V \cap \lambda,\qquad U_{\rho_1} \cap N_\delta(j) \;=\; U_{\rho_2} \cap N_\delta(j) \;=\; W_\delta \;=\; \mathrm{Club}^V(\delta) \cap N_\delta(j).$$
This yields a stark phase transition across the tower:
- At `N_ω(j)`: `λ`-many **distinct**, pairwise disjoint traces `U_ρ ∩ N_ω(j)`.
- At `N_δ(j)`: **all `λ`-many collapse into the single normal measure `W_δ ∈ N_δ(j)`**.

---

## 3. Total Internal-Stationarity Collapse & `U_ρ`-Measure-1 Inaccessibility Masking

### Theorem 3.1 (Non-Stationarity of `(S_μ^δ)^{N_δ(j)}` in `V` — `t1_internal_stationarity_collapse`)
Inside `N_δ(j)`, for **every** `N_δ(j)`-regular cardinal `μ < δ` (including every `ρ ∈ Reg^V ∩ λ` and even **`μ = ω`**), `(S_μ^δ)^{N_δ(j)} := {γ < δ : cf^{N_δ(j)}(γ) = μ} ∈ 𝒫(δ)^{N_δ(j)}` is stationary in `N_δ(j)`.
Yet `δ = κ_δ = crit(j_δ)` is strongly inaccessible (regular `> μ`) in `N_δ(j)`, so `δ ∉ j_δ((S_μ^δ)^{N_δ(j)}) = (S_μ^{j_δ(δ)})^{N_δ(j)}`, hence `(S_μ^δ)^{N_δ(j)} ∉ W_δ`.
By Theorem 1.1, there exists `α_0 < δ` (any `α_0` with `κ_{α_0} > μ`) such that:
$$(S_\mu^\delta)^{N_\delta(j)} \cap (C_\kappa \setminus \kappa_{\alpha_0}) = \emptyset \quad\text{and}\quad (S_\mu^\delta)^{N_\delta(j)} \cap (F_\kappa \setminus \alpha_0) = \emptyset.$$
Therefore `δ \ (S_μ^δ)^{N_δ(j)} ∈ Club^V(δ)`: **every** `(S_μ^δ)^{N_δ(j)}` is unconditionally **NON-STATIONARY in `V`**.

### Corollary 3.2 (`U_ρ`-Measure-1 Inaccessibility Masking — `t1_U_rho_measure1_inaccessibility_masking`)
For every `ρ ∈ Reg^V ∩ λ`, intersecting `F_κ ∈ U_ρ`, `(S_ρ^δ)^V ∈ U_ρ`, and `δ \ (S_ρ^δ)^{N_δ(j)} ∈ Club^V(δ) ⊆ U_ρ` shows that `U_ρ`-measure-1 many ordinals `η ∈ F_κ ∩ (S_ρ^δ)^V` satisfy:
- true external cofinality `cf^V(η) = ρ < λ` in `V`, while
- appearing **regular (strongly inaccessible!)** inside `N_δ(j)`: `cf^{N_δ(j)}(η) = η > ρ`.

---

## 4. Verification Ledger (`Wave44Gen125Cores.lean`, Lean 4.36.0)
| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen125RoleACores.olean Gen125RoleACores.lean` | `COMPILE_EXIT=0` |
| `LEAN_PATH=".:$LEAN_PATH" leanchecker Gen125RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`CoreM`, `Wave44Gen125.*`) | `map1: checked=15, bad=0`, `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |

### Abstraction Boundary
- `Wave44Gen125Cores.lean` formalizes the pure polymorphic logical, filter-theoretic, and order-theoretic skeletons with zero imports and strictly `[]` axioms (using explicit `hInWDec : inW X ∨ ¬ inW X` instead of `Classical`).
- The concrete `ZFR + λ-DC` model, Schlutzenberg's tower `⟨M_α(j) : α ≤ δ⟩`, `F_κ ∈ Club^V(δ)`, direct-limit representation `X = i_{α_0, δ}(X_0)`, and `inaccInN η` for `η ∈ F_κ` remain external to this standalone zero-import Lean kernel file.
