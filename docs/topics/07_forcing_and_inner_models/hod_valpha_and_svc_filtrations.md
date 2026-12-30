- Blacklist Checked: BANNED-01..51 (0 violations)
- Exact Novel Object: Class filtration `M_α := HOD_{V_α}^V` along `j`-fixed `α ≥ λ` in pure `ZFR` / `ZFR + λ-DC` / `ZF_2 + SR`, its exact capture cutoff `β(α)`, `SVC(V_α)` collapse vs. measurable successors `δ = (η^+)^V`, and `SR` lifts `k ↾ M_α : M_α ≺ M_α` (`crit(k) > α`)
- Escapes ZFC + I_0(λ), V_{κ_0} Forcing, & CanonicalModel N: No (the global odd-rank filtration escapes `I_0(λ)` & `V_{κ_0}` forcing, yet every local cutoff `β(α) = α + 1` calibrates in `L(V_{λ+1})`/`L(V_{λ+3})`, every `M_α` measurable-successor collapse calibrates in `CanonicalModel.pdf` `N` & `L(ℝ)`, and `SR` lifts reduce via `Col(ω, V_α) ∈ V_κ` to `HOD` in `BANNED-20`)
- Binary Verdict: CLEANLY DEAD
- One-Line Reason: Pure `ZFR` pins the exact cutoff to `β(α) = α + 1` at ALL `j`-fixed `α ≥ λ` (via `FarmerThm` at even/limit `α` and a new period-2 Ketonen cycle on `μ_0 ⊏ μ_m ⊏ μ_0` at odd `α = ε + 1`), forces every `V`-measurable successor `> θ_{α+1}^{M_α}` to be strongly inaccessible in `M_α` without clash, and reduces every `ZF_2 + SR` lift via `Col(ω, V_α) ∈ V_κ` to `BANNED-20`.

---

## 0. Baseline Pure-`ZF` / `ZFR` Verification of `M_α := HOD_{V_α}^V`

Work in pure `ZF` (`ZFR` = `ZF(j)` + `j : V ≺ V`, zero `DC` unless marked; `j_0 = j`, `j_{n+1} = j(j_n)`, `κ_n = crit(j_n)`, `λ = κ_ω(j)`). For any ordinal `α ≥ ω`, let `M_α := HOD_{V_α}^V` (hereditarily ordinal definable in `V` from `Ord ∪ V_α`).

**Proposition 0.1 (Pure `ZF` & `ZFR`).**
1. **Canonical `SVC(V_α)`:** In pure `ZF`, `|V_α| = |ω × V_α| = |(V_α)^{<ω}|` via a canonical `L_∈(α)`-definable Cantor–Bernstein bijection `π_α ∈ M_α` (base `α = ω`; successor `P(X) ≅ P(ω × X) ≅ P(X)^ω`; limit `V_α` closed under finite tuples). For any `γ ∈ Ord`, Replacement in `V` on lex-least defining triples `(θ_x, ⌜φ_x⌝, ξ_x)` for `x ∈ M_α ∩ V_γ` bounds `θ_x, ξ_x < Θ_γ`; Reflection in `V` puts `G_γ : Θ_γ × ω × Θ_γ × (V_α)^{<ω} ⇀ V_γ^{M_α}` inside `M_α`. Re-indexing via `π_α` and Gödel's `L`-bijection yields a canonical **`L_∈(α, γ)`-definable surjection `F_{α,γ} : η_{α,γ} × V_α ↠ V_γ^{M_α}` inside `M_α`**. Hence `M_α ⊨ ZF + SVC(V_α)`, `V_α^{M_α} = V_α`, and `⋃_α M_α = V`.
2. **`j`-Invariance & Odd-Rank Self-Embedding:** Whenever `j(α) = α`, `j ↾ M_α : M_α ≺ M_α` is a global external `L_∈`-elementary embedding, and `j_m(F_{α,γ}) = F_{α,γ}` for all `m < ω` whenever `j(γ) = γ`. At every **odd** `α = ε + 1` (`ε ≥ λ` even, `j(ε) = ε`), `s_0 := {⌈x, j(x)⌉ : x ∈ V_ε} ∈ V_α ⊆ M_α` (Quine–Rosser flat pairing `⌈·,·⌉` closes every even `V_ε`), and by `2006.01103` Thm 3.9 (`y ∈ s_0^+(X) ⇔ ∃a, b ∈ V_ε ((a|b) ⊆ X ∧ y ∈ (s_0(a)|s_0(b)))`), `j ↾ V_α = s_0^+ ∈ M_α`, giving **`M_α ⊨ ZF + SVC(V_α) + (V_α ≺ V_α)`**.
3. **Universal Properness at `α + 1`:** For EVERY `j`-fixed `α ≥ λ`, **`V_{α+1}^{M_α} ⊊ V_{α+1}^V`** strictly: for even `α`, `s_0 ∈ V_{α+1}^V \ M_α` (Thm 1.1); for odd `α = ε + 1`, `F_{α,ε+2}` canonically defines `⟨f_γ : γ < θ_{ε+2}^{M_α}⟩ ∈ M_α` with `f_γ : V_α ↠ γ` (`f_γ(a, x) = rk_{F(ζ(γ), a)}(x)` on minimal-`ζ(γ)` prewellorders), forcing **`θ_{ε+2}^{M_α} < θ_{ε+2}^V`** by `2006.01084` `NotODThm` (Thm 3.31).

---

## 1. Exact Capture / Cutoff Rank `β(α) := min{β > α : j ↾ V_β^{M_α} ∉ M_α}`

**Theorem 1.1 (Even & Limit `α ≥ λ` — Pure `ZFR`, zero `DC`).** *For EVERY `j`-fixed even ordinal `α ≥ λ` (including `α = λ`, even successors `α = λ + 2n` (`n ≥ 1`), `α = λ + ω`, `α = γ_0` with `V_{γ_0} ⊨ ZF`, and any `j`-fixed limit `α > λ` of arbitrary cofinality), **`j ↾ V_α ∉ M_α`**, hence **`β(α) = α + 1`** (capture already fails at `α`). Specifically, `j ↾ V_γ^{M_α} ∈ M_α` iff `γ ≤ α - 1` (for even successor `α = λ + 2n`, `n ≥ 1`, via `(j ↾ V_{α-2})^+`) or `γ < α` (for limit `α`).*

*Proof.* Let `θ_α := sup_{ξ < α} ℵ^*(V_ξ)`. Every `γ < θ_α` is `otp(R)` for a prewellorder `R ∈ V_α` (for limit `α`, `ξ + 4 < α`; for even successor `α = δ + 2`, flat-pair coded in `P(V_{δ+1}) = V_α`). Hence if `j ↾ V_α ∈ M_α`, then `j ↾ θ_α` is definable in `M_α` from `j ↾ V_α` (`j(γ) = otp((j ↾ V_α)(R))`), putting `j[θ_α] ∈ M_α = HOD_{V_α}^V`. This directly contradicts Goldberg's `FarmerThm` (`2006.01084` Thm 3.22, pure `ZF`): `j[θ_α]` is not definable in any `j`-fixed `V_η` from `j[V] ∪ V_α ∪ η` (representing `a ∈ V_α` as `j(f)(x)` with `x ∈ V_{ξ+1} ∈ V_α` — via `f = id` at limit `α`, and `f_a(e) = {u ∈ V_{δ+1} : e^+(u) ∈ a}` at `α = δ + 2` — derives a well-founded `U` on `V_{ξ+1} × γ` with `j_U[θ_α] ∈ M_U` and `j_U(θ_α) = θ_α`, whereupon `FixedPointUndefinabilityThm` runs full Łoś on the `ZFC` ultraproducts `∏ HOD_{\{S,T,u\}}/U` + Bukovský + Woodin's Solovay splitting to force `θ_α ≤^* V_{ξ+1}`, contradiction). *(Direct 4-line check at `α = λ`: if `j ↾ V_λ ∈ HOD_{\{p\}}` with `p ∈ V_{κ_n}`, then `k = j_n` fixes `T = trcl(\{p\}) ∈ V_{κ_n}`, lifts via `Col(ω, T) ∈ V_{κ_n}` in the forcing language of `HOD_T ⊨ SVC(T)` to `HOD_T[G] ⊨ ZFC` with `k[λ] ∈ HOD_T`, hitting Erdős–Hajnal `ω`-Jónsson Kunen.)* ∎

**Theorem 1.2 (Odd `α = ε + 1` — New Pure-`ZFR` Mutual-Internality Cutoff, zero `DC`).** *For EVERY `j`-fixed even ordinal `ε ≥ λ`, letting `α := ε + 1` (e.g., `λ + 2n + 1`, `λ + ω + 1`, `γ_0 + 1`) and `M := M_α`, **`j ↾ V_{α+1}^M ∉ M`** (and `j ↾ η_{α,ε+2} ∉ M`). Thus **`β(α) = α + 1 = ε + 2` EXACTLY**, sharpening `NotODThm`'s `β(α) ≤ ε + 3`.*

*Proof.* Suppose toward a contradiction that `k_0 := j_0 ↾ V_{ε+2}^M ∈ M`. Since `j_0(ε) = ε` and `j_0 : (V, ∈, j_0) ≺ (V, ∈, j_1)`, internal induction on `m < ω` (for `Σ_N`-elementarity, `N` exceeding the complexity of `M` and `F := F_{α,ε+3}`) shows for every `m < ω`: `j_m(ε) = ε`, `j_m(M) = M`, `j_m(F) = F`, `j_m(V_{ε+2}^M) = V_{ε+2}^M`, `k_m := j_0^m(k_0) = j_m ↾ V_{ε+2}^M ∈ M`, `s_m := {⌈x, j_m(x)⌉ : x ∈ V_ε} ∈ V_{ε+1}`, and `μ_m := {A ∈ V_{ε+2}^M : s_m ∈ k_m(A)} ∈ M` is a countably complete ultrafilter on `V_{ε+1}` in `M` with `j_0(μ_m) = μ_{m+1}`.

Since `k_0 ∈ V_{ε+3}^M = ran(F)`, pick `ξ_0 < η_{α,ε+3}` and `a_0 ∈ V_{ε+1}` with `F(ξ_0, a_0) = k_0`. In pure `ZFR`, `S := {ξ ∈ Ord : ∀m < ω (j_m(ξ) > ξ)}` is empty (using `j_0`-fixed `γ > ξ` to compute `j_m ↾ γ = j_0^m(j_0 ↾ γ)` via `j_0`-Replacement; if `S ≠ ∅`, `j_0(min S)` is least with `∀m (j_{m+1}(ζ) > ζ)`, forcing `j_0(min S) ≤ min S`, contradiction). Let `m < ω` be least with `j_m(ξ_0) = ξ_0`. For `u ∈ {a_0, s_0} ⊆ V_{ε+1}`, define `f_u ∈ M` on `V_{ε+1}` by `f_u(e) := {x ∈ V_ε : ∃y ∈ u (⌈x, y⌉ ∈ e)}`; then `j_m(f_u)(s_m) = {x ∈ V_ε : j_m(x) ∈ j_m(u)} = u`. Set `G_m(e) := {A ∈ V_{ε+2}^M : f_{s_0}(e) ∈ F(ξ_0, f_{a_0}(e))(A)}` (`∈ M`). Since `j_m(F) = F` and `j_m(ξ_0) = ξ_0`, we get **`j_m(G_m)(s_m) = μ_0`**. Define `Z_e := {X ∈ V_{ε+2}^M : (e^+)^{-1}[X] ∈ G_m(e)}` (on `D_m := {e : G_m(e)` c.c.u. & `e^+` total`} ∈ μ_m`, else principal). Then for every `R ∈ V_{ε+2}^M` (`R ⊆ V_{ε+1}^2`),
`{e ∈ D_m : R^e ∈ Z_e} ∈ μ_m ⇔ (s_m^+)^{-1}[j_m(R)^{s_m}] ∈ j_m(G_m)(s_m) = μ_0 ⇔ {y : s_m ∈ j_m(R_y)} ∈ μ_0 ⇔ {y : R_y ∈ μ_m} ∈ μ_0,`
so `Z ∈ M` witnesses **`μ_0 ⊏ μ_m` in `M`**.
- **Case `m = 0`:** `μ_0 ⊏ μ_0` in `M` directly contradicts `2006.01084` `InternalIrrefl` (Cor A.13, pure `ZF`).
- **Case `m ≥ 1`:** Since `j_0(μ_{m-1}) = μ_m`, defining `W_y := {X ∈ V_{ε+2}^M : (y^+)^{-1}[X] ∈ μ_{m-1}}` (for `y^+` total, else principal) gives `{y : R_y ∈ W_y} ∈ μ_0 ⇔ (s_0^+)^{-1}[j_0(R)_{s_0}] ∈ μ_m ⇔ {e : R^e ∈ μ_0} ∈ μ_m`, so `W ∈ M` witnesses **`μ_m ⊏ μ_0` in `M`**. Now exploit the **common discontinuity point `κ_m`** of `j_0` and `j_m` (in pure `ZFR`, every `κ_n` is regular). Define `f_m, f_0 : V_{ε+1} → κ_m` in `M` by `f_m(e) = crit(e)` (if `< κ_m`, else `0`) and `f_0(y) = sup y[κ_{m-1}]` (if `< κ_m`, else `0`). For every `β < κ_m`:
  - `j_m(β) = β < κ_m = crit(s_m) < κ_{m+1} = j_m(κ_m)` ⇒ `{e : f_m(e) > β} ∈ μ_m`;
  - `j_0(β) < j_0(β + 1) ≤ sup j_0[κ_m] = sup s_0[j_0(κ_{m-1})] < κ_{m+1} = j_0(κ_m)` (regularity of `κ_{m+1}`) ⇒ `{y : f_0(y) > β} ∈ μ_0`.
  By `2006.01084` Lem A.12 (`EasyInternal`), `Z : (μ_0, f_0) → (μ_m, f_m)` AND `W : (μ_m, f_m) → (μ_0, f_0)` are filter comparisons in `M`, yielding an explicit period-2 infinite descending chain `… →_W (μ_0, f_0) →_Z (μ_m, f_m) →_W (μ_0, f_0)` inside `M`, contradicting `2006.01084` `KetonenWellfounded` (Thm A.8, pure `ZF`, zero `DC`). ∎

| `j`-fixed `α ≥ λ` | `j ↾ V_α ∈ M_α`? | Max `γ` with `j ↾ V_γ^{M_α} ∈ M_α` | Exact `β(α)` | Calibration |
|---|---|---|---|---|
| Limit `α` (`λ`, `λ+ω`, `γ_0`, any `cf`) | **No** (Thm 1.1) | All `γ < α` | `α + 1` (fails at `α`) | `L(V_{λ+1})` at `α = λ`; `L(V_{λ+3})` |
| Even succ. `α = λ + 2n` (`n ≥ 1`) | **No** (Thm 1.1) | `α - 1 = λ + 2n - 1` | `α + 1` (fails at `α`) | `L(V_{λ+3})` at `α = λ + 2` |
| Odd `α = ε + 1` (`λ+2n+1`, `γ_0+1`) | **Yes** (`s_0^+`) | `α = ε + 1` (Thm 1.2) | **`α + 1 = ε + 2`** | `L(V_{λ+1})` at `λ+1`; `L(V_{λ+3})` at `λ+1, λ+3` |

*Calibration note:* Schlutzenberg's `M_0 = L(V_{λ+1})[j ↾ V_{λ+2}]` (`2006.01077`) contains `j ↾ V_{λ+2}^{M_0}` ONLY because `j_0(M_0) = Ult(M_0, μ_0) ⊊ M_0` (no global `j_0 : M_0 ≺ M_0`), whereas `L(V_{λ+1})` under `ZFC + I_0(λ)` and `L(V_{λ+3})` under `I_{0,λ+2}` satisfy Thms 1.1–1.2 verbatim with zero contradiction. Every missing `j ↾ V_{ε+2}^{M_{ε+1}}` simply enters at the next odd stage `M_{ε+3}`.

---

## 2. `SVC(V_α)` Collapse `M_α[G_α] ⊨ ZFC` vs. Measurable Successors & `U ∩ M_α`

Let `ℙ_α := Col(ω, V_α) ∈ M_α` (`|ℙ_α| = |V_α|` in `M_α`), so `Θ^{M_α}(ℙ_α) = θ_{α+1}^{M_α} := (ℵ^*(V_α))^{M_α}`.

**Theorem 2.1 (Sharp Pure-`ZF` `SVC`-Ceiling in `M_α`).** *In `M_α ⊨ ZF + SVC(V_α)`:*
1. *`θ_{α+1}^{M_α} = (ω_1)^{M_α[G_α]}` is **regular** in `M_α`, and `ℙ_α` preserves all cardinals and cofinalities `≥ θ_{α+1}^{M_α}`.*
2. *For EVERY cardinal `η ≥ θ_{α+1}^{M_α}` of `M_α`, letting `δ := (η^+)^{M_α}`, `M_α` contains a sequence `⟨h_γ : γ < δ⟩` of surjections `h_γ : η ↠ γ` and an injection `δ ↪ P(η)^{M_α}` (so `(ℵ(P(η)))^{M_α} > δ`). Hence **`M_α` has NO measurable successor cardinal `δ > θ_{α+1}^{M_α}`** (and `(S_ω^δ)^{M_α}` splits into `δ`-many disjoint stationary sets in `M_α`).*

*Proof.* (1) Every `γ < θ_{α+1}^{M_α}` becomes countable in `M_α[G_α] ⊨ ZFC`; conversely `p ⊩ ġ : ω̌ ↠ θ̌` yields a partial surjection `ω × ℙ_α ⇀ θ` in `M_α`, proving `θ_{α+1}^{M_α} = (ω_1)^{M_α[G_α]}` (hence regular in `M_α`). For `μ > θ_{α+1}^{M_α}`, `p ⊩ ḟ : γ̌ → μ̌` (`γ < μ`) is covered by `A_ξ = {β : ∃q ≤ p (q ⊩ ḟ(ξ̌) = β̌)}` of size `< θ_{α+1}^{M_α} < μ`, preserving all cardinals/cofinalities `≥ θ_{α+1}^{M_α}`. (2) Using `F := F_{α,δ+2} : ρ × V_α ↠ V_{δ+2}^{M_α} ∈ M_α`, for each `γ < δ` pick the least `ζ(γ) < ρ` with `U_γ := {u ∈ V_α : F(ζ(γ), u) : η ↠ γ} ≠ ∅`. For `ξ < η`, `B_{γ,ξ} := {F(ζ(γ), u)(ξ) : u ∈ U_γ} ≤^* V_α` has `otp(B_{γ,ξ}) < θ_{α+1}^{M_α} ≤ η`; canonical enumerations `e_{γ,ξ} : otp(B_{γ,ξ}) → B_{γ,ξ}` give `h_γ : η × η ↠ γ` and `γ ↦ {(ξ_1, ξ_2) : h_γ(ξ_1) < h_γ(ξ_2)} : δ ↪ P(η^2)^{M_α}`, refuting any `δ`-complete nonprincipal ultrafilter on `δ` (`BANNED-36` Thm 1.2(1)). ∎

**Theorem 2.2 (Universal Strong Inaccessibility of `V`-Measurable Successors in `M_α` — Pure `ZF`).** *Let `δ = (η^+)^V` be ANY measurable successor in `V` carrying `U ∈ meas_δ(δ)^V`:*
1. *If `rk(U) < α`: `U ∈ V_α ⊆ M_α`, and `δ = (η^+)^{M_α} < α < θ_{α+1}^{M_α}` IS a measurable successor in `M_α` (below the `SVC` ceiling).*
2. *If `δ > θ_{α+1}^{M_α}` (necessarily `rk(U) > α`): **WITHOUT EVEN ASSUMING `U ∩ M_α ∈ M_α`**, **`δ` MUST be strongly inaccessible in `M_α`** (`cf^{M_α}(δ) = δ`, `∀γ < δ ((ℵ^*(P(γ)))^{M_α} < δ)`), and **`(η^+)^{M_α} < (η^+)^V` strictly** (zero gap even at `η < θ_{α+1}^{M_α} ≤ δ`, where `(η^+)^{M_α} ≤ θ_{α+1}^{M_α} < δ` or `δ ≤ θ_{α+1}^{M_α}`).*

*Proof.* (1) Immediate. (2) By `BANNED-36` Thm 1.2(1), `δ`-completeness of `U` in `V` forces `(ℵ(P(γ)))^V ≤ δ` for EVERY `γ < δ`. Regularity of `δ` in `M_α` is downward-absolute. If `δ = (γ^+)^{M_α}` (`γ ≥ θ_{α+1}^{M_α}`), Thm 2.1(2) yields `δ ↪ P(γ)^{M_α} ⊆ P(γ)^V` in `V`, contradicting `(ℵ(P(γ)))^V ≤ δ`; hence `δ` is a regular limit cardinal in `M_α` (and `M_α[G_α]`), giving `(η^+)^{M_α} < δ`. For any `γ < δ`, if `1_{ℙ_α} ⊩^{M_α} "|(P(γ)^{M_α})ˇ| ≥ δ̌"`, let `ė ∈ M_α` be the canonical `ℙ_α`-name (from `SVC(V_α)`) for an injection `δ̌ ↪ (P(γ)^{M_α})ˇ`. Since `|Ġ| = ω < δ = cf^{M_α[G_α]}(δ)`, some `p^* ∈ ℙ_α` has `I^* := {β < δ : ∃A ∈ P(γ)^{M_α} (p^* ⊩ ė(β̌) = Ǎ)} ∈ M_α` of size `δ`, yielding an injection `I^* ↪ P(γ)^{M_α} ⊆ P(γ)^V` in `V`, again contradicting `(ℵ(P(γ)))^V ≤ δ`. Thus `κ_γ := |P(γ)^{M_α}|^{M_α[G_α]} < δ`, so `(ℵ^*(P(γ)))^{M_α} ≤ (κ_γ^+)^{M_α[G_α]} < δ` since `δ` is a limit cardinal in `M_α[G_α]`. ∎

**Proposition 2.3 (Exact Status of `U ∩ M_α ∈ M_α`).**
- `U ∩ HOD^V ∈ HOD^V` unconditionally for sufficiently large `δ` (`BANNED-36` §2.1, cited as black box).
- **`U ∩ M_α ∈ M_α`** holds unconditionally when: (i) `rk(U) < α`; (ii) `U ∈ OD_{V_α}^V` (e.g., an `OD` `Club(δ)`-atom); or (iii) `U` is **`V_{α+2}`-complete** (e.g., derived from `k : V ≺ V` with `crit(k) > α + 3` under `ZF_2 + SR`) and `δ > max(θ_{α+2}^V, (ℵ(P(λ)))^{V[G_α]})`. *Proof of (iii):* For `G_α` `ℙ_α`-generic over `V`, `W_0 := M_α[G_α] = HOD_{V_α, G_α}^{V[G_α]} ⊨ ZFC` (definability of `⊩`) and `W_1 := M_{α,U}[G_α] = W_0[G_U]` via Vopěnka forcing `𝔹^* ∈ W_0` on the `OD` `<_k`-fiber `A` (`|A|^V ≤ λ`, `|𝔹^*|^{W_0} < (ℵ(P(λ)))^{V[G_α]} < δ`). `V_{α+2}`-completeness fixes `P(ℙ_α)`-valued functions `U`-a.e., lifting `U` to a `δ`-complete `Ũ ∈ W_1`; `ZFC` Lévy–Solovay gives `Ũ ∩ W_0 ∈ W_0`, hence `U ∩ M_α ∈ M_α[G_α] ∩ P(M_α)^V = P(M_α)^{M_α}` (`Y ∈ X ⇔ M_α ⊨ (p ⊩ Y̌ ∈ Ẋ)`). ∎
- Without `V_{α+2}`-completeness or `OD_{V_α}`, `λ`-blurry-`OD` alone does NOT force `U ∩ M_α ∈ M_α` (non-WO `ℙ_α`-intersections can break `U`), yet Thm 2.2 already settles `(η^+)^V` without it.

**Why ALL Four Collision Engines in Part 2 Fail Cleanly:**
1. *Woodin WEM / `V_α`-covering & `CanonicalModel.pdf` `N` Calibration:* `M_α` is NOT a weak extender model (`BANNED-38` Thm 2(3)) and fails covering at every `δ = (η^+)^V > θ_{α+1}^{M_α}` (mirroring `BANNED-40` refutation of HOD Hyp). Crucially, Goldberg's **`CanonicalModel.pdf` `N`** (consistent rel. `ZFC` + proper class of extendibles, `BANNED-29/38`) satisfies `ZF + DC + AD_ℝ + ¬SVC` + proper class of extendibles and measurable successors `δ = (η^+)^N`, and its exact filtration `M_α^N := HOD_{V_α}^N ⊨ SVC(V_α)` realizes Thms 2.1–2.2 + Prop 2.3(iii) verbatim!
2. *`λ`-blurry-`OD`:* Only makes `δ` measurable strongly inaccessible in `M_α`, matching `HOD^{L(ℝ)}` and `M_α^N`.
3. *`j`-Replacement across `⟨M_α⟩`:* As soon as `α ≥ η + 2` captures `P(η)^V`, `θ_{α+1}^{M_α} ≥ (η^+)^V` automatically jumps past `δ`; at any limit `γ`, `⋃_{α<γ} M_α ⊊ M_γ` fails Replacement/PowerSet on `γ` (by Prop 0.1(3), `V_γ ⊈ M_α` for all `α < γ`).
4. *`M_α ⊨ rBC(λ)`:* Permanently blocked by Thms 1.1–1.2 (`β(α) = α + 1`).

---

## 3. Filtration Reflection & `ZF_2 + SR` Stress-Test

1. **Reflecting `rBC(λ)` / `V_ζ ≺ V_ζ` under `ZFR + ∃γ > λ (V_γ ⊨ ZF)` (`BANNED-48`):**
   - At `γ_0 = min{γ > λ : V_γ ⊨ ZF}` (`cf(γ_0) = ω`, `j(γ_0) = γ_0`, `V_{γ_0} ⊨ ZF + rBC(λ)`), `M_{γ_0} ⊨ SVC(V_{γ_0}) + (V_{γ_0} ⊨ ZF + rBC(λ))` and `M_{γ_0+1} ⊨ SVC(V_{γ_0+1}) + (V_{γ_0+1} ≺ V_{γ_0+1})`. Zero clash: `V_{γ_0}` is merely a **set** model inside `M_{γ_0+1}` (collapsing via `Col(ω, V_{γ_0+1})` to `ZFC` + a countable transitive model of `ZF + rBC(λ)`, or `ZFR` at `V_{γ_1}` under `SR`); any transitive `A ⊨ ZF + rBC(λ)` sits inside `L(A) ⊨ SVC(A)`.
   - Downward reflection fails because `M_α ⊀ V` (`M_α ⊨ SVC(V_α)` while `V ⊨ ¬SVC(V_α)`). Under `ZF_2 + SR`, every super Reinhardt `κ > α` satisfies `V_κ ≺ V`, which yields `V_κ^{M_α} = M_α^{V_κ} ≺ M_α^V` — reflecting `M_α ⊨ ¬rBC(λ)` down, never `V ⊨ rBC(λ)` into `M_α`.
2. **`ZF_2 + SR` Embedding `k : V ≺ V` with `crit(k) = κ > α + 5` Lifting to `M_α[G_α] ⊨ ZFC`:**
   - Every super Reinhardt `κ > α + 5` is wLS (`BANNED-48` Thm 1B), so `κ > (ℵ^*(V_α))^V ≥ θ_{α+1}^{M_α}` automatically (`BANNED-48` Thm 1A(i)) and `k ↾ V_{α+5} = id` fixes `ℙ_α = Col(ω, V_α) ∈ V_κ` pointwise.
   - Hence `k` lifts BOTH to **`k^+ : V[G_α] ≺ V[G_α]`** (`V[G_α] ⊨ ZF_2 + SR`) AND to **`k^+ : M_α[G_α] ≺ M_α[G_α]`** (`M_α[G_α] ⊨ ZFC`, `crit(k^+) = κ`).
   - **Exact Reduction to `BANNED-20` (Why Zero Clash Occurs):**
     1. In `V[G_α] ⊨ ZF_2 + SR`, `V_α` is countable and `G_α ∈ V_κ^{V[G_α]}`, so **`M_α[G_α] = HOD_{\{G_α\}}^{V[G_α]}`** (by definability of `⊩`). Thus `(M_α[G_α], k^+)` reduces **1-to-1** to `(HOD_{\{p\}}^{V'}, k^+)` inside a small-forcing `SR` extension (`BANNED-20` & `BANNED-38` Regime 2).
     2. Kunen in `M_α[G_α] ⊨ ZFC` simply enforces `k[κ_ω(k)] ∉ M_α[G_α]` — already guaranteed by Thm 1.1 (since `M_α ⊆ M_{κ_ω(k)}`), because `M_α` fails `k`-Separation! External global `W ≺ W` on `ZFC` models with arbitrarily large `crit` already occurs in `ZFC + 0^#` (`L`).
     3. Adjoining `k` to define `M_α^k := HOD_{V_α}^k` triggers the predicate shift `k(M_α^k) = M_α^{k_1} ⊊ M_α^k` (`BANNED-20/24`), lifting `k` only into a proper inner model `M_α^{k_1}[G_α] ⊊ M_α^k[G_α]`. At `α = κ`, `k ↾ M_κ : M_κ ≺ M_{k(κ)}` lifts only into an outer model `M_{k(κ)}[H] ⊃neq M_κ[G]`.
     4. Combining `j` (`crit(j) < λ < α`) and `k` (`crit(k) > α + 5`) inside `M_α` gives `k(j ↾ V_α) = j ↾ V_α` (a countable-domain elementary embedding in `M_α[G_α]`), with zero cross-embedding clash. **Verdict: `CLEANLY DEAD`.**
