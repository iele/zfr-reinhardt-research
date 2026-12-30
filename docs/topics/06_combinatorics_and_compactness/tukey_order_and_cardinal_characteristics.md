- `Blacklist Checked: BANNED-01..48 (0 violations)`
- `Exact Novel Object: Pure-ZF Tukey order (≤_T^Tuk vs ≤_T^conv) on normal ultrafilters, Reinhardt ultrafilters μ_j^(ε) (ε∈{λ,λ+2}), and [V_{λ+m}]^{<κ_0}, plus the 9 higher cardinal characteristics (p_δ,t_δ,b_δ,d_δ,s_δ,r_δ,a_δ,i_δ,u_δ) at measurable successors δ=η^+ and weakly Mahlo δ>λ.`
- `Escapes ZFC + I_0(λ), V_{κ_0} Forcing, & CanonicalModel N: No (every pure-ZF Tukey/cardinal-characteristic obstruction is realized verbatim in L(ℝ)⊨AD at ω_1,ω_2, L(V_{λ+1})[j↾V_{λ+2}] and its +2 shift M_2, V_{κ_0} symmetric forcing, and CanonicalModel N).`
- `Binary Verdict: CLEANLY DEAD`
- `One-Line Reason: Pure-ZF separates ≤_T^Tuk from ≤_T^conv, collapses all 9 WO cardinal characteristics to ∞_wo on Goldberg's club and kills ≤λ concentration of μ_j^(ε), but every phenomenon harmonizes cleanly with AD, I_0(λ), V_{κ_0} forcing, and N.`

# Wave 24 Probe 3: Pure-`ZF` Tukey Order & Higher Cardinal Characteristics Above `λ`

## 0. Setup & Black-Box Citations
Work in pure `ZF` (explicitly noting where `λ-DC` or `WO(V_λ)` enters). We cite as black boxes: `BANNED-13` (`T2`), `BANNED-16` (ordinal-product `pcf`), `BANNED-28` (Tree Prikry on `η^+`), `BANNED-41` (`+2` shift `M_2 = L(V_{λ+3})[i ↾ V_{λ+4}]`), `BANNED-44` (`¬AC_δ`, Thm D2), and `BANNED-47` (`Gal(ℱ, δ, ρ)` Thms 1A–1C).

**Lemma 0 (Measurable Hartogs Collapse, Pure `ZF`).** *If `δ` is measurable (carries a `δ`-complete nonprincipal ultrafilter `U`), then `∀γ < δ, ℵ(P(γ)) ≤ δ` (strictly `< δ` if `δ` is a limit of measurables, e.g. weakly Mahlo under `rBC(λ)`).*
*Proof.* Given `f : δ → P(γ)`, set `Y_ξ = {α < δ : ξ ∈ f(α)}` if in `U`, else its complement. By `δ`-completeness, `I = ⋂_{ξ<γ} Y_ξ ∈ U` has size `δ` and `f ↾ I` is constant, so `δ ⇺ P(γ)`. ∎

---

## 1. Pure-`ZF` Tukey Order `≤_T` on Ultrafilters & Non-WO Directed Posets

In pure `ZF`, the two classical Tukey definitions decouple for non-WO directed posets `(P, ≤_P), (Q, ≤_Q)`:
- **Tukey map (`P ≤_T^Tuk Q`):** `∃f : P → Q` such that `∀q ∈ Q`, `f^{-1}(↓_Q q)` is bounded in `P` (choice-free equiv.: images of unbounded sets are unbounded).
- **Convergent map (`P ≤_T^conv Q`):** `∃g : Q → P` such that `∀p ∈ P ∃q ∈ Q ∀q' ≥_Q q (g(q') ≥_P p)` (choice-free equiv.: images of cofinal sets are cofinal).

**Theorem 1.1 (Pure-`ZF` Bounded-Complete Monotonization, RK-to-Tukey, & Galvin Duality).**
1. Every filter `(F, ⊇)` and every downward-closed ideal `(ℐ, ⊆)` is a bounded-complete upper semilattice (canonical `sup = ⋂` resp. `⋃`) and admits canonical monotonization of convergent maps (`g̃(q) = ⋃_{q'≥q} g(q')` resp. `⋂_{q'≥q} g(q')`). Hence in pure `ZF`, for any filter/ideal `P` and directed `Q`: `P ≤_T^Tuk Q ⇒ P ≤_T^conv Q` (via `g(q) = sup_P f^{-1}(↓_Q q)`).
2. **RK ⇒ Tukey (Pure `ZF`):** If `W = π_*(U)` (`W ≤_RK U`), then `f(A) = π^{-1}(A)` is Tukey and `g(B) = π[B]` is monotone convergent, so `W ≤_T^Tuk U` and `W ≤_T^conv U`.
3. **Tukey–Galvin Duality (Pure `ZF`, arbitrary WO or non-WO `X`):** For any `μ`-complete filter `F` (`μ ≥ 2`),
   `([X]^{<μ}, ⊆) ≤_T^Tuk (F, ⊇)  ⟺  ¬Gal(F, μ, X).`
   *(⇒: `A_x = f({x})` witnesses `¬Gal`. ⇐: `f(a) = ⋂_{x∈a} A_x ∈ F` has `I_B = {x : A_x ⊇ B}` of size `< μ`, bounding `f^{-1}(↓ B)`.)*
   By `BANNED-47` Thm 1A + Lemma 0, for **every** regular measurable `δ` and normal `U` on `δ`, `∀ρ ≥ δ^+`, `([ρ]^{<δ}, ⊆) ≰_T^Tuk (U, ⊇)`.
4. **Sharp Pure-`ZF` Separation `≤_T^conv ⇏ ≤_T^Tuk`:** For any normal ultrafilter `U` on regular `δ > ω` with `θ_U := otp(Ult(δ, U))` (well-founded in pure `ZF` by `ω_1`-completeness), `A ↦ [n_A]_U` (`n_A(ξ) = min(A \ (ξ+1))`) is monotone cofinal `(U, ⊇) → (θ_U, <)` (for any `[h]_U < θ_U`, `C_h = {γ : h[γ] ⊆ γ} ∈ U` gives `[h]_U < [n_{C_h}]_U`). Hence `(cf(θ_U), <) ≤_T^conv (U, ⊇)`. Yet for **every** regular `ρ ≥ ℵ(P(δ))`, `(ρ, <) ≰_T^Tuk (U, ⊇)` (any `f : ρ → U` has `|ran(f)| < ℵ(P(δ)) ≤ ρ`, so some fiber is unbounded in `ρ`).
   *Calibration:* Realized verbatim in `L(ℝ) ⊨ AD` at `(δ = ω_1, U = Club(ω_1), cf(θ_U) = ω_2 = ℵ(P(ω_1)))` and `(δ = ω_2, U = U^2_{ω_1}, cf(θ_U) = δ^1_3 = ℵ_{ω+1} ≥ ℵ(P(ω_2)))`, blocking any pure-`ZF` derivation of `¬Gal` from `≤_T^conv` without `AC_ρ`.

**Theorem 1.2 (Well-Orderable Bases for Normal `U` on `δ > λ`).**
In pure `ZF`, if `U` is a `δ`-complete nonprincipal ultrafilter on regular `δ` with a well-orderable base `B = {b_α : α < ρ}`:
1. `ρ ≥ δ^+` (for `ρ < δ`, `⋂ B ∈ U` drops `min(⋂ B)`; for `ρ = δ`, transfinite recursion with `min` picks disjoint `X = {x_α}`, `Y = {y_α}` meeting every `A_α = ⋂_{β≤α} b_β`, contradicting ultrafilter+base).
2. If `U` is normal, `{n_{b_α} : α < ρ}` dominates `(δ^δ, <)` everywhere, so `α ↦ [n_{b_α}]_U` is cofinal in `θ_U`, giving `max(δ^+, cf(θ_U)) ≤ ρ < ℵ(P(δ))`.
3. Hence whenever `ℵ(P(δ)) = δ^+` (Goldberg's club, or `δ^+` measurable) or `cf(θ_U) ≥ ℵ(P(δ))` (`AD` at `ω_1, ω_2`), `(U, ⊇)` has **no** well-orderable cofinal subset (`u_δ^wo` does not exist).

**Theorem 1.3 (Reinhardt Ultrafilters `μ_j^(ε)` (`ε ∈ {λ, λ+2}`): Concentration, Bases, & Rigidity).**
1. **Pure-`ZF` No-Small-Concentration Theorem (ZERO Choice):** Assume `ZF + (V_{λ+2} ≺ V_{λ+2})`. For every `γ < λ`, `π : γ → ℰ_λ`, and `ξ < j(γ)`, we have `j ↾ V_λ ≠ j^+(π)(ξ)`. Consequently, **no** `A ∈ μ_j^(λ)` (nor `A ∈ μ_j^(λ+2)` via restriction) has well-ordered cardinality `≤ λ`; under `rBC(λ) + WO(V_λ)` (`ℵ(V_{λ+1}) = λ^+`), **no** `A ∈ μ_j^(λ)` is well-orderable at all.
   *Proof.* Suppose `j ↾ V_λ = j^+(π)(ξ)` (`γ < λ, ξ < j(γ)`). Let `W = {X ⊆ γ : ξ ∈ j(X)}` (`κ_0`-complete). The ordinal ultrapower `M = Ult(λ, W) = ({}^γ λ)/W` is well-founded (choice-free via `κ_0 > ω`) with transitive collapse `λ̄ ≤ λ` and strictly increasing `k_W : λ̄ → λ`, `k_W([f]_W) = j(f)(ξ)`. Pick `m < ω` with `γ < κ_m` and set `τ = [c_{κ_m}]_W < λ̄`. For every `S ∈ V_{κ_0}`, `ℵ^*(S) < κ_0` (a prewellordering `≺ ∈ V_{κ_0}` of type `κ_0` would satisfy `j(≺) = ≺ ⇒ j(κ_0) = κ_0`), so by `j^m`-elementarity `τ < ℵ^*({}^γ κ_m) < κ_{m+1} = k_W(τ)`. Thus `μ := min{α < λ̄ : k_W(α) > α} < λ` exists. Now `X := {α < γ : ∃β < λ (π(α)(β) = μ)} ∈ W` because `j(μ) = j(μ)` witnesses `ξ ∈ j(X)`. For `α ∈ X`, let `g(α)` be the unique `β < λ` with `π(α)(β) = μ` (zero Choice). Then `ν := [g]_W < λ̄` satisfies `j(k_W(ν)) = (j^+(π)(ξ))(j(g)(ξ)) = j(μ)`, so `k_W(ν) = μ`, contradicting `μ = crit(k_W) ∉ ran(k_W)`. If `|A| = λ` (`A = ran(π)`), `ξ < j(λ) = λ` falls below some `κ_{n+1} = j(κ_n)`, reducing to `γ = κ_n < λ`. ∎
2. **Base Lower Bound:** Under `ZFR + λ-DC` (or `L(V_{λ+1})[j ↾ V_{λ+2}]`), any WO base `B = {b_α : α < ρ}` of `μ_j^(λ)` has `ρ ≥ λ^+`. *(Proof: For `ρ < λ`, canonical splitting on `Ψ(k) = {α < ρ : k ∈ b_α}` via `WO(V_λ)` forces `Ψ ↾ b_{α_0} : b_{α_0} ↪ P(ρ)` injective, giving `|b_{α_0}| ≤ 2^ρ < λ`, contradicting (1). For `ρ = λ`, write `B = ⋃_{n<ω} B_n` (`|B_n| = κ_n < λ`); by `AC_ω`, pick `A_n ∈ μ_j^(λ)` containing no `b ∈ B_n`; then `⋂_n A_n ∈ μ_j^(λ)` contains no `b ∈ B`.)*
3. **Tukey Order & Rigidity:** Restriction `π(k) = k ↾ V_λ` gives `π_*(μ_j^(λ+2)) = μ_j^(λ)`, hence `μ_j^(λ) ≤_RK μ_j^(λ+2)` and `μ_j^(λ) ≤_T^Tuk μ_j^(λ+2)` (pure `ZF`). Conversely, `j ↾ μ_j^(ε)` is **not** Tukey (for `B = {k : crit(k) > κ_0} ∈ j(μ_j^(ε))`, every `A_k = ℰ_ε \ {k}` with `crit(k) < κ_0` has `j(A_k) ⊇ B`, yet `⋂_k A_k = {k : crit(k) ≥ κ_0} ∉ μ_j^(ε)`). Worse, the Tukey invariant `add_wo(P) := min{|X| : X ⊆ P WO unbounded}` satisfies `add_wo(μ_j^(ε)) = κ_0 < κ_1 = add_wo(j(μ_j^(ε)))`, so `μ_j^(ε) ≰_T^Tuk j(μ_j^(ε))` in pure `ZF` (and `≰_T^conv` under `λ-DC`), refuting `μ_j^(ε) ≡_T j(μ_j^(ε))` with **zero** Dobrinen–Todorčević rigidity clash (already realized in `L(V_{λ+1})[j ↾ V_{λ+2}]` and `M_2`).

**Theorem 1.4 (Non-WO Directed Posets `([V_{λ+m}]^{<κ_0}, ⊆)` vs. `BANNED-13` `T2`).**
1. Under `ZFR + λ-DC`, for `m ∈ {1, 2}`, `([V_{λ+m}]^{<κ_0}, ⊆)` is **not** `≤_T^conv` any well-orderable poset `Q` (in particular has no WO cofinal subset): if `g : Q → [V_{λ+m}]^{<κ_0}` were convergent, `j(g)` yields a WO cofinal `B' ⊆ [V_{λ+m}]^{<κ_1}`, and pushing `B'` along any surjection `π : V_{λ+m} ↠ λ^+` gives a WO `κ_1`-directed cover of `λ^+` in `[λ^+]^{<κ_1}`, contradicting `BANNED-13` `T2`.
2. In pure `ZF + WO(V_λ)`, `([V_{λ+1}]^{<κ_0}, ⊆) <_T^conv ([V_{λ+2}]^{<κ_0}, ⊆)` strictly: if `g : [V_{λ+1}]^{<κ_0} → [V_{λ+2}]^{<κ_0}` were cofinal, composing with `π : V_{λ+2} ↠ θ_{λ+2} = Θ(V_{λ+1})` and canonical increasing enumerations of `π[g(a)]` gives a surjection `V_{λ+1} ↠ [V_{λ+1}]^{<κ_0} × κ_0 ↠ θ_{λ+2}`, contradiction (mirroring `([ℝ]^{<ω_1}, ⊆) <_T^conv ([P(ℝ)]^{<ω_1}, ⊆)` in `ZF + DC`).
3. For every `δ`-complete `U` on `δ > κ_0`, `add_wo([V_{λ+1}]^{<κ_0}) = κ_0 < δ = add_wo(U)` gives `([V_{λ+1}]^{<κ_0}, ⊆) ≰_T^Tuk (U, ⊇)` (and `≰_T^conv` under `λ-DC`).

---

## 2. Higher Cardinal Characteristics at Regular Measurables `δ > λ`

Let `δ > λ` be regular measurable with normal ultrafilter `U` (either a measurable successor `δ = η^+` where unconditionally `ℵ(P(η)) = δ`, or weakly Mahlo `δ` where `∀γ < δ, ℵ(P(γ)) < δ`). For each characteristic `𝔵_δ`, let `𝔵_δ^wo` denote the least ordinal size of a well-orderable witness (or `∞_wo` if none exists).

**Theorem 2.1 (Pure-`ZF` Lower Bounds & Surviving Cichoń/van Douwen Diagram at Regular Measurable `δ`).**
In pure `ZF` (ZERO Choice!), for every regular measurable `δ` carrying a normal ultrafilter `U`:
1. **Universal `≥ δ^+` Floor (for all 9 WO characteristics):**
   - `p_δ^wo, t_δ^wo ≥ δ^+`: any `≤δ`-sized `δ`-SFIP family `{A_α : α < δ}` has a canonical pseudo-intersection `P = {x_ξ}` via `x_ξ = min(⋂_{α≤ξ} A_α \ {x_η : η < ξ})`.
   - `b_δ^wo, d_δ^wo ≥ δ^+` (on `δ^δ / J_bd`): any `{f_α : α < δ}` is `<^*`-dominated by `g(ξ) = sup_{α<ξ}(f_α(ξ)+1)`.
   - `s_δ^wo ≥ δ^+`: given `{S_α : α < δ}`, set `Y_α = S_α` if `S_α ∈ U`, else `δ \ S_α`; by normality, `A = Δ_{α<δ} Y_α ∈ U` is unsplit by every `S_α`. *(The `ZFC` theorem `s_δ > δ ⇒ δ` inaccessible fails at measurable successors `δ = η^+` purely because `¬AC_{η^+}` kills Ulam matrices — identically to `ω_1` in `L(ℝ) ⊨ AD`!)*
   - `r_δ^wo, u_δ^wo ≥ δ^+`: given `{R_α : α < δ} ⊆ [δ]^δ`, transfinite recursion with `min` builds disjoint `X, Y` meeting each `R_α` `δ`-often, splitting every `R_α`.
   - `a_δ^wo ≥ δ^+` (non-trivial MAD, size `≥ δ`): given a.d. `{A_α : α < δ}`, `x_α = min(A_α \ (sup_{β<α} sup(A_α ∩ A_β) + sup_{β<α} x_β + 1))` produces `X = {x_α}` a.d. from all `A_α`.
   - `i_{δ,fin}^wo ≥ δ^+`: canonical well-ordering of finite disjoint pairs in `[δ]^{<ω}` lets `min`-recursion build `X` splitting every finite Boolean combination.
2. **Surviving Pure-`ZF` Inequalities (all proved canonically without AC):**
   `δ^+ ≤ p_δ^wo ≤ b_δ^wo ≤ min(d_δ^wo, r_δ^wo, a_δ^wo),   p_δ^wo ≤ t_δ^wo,   s_δ^wo ≤ d_δ^wo,   r_δ^wo ≤ u_δ^wo.`
   *(Proofs: `p_δ^wo ≤ b_δ^wo` via epigraphs `A_α = {(ξ,η) : η > f̃_α(ξ)}` and tails `C_{ξ_0}` on `δ×δ`; `b_δ^wo ≤ a_δ^wo` via Solomon's `f_α(ξ) = sup(A_α ∩ A'_ξ)` on disjointified `A'_ξ = A_ξ \ ⋃_{η<ξ} A_η`; `s_δ^wo ≤ d_δ^wo` & `b_δ^wo ≤ r_δ^wo` via even/odd intervals of the normal iterate `h_α` of `g_α` and `f_A(ξ) = min(A \ (ξ+1))`. By contrast, `t_δ^wo ≤ b_δ^wo` and `p_δ^wo = t_δ^wo` break on `¬DC_{δ^+}`.)*
3. **Total Collapse of `<δ`-Independent Families Above `λ`:** In pure `ZF + rBC(λ)` (in fact `ZF + ¬WO(P(λ))`), at **every** regular `δ > λ` (both `δ = η^+` and weakly Mahlo `δ`), **no** `<δ`-independent family `ℐ ⊆ P(δ)` has a well-orderable subset `{A_α : α < λ}` of size `λ`: otherwise `σ ∈ {}^λ 2 ↦ min(⋂_{σ(α)=1} A_α ∩ ⋂_{σ(α)=0} (δ \ A_α))` injects `P(λ) ↪ δ`, contradicting Kunen's `¬WO(P(λ))`. Under `λ-DC`, every `<λ`-sized `<δ`-independent family extends canonically by splitting its `≤ 2^γ < λ` atoms, so **no WO maximal `<δ`-independent family exists at all**. *(Calibrated by `<ω_1`-independent families on `ω_1` in `AD`.)*

**Theorem 2.2 (Hartogs-Ceiling Collapse & Absence of Any Collision).**
1. **Total WO Collapse on Goldberg's Club (`ℵ(P(δ)) = δ^+`):** Every WO witness `ℱ ⊆ P(δ)` for any of the 9 characteristics must satisfy `δ^+ ≤ |ℱ| < ℵ(P(δ)) = δ^+`. Thus **all 9** WO characteristics `(p_δ^wo, t_δ^wo, b_δ^wo, d_δ^wo, s_δ^wo, r_δ^wo, a_δ^wo, i_δ^wo, u_δ^wo)` equal `∞_wo` (undefined) simultaneously, and every surviving inequality in Thm 2.1(2) holds vacuously.
2. **Non-WO Witnesses:** `[δ]^δ` and `U` trivially witness non-WO splitting/reaping/ultrafilter bases; Fichtenholz–Kantorovich gives a non-WO finitely independent family of size `|P(δ)|`. Non-WO MAD families cannot be proved to exist without Zorn/`WO(P(δ))`: indeed in `L(ℝ) ⊨ AD`, Mycielski + Baire property on `β(x, y) = sup(A_x ∩ A_y) < ω_1` kills every injection `ℝ ↪` a.d. family on `ω_1`, eliminating even non-WO MAD families on `ω_1`.
3. **Zero Collision with `ℵ(P(δ))`, `¬AC_δ`, `BANNED-44` Thm D2, or `j(δ) = δ`:**
   - When `ℵ(P(δ)) > δ^+` (e.g. `δ = ω_2` in `AD` where `cf(ω_3) = ω_2`, or `δ = λ^+` after Tree Prikry `BANNED-28` on `λ^{++}`), `d_δ^wo = u_δ^wo = ∞_wo` still holds whenever `cf(θ_U) ≥ ℵ(P(δ))`, while `δ^+ ↪ P(δ)` forces none of the 9 witnesses to exist.
   - `j(δ) = δ` merely fixes `∞_wo` (or fixes any definable ordinal value `θ = 𝔵_δ^wo ∈ [δ^+, ℵ(P(δ)))` without fixing a witness `ℱ`); for `j(δ) > δ`, `j[𝒯]` having a pseudo-intersection in `j(δ)` already happens in `ZFC + measurable`.
   - `BANNED-44` Thm D2 only blocks lifting `j` to `V`-generics for `Add(δ, 1)^V`; inside `V`, canonical recursion over `HOD` builds `HOD`-generics for `Add(δ, 1)^HOD` whenever `(2^δ)^HOD ≤ δ` (already true in `AD` at `ω_1`, `L(V_{λ+1})` at `λ^+`, and `N`).

| Regime / Calibration Model | `≤_T^Tuk` vs `≤_T^conv` | `μ_j^(ε)` WO base / `≡_T j(μ_j)` | `9` WO Char. `𝔵_δ^wo` | `<δ`-Indep. Size `≥λ` |
|---|---|---|---|---|
| `L(ℝ) ⊨ AD` (`ω_1`, `ω_2`) | Separated at `ω_2`, `δ^1_3` | — (`μ_M`: no WO base) | All `∞_wo` at `ω_1`; `d,u=∞_wo` at `ω_2` | None (size `≥ω`) |
| `L(V_{λ+1})[j↾V_{λ+2}]` / `M_2` | Matches `λ^+` | No `≤λ` base; `≰_T j(μ_j)` via `add_wo` | Consistent (`≥λ^{++}` / `∞_wo`) | None (`¬WO(P(λ))`) |
| `CanonicalModel` `N` & `V_{κ_0}` forcing | Separated on Goldberg club | — (`V_{κ_0}` invariant) | All `∞_wo` on club (`ℵ(P(δ))=δ^+`) | None (`¬WO(P(λ))`) |
| `ZF+rBC(λ)` / `ZFR` / `ZFR+λ-DC` / `SR` | **Identical — 0 clash** | **Identical — 0 clash** | **Identical — 0 clash** | **Identical — 0 clash** |
