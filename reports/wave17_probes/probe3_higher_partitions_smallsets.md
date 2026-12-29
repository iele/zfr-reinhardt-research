- `Blacklist Checked: BANNED-01..27 (0 violations)`
- `Exact Novel Object: (1) Infinite-exponent, polarized, Jónsson/Rowbottom/Erdős, Kleinberg, and Chang partition relations strictly above λ (δ > θ_{λ+1}); (2) Pure-ZF constructions of Mohammd (2505.00637) (j, δ)-small sets X ⊆ E_δ (Thm 3.10) and eventually-dominating g ∈ ran(j) (Thm 2.2) at regular j-fixed δ > λ.`
- `Escapes ZFC + I_0(λ) & V_{κ_0} Forcing: Partial — Front 2 (E_δ for δ > θ_{λ+1}) escapes both L(V_{λ+1})[j ↾ V_{λ+2}] (where E_{λ+3} = ∅) and V_{κ_0}-forcing; Front 1 infinite-exponent arrows are killed by Col(ω, ρ) ∈ V_{κ_0} while all provable square-bracket/Chang relations hold verbatim in L(V_{λ+1}) under ZFC + I_0(λ).`
- `Binary Verdict: CLEANLY DEAD`
- `One-Line Reason: Col(ω, ρ) ∈ V_{κ_0} kills δ → (δ)^ω_2 / Kleinberg at all regular δ > λ while provable γ-Jónsson/Chang relations are ZFC + I_0(λ)-simulable, and every pure-ZF (j, δ)-small-set construction hits an exact one-powerset/one-rank wall (ℵ*(V_{η+1}) = θ_{η+2} ≫ η^+, j ↾ V_η ∉ L(V_η) ∪ HOD_{V_η}, and Mohammd Lem 5.1–5.2 fail outright without AC).`

---

# Wave 17 Probe 3: Higher Partitions & Pure-`ZF` `(j, δ)`-Small Sets Strictly Above `λ`

## 1. Front 1: Infinite-Exponent, Polarized, Kleinberg, & Chang Partitions Above `λ`

### 1.1 Exact Classification (Provable vs. Refutable vs. Unprovable in `ZFR + λ-DC` / `ZF + rBC(λ)`)

| Relation / Principle (strictly above `λ`) | Status | Exact Mechanism / Witness |
|---|---|---|
| `δ → (δ)^{<ω}_μ` (`μ < δ`), Rowbottom, `α`-Erdős (`α ≤ δ`), polarized `(δ, γ) → (δ, γ)_μ` (`γ < δ, μ < cf(γ)`) at measurable `δ > λ` (incl. `δ = η^+` for singular rank-reflecting `η > λ`) | **PROVABLE** in `ZF + rBC(λ)` | Goldberg `2106.05916` Thm 3.13 + `2505.00637` Thm 4.10 give `η^+`-complete ultrafilter `U` on `η^+`; its `<_U`-least unbounded projection `W = f_*(U)` is **normal** `η^+`-complete in pure `ZF` (zero AC). Canonical induction on `n < ω` (unique `W`-constant colors + `△` + `⋂_{n<ω}`) proves `δ → (δ)^{<ω}_μ` and `(δ, γ) → (δ, γ)_μ` choice-freely. |
| `δ → [δ]^γ_δ` (`γ`-Jónsson), `δ → [δ]^γ_α` (`α ∈ [λ, δ]`), `δ → [δ]^γ_{μ, <μ}` (`k(μ) > μ`), and Chang `(δ, μ^+) ↠ (δ, μ)` for all `δ ≥ λ`, `γ < λ` | **PROVABLE** in `ZF + rBC(λ)` | Apter–Sargsyan (2004) lifted via `2505.00637` Lem 4.7: pick `k : V_β ≺ V_β` fixing `δ` with `γ < crit(k) < λ`. Then `k[δ]` omits `crit(k)`, satisfies `k(F)"[k[δ]]^γ ⊆ k[μ]` (`|k[μ]| = μ < k(μ)`), and `k[δ] ≺ k(𝒜)` (ordinal domains have canonical `ZF` Skolem functions). **Already holds verbatim for all `δ ≥ λ` in `L(V_{λ+1})` under `ZFC + I_0(λ)`.** |
| Two-cardinal reflection `(η^+, η) ↠ (η̄^+, η̄)` (unboundedly many `η̄ < η`) and `(θ_{ε+1}, θ_ε) ↠ (θ_{ε̄+1}, θ_{ε̄})` (`k(ε) > ε`) | **PROVABLE** in `ZF + rBC(λ)` | Immediate from `π : V_{ν̄} ≺ V_ν` witnessing almost supercompactness of `η > λ` (taking `B = π[(η̄)^+]`) and `k[θ_{ε+1}] ≺ k(𝒜)`. Consistent with `ZFC + supercompact` / `I_0`. |
| `η ↛ (η)^2_2`, `(η^+, η) ↛ (η^+, η)_{cf(η)}` at singular `η > λ` (incl. every successor almost supercompact `η > λ` & singular limit `θ_α`); `α ↛ (ω)^ω_2` for `α ≤ λ` under `λ-DC` | **REFUTABLE** in `ZF` (+ `λ-DC` for `α ≤ λ`) | Block-coloring along cofinal `⟨η_i : i < cf(η)⟩` gives `η ↛ (η)^2_2`. Under `λ-DC`, `V_λ ⊨ ZFC`, so `WO(P(ω))` gives `E : [ω]^ω → 2` with no homogeneous `A ∈ [ω]^ω`, lifting via blocks `λ = sup κ_n` to `λ ↛ (ω)^ω_2`. |
| `δ → (δ)^ω_2`, `δ → (δ)^{ω+ω}_2` (Kleinberg), `δ → (δ)^{κ_0}_2`, strong/weak partition, `(δ^+, δ) → (δ^+, δ)^{1,ω}_2`, and `δ → [δ]^ω_ν` (`ν < κ_0`) at **every** regular `δ > λ` | **UNPROVABLE** in `ZFR + λ-DC` | **Killed simultaneously at ALL regular `δ > λ` by small well-orderable forcing `Col(ω, ρ) ∈ V_{κ_0}`** (Theorem 1.2 below). |

### 1.2 Simultaneous Small-Forcing Kill of Infinite-Exponent Arrows Above `λ`

**Lemma 1.1 (Pure `ZF`).** *For every regular uncountable cardinal `δ`, `δ → (δ)^ω_2` implies that `S_ω^δ` is an atom of `Club_δ` (cannot be split into two disjoint stationary subsets).*
*Proof.* Given `S ⊆ S_ω^δ`, color `a ∈ [δ]^ω` by `F_S(a) = 1` iff `sup(a) ∈ S`. Let `H ∈ [δ]^δ` be homogeneous of color `i`. Then `C = lim(H) ∩ δ` is club in `δ` (zero AC: iterate `ξ_{n+1} = min(H \ (ξ_n + 1))`). For any `α ∈ C ∩ S_ω^δ`, instantiate one strictly increasing cofinal `f : ω → α` and set `g(0) = min(H \ f(0))`, `g(n+1) = min(H \ max(f(n+1), g(n)+1))`. Then `ran(g) ∈ [H]^ω` has `sup(ran(g)) = α`, so `α ∈ S ⇔ i = 1`; thus `C ∩ S_ω^δ` lies wholly inside `S` or `S_ω^δ \ S`. □

**Theorem 1.2.** *If `ZFR + λ-DC` (resp. `ZFR`, `ZF + rBC(λ)`) is consistent, it is consistent with `∀δ > λ (δ \text{ regular} ⇒ δ ↛ (δ)^ω_2)` (and `δ ↛ [δ]^ω_ν` for any chosen `ν < κ_0`).*
*Proof.* In `ZFR`, `κ_0` is a limit of measurable (hence regular uncountable) cardinals; fix regular uncountable `ρ < κ_0` (in `rBC(λ)`, take `ρ = crit(k_0) < λ`). The poset `ℙ = Col(ω, ρ) ∈ V_{κ_0}` is well-orderable of size `ρ < κ_0`, so forcing with `G ⊆ ℙ` lifts `j` (preserving `ZFR` and `rBC(λ)`) and preserves `λ-DC` (maximal antichains of `ℙ` have size `≤ ρ < λ`, so `AC_ρ` from `λ-DC` mixes names at each step `< λ`). For every regular `δ > ρ`, `|ℙ| = ρ < δ` ensures choice-freely that every `V[G]`-club `Ċ ⊆ δ` contains the `V`-club of closure points of `α ↦ sup{β < δ : ∃p ∈ ℙ (p ⊩ β = min(Ċ \ (α+1)))}`, so `δ` stays regular and both `(S_ω^δ)^V` and `(S_ρ^δ)^V` stay stationary in `V[G]`. Since `cf^{V[G]}(ρ) = ω`, `(S_ω^δ)^{V[G]} ⊇ (S_ω^δ)^V ⊔ (S_ρ^δ)^V` splits into two stationary sets, refuting `δ → (δ)^ω_2` by Lemma 1.1. Taking `Col(ω, μ)` for `μ < κ_0` above `ν`-many regulars splits `S_ω^δ` into `ν` stationary sets and refutes `δ → [δ]^ω_ν`. □

### 1.3 Zero Collision With Periodicity, `2505.00637` Thm 4.10, or `T2`
1. **Kleinberg vs. Goldberg Cor 8.4 (`< κ_0` regulars in `(θ_ε, θ_{ε+1})`):** First, Kleinberg's hypothesis `δ → (δ)^{ω+ω}_2` is unprovable above `λ` (Thm 1.2). Second, even if `θ_ε` (`ε ≥ κ` even) were a strong partition cardinal, Kleinberg's normal-measure ultrapowers `j_{U_γ}(θ_ε)` satisfy `j_{U_γ}(θ_ε) ≥ θ_ε^+`, which lies *above* `(θ_ε, θ_{ε+1}) = ∅` whenever `θ_{ε+1} = θ_ε^+` (Goldberg Conj. 9.1), and `j_{U_ω}(θ_ε^+) = θ_ε^{++}` has cofinality `θ_ε^+ ≥ θ_ε` (consistent with Goldberg Cor 2.18 and `2505.00637` Thm 4.10).
2. **Chang / Polarized / Jónsson vs. `T2` (`BANNED-13`):** Downward two-cardinal substructures `B ≺ 𝒜` and homogeneous sets `H` produce *thinning* witnesses, never a well-orderable cofinal cover in `[ρ]^{<μ}` (`T2`). Every provable finite-exponent / polarized / Chang / `γ`-Jónsson property above `λ` harmonizes with `AD`, `L(V_{λ+1})`, and Goldberg's periodicity.

---

## 2. Front 2: Pure-`ZF` Attack on `2505.00637` Thm 3.10 `(j, δ)`-Small Sets & Thm 2.2

### 2.1 Non-Well-Orderable `(j, δ)`-Smallness & Cumulative Cover Criterion
In `2505.00637` (`ZFR`), for regular `δ > λ` with `j(δ) = δ`, `X ⊆ E_δ` is `(j, δ)`-small iff `j ↾ V_δ ∈ j(X)` and `∀ξ < δ, sup{k(ξ) : k ∈ X} < δ`. Theorem 3.10 proves no `(j, δ)`-small set exists via Theorem 2.2 (no `g ∈ ran(j)` has `j ↾ δ ≤^* g`).

**Proposition 2.1 (Pure `ZFR` Cover & Non-WO Surjection Criterion).** *Let `δ > λ` be regular with `j(δ) = δ`, let `Z ⊆ E_δ` satisfy `j ↾ V_δ ∈ j(Z)`, and let `Y` be **any** (possibly non-well-orderable) set with `ℵ^*(Y) ≤ δ`. Then:*
1. *`Z` cannot be covered as `Z = ⋃_{α < δ} X_α` with `∀α, ξ < δ (sup{k(ξ) : k ∈ X_α} < δ)`.*
2. *In particular, `{k ↾ δ : k ∈ Z} ≰^* δ × Y` (hence for `δ = η^+` with `η` singular rank-reflecting, `E_η ≰^* η^+ × V_η`, and `ℵ^*(R(j ↾ V_η)) > η^+`).*

*Proof.* (1) For `β < δ`, `Y_β := ⋃_{α < β} X_α` is pointwise bounded on `δ` by regularity of `δ` (zero AC). Since `j ↾ V_δ ∈ j(Z) = ⋃_{α < δ} j(X)_α`, pick `γ < δ` with `j ↾ V_δ ∈ j(X)_γ` and set `β = γ + 1 < δ`; then `j(β) ≥ β > γ` puts `j ↾ V_δ ∈ j(Y_β)`, making `Y_β` `(j, δ)`-small, contradicting Thm 3.10. (2) If `p : δ × Y → {k ↾ δ : k ∈ Z}` is a partial surjection, `X_α = {k ∈ Z : ∃y ∈ Y, p(α, y) = k ↾ δ}` gives `ot({k(ξ) : k ∈ X_α}) < ℵ^*(Y) ≤ δ`, so `sup{k(ξ) : k ∈ X_α} < δ` by regularity of `δ`, contradicting (1). □

### 2.2 Exhaustive Audit of All Pure-`ZF` Construction Routes & Exact Walls

1. **Direct Rank / Periodicity Stratification (`δ = η^+`, `δ = θ_{ε+2}`, `δ = θ_{ε+3}`): The Exact One-Rank Wall.**
   - **`δ = η^+ = θ_{η+1}` (`η > λ` singular rank-reflecting, `cf(η) = ω`, `j(η) = η`):** `k ↾ η^+` is determined by `k ↾ V_η ∈ E_η ⊆ V_{η+1} ≈ (V_η)^ω`, while `ℵ^*(V_η) = η^+` and `ℵ(V_{η+1}) = η^+` (`Goldberg_ChoicelessCardinalsContinuum` §7). Thus every *well-orderable* `W ⊆ E_η` has `|W| ≤ η < η^+` (automatically pointwise bounded, hence cannot have `j ↾ V_η ∈ j(W)`). Meanwhile `V_{η+1}` (and `(V_η)^ω`, via `A ↦ ⟨A ∩ V_{η_n}⟩`) has `ℵ^*(V_{η+1}) = θ_{η+2}`, a strong limit cardinal `≫ η^{++}` (Goldberg Thm 8.1), blocking `E_η ≤^* η^+ × V_η`. Note: the exact analogue for `E_λ^* = {k : V_λ ≺ V_λ | k^+ : V_{λ+1} ≺ V_{λ+1}}` at `δ = λ^+` **already has no `(j, λ^+)`-small set inside `L(V_{λ+1})` under `ZFC + I_0(λ)`** (since Thm 2.2 holds in `L(V_{λ+1})`).
   - **Even `δ = θ_{ε+2}` (if regular, `ε ≥ κ` even):** By odd-rank failure of canonical extension at `ε + 1`, `k ↾ θ_{ε+2}` is determined only by `k ↾ V_{ε+2} ∈ V_{ε+3}`, which has `ℵ^*(V_{ε+3}) = θ_{ε+4} > θ_{ε+2}`.
   - **Odd `δ = θ_{ε+3}` (or `δ = θ_{ε+2}^+`, `ε ≥ κ` even):** By Goldberg–Schlutzenberg Thm 3.2(2) and Goldberg Lem 8.2, `k ↾ θ_{ε+3}` *is* determined by `k ↾ V_{ε+2} ∈ V_{ε+3}` and by the derived extender `E(k)` of length `θ_{ε+2}`. Yet `ℵ^*(V_{ε+3}) = θ_{ε+4} > θ_{ε+3}`, and by Goldberg Thm 8.3 `θ_{ε+3} ≤^* P(θ_{ε+2})`, forcing `ℵ^*(P(θ_{ε+2})) ≥ θ_{ε+3}^+ > δ` — **again exactly one powerset/Lindenbaum step too large.**

2. **Inner-Model Truncations (`L(V_η)`, `HOD_{V_η}`, `HOD_a`): Choice-Free Condensation & Critical-Sequence Escape.**
   - **Choice-Free `L(V_η)` Condensation (Pure `ZF`):** For any infinite limit `η` and `A ∈ P(V_η) ∩ L_β(V_η)`, closing `H_0 = V_η ∪ {A}` under existential witnesses by picking the lexicographically least ordinal tuple `(ψ, ξ⃗) ∈ ω × β^{<ω}` and adding *all* `{def(ψ, b⃗, ξ⃗) : b⃗ ∈ V_η^{<ω}}` builds `H ≺ L_β(V_η)` with `H ≤^* V_η`; Mostowski collapse yields `A ∈ L_α(V_η)` for some `α < θ_{η+1}`. Thus `P(V_η) ∩ L(V_η) = ⋃_{α < η^+} (P(V_η) ∩ L_α(V_η))` with `L_α(V_η) ≤^* V_η`. By Prop 2.1, **`j ↾ V_η ∉ L(V_η)`** (zero contradiction; kills `X = E_{η^+} ∩ L(V_η)`).
   - **`HOD_{V_η}` & `ZFC` Inner Models:** If `j ↾ V_λ` were definable from `a_0 ∈ V_λ` and `ξ_0 ∈ Ord`, pick `m` with `a_0 ∈ V_{κ_m}` and apply `2505.00637` Lem 4.7 to `j_m` to get `r ≥ 1` with `j_{m+r}(ξ_0) = ξ_0` and `j_{m+r}(a_0) = a_0`. Then `j_{m+r}(j ↾ V_λ) = j ↾ V_λ`, contradicting `2505.00637` Lem 3.3 (its critical sequence omits `κ_{m+r}`). Thus **`j ↾ V_η ∉ HOD_{V_η}`** (and `j ↾ V_δ ∉ HOD_a` for `j(a) = a` by Kunen in `HOD_a ⊨ ZFC`).

3. **Why Mohammd's `AC` Route (`2505.00637` Lemmas 5.1–5.2) Collapses in Pure `ZF + rBC(λ)`.**
   - In Lemma 5.1, `AC` is used on line 361 to choose cofinal `A_α ⊆ α` (`|A_α| < η'`) for `α ∈ E = {α < η^+ : cf(α) < η'}`. In pure `ZF + rBC(λ)`, any normal `η^+`-complete ultrafilter `W = f_*(U)` on `η^+` concentrates on `S_{γ_0}^{η^+}` for a unique regular `γ_0 < η`; Fodor on `W` **outright refutes** any choice of cofinal `A_β ⊆ β` of size `< η` on `S_{γ_0}^{η^+}` (the `ξ`-th element of `A_β` would be regressive, hence constant `= δ_ξ` mod `W`, making `β = sup_{ξ<τ_0} δ_ξ` constant mod `W`). Goldberg's Wellordered Collection Lemma (`2106.05916` Cor 2.22) for length `η^+` only returns `τ` of `scott^*(τ) ≤ ρ` with `ρ > η^+`, useless for `< η'`-bounding.
   - Even if `[η^+]^ω = ⋃_{α < η^+} [M_α]^ω` (`|M_α| < η'`) held, canonical enumerations of `M_α` give `[η^+]^ω ≤^* η^+ × V_{η'+1}` and `ℵ^*([η^+]^ω) ≤ η^{++}`, while `V_{η+1}` does **not** inject into `[η^+]^ω` (non-WO `V_η`) and has `ℵ^*(V_{η+1}) = θ_{η+2} ≫ η^{++}`, killing Lemma 5.2 completely.

4. **Ultrafilter (`β_κ`), Partition-Homogeneous, & Canonical-Function Routes vs. Thm 2.2.**
   - **Extender / `β_κ` Coding:** Every `k ∈ E_{η^+}` fixing `η` is coded by `⟨U_α(k) : α < η⟩ ∈ B(η)^η`, which fails twice: `crit(j) = κ_0 < κ` puts `U_α(j) ∉ β_κ(η)`, and even over well-orderable `β_κ(η)`, `|β_κ(η)| < θ_{η+2}` can exceed `η^+` while `η`-sequences explode to `P(η)` (`BANNED-16`).
   - **Definable `f(ξ) = sup{Ult(ξ, U) : U ∈ B(ξ)}` vs. Thm 2.2:** For regular `j`-fixed `δ = θ_{ε+2}`, Goldberg Prop 7.7 + Cor 7.13 make `f : δ → δ` well-defined and in `ran(j)`, yet `f(η) ≤ θ_{η+2} < j(η)` at every `j`-moved rank-reflecting `η < δ`.
   - **Ultrafilters & Canonical Functions on `S_{κ_0}^δ`:** For `j`-fixed well-founded `U` on `δ`, Goldberg Lem 7.6 gives `Fix(j) ∩ δ ∈ U`, so `[j ↾ δ]_U = [id]_U` (trivial mod `U`, giving zero bound on `S_{κ_0}^δ`, where `Fix(j) ∩ S_{κ_0}^δ = ∅` since `cf(j(α)) = κ_1 > κ_0 = cf(α)`). Conversely, for any well-founded ultrafilter `W` extending `Club_δ ↾ S_{κ_0}^δ` (exists for sufficiently large regular `δ` by Goldberg `2106.05916` Thm 4.11; `j(W) ≠ W` concentrates on `S_{κ_1}^δ`), running Mohammd Thm 2.2 at every `α ∈ C ∩ S_{κ_0}^δ` (`C = cl(C_x ∩ C_y ∩ C_{j ↾ δ})`, and trivially if `f(β) ≤ β` eventually) proves in pure `ZFR`:
     $$\forall f : \delta \to \delta,\quad \{ \alpha < \delta : j(f)(\alpha) < j(\alpha) \} \in W,\quad \text{hence } \sup\{[j(f)]_W : f : \delta \to \delta\} \le [j \upharpoonright \delta]_W < \operatorname{Ult}(\delta, W).$$
     This exact inequality already holds at `δ = λ^+` in `L(V_{λ+1})` under `ZFC + I_0(λ)`.

## 3. Conclusion
Both fronts are **CLEANLY DEAD**. Strictly above `λ`, `Col(ω, ρ) ∈ V_{κ_0}` kills all infinite-exponent arrows (`δ → (δ)^ω_2`, Kleinberg) across every regular `δ > λ`, while all provable finite-exponent, polarized, `γ`-Jónsson, and Chang relations are compatible with Goldberg's periodicity and `L(V_{λ+1})`. On Front 2, Mohammd's Theorem 3.10 is sealed in pure `ZFR` / `ZFR + λ-DC` by an exact one-powerset/one-rank obstruction (`ℵ^*(V_{η+1}) = θ_{η+2} ≫ η^+`, `ℵ^*(P(θ_{ε+2})) > θ_{ε+3}`), Choice-free `L(V_η)` Condensation (`j ↾ V_η ∉ L(V_η) ∪ HOD_{V_η}`), and the outright failure of Mohammd Lemmas 5.1–5.2 without `AC`.
