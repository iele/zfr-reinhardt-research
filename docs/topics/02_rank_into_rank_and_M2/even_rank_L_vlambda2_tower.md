- Blacklist Checked: BANNED-01..75 (0 violations)
- Exact Novel Object: Even-rank constructible inner model `ℒ_2 = L(V_{λ+2})`, its adjunctions `ℒ_2[j ↾ V_{λ+2}]` vs. `ℒ_2[j ↾ V_{λ+3}]`, internal ultrapowers `Ult_0(ℒ_2, μ_j^{(λ)} / U_{j[V_{λ+1}]} / μ_j^{(λ+2)})`, Woodin's `I_0` structure theory & `HOD^{ℒ_2}` cardinal spectrum vs. `HOD^{ℒ_1}, HOD^{ℒ_3}`, and the period-2 ladder `ℒ_1 ⊊ ℒ_2 ⊊ ℒ_3 ⊊ … ⊊ ℒ_ω` under `ZFR + λ-DC` and `V_{λ+4} ≺ V_{λ+4} + λ-DC`.
- Escapes ZFC + I_0(λ) & V_{κ_0} Forcing: Yes for `ℒ_1 ⊊ ℒ_2` (`V_{λ+1}^# ∈ V_{λ+2}` and `V_{λ+2} ⊋ V_{λ+2}^{ℒ_1}` strictly exceed `M_0`; invariant under `ℙ ∈ V_{κ_0}` preserving `λ-DC`), YET every even-rank phenomenon mirrors `L(V_λ) ⊊ L(V_λ)[j ↾ V_λ] ⊊ L(V_{λ+1})` 2 ranks lower in `ZFC + I_0(λ)` and calibrates verbatim through rank `λ+4` in `M_2 = L(V_{λ+3})[i ↾ V_{λ+4}]` (`I_{0, λ+2}`, `BANNED-41`).
- Binary Verdict: CLEANLY DEAD
- One-Line Reason: `Ult_0(ℒ_2, μ_j^{(λ)}) = ℒ_2` satisfies full Łoś in pure `ZF` while `μ_j^{(λ+2)}` is empty on `ℒ_2`, `ℒ_2[j ↾ V_{λ+2}]` strictly fails `V_{λ+3} ≺ V_{λ+3}` in pure `ZF`, `HOD^{ℒ_2}` breaks odd-rank Coding/`Θ_2`-strong-limitness via zero-generator `Ult(Θ_2, E) = Θ_2` (`EvenSmallThm`), and the entire period-2 tower `ℒ_1 ⊊ ℒ_2 ⊊ ℒ_3 ⊊ … ⊊ ℒ_ω` calibrates cleanly in `M_2` / `ZFC + I_0(λ)` with zero contradiction.

# Core Wave 33 Probe 1: Even-Rank `L(V_{λ+2})`, Woodin's `I_0` Machinery, `HOD^{L(V_{λ+2})}`, & the Period-2 Tower `L(V_{λ+n})`

Notation: For limit `λ` and `1 ≤ n < ω`, set `ℒ_n := L(V_{λ+n})`, `ℒ_ω := L(V_{λ+ω})`, `Θ_n := Θ^{ℒ_n} = θ_{λ+n+1}^{ℒ_n} = ℵ^*(V_{λ+n})^{ℒ_n}`, and `H_n := HOD^{ℒ_n} ⊨ ZFC`. Under `ZFR + λ-DC` (or `V_{λ+4} ≺ V_{λ+4} + λ-DC`, lifting to `I_{0, λ+2}` on `ℒ_3` by `2006.01077` Thm 7.3), `j` has critical sequence `κ_0 < κ_1 < ⋯ ↑ λ`, `V_λ ⊨ ZFC`, `j(V_{λ+n}) = V_{λ+n}`, and `j ↾ ℒ_n : ℒ_n ≺ ℒ_n` is an external elementary embedding (while `j ↾ V_{λ+2} ∉ ℒ_2` by `BANNED-42` Thm A).

---

## 1. Exact Structure of Even-Rank `L(V_{λ+2})`: Sharp Questions 1 & 2

### 1.1 Pure-`ZF` Coding & `λ-DC` in `ℒ_n` (`1 ≤ n < ω`)
**Proposition 1.1 (Pure `ZF`).** *For every limit ordinal `λ` and every `1 ≤ n < ω`:*
1. *There is a parameter-free injection `c_n : V_λ × V_{λ+n} ↪ V_{λ+n}`, hence `(V_{λ+n})^{V_λ} ↪ V_{λ+n}` and `(V_{λ+n})^λ ↪ V_{λ+n}`.*
2. *Consequently, `ZF + DC_λ(V_{λ+n}) ⊢ ℒ_n ⊨ ZF + λ-DC + SVC(V_{λ+n})`.*

*Proof.* (1) Induct on `n`: for `n = 1`, `c_1(a, x) := {⟨0, a⟩} ∪ {⟨1, u⟩ : u ∈ x} ∈ P(V_λ) = V_{λ+1}` (standard Kuratowski pairs in `V_λ`); for `n + 1`, `c_{n+1}(a, X) := {c_n(0, a)} ∪ {c_n(1, x) : x ∈ X} ∈ V_{λ+n+1}`. By induction `ran(c_n(0, ·)) ∩ ran(c_n(1, ·)) = ∅`, so `a, X` decode uniquely. Mapping `f : V_λ → V_{λ+n} = P(V_{λ+n-1})` to `{c_{n-1}(a, x) : a ∈ V_λ, x ∈ f(a)} ∈ V_{λ+n}` (and `{⟨a, u⟩ : u ∈ f(a)}` for `n = 1`) injects `(V_{λ+n})^{V_λ} ↪ V_{λ+n}`.
(2) `ℒ_n ⊨ SVC(V_{λ+n})` via the canonical parameter-free surjection `F : Ord × V_{λ+n} ↠ ℒ_n` (`V_{λ+n}^{<ω} ↪ V_{λ+n}`). Given a total relation `R ∈ ℒ_n` on `A ∈ ℒ_n`, define a total relation `R^*` on `(V_{λ+n})^{<λ}` by reconstructing `⟨a_β : β < α⟩` recursively inside `ℒ_n` from `⟨x_β : β < α⟩` via `a_β := F(ξ(⟨a_γ : γ < β⟩), x_β)`, where `ξ(t)` is the **least ordinal `ξ`** such that `∃y ∈ V_{λ+n} R(t, F(ξ, y))`, and setting `R^*(⟨x_β : β < α⟩, x) ⇔ R(⟨a_β : β < α⟩, F(ξ(⟨a_β : β < α⟩), x))`. By `DC_λ(V_{λ+n})` in `V`, pick a `λ`-branch `x⃗ ∈ (V_{λ+n})^λ`. By (1), `x⃗` is coded into `V_{λ+n}^V ⊆ ℒ_n`, so `x⃗ ∈ ℒ_n` and the choice-free least-ordinal recursion produces `⟨a_α : α < λ⟩ ∈ ℒ_n`. `□`

### 1.2 Sharp Question 1: Can `L(V_{λ+2})` Contain ANY Nontrivial `k : V_{λ+2} ≺ V_{λ+2}`?
**Theorem 1.2 (Sharp Obstruction & Conditional Elimination for `ℰ^{nt}(V_{λ+2}) ∩ ℒ_2`).**
1. *(Pure `ZF`):* `ℰ^{nt}(V_{λ+2}) ∩ L_1(V_{λ+2}) = ∅` (`EvenUndefinable`, `2006.01103` Thm 3.10), and no `k ∈ ℰ^{nt}(V_{λ+2}) ∩ ℒ_2` extends to `V_{λ+3}^{ℒ_2} ≺ V_{λ+3}^{ℒ_2}` (extending `BANNED-42` Thm A from `j ↾ V_{λ+2}` to arbitrary `k` via Matthews Suzuki on `L_{Θ_2}(V_{λ+2}) ⊨ ZF^-`).
2. *(`ZF + DC_ω(V_{λ+2})`):* No `k ∈ ℰ_1^{nt}(V_{λ+2}) ∩ ℒ_2` extends even **`Σ_0`-elementarily** to `V_{λ+3}^{ℒ_2}` — equivalently (`2006.01103` Lem 4.7(2)), **`μ_k`-uniformization MUST FAIL in `ℒ_2`** for every hypothetical `k ∈ ℰ_1^{nt}(V_{λ+2}) ∩ ℒ_2`.
3. *(Downwards Absoluteness of `V_{λ+1}`-Collection & Conditional Kill):* `V_{λ+1}`-Collection (every total `R ⊆ V_{λ+1} × V_{λ+2}` has a total `S ⊆ R` with `ran(S) ≤^* V_{λ+1}`) is **downwards absolute from `V` to `ℒ_2` in pure `ZF`**. Consequently,
   $$\mathsf{ZF} + \mathrm{DC}_\omega(V_{\lambda+2}) + (V_{\lambda+1}\text{-Collection}) \vdash \mathscr{E}_1^{\mathrm{nt}}(V_{\lambda+2}) \cap L(V_{\lambda+2}) = \emptyset.$$

*Proof.* (2) Suppose `k ∈ ℰ_1^{nt}(V_{λ+2}) ∩ ℒ_2` has `μ_k`-uniformization in `ℒ_2` (`μ_k = {X ∈ V_{λ+2} : k ↾ V_λ ∈ k(X)} ∈ ℒ_2`). For any `f : ℰ(V_λ) → ℒ_2` in `ℒ_2` with `∀^*_{μ_k} e (ℒ_2 ⊨ ∃y φ(y, f(e)))`, let `α_e` be the least ordinal with `∃p ∈ V_{λ+2} (ℒ_2 ⊨ φ(F(α_e, p), f(e)))` and set `R := {(e, p) ∈ ℰ(V_λ) × V_{λ+2} : ℒ_2 ⊨ φ(F(α_e, p), f(e))} ∈ V_{λ+3}^{ℒ_2}`. Uniformizing `R` by `h ∈ ℒ_2` gives `g(e) = F(α_e, h(e)) ∈ ℒ_2`, proving **full Łoś** for `Ult_0(ℒ_2, μ_k)`. By `DC_ω` in `ℒ_2` (Prop 1.1) and `ω_1`-completeness of `μ_k`, `Ult_0(ℒ_2, μ_k)` is well-founded; since `Ult(V_{λ+2}, μ_k) = V_{λ+2}` (`2006.01103` Lem 4.5), it collapses to `ℒ_2`, giving a self-embedding of `ℒ_2` definable from `μ_k ∈ ℒ_2`, contradicting Suzuki.
(3) *Downwards absoluteness:* Given total `R ⊆ V_{λ+1} × V_{λ+2}` in `ℒ_2`, pick `S ⊆ R` and `p : V_{λ+1} ↠ ran(S)` in `V`. Coding `p` by `p̃ := {⌈x, y⌉ ∈ V_{λ+1} : y ∈ p(x)} ∈ V_{λ+2}^V ⊆ ℒ_2` puts `p, ran(p) ∈ ℒ_2`, so `S^* := R ∩ (V_{λ+1} × ran(p)) ∈ ℒ_2` witnesses `V_{λ+1}`-Collection in `ℒ_2`. *Elimination:* Given `R ⊆ ℰ(V_λ) × V_{λ+2}` in `ℒ_2` with `dom(R) ∈ μ_k`, `V_{λ+1}`-Collection in `ℒ_2` yields `S ⊆ R` and `p : V_{λ+1} ↠ ran(S)` in `ℒ_2`. Pulling back gives **`R' := {(e, x) ∈ ℰ(V_λ) × V_{λ+1} : (e, p(x)) ∈ S} ∈ V_{λ+2} = dom(k)`**, so Goldberg's `CollectionLos` (`2006.01084` Lem 6.4) applies `k` directly to `R'` to `μ_k`-uniformize `R'` (hence `R`) in `ℒ_2`, contradicting (2). `□`

*Exact Barrier in Bare `ZF + (V_{λ+3} ≺ V_{λ+3})` (No `V_{λ+1}`-Collection):* Two ranks lower at limit `L(V_λ)`, `V_{λ+1} ≺ V_{λ+1}` unconditionally forces `cf^{L(V_λ)}(λ) > ω` — hence **`ℰ^{nt}(V_λ) ∩ L(V_λ) = ∅`** — because any cofinal `c : ω → λ` in `L(V_λ)` has minimal defining parameter rank `δ < λ` fixed by `j` (so `δ < κ_0`, forcing `j(c) = c`, contradiction). At even successor `ℒ_2`, `⟨κ_n⟩ ∈ V_{λ+1} ⊆ ℒ_2` disables that limit-rank kill, while unlike odd `ℒ_1` (where `HOD_{V_{λ+1}}` builds in `V_{λ+1}`-Collection, yielding `2006.01077` Lem 4.1 unconditionally), `R ⊆ ℰ(V_λ) × V_{λ+2}` sits in `V_{λ+3}^{ℒ_2}` one rank above `dom(k) = V_{λ+2}`. (This exact rank-1 gap also flags a typo in `2006.01084` Thm 6.8 `Equicon`, where `L(V_{λ+2})[𝒰]` must read `L(V_{λ+1})[𝒰]` for `InnerUltraLemma`.) Whether a non-`Σ_0`-extendible `k ∈ ℰ^{nt}(V_{λ+2}) ∩ ℒ_2` can exist when `V_{λ+1}`-Collection fails (e.g. `cf(θ_{λ+2}) = λ^+`, matching `AD_ℝ + DC + cf(Θ) = ω_1`) remains the exact sharp boundary — with zero contradiction.

### 1.3 Sharp Question 2: `L(V_{λ+2})[j ↾ V_{λ+2}]` vs. `L(V_{λ+2})[j ↾ V_{λ+3}]`
Let `k_2 := j ↾ V_{λ+2} ∈ V_{λ+3}^V`, `N := ℒ_2[k_2]`, `j_1 := j(j)`, and `N_1 := ℒ_2[j_1 ↾ V_{λ+2}]` (under `ZFR` or `I_{0, λ+2}`).

**Theorem 1.3 (Exact Adjunction Profile & Universal `V_{λ+3}`-Kill).**
1. *(Rank Agreement vs. Jump):* `V_{λ+2}^N = V_{λ+2}^V` trivially (`V_{λ+2}^V ⊆ ℒ_2 ⊆ N ⊆ V`), whereas **`V_{λ+3}^{ℒ_2} ⊊ V_{λ+3}^N`** (`k_2, μ_j^{(λ)} ∈ V_{λ+3}^N \setminus ℒ_2`, reversing Schlutzenberg `2006.01077` Thm 3.1!). Moreover **`ℒ_2[j ↾ V_{λ+3}^{ℒ_2}] = N`**, whereas **`ℒ_2[j ↾ V_{λ+3}^V] = ℒ_3`** (since `V_{λ+3}^V = dom(j ↾ V_{λ+3}^V)` and `j ↾ V_{λ+3}^V = (k_2)^+ ∈ L_1(V_{λ+3}^V) ⊆ ℒ_3`!).
2. *(Strict Shift Descent):* `j` restricts to an elementary embedding **`j ↾ N : N ≺ N_1`**, with **`N_1 ⊊ N`** strictly (`j_1 ↾ V_{λ+2} = (k_2)^+(k_2) ∈ N`, while `k_2 ∉ N_1`), yielding `Ult_0(N, μ_j^{(λ)}) = N_1` with full Łoś in pure `ZF` and a strictly descending chain `N = N_0 ⊋ N_1 ⊋ N_2 ⊋ … ⊋ ℒ_2`.
3. *(Universal Kill of `V_{λ+3} ≺ V_{λ+3}` in `ℒ_2[A]`):* For **every** `A ∈ V_{λ+3}` (in particular `A = k_2` or `A = ∅`):
   - **Pure `ZF`:** `ℒ_2[A] ⊨ ℰ^{nt}(V_{λ+3}) = ∅` (so **`N ⊭ (V_{λ+3} ≺ V_{λ+3})`**!).
   - **`ZF + DC_ω(V_{λ+2})`:** **`ℒ_2[A] ⊨ ℰ_2^{nt}(V_{λ+3}) = ∅`** (so `j ↾ V_{λ+3}^N : V_{λ+3}^N → V_{λ+3}^N` is only `Σ_0`-elementary into `V_{λ+3}^N` and fully elementary into `V_{λ+3}^{N_1} ⊊ V_{λ+3}^N`).

*Proof.* (2) By the proof of Thm 2.1(1) below applied to `j ↾ N : N ≺ N_1`, `H_1 := Hull^{N_1}(ran(j ↾ N) ∪ {j ↾ V_λ}) ≺ N_1` contains `V_{λ+2}` and `j(k_2)`, so `Ult_0(N, μ_j^{(λ)}) ≅ H_1 ≺ N_1` collapses to `N_1`. If `k_2 ∈ N_1`, then `N_1 = N` and `i_{μ_j^{(λ)}}^N : N ≺ N` is definable over `N` from `μ_j^{(λ)} ∈ N`, contradicting Suzuki.
(3) Suppose `ℓ ∈ ℒ_2[A]` is nontrivial in `ℰ(V_{λ+3}^{ℒ_2[A]})` (resp. `ℰ_2` under `DC_ω(V_{λ+2})`). Set `M_ℓ := ℒ_2[ℓ(A)] ⊆ ℒ_2[A]`.
- *Case 1 (`A ∈ M_ℓ`):* Then `M_ℓ = ℒ_2[A]`. Under `DC_ω(V_{λ+2})`, `μ_ℓ`-uniformization holds in `ℒ_2[A]` (`ℓ ∈ ℰ_0`), so `Ult_0(ℒ_2[A], μ_ℓ) = M_ℓ = ℒ_2[A]` gives a definable self-embedding of `ℒ_2[A]` from `μ_ℓ ∈ ℒ_2[A]`, contradicting Suzuki. In pure `ZF`, `ℓ` (`∈ ℰ`) lifts via tree-codes to a **cofinal** fully elementary `ℓ̃ : L_{Θ^{ℒ_2[A]}}(V_{λ+2}, A) ≺ L_{Θ^{ℒ_2[A]}}(V_{λ+2}, A)` (`L_α(V_{λ+2}, A) ⊆ L_{β_0+α}(V_{λ+2}, ℓ(A)) ⊆ ℓ̃(L_{β_0+α}(V_{λ+2}, A))` once `A ∈ L_{β_0}(V_{λ+2}, ℓ(A))`) definable from `ℓ ↾ V_{λ+2}`, contradicting Matthews Suzuki (`2009.01127` Thm 3.4).
- *Case 2 (`A ∉ M_ℓ`):* By Choice-Free Condensation, `X ∈ V_{λ+3}^{ℒ_2[p]} ⇔ ∃T ∈ V_{λ+3} (T` codes a well-founded `L_α(V_{λ+2}, p) ∋ X)`. Under `DC_ω(V_{λ+2})`, well-foundedness of `T` is `Δ_0(T, V_{λ+2}, ω)` via Prop 1.1 (`(V_{λ+2})^ω ↪ V_{λ+2}`), making `∃X (X ∉ L(V_{λ+2}, p))` a **`Σ_2`** formula over `V_{λ+3}^{ℒ_2[A]}` (`Σ_3` in pure `ZF`). Witnessed by `X = A` at `p = ℓ(A)`, pullback via `ℓ` yields `V_{λ+3}^{ℒ_2[A]} ⊨ ∃X (X ∉ L(V_{λ+2}, A))`, contradiction! `□`

---

## 2. Woodin's `I_0` Structure Theory Pushed to Even `L(V_{λ+2})` & `HOD^{L(V_{λ+2})}` Spectrum

### 2.1 Ultrapower Recovery, Exact 4-Point Even-Rank Breakdown, & Generic Absoluteness
**Theorem 2.1 (Pure `ZF`, zero `WO(V_{λ+2})`/`DC`, assuming `j : ℒ_2 ≺ ℒ_2` with `crit(j) = κ_0 < λ`).**
1. *(Surprise Pure-`ZF` Full-Łoś Recovery via `μ_j^{(λ)}` / `U_{j[V_{λ+1}]}`):* Define the three `ℒ_2`-ultrafilters:
   - `μ_j^{(λ)} := {X ∈ V_{λ+2} : j ↾ V_λ ∈ j(X)}` (on `V_{λ+1}`),
   - `U_{j ↾ V_{λ+1}} := {X ∈ V_{λ+3}^{ℒ_2} : j ↾ V_{λ+1} ∈ j(X)}` and `U_{j[V_{λ+1}]} := {X ∈ V_{λ+3}^{ℒ_2} : j[V_{λ+1}] ∈ j(X)}` (both on `V_{λ+2}`).
   All three are **RK-isomorphic** over `ℒ_2` (via `e ↦ e^+ ↦ ran(e^+)` with inverse Mostowski collapse of `ran(e^+) ∩ V_λ` recovering `e`). Moreover, **`Ult_0(ℒ_2, μ_j^{(λ)})` is extensional, well-founded, satisfies FULL Łoś, and collapses to `ℒ_2`**, factoring `j ↾ ℒ_2 = k_1 ∘ j_0` where `j_0 = i_{μ_j^{(λ)}}` and `crit(k_1) ≥ Θ_2`, so **`j_0 ↾ L_{Θ_2}(V_{λ+2}) = j ↾ L_{Θ_2}(V_{λ+2})`**!
2. *(Exact 4-Point Failure of Woodin's `I_0` Machinery at Even `ℒ_2`):*
   - **(a) Empty higher-seed measure:** `j ↾ V_{λ+2} ∉ ℒ_2` (`BANNED-42` Thm A) forces `j ↾ V_{λ+2} ∉ V_{λ+3}^{ℒ_2} = j(V_{λ+3}^{ℒ_2})`, so `{X ∈ V_{λ+4}^{ℒ_2} : j ↾ V_{λ+2} ∈ j(X)} = ∅` (`μ_j^{(λ+2)}` lives only on odd `ℒ_3`, never even `ℒ_2`).
   - **(b) Failure of `V_{λ+2}`-weak amenability:** `μ_j^{(λ)}` is `V_{λ+1}`-weakly amenable to `ℒ_2`, yet fails `V_{λ+2}`-weak amenability (`μ_j^{(λ)} ∉ ℒ_2`, else Suzuki on `Ult_0(ℒ_2, μ_j^{(λ)}) = ℒ_2`), blocking Schlutzenberg's `V_{λ+3}`-preservation (Thm 1.3(1)).
   - **(c) Zero generators above `θ_{λ+2}^V` & failure of Coding Lemma / weak inaccessibility at `Θ_2`:** For the length-`θ_{λ+2}^V` extender `E := ⟨E_a : a ∈ [θ_{λ+2}^V]^{<ω}⟩` of `j ↾ ℒ_2`, localized `NoGeneratorLma` (`2006.01084` Lem 4.6) gives **`Ult(Θ_2, E) = Θ_2`** (`∀ν < Θ_2 ∃α, β < θ_{λ+2}^V ∃g : α → Θ_2` in `ℒ_2` with `ν = j(g)(β)`). Hence `(θ_{λ+2}^V, Θ_2)` contains **`< κ_0` regular cardinals of `ℒ_2`** (localized `EvenSmallThm`), so `Θ_2` is **never weakly inaccessible** in `ℒ_2` (though regular by `2006.01077` Prop 2.1), and Coding fails at `V_{λ+2}` (`θ_{λ+3}^V ≤^* P(θ_{λ+2}^V)` under `ZFR`).
   - **(d) Collapse of Generic Absoluteness & `U(j)`-Representability:** Whereas odd `ℒ_1` is literally invariant under `Col(λ^+, V_{λ+1})`, even `ℒ_2` is shattered (`WO(V_{λ+1}) ∈ V[H]_{λ+2}` kills all `V_{λ+2}` embeddings by `BANNED-71` Thm 2.1). Under `Prikry(U_0) ∈ V_{κ_1}`, `j_1` lifts to `ℒ_2^{V[g]}`, yet `U(j)`-representability breaks on `¬WO(V_{λ+1})` + failure of Coding & `V_{λ+2}`-weak amenability.

*Proof of (1).* Let `H := Hull^{ℒ_2}(ran(j) ∪ {j ↾ V_λ})`. As in `2006.01077` Prop 2.4, `π([f]) := j(f)(j ↾ V_λ)` is an `∈`-isomorphism `Ult_0(ℒ_2, μ_j^{(λ)}) ≅ H`. Every `y ∈ V_{λ+2}` lies in `H` since `y = ((j ↾ V_λ)^+)^{-1}[j(y)]`, so **`V_{λ+2} ⊆ H`**. By Tarski–Vaught (`ℒ_2 ⊨ V = HOD_{V_{λ+2}}`): if `ℒ_2 ⊨ ∃z φ(z, b⃗)` (`b⃗ ∈ H`), the least `α` with `∃p ∈ V_{λ+2} φ(F(α, p), b⃗)` is in `H`, and any witness `p ∈ V_{λ+2} ⊆ H` puts `F(α, p) ∈ H`. Thus `H ≺ ℒ_2`, collapsing to `ℒ_2` via `k_1 : ℒ_2 ≅ H ≺ ℒ_2` with `k_1 ↾ V_{λ+2} = id`. If `κ := crit(k_1) < Θ_2`, any surjection `f : V_{λ+2} ↠ κ` in `ℒ_2` satisfies `ran(k_1(f)) = {k_1(f)(k_1(x)) : x ∈ V_{λ+2}} = {k_1(f(x)) : x ∈ V_{λ+2}} = κ < k_1(κ)`, contradiction. Hence `crit(k_1) ≥ Θ_2`, so `k_1 ↾ L_{Θ_2}(V_{λ+2}) = id`. `□`

### 2.2 Exact Large-Cardinal Spectrum of `H_2 = HOD^{L(V_{λ+2})}` vs. `H_1 = HOD^{L(V_{λ+1})}` & `H_3 = HOD^{L(V_{λ+3})}`
**Theorem 2.2 (`ZFR + λ-DC`, and through `n ≤ 3` under `V_{λ+4} ≺ V_{λ+4} + λ-DC`).**
1. *(Strict Real-Adding `HOD`-Tower):* Since `ℒ_n` is definable in `ℒ_{n+1}` from ordinal `λ`, **`H_1 ⊊ H_2 ⊊ H_3 ⊊ ⋯ ⊊ H_ω ⊆ HOD^V`**. For every `n < ω`, `(V_{λ+n})^# ∈ V_{λ+n+1} ⊆ ℒ_{n+1}` is definable in `ℒ_{n+1}` from `λ`, putting **`Th(ℒ_n) ∈ P(ω) ∩ (H_{n+1} \setminus H_n)`** (by Tarski's Theorem); hence **`P(ω) ⊈ H_n`** (and `V_λ ⊈ H_n`) for every `n < ω`, even though `V_λ` is identical across all `ℒ_n`!
2. *(Vopěnka Chain-Condition Split):* In pure `ZF`, `Vop_{V_{λ+n}} ∈ H_n` is `Θ_n`-cc of size `≤ Θ_n`, forcing **`(Θ_n^+)^{ℒ_n} = (Θ_n^+)^{H_n}`** for all `n`. At even `n = 2`, however, `⟨W_α : α < θ_{λ+2}^V⟩ ∈ H_2` (`W_α := {R ∈ V_{λ+2} : R` a PWO of `V_{λ+1}` of length `α}`) is a size-`θ_{λ+2}^V` antichain in `Vop_{V_{λ+2}}`, allowing `H_2` to place cardinals in `(θ_{λ+2}^V, Θ_2)` while `2^{θ_{λ+2}^V} ≤ Θ_2` in `H_2` (and collapsing to `Θ_2 = (θ_{λ+2}^+)^{H_2} = (2^{θ_{λ+2}})^{H_2}` in `M_0`, where `ℒ_2 = ℒ_1`).
3. *(Exact Comparative Spectrum — Even/Odd Parity Signature):*

| Cardinal | `H_1 = HOD^{L(V_{λ+1})}` (odd) | `H_2 = HOD^{L(V_{λ+2})}` (even) | `H_3 = HOD^{L(V_{λ+3})}` (odd) |
| :--- | :--- | :--- | :--- |
| **`λ`** | Reg., strongly inacc., greatly Mahlo, stat. lim. of weakly compacts (`Woodin` in `HOD_{⊲}^{ℒ_1}` / under `HH^{V_λ}`; stat. lim. of measurables in `ZFC`, `2609.32338` Cor 6.3) | Identical to `H_1` (`H_2 ⊆ (ℒ_2)_ω[j_ω]`, `2006.01077` §6 + `2002.01215`; every `OD` club fixed by `j_m` for `m ≫ 0`) | Identical to `H_1` |
| **`λ^+`** | **Measurable** (`Club_ω(λ^+) ∩ H_1 ∈ H_1`, `2006.01084` §5; `ω`-strongly measurable) | **Measurable** (`P(λ^+)^V = P(λ^+)^{ℒ_2}`; `Club_ω(λ^+) ∩ H_2 ∈ H_2`) | **Measurable** (`P(λ^+)^V = P(λ^+)^{ℒ_3}`) |
| **`Θ_1 = θ_{λ+2}^{ℒ_1}`** | Reg., **strongly inacc.** (`InnerModelCodingThm`; Woodin under `I_0` HOD-analysis) | **Singular, `cf^{H_2}(Θ_1) = ω`** (via `OD^{ℒ_2}` `V_{λ+1}^#`-hull seq.) | **Singular, `cf^{H_3}(Θ_1) = ω`** |
| **`θ_0^{ℒ_2}` & `θ_{λ+2}^V`** | `> Θ_1` (not in `L_{Θ_1}`) | `θ_0^{ℒ_2}` **strongly inacc.**; `θ_{λ+2}^V` **strong limit** (`(2^η)^{H_2} < ℵ(V_{λ+2})^V = θ_{λ+2}^V`, `2201.11557` Thm 5.1), reg. under `V_{λ+1}`-Coll., lim. of `OD` inacc. `θ_α^{ℒ_2}` (`AD_ℝ` `Θ`-analog) | Same as `H_2` (`θ_{λ+2}^V` strong limit; `≤ θ_{λ+3}^V`) |
| **`Θ_2 = θ_{λ+3}^{ℒ_2}`** | `= (Θ_1^+)^{H_1} = (2^{Θ_1})^{H_1}` in `M_0` (**successor**, non-inacc., non-Woodin) | Reg., `(2^{θ_{λ+2}^V})^{H_2} ≤ |Vop_{V_{λ+2}}|^{H_2} ≤ Θ_2`, **zero `j`-generators** in `(θ_{λ+2}^V, Θ_2)` (`Ult(Θ_2, E) = Θ_2`), `< κ_0` `ℒ_2`-regulars above `θ_{λ+2}^V`; breaks `I_0` Coding/`Θ`-Woodin machinery | **Singular, `cf^{H_3}(Θ_2) = ω`** (via `OD^{ℒ_3}` `(V_{λ+2})^#`-hull seq.) |
| **`Θ_3 = θ_{λ+4}^{ℒ_3}`** | `> Θ_1` | `> Θ_2` | **Odd-rank restored:** reg. & strong limit in `ℒ_3` (`InnerModelCodingThm` at `ε = λ+2`), **strongly inacc.** in `H_3` |

*(Proof notes: `(2^η)^{H_2} < θ_{λ+2}^V` for `η < θ_{λ+2}^V` follows from `p : V_{λ+1} ↠ η` (`p ∈ V_{λ+2}`) injecting `P(η) ∩ H_2 ↪ V_{λ+2}^V` and `ℵ(V_{λ+2})^V = θ_{λ+2}^V`; `(2^{θ_{λ+2}^V})^{H_2} ≤ |Vop_{V_{λ+2}}|^{H_2} ≤ Θ_2` follows from `P(V_{λ+2})^{ℒ_2} ⊆ L_{Θ_2}(V_{λ+2})` giving `Θ_2 × V_{λ+2} ↠ Vop_{V_{λ+2}}`, hence `|Vop_{V_{λ+2}}|^{ℒ_2} ≤ Θ_2` via canonical ordinal ranking and `(Θ_2^+)^{H_2} = (Θ_2^+)^{ℒ_2}`; `θ_0^{ℒ_2} := Θ^{HOD_{V_{λ+1}}^{ℒ_2}}` is strongly inaccessible in `H_2` via `2201.11557` Thm 4.2; `cf^{H_{n+1}}(Θ_n) = ω` via `α_m := sup(Hull^{ℒ_n}(V_{λ+n} ∪ {ι_0, …, ι_{m-1}}) ∩ Θ_n) < Θ_n` from `(V_{λ+n})^# ∈ V_{λ+n+1}`.)*

---

## 3. The Period-2 Ladder `ℒ_1 ⊊ ℒ_2 ⊊ ℒ_3 ⊊ … ⊊ ℒ_ω` & Zero-Clash Calibration

**Theorem 3.1 (Strict Ladder, Finite `λ-DC` vs. Limit `¬DC_ω`, & Exact Calibration).** Under `ZFR + λ-DC`:
1. **`ℒ_1 ⊊ ℒ_2 ⊊ ℒ_3 ⊊ … ⊊ ⋃_{n<ω} ℒ_n ⊊ ℒ_ω ⊊ V`**, witnessed at odd→even by `(V_{λ+2k+1})^# ∈ V_{λ+2k+2} \setminus ℒ_{2k+1}` (and `M_{2k} = ℒ_{2k+1}[j ↾ V_{λ+2k+2}^{ℒ_{2k+1}}] ⊊ ℒ_{2k+2}`), at even→odd by `j ↾ V_{λ+2k}, (V_{λ+2k})^# ∈ V_{λ+2k+1} \setminus ℒ_{2k}`, at finite→`ω` by `⟨(V_{λ+n})^# : n < ω⟩ ∈ ℒ_ω`, and at `ω`→`V` by `j ↾ V_{λ+ω} ∉ ℒ_ω` (`BANNED-48`).
2. *(Sharp Choice Cliff at `ω`):* Every finite stage `ℒ_n` (`1 ≤ n < ω`) satisfies **`λ-DC + SVC(V_{λ+n})`** (Prop 1.1), whereas **`ℒ_ω ⊭ DC_ω`**! *(6-line proof: let `T_ω^* ∈ ℒ_ω` be the pruned height-`ω` tree of all `e ∈ ℰ^{nt}(V_{λ+n})` (`n < ω`) ordered by `⊆`. Since `j ↾ V_{λ+ω}` is a cofinal branch in `V`, `T_ω^*` is nonempty and leafless. If `ℒ_ω ⊨ DC_ω`, a branch `k = ⋃_n e_n : V_{λ+ω} ≺ V_{λ+ω}` belongs to `ℒ_ω`; then `Ult_0(ℒ_ω, E_k)` satisfies full Łoś (`V_{λ+ω}`-generated) and well-foundedness (`DC_ω` + `ω_1`-completeness), collapsing to `ℒ_ω` and contradicting Suzuki!)*
3. *(Zero Clash & Exact Calibration):* All four potential clash fronts miss cleanly:
   - **`SVC(V_{λ+2})` + external `j : ℒ_2 ≺ ℒ_2` vs. `¬rBC` (`BANNED-07`):** `ℒ_2 ⊨ ℰ^{nt}(V_{λ+3}) = ∅` (Thm 1.3(3)), and `j ↾ V_{λ+2}, μ_j^{(λ)} ∉ ℒ_2`.
   - **Exact `-2`-rank mirror in `ZFC + I_0(λ)`:** The entire even/odd sandwich `ℒ_2 ⊊ … ⊊ ℒ_2[j_1 ↾ V_{λ+2}] ⊊ ℒ_2[j ↾ V_{λ+2}] ⊊ ℒ_3 = ℒ_2[j ↾ V_{λ+3}^V]` (with `ℒ_2[j ↾ V_{λ+2}] ⊨ ℰ^{nt}(V_{λ+3}) = ∅`, `H_1 ⊊ H_2` gaining `Th(ℒ_1) ∈ P(ω)`, and `cf^{H_2}(Θ_1) = ω`) already occurs **verbatim 2 ranks lower** as `L(V_λ) ⊊ … ⊊ L(V_λ)[j_1 ↾ V_λ] ⊊ L(V_λ)[j ↾ V_λ] ⊊ L(V_{λ+1}) = L(V_λ)[j ↾ V_{λ+1}^V]` in `ZFC + I_0(λ)`!
   - **Direct `I_{0, λ+2}` calibration:** `M_2 = L(V_{λ+3})[i ↾ V_{λ+4}] ⊨ ZF + λ-DC + (V_{λ+4} ≺ V_{λ+4})` (`BANNED-41`) simultaneously realizes `ℒ_1 ⊊ M_0 ⊊ ℒ_2 ⊊ ℒ_2[i ↾ V_{λ+2}] ⊊ ℒ_3 ⊊ M_2`, `H_1 ⊊ H_2 ⊊ H_3`, and all Thms 1.1–2.2 without contradiction.

**Verdict: `CLEANLY DEAD`.**
