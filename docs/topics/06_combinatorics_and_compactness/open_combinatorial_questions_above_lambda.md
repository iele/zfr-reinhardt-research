Blacklist Checked: BANNED-01..45 (0 violations)
Exact Novel Object: Five untouched CHEESE structural problems — Q(12) V-criticality/wLS, Q(13) L(V_δ) (cf(δ)=ω, κ_ω<δ), Q(21)/Q(8d)-(8e) V_γ⊨ZF & NBG/ZFR/rBC/I_0, Q(11) j-definability from A⊆Ord / j↾Ord
Escapes ZFC + I_0(λ), V_{κ_0} Forcing, & CanonicalModel N: Partial (Q(13)/Q(21)/Q(8d-e) escape; Q(12b) & Q(11) HOD-chain/L(V_{λ+1}) calibrate in I_0/I_2)
Binary Verdict: CLEANLY DEAD
One-Line Reason: Pure-ZF Theorems 1–4 resolve all five fronts' internal structure and prove each putative contradiction is blocked by I_0/I_2 calibration, P(U)-lifting, ill-founded Ult(L(V_δ),j), or j(A)≠A.

# Wave 23 Surgical Probe 1: CHEESE Q(11), Q(12), Q(13), Q(21), Q(8d)–(8e)

Base theory is pure `ZF` unless `DC` / `λ-DC` is marked explicitly. `ZFR` denotes `ZF(j)` (`j`-Separation/Replacement + `j: V ≺_{Σ_1} V`, which yields full `L_∈`-elementarity as a schema; `κ_0 = crit(j)`, `λ = κ_ω(j)`).

---

## 1. CHEESE Q(12): `$V$-Criticality`, Weakly LS Cardinals, & Suzuki-Trap

Recall (Usuba `2004.01515`): an uncountable cardinal `θ` is **weakly LS (wLS)** iff `∀γ<θ ∀α≥θ ∀x∈V_α ∃X≺V_α (V_γ∪{x}⊆X ∧ collapse(X)∈V_θ)`.

**Theorem 1A (Pure `ZF`, Usuba Lem. 3 verified):** If `θ` is wLS, then (i) `∀γ<θ (ℵ^*(V_γ) ≤ θ)` and (ii) `∀δ≥θ (cf(δ^+) ≥ θ)`.
*Proof:* (i) If `h: V_γ ↠ θ`, pick `X ≺ V_{θ+2}` with `V_γ ∪ {h} ⊆ X` and `M = collapse(X) ∈ V_θ`; then `θ = h[V_γ] ⊆ X ⇒ θ ⊆ M`, contradicting `M ∈ V_θ`. (ii) If `f: V_γ → δ^+` is cofinal (`γ < θ ≤ δ`), pick `X ≺ V_{δ^+ + 3}` with `V_γ ∪ {f, δ, δ^+} ⊆ X`, `π: X → M ∈ V_θ`. Every `ξ < δ^+` lies below some `f(u) ∈ X`, so `∃g ∈ X (g: δ ↠ f(u))`. Thus `H: M × δ ↠ δ^+` via `H(a, ζ) = π^{-1}(a)(ζ)` (when `π^{-1}(a): δ → δ^+`, else `0`). Each `S_ζ = {H(a, ζ): a ∈ M}` has `η_ζ = otp(S_ζ) < ℵ^*(M) ≤ θ ≤ δ` (by (i)), with canonical enumeration `e_ζ: η_ζ → S_ζ` (zero Choice). Then `(ζ, ι) ↦ e_ζ(ι)` maps `δ × δ ↠ δ^+`, contradiction since `|δ × δ| = δ`. ∎

**Theorem 1B (Pure `ZFR`, zero `DC` — wLS Independence Below Arbitrarily Large `η > λ`):**
1. **`ZF_2 + SR` proves a proper class of wLS cardinals:** For `k: V ≺ V` with `crit(k) = κ`, `k(κ) > α`, `γ < κ`, `x ∈ V_α`: `k[V_α] ≺ V_{k(α)}` contains `V_γ ∪ {k(x)}` and collapses to `V_α ∈ V_{k(κ)}`, reflecting wLS to `κ` and hence to arbitrarily large `k(κ)`. Thus `ZFR` cannot refute a proper class of wLS cardinals unless `ZF_2 + SR` is inconsistent.
2. **Normal-Measure `j`-Fixation & `P(U)` Kill (pure `ZFR`, no `DC`):** Let `η > λ` be `j`-fixed with `δ = η^+` regular and `U` any normal ultrafilter on `δ` concentrating on `S_ω^δ` (proper class exists in pure `ZFR`, Goldberg `2106.05916`). Since `j(δ) = δ` and `δ` is regular uncountable, `C = {γ < δ: j[γ] ⊆ γ}` is club in `δ` and `C ∩ S_ω^δ ⊆ Fix(j) ∩ δ ∈ U`. For every `A ∈ U`, `A ∩ C ∩ S_ω^δ ⊆ j(A)`, hence `j(A) ∈ U` and `j(U) = U`. In pure `ZF`, Tree Prikry `P(U)` satisfies the Prikry Lemma (canonical-tree closure on `S_i = {t: ∃T' (t,T') ⊩ φ_i}` avoids `AC_δ`) and preserves `δ = η^+` (if `(s, T) ⊩ ḟ: η ↠ δ`, `B_t = {α: ∃ξ<η (t ∈ S_{ξ,α})}` has `|B_t| ≤ η < δ` and by `δ`-completeness `{α: γ ∈ B_{t^⟨α⟩}} ∈ U ⇒ γ ∈ B_t`, so picking `γ_0 ∉ B_s` builds `(s, T^*) ⊩ γ_0 ∉ ran(ḟ)`). Below `(∅, [Fix(j) ∩ δ]^{<ω})`, `T ∩ j(T)` is dense, giving `j[G] ⊆ G`, `(V[G], j^+) ⊨ ZFR`, and `cf^{V[G]}(η^+) = ω`. By Thm 1A(ii), **no cardinal `θ ≤ η` is wLS in `V[G]`** (`ZFR` cannot prove `κ_0`, `λ`, or any fixed ordinal is wLS; cf. `BANNED-28`). ∎

**Theorem 1C (Pure `ZF`, Schlutzenberg `2006.10574` Thm 5.8 verified without `DC` & Suzuki-Trap Kill):**
1. Under `ZF` + proper class of wLS cardinals, `κ` is `$V$-critical` (`∃k: V ≺ M` transitive, `crit(k) = κ`) iff `Φ_{V-crit}(κ)` holds: `∃θ > κ` wLS `∃N` transitive `∃e: V_θ ≺ N` (`crit(e) = κ`) `∃θ' > rk(e,N)` wLS such that no nonempty `Ā ∈ V_{θ'}` of triples `(γ, r, a)` (`γ < θ`, `r: V_γ → θ'`, `a ∈ e(V_γ)`) has `∀(γ,r,a)∈Ā ∃(γ',r',a')∈Ā ((a',a) ∈ e({(u,v): r'(u)<r(v)}))`.
   *Proof:* (`⇒`) Take `e = k ↾ V_θ`; `[γ, r, a] ↦ k(r)(a)` embeds `Ult(V, e)` into transitive `M`, killing any `Ā`. (`⇐`) wLS of `θ` proves full Łoś for `Ult(V, e)` without `AC` (reflect witness ranks to `V_α`, take `X ≺ V_α` with `V_γ ∪ {f} ⊆ X` and `M_X = collapse(X) ∈ V_θ`, use `g = π^{-1}: M_X → V_α`). wLS of `θ'` proves well-foundedness without `DC` (any ill-foundedness witness set `A` reflects via `X ≺ V_α` with `V_{rk(e,N)+2} ∪ {A} ⊆ X` and `collapse(X) ∈ V_{θ'}` to `Ā ∈ V_{θ'}`). Collapse gives definable `k: V ≺ M` with `crit(k) = κ`. ∎
2. **Suzuki-Trap Verdict (Q(12b)) — CLEANLY DEAD:** Under `ZFR` + proper class of wLS (hence `ZF_2 + SR`), `Φ_{V-crit}` is parameter-free first-order, so `μ_0 = min(V-crit)` satisfies `j(μ_0) = μ_0` and `μ_0 < crit(j)` (moreover `μ_α = min(V-crit \ α)` is fixed for all `α < crit(j)`, so **`crit(j)` is a limit of `$V$-critical` cardinals**). **No clash is possible:** any first-order `P(κ, p)` with `j(p) = p` satisfied by `κ_0` reflects below `κ_0` (`∃μ < j(κ_0) P(μ, j(p))`), so `ZFR` can never force `crit(j) = μ_P`; every witness `k: V ≺ M` for `μ_0` simply has `M ⊊ V` (under `λ-DC`, every measurable `μ < κ_0` is `$V$-critical` via `Ult(V, U)`, so `μ_0` is literally the least measurable `< κ_0`, matching `ZFC + I_0(λ)`).

---

## 2. CHEESE Q(13): `V = L(V_δ)` with `cf(δ) = ω` and `κ_ω(j) < δ`

**Theorem 2A (Pure `ZF`, zero `DC` — Full Łoś & Forcing-Suzuki Ill-Foundedness):** Let `M ⊨ ZF + V = L(V_δ)` with `cf^M(δ) = ω` (cofinal `⟨δ_n: n < ω⟩`), and let `M[G]` be any set-generic extension of `M` (including `M` itself) with `V_δ^{M[G]} = V_δ^M` containing a nontrivial `j: V_δ ≺ V_δ` (allowing `κ_ω(j) < δ` or `κ_ω(j) = δ`).
1. **Full Łoś:** The extender ultrapower `U = Ult(L(V_δ), j)` (functions `f: V_γ → M` in `M`, `γ < δ`, seeds `a ∈ V_δ`) satisfies full Łoś in pure `ZF` and `V_{i_j(δ)}^U = V_δ`.
   *Proof:* Given `S = {u ∈ V_γ: M ⊨ ∃y φ(y, f(u))}` and `a ∈ j(S)`: for each `u ∈ S` pick the lexicographically least ordinal tuple `(α(u), k(u), β⃗(u))` admitting `w ∈ V_δ` with `M ⊨ φ(t_{k(u)}^{L_{α(u)}(V_δ)}(β⃗(u), w), f(u))`, and let `n(u) < ω` be least with such `w ∈ V_{δ_{n(u)}}`. Set `S_n = {u ∈ S: n(u) ≤ n} ∈ V_{γ+1}`. Then `⟨S_n: n < ω⟩ ∈ V_{γ+4} ⊆ V_δ`; since `ω < crit(j)`, `j(S) = ⋃_{n<ω} j(S_n)`, so `a ∈ j(S_{n_0})` for a single `n_0 < ω`. Defining `g(u, w) = t_{k(u)}^{L_{α(u)}(V_δ)}(β⃗(u), w)` on `S_{n_0} × V_{δ_{n_0}}` (zero Choice) puts `R = {(u,w): φ(g(u,w), f(u))} ∈ V_δ`, giving `b ∈ V_{j(δ_{n_0})}` with `(a,b) ∈ j(R)`. Same rank-bounding yields `V_{i_j(δ)}^U = V_δ`. ∎
2. **Mandatory Ill-Foundedness (Forcing-Suzuki):** `U = Ult(L(V_δ), j)` **must be ill-founded in `M[G]`**.
   *Proof:* If `U` were well-founded, Mostowski collapse gives a nontrivial `i_j: M ≺ M` definable in `M[G]` by a fixed `φ(·, ·, j)`. In `M`, define without parameters `μ_0 = min {κ ∈ Ord^M: ∃ℙ ∃p ∈ ℙ ∃σ̇ (p ⊩_ℙ "φ(·,·,σ̇): M̌ ≺_{Σ_1} M̌ with crit = κ")}`. Forcing below a witness `(ℙ_0, p_0, σ̇_0)` yields `M[H]` with elementary `k: M ≺ M` of `crit(k) = μ_0` yet `k(μ_0) = μ_0`, contradiction! ∎

**Theorem 2B (Pure `ZFR`, zero `DC` — No `ZFR` / `V_{λ+ω+1}` Contradiction):**
1. Under `ZFR`, for every limit `δ > λ` with `j(δ) = δ` and `cf(δ) = ω` (e.g., `δ = λ + ω`), **`j ↾ V_δ ∉ L(V_δ)[G]` for EVERY `V_δ`-preserving set-generic `L(V_δ)[G] ⊆ V`**!
   *Proof:* `j ↾ L(V_δ): L(V_δ) ≺ L(V_δ)` factors `Ult(L(V_δ), j ↾ V_δ)` elementarily into transitive `L(V_δ)`, proving `Ult(L(V_δ), j ↾ V_δ)` is well-founded in `V` — contradicting Thm 2A(2) if `j ↾ V_δ ∈ L(V_δ)[G]`. ∎
2. **Obstruction to Contradiction (CLEANLY DEAD):** Even if `ZF + V = L(V_δ) + cf(δ) = ω` refuted `∃k: V_δ ≺ V_δ (κ_ω(k) < δ)`, **this cannot contradict `ZFR`, `rBC(λ)`, or `V_{λ+ω+1} ≺ V_{λ+ω+1}`:** (a) Thm 2B already places `j ↾ V_δ ∉ L(V_δ)[G]` harmlessly; (b) `L(V_{λ+ω})` need not satisfy `DC` even when `V ⊨ ZFR + δ-DC` (identically to `L(V_λ)` under `ZFC + I_3(λ)`), so the pruned tree `T^* ∈ L(V_{λ+ω})` of `V_{λ+2n+1} ≺ V_{λ+2n+1}` approximations need not have a branch in `L(V_{λ+ω})`; (c) forcing with `(T^*, ⊇)` over `M = L(V_{λ+ω})` (adding a real by `BANNED-45` Thm 1' splitting) yields a generic branch `k_G: V_{λ+ω}^M ≺ V_{λ+ω}^M` with `κ_ω(k_G) = λ < λ + ω` whose `Ult(M, k_G)` **is** ill-founded (by Thm 2A), proving `κ_ω < δ` does NOT force well-foundedness of `Ult(L(V_δ), k)`.

---

## 3. CHEESE Q(21) & Q(8d)–(8e): `∃γ > λ (V_γ ⊨ ZF)` & `NBG`/`ZFR`/`rBC`/`I_0`

**Theorem 3A (Pure `ZFR`, zero `DC` — Exact Q(21) ↔ Q(8e) Coupling):**
1. `ZFR ⊢ V_λ ⊨ ZF` (`V_{κ_0} ≺ V_{κ_1} ≺ … ≺ V_λ`, since `V_{κ_0}` is inaccessible and `j(V_{κ_n}) = V_{κ_{n+1}}` gives `V_{κ_n} ≺ V_{κ_{n+1}}`).
2. **`ZFR + ∃γ > λ (V_γ ⊨ ZF) ⊢ ∃γ_0 > λ (cf(γ_0) = ω ∧ j(γ_0) = γ_0 ∧ V_{γ_0} ⊨ ZF + rBC(λ))`**, hence **`ZFR + ∃γ > λ (V_γ ⊨ ZF) ⊢ Con(ZF + rBC)`**.
   *Proof:* Let `γ_0 = min {γ > λ: V_γ ⊨ ZF}`. Since `λ = κ_ω(j_n)`, `j_n(γ_0) = γ_0` for all `n < ω`. Setting `α_0 = λ + 1` and `α_{k+1} = min{α > α_k: V_α ≺_{Σ_{k+1}} V_{γ_0}}` (using `Sat(V_{γ_0}) ∈ V`, zero Choice) gives `V_{sup α_k} ≺ V_{γ_0} ⊨ ZF`, so `γ_0 = sup α_k` and `cf(γ_0) = ω`. If `V_{γ_0} ⊭ rBC(λ)`, pick `α < λ` and the least `β_0 ∈ [λ, γ_0)` lacking `k: V_{β_0} ≺ V_{β_0}` with `α < crit(k) < λ`; `β_0` is definable from `(γ_0, λ, α)`, so choosing `n` with `α < κ_n < λ` gives `j_n(β_0) = β_0`, whence `j_n ↾ V_{β_0} ∈ V_{β_0+2} ⊆ V_{γ_0}`, contradiction! ∎
3. **Consequences & Consistency/Reflection Map:**
   - **No refutation of `∃γ > λ (V_γ ⊨ ZF)` in `ZFR`:** `ZF_2 + SR` (or just `ZFR + ∃δ > λ` inaccessible) proves `∃γ > λ (V_γ ⊨ ZF)` via inaccessible `γ = k(κ) > λ`.
   - **Q(21) vs. Q(8e) Twin Law:** `NBG + Reinhardt` is conservative over `ZFR` (`BANNED-24`). By Thm 3A(2) + Gödel's 2nd Incompleteness Theorem, **`ZFR ⊢ ∃γ > λ (V_γ ⊨ ZF)` implies `Con(ZFR) > Con(ZF + rBC)` strictly (refuting Q(8e))**, while `Con(ZFR) ⇔ Con(ZF + rBC)` implies `ZFR ⊬ ∃γ > λ (V_γ ⊨ ZF)`. Conversely, `rBC(λ)` is `Π_2` downward-absolute to `V_{γ_0}` (yielding models of `ZF + rBC + ¬∃γ > λ (V_γ ⊨ ZF)`), where compactness fails to build `ZFR` because `k: V_β ≺ V_β` is chosen *after* `V_β ≺_{Σ_N} V`, failing `Σ_n(k)`-Replacement; and `ZFR` cannot reflect `Sat_V` (`BANNED-24`).

**Theorem 3B (Q(8d) — Exact `DC` Wall Between Pure `ZFR` and `ZFC + I_0`):**
1. **`ZFR + λ-DC ⊢ Con(ZFC + I_0)` (explicit `λ-DC` proof):** For `γ < κ_0`, `ℵ(V_γ) < κ_0 < λ`, so `DC_{ℵ(V_γ)}` forces `WO(V_γ)` (a tree of injections `α → V_γ` cannot reach `ℵ(V_γ)`), hence `V_λ ⊨ ZFC ∧ WO(V_λ)` by `j` and `AC_ω`. Forcing with `ℙ = Col(λ^+, V_{λ+4}^V)` under `λ-DC` (`λ^+` regular) adds no subsets of `V_λ` (`V_{λ+1}^{V[G]} = V_{λ+1}^V`). Coding `(V_{λ+4}^V, U_j)` (where `U_j = {X ∈ L(V_{λ+1}) ∩ P(V_{λ+1}): j ↾ V_λ ∈ j(X)} ∈ V_{λ+4}^V`) into `E ⊆ λ^+` yields `L[E] ⊨ ZFC + I_0(λ)` (`Ult(L(V_{λ+1}), U_j)` is well-founded in `V[G]` via `j` in `V`, hence in `L[E]`). *(Goldberg 2016 extends this to `NBG + ω-DC + Reinhardt`.)*
2. **Pure `ZFR` without `DC` (Q(8d) obstruction):** Pure `ZFR` gives `L[U] ⊨ ZFC + measurable` (`U = {X ⊆ κ_0: κ_0 ∈ j(X)}`), and over `H = HOD^V ⊨ ZFC` (`j ↾ H: H ≺ H`), picking `j`-fixed `V_θ^H ⊨ ZFC_N` and forcing `Col(ω, V_θ^H)` yields an elementary `e: L_θ(V_{λ+1}^H) ≺ L_θ(V_{λ+1}^H)` in `H[G]` (by pure-`ZF` absoluteness of tree ill-foundedness for `T ∈ H[G]` using `j ↾ L_θ(V_{λ+1}^H)` as branch). However, this only gives **virtual `I_0`** (consistent below an `ω_1`-Erdős cardinal), while both `WO(V_λ)` and `< λ^+`-distributivity of `Col(λ^+, V_{λ+4})` fail without `DC`. No inconsistency arises.

---

## 4. CHEESE Q(11): Definability of `j` From `A ⊆ Ord` / `j ↾ Ord`

**Theorem 4A (Pure `ZF(j, A)`, zero `DC` — No `j`-Invariant `A`):** If `(V, ∈, A) ⊨ ZF(A)` and `j(A ∩ α) = A ∩ j(α)` for all `α ∈ Ord`, then `j` is NOT definable over `(V, ∈, A)` from any set parameter `p ∈ V`.
*Proof:* `j(V_α, A ∩ α) = (V_{j(α)}, A ∩ j(α))` gives `Σ_1(A)`-elementarity, hence full `L_∈(A)`-elementarity by Reflection in `ZF(A)`. If `φ(p, ·, ·)` defines `j`, let `μ_0 = min {crit(k_q): k_q = φ(q, ·, ·): (V, A) ≺_{Σ_1} (V, A) nontrivial}`; `μ_0` is parameter-free definable in `(V, A)`, so a witness `k_{q_0}` fixes `μ_0`, contradiction! ∎

**Theorem 4B (Pure `ZFR`, zero `DC` — `A = j ↾ Ord` Evades Thm 4A, `HOD_A`, & `EvenUndefinable`):**
1. Since `j(j ↾ Ord) = j_1 ↾ Ord ≠ j ↾ Ord`, Thm 4A does not apply to `A = j ↾ Ord`.
2. **Ordinal/set-of-ordinals parameter case (`p ⊆ Ord`):** If `j` is definable over `(V, ∈, j ↾ Ord)` from `p_0 = p ⊆ Ord`, set `p_{n+1} = j_n(p_n)`, `H_0 = HOD_{j ↾ Ord, p_0} ⊨ ZFC`, and `H_{n+1} = j_n(H_n) = HOD_{j_{n+1} ↾ Ord, p_{n+1}}` (since `j_n · j_n = j_{n+1}` by left-distributivity). Since `j_n` is definable in `(V, j_n ↾ Ord, p_n)`, every `j_n ↾ V_α^{H_n} ∈ H_n`, `(H_n, j_n ↾ H_n) ⊨ ZFC(j_n ↾ H_n)`, and `H_0 ⊃neq H_1 ⊃neq H_2 ⊃neq …` is strictly descending with `j_n[λ] ∈ H_n \ H_{n+1}` (by Kunen in `H_n ⊨ ZFC`, and identically for `L[j ↾ Ord]` if `j_1 ↾ Ord ∈ L[j ↾ Ord]`). **No contradiction:** this exact structure is realized verbatim by the `ω`-iterate chain `M_0 ⊃neq M_1 ⊃neq …` of `ZFC + I_2(λ)` (or `I_0(λ)`).
3. **Bypassing `EvenUndefinable`:** For arbitrary `p ∈ V`, Reflection in `(V, ∈, A) ⊨ ZF(A)` + `j`-Replacement gives a proper class of `j`-fixed limit `δ > max(λ, rk(p))` with `j ↾ V_δ` definable over `(V_δ, ∈, A ∩ δ)` from `p` (so `A ∩ δ ∈ V_{δ+1} \ V_δ`). Reflection never holds at successor even ranks `δ + 2`; computing `j ↾ V_{δ+2}` uses `(V_{δ'}, ∈, A ∩ δ')` at a higher limit `δ' > Θ(V_{δ+2})`, supplying ordinal-action data above `δ + 2` invisible to `V_{δ+2}`.

**Theorem 4C (Positive Calibrations & Why Q(11) Yields No Crack):**
1. **`I_0` calibration:** Under `ZFC + I_0(λ) + (V_λ ⊨ V = HOD)`, the canonical bijection `F: λ ↔ V_λ` is parameter-free definable over `V_λ` (`j(F) = F`), so `j(x) = F(j(F^{-1}(x)))` on `V_λ`, `j ↾ V_{λ+1} = (j ↾ V_λ)^+`, and **`j: L(V_{λ+1}) ≺ L(V_{λ+1})` is parameter-free definable over `(L(V_{λ+1}), ∈, j ↾ Ord)`** despite `¬WO(V_{λ+1})` (failing only `j`-Separation at `j ↾ Θ^{L(V_{λ+1})} ∉ L(V_{λ+1})`).
2. **Ultrafilter-coding calibration (`N_{ω_1}` / `L(P(Ord))`):** In any `W = L(P(Ord)) ⊨ ZFR` with a definable class well-ordering `F: Ord ↔ β_{ω_1}(Ord)`, coding `(α, ξ) ↦ F^{-1}(U_{α, ξ})` (`U_{α, ξ} = {X ⊆ α: ξ ∈ j(X)}`) into `A ⊆ Ord` defines `j(X) = {ξ < j(α): X ∈ U_{α, ξ}}` on `P(Ord)` and hence all of `j` over `(W, ∈, A)`. Conversely, `ZFR ⊢ ¬SVC` (via `Col(ω, S)` + Lévy–Solovay preserving a measurable successor `δ = γ^+ > ℵ^*(Col(ω, S))`) rules out `V = HOD_S`, keeping Q(11) cleanly open with zero inconsistency.

---

## 5. Verdict Summary

| CHEESE Problem | Exact Status Under Pure `ZF` / `ZFR` / `ZF_2 + SR` | Inconsistency / Crack? |
|---|---|---|
| **Q(12)** `$V$-crit` / wLS | `SR ⇒` class of wLS `⇒ Φ_{V-crit}` definable `⇒ crit(j)` is limit of `$V$-crit` (`μ_0 < crit(j)`); `ZFR + P(U)` kills wLS `≤ η` (Thms 1A–1C) | **CLEANLY DEAD** (calibrated in `I_0(λ)`) |
| **Q(13)** `L(V_δ)`, `cf(δ)=ω` | Pure-`ZF` Full Łoś + Forcing-Suzuki ill-foundedness for `Ult(L(V_δ), j)`; `ZFR ⊢ j ↾ V_δ ∉ L(V_δ)[G]` (`V_δ`-pres.); `T^*` gives ill-founded `k_G` (Thms 2A–2B) | **CLEANLY DEAD** (`L(V_δ) ⊭ DC`, no clash) |
| **Q(21) & Q(8e)** `V_γ ⊨ ZF` | `ZFR + ∃γ>λ (V_γ⊨ZF) ⊢ Con(ZF+rBC)`; hence `Q(21)=Yes ⇒ Q(8e)=No` (`Con(ZFR)>Con(rBC)`); `SR` proves `∃γ>λ (V_γ⊨ZF)` (Thm 3A) | **CLEANLY DEAD** (no refutation or clash) |
| **Q(8d)** `NBG+R ⇒ I_0` | `ZFR + λ-DC ⊢ Con(ZFC+I_0)` via `Col(λ^+, V_{λ+4})`; pure `ZFR` gives `L[U]` measurable + virtual `I_0` in `HOD^{Col}` (Thm 3B) | **CLEANLY DEAD** (pure `DC` wall) |
| **Q(11)** `j` from `A⊆Ord` | No `j`-invariant `A` (Thm 4A); `A = j ↾ Ord` evades Suzuki (`j(A)≠A`), `HOD_A` chain calibrates in `I_2`, `EvenUndefinable` bypassed (Thms 4B–4C) | **CLEANLY DEAD** (calibrated in `I_0`/`I_2`) |
