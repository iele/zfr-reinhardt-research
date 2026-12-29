- **Blacklist Checked:** BANNED-01..33 (0 violations)
- **Exact Novel Object:** Choiceless internal ultrapowers `Ult(V, U)` / `Ult_V(HOD, U)` for `U ∈ meas_γ(κ)` (`κ ≥ γ > λ`), Goldberg's June 2026 `λ`-blurry-`OD` `HOD`-amenability, commuting/non-commuting `(j, i_U)`, raw vs. internal Mitchell order `◁` on `δ > λ`, and `rBC + DC + UA ⇒ ω_1` measurable.
- **Escapes `ZFC + I_0(λ)` & `V_{κ_0}` Forcing:** No (non-Łoś `Club(δ)`-atoms, `HOD`-amenable `j_U ↾ HOD` with `j_U(δ) ≫ (2^δ)^{HOD}`, commuting/non-commuting `(j, i_U)`, and `◁` strictness all harmonize with `L(V_{λ+1})`, `L(ℝ) ⊨ AD`, and `ZFC +` class Woodins; `rBC + DC + UA ⇒ ω_1` measurable is broken by `Col(ω, ω_1) ∈ V_{κ_0}` and simply yields `ZFR + λ-DC ⊢ ¬UA`).
- **Binary Verdict:** CLEANLY DEAD
- **One-Line Reason:** Every ultrapower, `λ`-blurry-`OD`/`HOD`-amenability, Theorem 2.1, commuting-`(j, i_U)`, Mitchell-order, and `UA` route either fails Łoś unconditionally, reduces cleanly to `ZFC`/`AD`/`I_0(λ)`-consistent structures inside `HOD`, or merely refutes the extra axiom `UA` under `ω_1-DC` without contradicting pure `ZF + rBC(λ)` or `ZFR + λ-DC`.

---

## 1. Exact Choiceless Łoś & `Ult(V, U)` Audit Above `λ`

Fix `U ∈ meas_γ(κ)` (`κ ≥ γ > λ`, well-founded `γ`-complete ultrafilter on ordinal `κ`) in pure `ZF + rBC(λ)` or `ZFR + λ-DC`.

### 1.1 Exact Four-Way Equivalence in Pure `ZF`
**Theorem 1.1 (`ZF`).** For any ultrafilter `U` on an ordinal `κ`, the following are equivalent for the uncollapsed ultrapower `Ult(V, U) = (V^κ / U, ∈_U)`:
1. Full Łoś's Theorem holds for `Ult(V, U)`.
2. `Σ_0`-Łoś holds for `Ult(V, U)` (even just for `∃x ∈ y (x = x)`).
3. `Ult(V, U)` is extensional.
4. `U`-a.e. `AC_κ` holds: for every `κ`-sequence `⟨A_α : α < κ⟩` of nonempty sets, `∃S ∈ U ∃f` with `∀α ∈ S (f(α) ∈ A_α)`.

*Proof.* `(1)⇒(2)` and `(1)⇒(3)` are immediate. `(2)⇒(4)`: apply `∃x ∈ y (x = x)` to `y = [α ↦ A_α]_U`. `(3)⇒(4)`: `[α ↦ A_α]_U ≠_U [∅]_U` and `[∅]_U` has no `∈_U`-members, so extensionality forces some `[f]_U ∈_U [α ↦ A_α]_U`. `(4)⇒(1)`: atomic/Boolean cases are automatic; for `∃y φ(y, [f⃗]_U)` on `B ∈ U`, Scott's trick + `ZF`-Replacement gives the set-function `α ↦ A_α = {y : φ(y, f⃗(α)) of minimal rank}` (`α ∈ B`), and `U`-a.e. `AC_κ` picks `[g]_U`. `□`

### 1.2 Unconditional Pure-`ZF` Failure of `Σ_0`-Łoś and Extensionality Above `λ`
**Theorem 1.2 (`ZF`).** Both `Ult(V, U)` and `Ult_0(V_α, U)` fail `Σ_0`-Łoś, extensionality, and `U`-a.e. `AC_κ` in ALL four canonical `rBC(λ)` regimes:
1. **Measurable successors `δ = η^+` (`2106.05916` Thm 3.13; `λ^+` under `λ-DC`), ANY `δ`-complete nonprincipal `U` on `δ`:** `δ`-completeness forces `ℵ(P(η)) = η^+` (if `φ : δ ↪ P(η)`, then `⋂_{ξ<η} {α : ξ ∈ φ(α) ↔ {β : ξ ∈ φ(β)} ∈ U} ∈ U` has size `≤ 1`). Thus `A_α = {R ⊆ η×η : (η, R) ≅ (α, ∈)}` (`η ≤ α < η^+`) admits no `U`-a.e. choice function `h` (else `h ↾ S` injects `η^+ ↪ P(η×η)`). Fails already in `Ult_0(V_{η+3}, U)`.
2. **Normal `μ`-complete `U` on regular `μ` concentrating on singulars (`{α < μ : α singular} ∈ U`):** Regressivity of `α ↦ cf(α)` gives `S_ρ^μ ∈ U` for some regular `ρ < μ`. Then `A_α = {c : ρ → α cofinal}` (`α ∈ S_ρ^μ`) has no `U`-a.e. choice function `h`: by normality, each `α ↦ h(α)(ξ)` (`ξ < ρ`) is uniquely constant `= γ_ξ < μ` on `T_ξ ∈ U`, so `⋂_{ξ<ρ} T_ξ ∈ U` bounds `ran(h(α)) ⊆ sup_{ξ<ρ} γ_ξ < α` for large `α`, contradiction. Fails in `Ult_0(V_{μ+2}, U)`.
3. **EVERY `Club(μ)`-atom `U = Club(μ) ↾ S` on regular `μ` (`2106.05916` Thm 4.12), EVEN when `μ` is weakly Mahlo and `S ⊆ Reg ∩ μ`:** `S_0 = {α ∈ S : S ∩ α nonstationary in α}` is stationary in `μ` (for any club `C ⊆ μ`, `α = min(S ∩ lim(C))` has `lim(C) ∩ α` club disjoint from `S` if `cf(α) > ω`, and `S ⊆ lim(μ)` misses a cofinal `ω`-sequence of successors if `cf(α) = ω`), so `S_0 ∈ U`. Then `A_α = {C ⊆ α : C club in α ∧ C ∩ S = ∅}` (`α ∈ S_0`) has no `U`-a.e. choice function `α ↦ C_α` on `T ∈ U`: otherwise `C_* = {β < μ : {α ∈ T : β ∈ C_α} ∈ U}` is closed (`μ`-completeness) and unbounded (normality on `α ↦ min(C_α \ (β_0 + 1))`), hence intersects `S` at some `β ∈ S ∩ C_*`, giving `α ∈ T` with `β ∈ S ∩ C_α`, contradiction. Fails in `Ult_0(V_{μ+2}, U)`.
4. **Uniform `U` on regular `μ = θ_{ε+2} = Θ(V_{ε+1})` (`ε ≥ λ` even):** `A_α = {R ⊆ V_{ε+1}^2 : R` prewellorder of rank `α}` (`α < θ_{ε+2}`) admits no `U`-a.e. choice function because `ℵ(V_{ε+2}) = θ_{ε+2}` (`2201.11557` Thm 5.3).

### 1.3 What Survives in Pure `ZF`
- **`Ult(HOD, U ∩ HOD)` (functions in `HOD`) and `Ult_V(HOD, U)` (ALL `f : κ → HOD` in `V`):** BOTH satisfy **full Łoś, extensionality, and well-foundedness** in pure `ZF` via the parameter-free canonical global well-ordering `<_{HOD}` (picking `<_{HOD}`-least witnesses requires zero choice!). Thus `j_U^H := j_U ↾ HOD : HOD → H_U := col(Ult_V(HOD, U))` and `i_{U ∩ HOD} : HOD → Ult(HOD, U ∩ HOD)` are both fully elementary into transitive `ZFC` models, with factor map `k : Ult(HOD, U ∩ HOD) ≺ H_U`.
- **`Ult(HWO, U)` / `Ord` / `P(Ord)`:** `Ult(HWO, U)` satisfies `Δ_0`-Łoś and cofinal `Σ_1`-elementarity (`Goldberg_UAFromAD.txt` §2.3); `Ord^{Ult(V,U)}` and `P(Ord)^{Ult(V,U)}` are provably extensional in `ZF`.
- **Non-thin Mahlo measures:** Only a non-thin ZFC-style normal `μ`-complete `U` on a measurable Mahlo `μ > λ` concentrating on `Reg ∩ μ` (properly extending `Club(μ)`) escapes (1)–(4); full Łoś for such `U` is consistent with `¬WO(V_{λ+1})` (e.g., `L(V_{λ+1})[U]`), though pure `ZF + rBC(λ)` never constructs one.

---

## 2. Goldberg's June 2026 `λ`-Blurry-`OD` Theorem & `HOD`-Amenability Collision Test

### 2.1 Rigorous Verification (`Goldberg_HODandUA.txt` lines 104–109)
Let `λ` be the least rank-Berkeley cardinal. Choose `γ > (2^{ℵ(P(λ))})^{HOD}` large enough for `2106.05916` Lemma 3.6 (so `meas_γ(κ)` is well-founded and well-orderable for all `κ ≥ γ`). For ANY `κ ≥ γ` and ANY `U ∈ meas_γ(κ)`:
1. **Blurry `OD`:** `A = {W ∈ meas_γ(κ) : |W|_k = |U|_k}` is `OD` (from `γ, κ, |U|_k`) and is a `<_k`-antichain, so `|A| ≤ λ` by `2106.05916` Thm 4.7(2).
2. **Uniformly small Vopěnka forcing:** `HOD_U = HOD[G_U]` where `𝔹 = Vop(A) ≅ P(A) ∩ OD ∈ HOD` satisfies `|𝔹|^{HOD} < ℵ(P(λ))` (in `ZFR + λ-DC`, `ℵ(P(λ)) = λ^+`, so `|𝔹|^{HOD} ≤ λ`!).
3. **Exact amenability status:**
   - Because `U ∩ HOD_U ∈ HOD_U` is `γ`-complete and `(2^{|𝔹|})^{HOD} < γ`, **Lévy–Solovay** yields **`U ∩ HOD ∈ HOD`** unconditionally! Hence `i_{U ∩ HOD} : HOD → Ult(HOD, U ∩ HOD)` is **definable in `HOD`** (amenable to `HOD`).
   - For the full `V`-ultrapower restriction `j_U^H : HOD → H_U = Ult_V(HOD, U)`: `H_U ⊆ HOD_U` and `j_U^H` is unconditionally **amenable to `HOD_U = HOD[G_U]`**. By **Schlutzenberg's Lemma 2.2** (`2002.01215`), `j_U^H` is amenable to `HOD` **iff `H_U ⊆ HOD`**. *(Subtlety check: in general `ZFC`, smallness `|𝔹|^M < crit(e)` alone does NOT force an `M[G]`-amenable `e : M → N ⊆ M[G]` to satisfy `N ⊆ M` or `M`-amenability — counterexample: an `Add(ω, 1)`-guided `ω`-iteration `j_g : M → M_ω ⊆ M[g]` alternating two normal measures `U_0, U_1 ∈ M` on `κ > (2^ω)^M`, where `j_g ↾ P(κ)^M ∉ M` recovers `g`!)* Even granting full `HOD`-amenability of BOTH `i_{U ∩ HOD}` and `j_U^H`, ALL three collision tests below fail cleanly.

### 2.2 Collision Tests Inside `HOD ⊨ ZFC`
- **(a) Kunen's Inconsistency in `HOD` / `HOD_U` — DEAD:**
  1. Neither `Ult(HOD, U ∩ HOD)` nor `H_U = Ult_V(HOD, U)` can equal `HOD` (for `H_U`: if `H_U = HOD`, since `|𝔹|^{HOD} < crit(j_U^H)`, `j_U^H` lifts to a `HOD_U`-amenable `HOD_U → HOD_U`, contradicting Kunen in `HOD_U ⊨ ZFC`; thus `H_U ⊊ HOD` / `H_U ≠ HOD` automatically, with zero clash since `Ult(V, U) ≠ V`).
  2. Every sufficiently large `V`-regular cardinal `δ ≥ γ` (including `V`-measurable successors `δ = (η^+)^V`) carries normal `U ∈ meas_δ(δ)`, so `U ∩ HOD ∈ HOD` makes `δ` **measurable (hence strongly inaccessible) in `HOD`**, with `(η^+)^{HOD} < (η^+)^V`. This exact configuration (including `HOD`-amenable `j_U^H` with `j_U^H(δ) ≫ (2^δ)^{HOD}` and `|Reg^V ∩ δ|` distinct normal measures `U_ρ ∩ HOD` in `HOD`) already occurs in `L(ℝ) ⊨ AD` (`2603.20951`: `ω_1, ω_2, δ^1_n` measurable in `HOD`, `j_U^H(ω_1) = ω_2^{L(ℝ)} ≫ (2^{ω_1})^{HOD}`, `H_U` a proper normal iterate of `HOD`) and is consistent with `ZFC +` proper class of Woodin/measurable cardinals.
- **(b) Goldberg Theorem 2.1 (`Goldberg_HODandUA.txt` line 95) vs. `≤ λ` Antichains — TRIPLE-BLOCKED / DEAD:**
  1. Thm 2.1 requires `¬(HOD hyp)` **inside** the `ZFC` model (`HOD^{HOD} ≠ HOD`), whereas `HOD^V` can satisfy `V = HOD + UA` (as in `L(ℝ)` and Nairian models `2610.19088`) even while `V` is far from `HOD`.
  2. `ZF + rBC(λ)` produces only measurable cardinals in `HOD`, NOT extendibles or strongly compacts (open Q70, `BANNED-09`); in `V`, Adkisson–Ben-Neria `2511.07622` Thm 4 rules out `(δ, μ)`-regular well-founded ultrafilters on ordinals whenever `μ ≰^* δ^δ`.
  3. Even hypothetical `<_k^{HOD}`-incomparable `HOD`-measures need not generate `γ`-complete filters in `V` (`(P(κ') ∩ HOD)^ω ⊈ HOD`) nor stay `<_k^V`-incomparable in `V`.
- **(c) Commuting & Non-Commuting `(j, i_U)` (`2511.07622` Thm 17 / `Goldberg_ChoicelessCardinalsContinuum` Lem 7.6) — DEAD:**
  1. **Commuting case (`j(U) = U`, `Fix(j) ∩ κ ∈ U`):** For every `f : κ → V`, `j(f)(α) = j(f)(j(α)) = j(f(α))` on `Fix(j) ∩ κ ∈ U`, so `j^*([f]_U) = [j(f)]_U = [α ↦ j(f(α))]_U = j_U(j ↾ V_α)([f]_U)`. Thus `j` and `j_U` (and `j_U^H`) commute EXACTLY (`j ∘ j_U^H = j_U^H ∘ j`, `j(H_U) = H_U`). This never triggers Kunen in `H_U ⊆ HOD_U` because `j ↾ Ord` is non-amenable to `HOD_U` (`2402.04065` Lem 2.5).
  2. **Non-commuting case (`j(U) ≠ U`):** By `2106.05916` Lem 4.5–4.6, `U <_k j(U)`, giving the comparison `i_U ∘ j_U^H = i_{U^*} ∘ j_{j(U)}^H` (`U^* = [α ↦ D_α]_{j(U)}`) alongside `j ∘ j_U^H = j_{j(U)}^H ∘ j`. None of `j_U^H, j_{j(U)}^H, i_U, i_{U^*}` is invertible, so `j` cannot be extracted inside `HOD`. Both commuting and non-commuting diagrams already occur verbatim in `(L(V_{λ+1}), j)` under `ZFC + I_0(λ)`.

---

## 3. Mitchell Order `◁` on `δ > λ` & `rBC + DC + UA ⇒ ω_1` Measurable

### 3.1 Internal `◁_{int}` vs. Raw `◁` Without Full Łoś
On normal well-founded `δ`-complete measures `U, W` on `δ > λ` (where Łoś fails by Thm 1.2), two orders separate (`Goldberg_UAFromAD.txt` §3.3):
- **Internal Mitchell order (`U ◁_{int} W`:** `U = [α ↦ U_α]_W` with `U_α ∈ meas(α)` for `W`-a.e. `α`): coincides verbatim with `<_k`, hence is **strict and well-founded in pure `ZF`** (`2106.05916` Thm 4.2, zero Łoś/DC needed).
- **Raw Mitchell order (`U ◁ W`:** `U = [α ↦ X_α]_W` for arbitrary `X_α ⊆ P(α)`): coincides in pure `ZF` with super-Lipschitz reducibility `U <_L W` (`f(A) = {α < δ : A ∩ α ∈ X_α}`, `Goldberg_UAFromAD.txt` Prop 3.13).
  - **Theorem 3.1 (`ZF`, `U ⋪ U` without Łoś):** Raw `◁` is a **strict partial order in pure `ZF`** — in particular, **`U ◁ U` CANNOT occur even without Łoś, `DC`, or `AC`!** *Proof (4 lines):* If `A ∈ U ⇔ {α < δ : A ∩ α ∈ X_α} ∈ U`, define `A_* ⊆ δ` by transfinite recursion `α ∈ A_* ⇔ A_* ∩ α ∉ X_α`. Then `{α < δ : A_* ∩ α ∈ X_α} = δ \ A_*`, forcing `A_* ∈ U ⇔ δ \ A_* ∈ U`, contradiction. Transitivity holds because super-Lipschitz maps compose. `□`
  - **Descending chains without `UA`:** Since `U <_k W ⇒ U ◁ W` and raw `◁` is strict, `U ◁ W ⇒ W ≮_k U`. Hence on `meas_γ(δ)` (`δ ≥ γ > λ`), any strictly `◁`-descending chain `⟨U_α : α < λ^+⟩` yields a `λ^+`-sized `<_k`-antichain by pure-`ZF` Erdős–Dushnik–Miller `λ^+ → (λ^+, ω)^2` (since `<_k` is well-founded), contradicting `2106.05916` Thm 4.7(2). Thus every raw `◁`-descending chain has size `≤ λ`. An `ω`-chain `U_0 ▷ U_1 ▷ ...` (witnessed by `f_n`) yields a non-BP/non-measurable flip function `Φ : 2^ω → 2` (`Φ(x) = 1 ⇔ A_0^x ∈ U_0` via simultaneous recursion `α ∈ A_n^x ⇔ [α ∈ f_n(A_{n+1}^x ∩ α)] ⊕ x(n)`) plus an infinite `<_k`-antichain; under `ZFR + λ-DC` (`V_λ ⊨ ZFC`), flip functions exist, so well-foundedness of raw `◁` without `UA` opens no inconsistency.

### 3.2 Exact Proof of `ZF + DC + rBC(λ) + UA ⇒ ω_1` Measurable (`Goldberg_HODandUA.txt` line 112) & Clash Audit
**Theorem 3.2 (Goldberg, `ZF + DC`).** `rBC(λ) + UA ⇒ ω_1` is measurable.
*Proof.* Pick sufficiently large regular `δ` with `Club(δ)` `δ`-complete and atomic (`2106.05916` Thm 3.3, 4.12). Let `U, W` be normal `δ`-complete `Club(δ)`-atoms concentrating on `S_ω^δ` and `S_{ω_1}^δ`, respectively (`U ≠ W`). We have `W ≮_k U`: if `W = U-lim_{α ∈ S_ω^δ} W_α` with each `W_α` countably complete on `α`, then `cf(α) = ω` forces `W_α` to concentrate on some `β_α < α`; by normality of `U`, `β_α = β_* < δ` on a `U`-large set, giving `β_* ∈ W`, contradicting uniformity of `W`. By `UA` (linearity of `<_k` under `DC`, `Goldberg_UAFromAD.txt` Thm 3.8), `U <_k W`, witnessed by `⟨U_α : α ∈ S_{ω_1}^δ⟩` of countably complete ultrafilters on `α`. By normality of `W` again, `U_α` is unbounded in `α` for `W`-a.e. `α ∈ S_{ω_1}^δ`. Picking one such `α` and a cofinal `f : ω_1 → α`, the pushforward `g_*(U_α)` along `g(ξ) = min{ν < ω_1 : f(ν) > ξ}` is a nonprincipal `ω_1`-complete ultrafilter on `ω_1`. `□`

*(Bonus pure-`ZF + rBC(λ)` check:* Dropping `UA`, the identical argument shows `{U_ρ : ρ ∈ N_0}` is a `<_k`-antichain where `N_0 = {ρ ∈ Reg : ρ` has no uniform well-founded ultrafilter`}`, so `|N_0| ≤ λ` — which holds harmlessly because every regular `ρ` moved by some `j : V_η → V_η` has `sup j[ρ] < j(ρ)` and thus carries `{A ⊆ ρ : sup j[ρ] ∈ j(A)}`, leaving `< λ` fixed regulars!)*

**Forcing & `N_ν` Clash Audit — CLEANLY DEAD:**
1. **In `ZFR + λ-DC` (or `ZF + ω_1-DC + rBC`):** `ω_1-DC ⇒ AC_{ω_1} ⇒ ω_1` is NOT measurable (by Thm 1.2(1) at `η = ω`). Hence Thm 3.2 simply proves **`ZFR + λ-DC ⊢ ¬UA`** — zero contradiction, since `rBC(λ)` only bounds `<_k`-antichains by `≤ λ` (and `U` on `S_ω^δ`, `W` on `S_{ω_1}^δ` explicitly witness `¬UA`).
2. **Small forcing (`V_{κ_0}`):** `Col(ω, ω_1)` kills `ω_1`-measurability AND simultaneously destroys `UA` (splitting `S_ω^δ` into incomparable atoms).
3. **Goldberg's `N_ν = L(P(β_ν(Ord)))` (`2107.13119`, `BANNED-33`):** Since `P(Ord)^{N_ν} = P(Ord)^V` and `β_ν(Ord)^{N_ν} = β_ν(Ord)^V`, `ω_1` is measurable in `N_ν` iff in `V`, and `N_ν` never forces `UA` (inheriting `¬UA` cleanly from `ZFR + λ-DC`).
