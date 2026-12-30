- `Blacklist Checked: BANNED-01..27 (0 violations)`
- `Exact Novel Object: Choiceless stationary towers Q_{<κ}/P_{<κ}/Q^{λ^+}_{<κ} (κ > λ), Poveda forcing ℙ_ν / 𝕏* (arXiv:2612.36019), and Goldberg's Dec 27, 2026 canonical inner model N (CanonicalModel.pdf) / N_λ / Woodin-Thm-226 outer W → N^W inside V ⊨ ZFR + λ-DC or ZF_2 + SR`
- `Escapes ZFC + I_0(λ) & V_{κ_0} Forcing: Yes (novel κ > λ choiceless engine & W → N^W test; only the κ < κ_0, ν < λ subcase reduces to I_0(λ)/V_{κ_0})`
- `Binary Verdict: CLEANLY DEAD`
- `One-Line Reason: For κ > λ, Łoś for Q_{<κ}/Q^{λ^+}_{<κ}/P_{<κ} is unprovable in ZF + λ-DC + class many supercompacts (proved via symmetric model M_λ and AD_ℝ model N) and Poveda/Goldberg's engine breaks at 4 hard AC walls (≺-Skolem hulls, bijections on covering sets, U-commutation on P_{ω_1}(X), and Col(ω,<κ) properness); even granting i : V ≺ M and N^V, no clash with ZFR + λ-DC / SR / Kunen / No-Berkeley occurs, and Goldberg's Thm 3.11 refutes the HOD Conjecture in the opposite direction.`

# Wave 17 Surgical Probe 1: Choiceless Stationary Towers, Poveda Forcing, and Goldberg's Canonical Model `N`

## 1. Exact Theorem & AC-Dependency Audit (`CanonicalModel.pdf` & `arXiv:2612.36019`)

Direct inspection of Goldberg (*A canonical model of set theory*, Dec 27, 2026, `CanonicalModel.pdf`) and Poveda (*The failure of the Ultimate-L conjecture*, Dec 21, 2026, `2612.36019v1`) locates every essential `AC` dependency:

| Result (Citation) | Core Mechanism | Hard `AC` Dependency Breaking Above `λ` (where `¬WO(P(λ))`) |
|---|---|---|
| `Q_{<κ}` / `P_{<κ}` generic ultrapower `Ult(V,G)` (Larson `[8]`, used in `CM` §2 & `Pov` §2) | Łoś's Theorem + Fodor (`[id]_G = i[X]`) + Woodin capturing/well-foundedness | Needs choice on `a ∈ Q_{<κ}` for witnesses of rank `≥ κ` (cannot enter `⋃ b ∈ V_κ`); fails even for `Σ_0` `∃e(e:ω↠σ)` on `P_{ω_1}(A)` (Prop. A1 below); Fodor on `P_{ω_1}(Z)` needs `AC_Z`. |
| Poveda forcing `ℙ_ν` (`CM` Eq. (2), Thm 2.16, Cor 2.18) & `𝕏*` (`Pov` Not. 2.3, Thm 2.1) | `ℳ_ν = (V_{ν+ω}, κ, ≺, U_n)`, `𝒜* = (V_{Θ+ω}, ∈, ◁, ...)`; countable `X ≺ ℳ_ν`; `H_Pov ⊆ j(ℙ_ν)` with `⋃ H_Pov = j[V_{ν+ω}]` | **Four hard walls:** (1) fixed well-ordering `≺`/`◁` of `V_{ν+ω}`/`V_{Θ+ω}` for canonical Skolem terms `Hull^{ℳ_ν}` (`CM` Lem 2.19 `X⟨σ⟩`, `Pov` Lems 2.6, 2.8, 2.12, Subcl. 2.17.2.1); (2) `j[X] ∈ j(ℙ_ν)` needs `j[X]` countable in `M`; (3) `Pov` Claim 2.17.2 requires `f:η→y` (`P_{<δ}`) or bijection `g:ζ→z` + Solovay splitting `⟨S_i⟩_{i<ζ}` (`Q_{<δ}`); (4) `V_{ν+ω}` (`ν > λ`) contains `V_{λ+2}`, which has no well-ordering in `ZFR`. |
| Canonical Function Thm (`CM` Thm 2.15, Thm 2.13, Thm 2.3(1)–(2)) | `ā = Hull^{ℳ_ν}(a)`, `a⟨σ⟩` decides `ot(⋃ Ḣ ∩ ξ)` for `U`-a.e. `σ`, then reverse quantifiers across `a ∈ P_{ω_1}(X)` | Needs `≺`-Skolem hulls (`CM` p. 10) AND `|P_{ω_1}(X)| < κ` to commute `∀a ∈ P_{ω_1}(X)` with `κ`-complete `U`; for `X = λ` (with `WO(V_λ)`) `P(λ) ↪ λ^ω ↪ P_{ω_1}(λ)`, so `P_{ω_1}(λ)` is non-well-orderable. |
| `Q_{<κ}`–`Col(ω,<κ)` properness (`CM` Thm 2.31, Thm 2.3(4), Thm 2.24, Thm 2.10) | `V[G][H]` totally proper over both `V[G]` and `V[H]`; Eisworth–Roitman total master conditions (Lem 2.26); uB `⇒ AD_ℝ` (Cor 2.11) | `CM` p. 14–15 needs `|P(Col(ω,<κ̄))| < κ` (fails for `κ̄ > λ`), `|ℱ| < κ`, and a surjection `π: κ → ℙ` in `M_u[G]`, all requiring `WO(V_κ)`. |
| Universality & Transfer (`CM` Props 3.1–3.2, Thms 3.3, 3.6–3.10) | `i ↾ C_η ∈ N` via Thm 2.31 + `Col(ω,<κ)` homogeneity; Usuba's `P_δ(N_α)` (`||Y|| < δ`) gives `δ`-cover/approx; Hamkins Thms 3.8–3.9 | Thms 3.6, 3.8–3.9 adapt to choiceless inner `W ⊆ V` (Usuba `[21]`), **but** Prop 3.1 (Fodor), Thm 3.3 (Thm 2.31), and Thm 3.7 (Cor 2.14 + Thm 3.3) all require `V ⊨ ZFC`. |

---

## 2. Path A: Choiceless Stationary Towers `Q_{<κ}` / `P_{<κ}` / `Q^{λ^+}_{<κ}` and Poveda's `H_Pov`

### 2.1 Unprovability / Failure of Łoś's Theorem Without `AC` (Even Under `λ-DC` + Proper Class of Supercompacts)

**Proposition A1 (Symmetry Kill of Łoś for `Q_{<κ}`, `Q^{λ^+}_{<κ}`, and `P_{<κ}`).** *Relative to `ZFC` + proper class of supercompacts, there is a model `M_λ ⊨ ZF + λ-DC` + proper class of supercompacts/extendibles containing a set `A ⊆ P(λ^+)` (so `A ∈ V_{λ+4} ⊆ V_κ` for every supercompact `κ > λ^{++}`) such that for `a = P_{ω_1}(A) \ {∅}` (resp. `P_{λ^+}(A) \ {∅}`), EVERY `σ ∈ a` satisfies `∃e (e : ω ↠ σ)` (resp. `e : λ ↠ σ`), yet there is NO stationary `b ≤ a` (on ANY `Z ⊇ A`) in `Q_{<κ}` (resp. `Q^{λ^+}_{<κ}`) carrying a function `g : b → {}^ω A` (resp. `{}^λ A`) with `ran(g(τ)) = τ ∩ A` for all `τ ∈ b`. The same holds in `P_{<κ}` below `c_{λ^+}^{WO}`.*

*Proof.* Over `V_0 ⊨ ZFC` + proper class of supercompacts above `λ`, let `M_λ` be the symmetric extension of `ℙ = ∏_{α < λ^{++}} Add(λ^+, 1)` (`<λ^+`-support) under permutations of `λ^{++}` with `≤ λ`-sized supports. By `λ^+`-closure of `ℙ` and `λ^+`-completeness of the support filter, `M_λ ⊨ ZF + λ-DC`; by Lévy–Solovay all supercompacts `κ > λ^{++}` survive. Let `A = {a_α : α < λ^{++}}`. Given any `Z ⊇ A`, stationary `b ⊆ P_{ω_1}(Z)` (or `P_{λ^+}(Z)`), and `g : b → {}^ω A` (or `{}^λ A`) in `M_λ`, pick a `≤ λ`-sized support `E ⊆ λ^{++}` for `Z, b, g` and distinct `α, β ∈ λ^{++} \ E`. The transposition `π = (α, β)` has support `E ∪ {α, β}` of size `≤ λ`, so `π ↾ Z ∈ M_λ`. Hence `C_π = {τ : a_α, a_β ∈ τ ∧ π[τ] = τ}` is a Kueker club in `M_λ`. Pick `τ ∈ b ∩ C_π`. Since `π` fixes `g` and `τ`, `π(g(τ)) = g(π(τ)) = g(τ)`, so `π` fixes `ran(g(τ)) = τ ∩ A` pointwise, contradicting `a_α ∈ τ ∩ A` and `π(a_α) = a_β ≠ a_α`. ∎

**Proposition A2 (Ultrafilter Kill in `ZF + DC + AD_ℝ`, e.g., Goldberg's `N`).** *In `ZF + DC + AD_ℝ`, the Kueker club filter on `P_{ω_1}(ℝ)` is a normal fine `ω_1`-complete ultrafilter `F` (every game on `ℝ` has a winning strategy `τ : ℝ^{<ω} → ℝ` whose closure club `C_τ` lies in `A` or `P_{ω_1}(ℝ) \ A`). Hence no stationary `b ⊆ P_{ω_1}(ℝ)` carries `g : b → {}^ω ℝ` enumerating `σ`: by normality each `g(σ)(n)` is constant `= r_n` on `B_n ∈ F`; by `ω_1`-completeness `B = ⋂_{n<ω} B_n ∈ F`; by fineness picking `r^* ∈ ℝ \ {r_n : n < ω}` yields `σ ∈ B` with `r^* ∈ σ = {r_n}`, contradiction.*

In `V ⊨ ZFR + λ-DC` (`κ > λ + 3`), `X = P(P(λ)) \ {∅} ∈ V_{λ+3} ∈ V_κ` has no choice function (by Zermelo + `¬WO(P(λ))`), directly blocking the `AC`-based Łoś proof for `Ult(V, G)` (especially for witnesses of rank `≥ κ`, which cannot be absorbed into `⋃ b ∈ V_κ`).

### 2.2 Subcase Analysis: What Happens Even If `i : V ≺ M ⊆ V[G]` Exists?

1. **Small tower `κ < κ_0` (`V_λ` well-orderable, `V ⊨ ZFR + λ-DC`):** Since `V_κ ⊨ ZFC` and `|a| < κ < λ`, `λ-DC` *does* yield full Łoś + well-foundedness for `Q_{<κ}`, and Poveda's `ℙ_ν` + `H_Pov` run verbatim for all `ν < λ`. **However**, `Q_{<κ} ∈ V_{κ_0}` is small forcing (`BANNED-03` — `j` lifts uniquely to `j^+ : V[G] → V[G]` commuting with `i`), and the entire `<λ` construction runs verbatim inside Schlutzenberg's `I_0(λ)` model `W_S = L(V_{λ+1})[j_0]` (`BANNED-11`). At `ν ≥ λ`, `V_{ν+ω}` loses `≺` and `ℙ_ν` collapses.
2. **Hypothetical `Q_{<κ}` above `λ` (`κ > λ`, `i : V ≺ M ⊆ V[G]` with `i(ω_1^V) = κ > λ`, `M^ω ∩ V[G] ⊆ M`, plus hypothetical `H_Pov` recovering `i[V_{λ+ω}]`):** **Zero contradiction.**
   - By elementarity, `i(j) : M → M` is a Reinhardt embedding of `M` with `crit(i(j)) = i(κ_0) ≥ κ > λ` and `sup = i(λ) > κ`.
   - `i[V_{λ+2}] ∈ M` and `i[V_{λ+ω}] = ⋃ H_Pov ∈ M[H_Pov]` are *countable* elementary substructures of `V_{i(λ)+ω}^M`; their collapse `(V_{λ+ω}^V, j ↾ V_{λ+ω}^V)` is merely a *countable* transitive model of `V_{λ+2} ≺ V_{λ+2}` inside `M[H_Pov]` (`λ < ω_1^M`), NOT `V_{λ+ω}^M`. This is completely consistent (already realized in `V_0 ⊨ ZFC + I_1(λ)` by `Q_{<κ}` or `Col(ω, V_{λ+2})`, and internally by collapsing a countable `X ≺ (V_{λ+ω}, j ↾ V_{λ+ω})`).
   - Well-ordering `V_{λ+2}^V` in `M` violates neither `ZFR` in `V` (since the enumeration lies in `M \ V`) nor `ZFR` in `M` (which holds at `i(λ) > κ`, where `M ⊨ ¬WO(P(i(λ)))`).
3. **Hypothetical `P_{<κ}` below `p_μ = {α < μ}` (`λ < μ < κ`, `μ` inaccessible/extendible in `V ⊨ ZFR + λ-DC`):** Pure `ZF` proves *both*
   - `c_μ^{WO} = {τ ⊆ μ ∪ P(λ) : τ ∩ μ ∈ μ ∧ WO(τ ∩ P(λ)) ∧ |τ ∩ P(λ)| < μ}` (close `λ+1` under `F` in `ω` steps alternating `α_{n+1} = sup(cl_F(α_n) ∩ μ) < μ`), and
   - `c_μ^{full} = {τ ⊆ μ ∪ P(λ) : τ ∩ μ ∈ μ ∧ P(λ) ⊆ τ}` (for `μ > ℵ(V_{λ+2})` inaccessible, `F[(α ∪ P(λ))^{<ω}] ∩ μ` is bounded `< μ`)
   are stationary below `p_μ`. Below `c_μ^{WO}`, `i[P(λ)^V] = P(λ)^V` becomes well-orderable of size `< κ` in `M` while `P(λ)^V ⊊ P(λ)^M` (identical to `P_{<κ}` below `p_{λ^+}` under `2^λ ≥ λ^+` in `ZFC`, or `BANNED-27`); below `c_μ^{full}`, `V_{λ+2}^M = V_{λ+2}^V` and `i ↾ V_{λ+2} = id`, already realized by ground-model embeddings `i : V → V` in `ZF_2 + SR`. Neither yields any contradiction.

---

## 3. Path B: Goldberg's Canonical Model `N` (and `N_λ`) Inside `ZF_2 + SR` / `ZFR + λ-DC` or `ZFC` Grounds/Shadows

### 3.1 Direct Definition of `N` Inside `V ⊨ ZF_2 + SR + DC` (or `ZFR + λ-DC`)
- Using well-ordered supports `G_{<κ}^{WO} = {f : P_{ω_1}(α) → Ord | α < κ}`, `<_{GH}` is well-founded under `DC`, so `||f||_κ` and Definition 2.1–2.2 (`C_η`, `N`) are syntactically well-defined.
- **Proof collapse:** Every invariance, supercompactness, determinacy, and universality theorem (`CM` Thms 2.3, 2.5, 2.8, 2.10, 2.13, 2.15, 2.24, 2.29, 2.31, 3.3, 3.7) fails above `λ` at the four `AC` walls of §1.
- **No contradiction even if `N` satisfied ALL of `CM` Thms 2.3–3.10 in `V`:**
  1. *Consistency witness (`N^N = N`):* Over `V_0 ⊨ ZFC` + proper class of extendibles + `I_0(λ)` (`λ > δ_0`, first extendible), Goldberg's `N` satisfies `ZF + DC + AD_ℝ + ω_1 supercompact +` proper class of extendibles `+ I_1(λ) + I_0(λ)` (by Thm 3.10 & Prop 2.4). Inside `N`, the club filter on `P_{ω_1}(α)` is already an ultrafilter, so every `f ∈ G_{<κ}^{WO}` and every `S ⊆ η` in `N` is canonical, giving `N^N = N`.
  2. *No `λ-DC` vs. `AD_ℝ` clash:* Although `AD_ℝ ⊢ ¬ω_1-DC` (no injection `ω_1 → ℝ`), `N ⊆ V` is only `ω`-closed (Prop 2.4) with cover cardinal `δ_0 > ω_1`, so `N` legitimately drops `λ-DC` (just as `N ⊆ V_0 ⊨ ZFC` drops full `AC`) to `DC`.
  3. *No `Thm 3.10` clash with `ZFR`/`SR`:* Under `V ⊨ ZF_2 + SR`, `V_{κ_0} ≺ V` puts the first extendible `δ_0 < κ_0`. If `N` satisfied `δ_0`-cover/approx and Thm 3.8–3.9, `j(δ_0) = δ_0` and `j ↾ H(δ_0^+) = id` would simply restrict `j` to `j ↾ N : N → N`, yielding a model `N ⊨ ZF + DC + AD_ℝ + ω_1 supercompact + ZFR/SR`, with zero known contradiction (and `j ↾ HOD^N` remains external, `BANNED-20`).

### 3.2 Higher-Cardinal Analogue `N_λ` (`P_{λ^+}` / `P_{κ_0}`)
Replacing `P_{ω_1}` by `P_{λ^+}` or `P_{κ_0}` fails *both* choicelessly (Prop. A1 kills Łoś for `Q^{λ^+}_{<κ}`; `P(λ) ↪ P_{λ^+}(P(λ))` via singletons keeps supports non-well-orderable; `V_{ν+ω}` still lacks `≺`) *and* even in `ZFC` (there is no `Q^{<μ}_{<κ}` analogue of Woodin's `Q_{<κ}`–`Col(ω,<κ)` properness Thm 2.31, Eisworth–Roitman countable-distributive properness Thm 2.24, or uB/`AD_ℝ` transfer Thm 2.10 for `μ > ω_1`).

### 3.3 `ZFC` Inner Models and Woodin–Thm-226 Outer Models (Distinct from `BANNED-20`/`27`)
- *Inner `ZFC` model `W ⊆ V` (e.g. `HOD`):* By Kunen in `W ⊨ ZFC`, `j ↾ V_{λ+2}^W ∉ W`, so `j ↾ W` is external and `CM` Thm 3.3/3.9 cannot transfer `rBC`/`ZFR` into `N^W` (only `≤ I_1` embeddings in `W` transfer, which are `ZFC + I_0(λ)`-consistent).
- *Outer `ZFC` model `W ⊇ V` via Woodin's class collapse forcing (`[24, Thm 226]`, used in `CM` Thm 3.11 & Aguilera–Bagaria–Lücke `2411.11568`):* Over `V ⊨ ZF_2 + SR + DC`, Woodin's weakly homogeneous class iteration produces `W ⊨ ZFC` + proper class of extendibles + ultraexacting cardinals (with `HOD^W ⊆ V`), destroying `j : V → V`. Constructing `N^W ⊆ W` transfers `W`'s extendibles and ultraexacting cardinals (`crit > δ_0^W`) down to `N^W` without contradiction: `V` and `N^W` are simply two distinct choiceless inner models of `W`, and `CM` **Theorem 3.11** uses `N` → Woodin `[24, Thm 226]` to **refute Woodin's HOD Conjecture** from a proper class of extendibles—*removing* rather than creating the HOD-conjecture obstruction against `ZFR`/`SR`/ultraexacting cardinals.

## 4. Final Verdict

**CLEANLY DEAD.** Neither choiceless stationary towers (`Q_{<κ}`, `P_{<κ}`, `Q^{λ^+}_{<κ}`), nor Poveda's forcing (`2612.36019`), nor Goldberg's canonical model `N` (`CanonicalModel.pdf`, or `N_λ`, or `W → N^W`) yields any contradiction with `ZFR + λ-DC`, `ZF_2 + SR`, or `ZF + DC + rBC(λ) +` proper class of supercompacts/extendibles.
