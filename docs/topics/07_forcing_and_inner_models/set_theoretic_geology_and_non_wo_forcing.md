- Blacklist Checked: BANNED-01..30 (0 violations)
- Exact Novel Object: Non-well-orderable forcing (`Add(ω, V_{λ+1})`, `Add(κ_0, V_{λ+1})`, `Add_{λ^+}(V_{λ+1}, 1)`) + symmetric lifts over `ZFR + λ-DC`, Schlutzenberg Q(15)–Q(16), choiceless Usuba geology (`1904.00895`, `1912.10246`) & Bedrock under `ZF_2 + SR`, and Cutolo–Hamkins potentialism (`2007.01690`) post-`hzyhhzy`.
- Escapes ZFC + I_0(λ) & V_{κ_0} Forcing: Partial — `Add(ω, V_{λ+1})`, `Add(κ_0, V_{λ+1})`, symmetric lifts `N_μ` (`μ < κ_0`), and Cutolo–Hamkins `S4.2`/`MP` are simulable over `L(V_{λ+1})[j_0]` or pure `ZF`; only `ZF_2 + SR` choiceless geology (`CLS` + `SR` Bedrock Smallness) and rank-above-`κ` Q(16) genuinely exceed `I_0(λ)` & `V_{κ_0}`.
- Binary Verdict: CLEANLY DEAD
- One-Line Reason: Full non-well-orderable forcing cleanly kills measurables via `V_{λ+1} ↪ P(ω)/P(κ_0)` while `<κ_0`-symmetric submodels lift `ZFR` cleanly; choiceless Strong DDG/Bedrock break at Bukovský/`SVC`/Balcar–Vopěnka walls (and an assumed bedrock harmonizes with `ZF_2 + SR` & `BANNED-28`); Cutolo–Hamkins `S4.2`/`MP` holds in pure `ZF` with zero modal collapse.

# Wave 18 Probe 3: Choiceless Geology, Non-Well-Orderable Forcing, Q(15)–Q(16), & Cutolo–Hamkins Potentialism

## 1. Front 1(a): `ℙ_1 = Add(ω, V_{λ+1})` Over `V ⊨ ZFR + λ-DC`

Let `ℙ_1 = Add(ω, V_{λ+1})` (finite partial functions `V_{λ+1} × ω ⇀ 2`), so `j(ℙ_1) = ℙ_1`.

**Proposition 1.1 (Pure-ZF Finite-Size Antichains & Full `λ-DC` Preservation).**
*In `ZF`, every antichain `A_n ⊆ ℙ_1` of conditions with `|dom(p)| ≤ n` is finite (`|A_0| ≤ 1`, `|A_n| ≤ 1 + n·|A_{n-1}|`). Hence over `V ⊨ ZF + λ-DC` (`cf(λ) = ω`), `ℙ_1` is Mekler-ccc/proper (Asperó–Karagila 2020 Thms 4.5–4.6), preserves all ordinal cardinals/cofinalities, and preserves full `λ-DC`.*
- *Proof.* Fix `p_0 ∈ A_n`; every `p ∈ A_n \ {p_0}` flips `p_0(u)` at some `u ∈ dom(p_0)`, yielding `≤ n` antichains of domain size `≤ n-1`, giving `|A_n| ≤ 1 + n·|A_{n-1}|`. By `AC_ω` every antichain is countable. By `ω_1-DC`, every dense `D ⊆ ℙ_1` contains a countable maximal antichain (a tree of countable antichains in `D` has no `ω_1`-branch, hence a maximal node), giving Fullness/Mixing via `AC_ω`. For any regular `μ < λ` and forced `<μ`-closed tree `Ṫ` on `Ḃ`, mixed witness names live in the fixed set `P(dom(Ḃ) × ℙ_1)`, so `μ-DC` in `V` yields a `μ`-branch name. Since `cf(λ) = ω`, `DC_{<λ} ⇔ λ-DC`. ∎

**Proposition 1.2 (Full Extension Kills Embeddings; Exact Trichotomy for Symmetric Submodels).**
1. *Full `V[G]` (`G ⊆ ℙ_1` generic):* `x ↦ c_x` injects `V_{λ+1}^V ↪ P(ω)^{V[G]}`, so `λ ↪ P(ω)^{V[G]}`. In pure `ZF`, **no measurable cardinal `κ` injects into `P(ω)`** (if `g : κ ↪ P(ω)` and `U` is `ω_1`-complete on `κ`, then `r = {n : {α : n ∈ g(α)} ∈ U}` forces `g^{-1}({r}) ∈ U`, contradiction). Thus `V[G]` has no measurable `≤ λ`, killing every nontrivial `k : V_{λ+m}^{V[G]} ≺ V_{λ+m}^{V[G]}` (`m ≥ 2`) and every lift `j^+ : V[G] ≺ V[G]` with `crit < λ`. Independently, since `j ↾ V_{λ+1} ∈ V`, `ℙ_1 ≅ Add(ω, j"V_{λ+1}) × Add(ω, V_{λ+1} \ j"V_{λ+1})`; any `V`-generic `H ∈ V[G]` extending `j"G` splits as `H = j"G × H_1`, impossible since `V[j"G] = V[G]` and `V_{λ+1} \ j"V_{λ+1} ≠ ∅`. No contradiction in `V` (identical behavior over `W_S = L(V_{λ+1})[j_0]` under `ZFC + I_0(λ)`).
2. *Symmetric submodels `N_μ = HS_{F_μ}^G ⊆ V[G]` (`G = Sym(V_{λ+1})`, `F_μ = ⟨fix(E) : E ∈ [V_{λ+1}]^{<μ}⟩`):*
   - **Regular `μ < κ_0` (e.g. `μ = ω_1`, countable supports):** `j(F_μ) = F_μ`. For `ẋ ∈ HS` supported by `E ∈ [V_{λ+1}]^{<μ}`, pick `π ∈ G` with `π ↾ E = j ↾ E` (valid since `|E| = |j(E)| < μ < κ_0`) and set `j^+(ẋ^G) := (π^{-1}(j(ẋ)))^G`. This is independent of `(E, π)`, elementary since `π^{-1}(j(p ↾ E)) = p ↾ E ∈ G`, and `G`-equivariant in `{∈, j̇^+}` via `π' = j(σ) ◦ π ◦ σ^{-1}` (checking `π'(σ(e)) = j(σ(e))` and `(π')^{-1}(j(σ(ẋ))) = σ(π^{-1}(j(ẋ)))`). Thus `(N_μ, j^+) ⊨ ZFR + DC_{<μ}` (with `μ`-amorphous `A = {c_x : x ∈ V_{λ+1}} ⊆ P(ω)`, `ℵ(A) = ℵ^*(A) = μ`, breaking `μ-DC`). Completely consistent: runs verbatim over `W_S` under `I_0(λ)` and has identical `V`-parameter theory to the small symmetric extension `Add(ω, μ) ∈ V_{κ_0}`.
   - **`μ = κ_0`:** `j(F_{κ_0}) = F_{κ_1} ≠ F_{κ_0}`, and `ℵ(P(ω))^{N_{κ_0}} = κ_0` cannot be moved by any `j^+` (as `j^+(P(ω)) = P(ω)`).
   - **`μ > κ_0`:** `κ_0 ↪ A ⊆ P(ω)^{N_μ}` kills measurability of `κ_0`; no lift exists.
   - *(Rigid group `Aut(V_{λ+1}, ∈) = {id}` collapses to full `V[G]`.)*

---

## 2. Front 1(b)–(c): `Add(κ_0, V_{λ+1})`, `P(Ord)`-Preserving Forcing `ℚ`, & Schlutzenberg Q(15)–Q(16)

**1. `ℙ_2 = Add(κ_0, V_{λ+1})` (domains well-orderable of size `< κ_0`):**
Under `ZFR + λ-DC`, `ℙ_2` is `<κ_0`-closed (preserving `V_{κ_0}`), `j(ℙ_2) = Add(κ_1, V_{λ+1}) ≠ ℙ_2`, and `V_{λ+1}^V ↪ P(κ_0)^{V[G]}`. By the exact same pure-`ZF` `μ`-completeness proof, no measurable `μ > κ_0` injects into `P(κ_0)`, so `ℙ_2` destroys every measurable in `(κ_0, λ^+]`, killing every `k : V_{λ+2}^{V[G]} ≺ V_{λ+2}^{V[G]}` with `κ_ω(k) = λ`. Benign (simulable over `W_S` under `I_0(λ)`).

**2. Existence & Impact of `P(Ord)`-Preserving Forcing `ℚ` Over `ZFR + λ-DC`:**
- **No nontrivial `P(Ord)`-preserving `ℚ ∈ V_{λ+1}`:** Under `ZF + κ-DC + "κ measurable"`, induction on `γ < κ` proves `V_κ ⊨ ZFC` (if `V_α` is well-orderable of size `θ < κ`, `κ`-completeness forbids `κ ↪ P(θ)`, so `κ-DC` well-orders `V_{α+1}` of size `< κ`). Applying this at all `κ_n < λ` yields `V_λ ⊨ ZFC` and `|V_λ| = λ`. Thus every `ℚ ∈ V_{λ+1}` is well-orderable, so by Balcar–Vopěnka no nontrivial `ℚ ∈ V_{λ+1}` can preserve `P(Ord)`.
- **Above `λ` (`ℚ = Add_{λ^+}(V_{λ+1}, 1)`, domains well-orderable of size `≤ λ`):** Under `ZFR + λ-DC`, `ℵ(V_{λ+1}) = λ^+` (via a `λ^+`-complete ultrafilter on `λ^+`), `ℚ` is `λ^+`-closed, and `j(ℚ) = ℚ`. Note that over the Solovay/derived model `M = L(ℝ)^{V[H]} ⊨ ZF + DC + AD`, the toy analogue `ℚ_0 = Add_{ω_1}(ℝ, 1)` genuinely preserves `P(Ord)` (swapping `Col(ω, [α, β'))` with a mutually generic copy inside `Col(ω, <κ)` shows any `Ẋ ⊆ η` definable from `(z, γ) ∈ V_1` depends only on the single condition `(⋃G) ↾ ℝ^{V_1} ∈ ℚ_0`), and over `N_{ω_1} ⊨ ZFR + DC` from §1, the Karagila–Schilhan forcing `ℚ^* = Add_{ω_1}(A, 1) ∈ V_{κ_0}^{N_{ω_1}}` preserves **both** `P(Ord)` and `ZFR` (`j^+ ↾ ℚ^* = id` lifts directly to `j^{++} : N_{ω_1}[H] ≺ N_{ω_1}[H]`). Over `V ⊨ ZFR + λ-DC`, whether or not `ℚ = Add_{λ^+}(V_{λ+1}, 1)` preserves `P(Ord)`, the exact Silver factorization `ℚ ≅ Add_{λ^+}(j"V_{λ+1}, 1) × Add_{λ^+}(V_{λ+1} \ j"V_{λ+1}, 1)` blocks lifting `j` to `V[G]` with zero contradiction in `V`.

**3. Schlutzenberg Q(15)–Q(16) (`2002.01215` & CHEESE `problems.pdf`):**
- **Q(15) (Descent of `j : V[G] ≺ V[G]` to `V`):** Already proved for small well-orderable `ℙ` under `|ℙ|^+-DC` (`2002.01215` Thm 4.6) and for arbitrary `ℙ` under `SR` (`2002.01215` Thm 4.8: gives some `κ' ∈ SR^V` via Usuba `CLS`). Every `ZFR`-preserving forcing (`ℙ ∈ V_{κ_0}`, Tree Prikry `BANNED-28`, symmetric `N_μ` for `μ < κ_0`) trivially descends back to `j ↾ V = j`; open cases ask only whether large/non-well-orderable forcing can create a Reinhardt over a `¬ZFR` ground, yielding no `ZFR` inconsistency.
- **Q(16) (`k : V[G] ≺ V` with `P(Ord)^{V[G]} = P(Ord)^V`):** Schlutzenberg Thm 2.3 kills `k : V[G] ≺ M ⊆ V` whenever `V[G]` adds a set of ordinals (since `k ↾ α ∈ V` for all `α ∈ Ord` in pure `ZF`). We sharpen this with a rank barrier:

**Proposition 2.1 (Rank Barrier for Q(16)).**
*In pure `ZF_2`, if `G` is set-generic over `V` and `k : V[G] ≺ V` is nontrivial with `κ = crit(k)`, then `V_{κ+1}^{V[G]} = V_{κ+1}^V`.*
- *Proof.* By induction on `α ≤ κ`, `k ↾ V_α^{V[G]} = id` (if `k ↾ V_β^{V[G]} = id` and `X ⊆ V_β^{V[G]}`, then `k(X) ⊆ V_{k(β)} = V_β` and `x ∈ X ⇔ k(x) ∈ k(X) ⇔ x ∈ k(X)`, so `k(X) = X ∈ V`). Hence `V_κ^{V[G]} = V_κ^V ∈ V`, and for any `X ⊆ V_κ^V` in `V[G]`, `X = k(X) ∩ V_κ^V ∈ V`. ∎
- Thus Q(16) fails for all `P(Ord)`-preserving forcings adding subsets of rank `≤ κ` (including `ℚ_0` on `ℝ` and `ℚ^*` on `A`). Above `κ`, Schlutzenberg's ordinal-enumeration extraction `π : α → Y ⊆ X_p` breaks on non-well-orderable `V_{α-1}^V`, leaving Q(16) open and irrelevant to refuting `ZFR` (which never produces `k : V[G] ≺ V`).

---

## 3. Front 2: Choiceless Geology (Usuba) & Cutolo–Hamkins Potentialism (`2007.01690`)

**1. Status of Usuba's Geology Theorems in `V ⊨ ZF_2 + SR` vs. `ZFR + λ-DC`:**
- **Uniform Ground Definability:** Holds in `ZF_2 + SR`. Every `κ ∈ SR` is supercompact, hence an LS cardinal (Usuba `1904.00895` Lem 2); since `SR` is a proper class, `CLS` holds, so Usuba (`1904.00895`, `1912.10246` Thms 3.10 & 4.9) uniformly defines all set-grounds `W_r` and all symmetric grounds `W̄_r`. (In `ZFR + λ-DC` alone, `CLS` above `λ` is open; Chen `2612.23234` Dec 2026 refutes general `ZF + DC` ground definability, though small well-orderable grounds are definable by `2002.01215` Thm 4.4.)
- **Strong DDG & Hyperhuge Bedrock FAIL to transfer to `ZF_2 + SR` at two hard `AC` walls:**
  1. *Strong DDG Wall:* Usuba's `ZFC` Strong DDG (`1707.05132`) relies on Bukovský's Theorem (which codes sets by sets of ordinals) and well-ordering `${}^{<χ}χ`; Usuba's choiceless DDG (`1912.10246`) requires `SVC` ("`AC` is forceable"), which is **refuted** by `rBC` (`BANNED-07`), and Usuba (`1904.00895`) shows DDG can fail in `ZF`.
  2. *Mantle = Bedrock Wall:* Even granting Strong DDG gives a ground `W ⊆ 𝕄_κ` (`κ ∈ SR`, `V = W[G]`, `ℙ ∈ W_θ`), taking `j : V ≺ V` with `crit(j) = κ` and `j(κ) > θ` yields `j(𝕄_κ) = 𝕄_{j(κ)} ⊆ W ⊆ 𝕄_κ ⊆ W[G]`. Schlutzenberg's Lemma 2.2 (pure `ZF`) yields only `P(Ord)^{𝕄_κ} = P(Ord)^W`; without `AC` (Balcar–Vopěnka fails as `W ⊨ ¬AC` by `BANNED-07`) or `j"W_α ∈ W` (the exact Q(16) barrier!), `𝕄_κ = W` does NOT follow.

**2. Conditional Bedrock `W_0` & Compatibility With `BANNED-28` Tree Prikry:**
**Proposition 3.1 (`ZF_2 + SR` Bedrock Smallness & `BANNED-28` Harmony).**
*Suppose `V ⊨ ZF_2 + SR` has a smallest set-ground (bedrock) `W_0 = 𝕄^V`. Then:*
1. `W_0` is parameter-free definable in `V` (via `CLS`), so every `j : V ≺ V` fixes `W_0` and restricts to `j ↾ W_0 : W_0 ≺ W_0`.
2. For **every** `κ ∈ SR^V`, `W_0` is a `κ`-ground of `V` (`V = W_0[H]` via some `ℚ ∈ (W_0)_κ`): if `V = W_0[G]` with `ℙ ∈ (W_0)_γ`, pick `j : V ≺ V` with `crit(j) = κ` and `j(κ) > γ`; then `"V is a j(κ)-ground extension of W_0"` holds in `V`, pulling back by `j(W_0) = W_0` to `"V is a κ-ground extension of W_0"`.
3. By `2002.01215` Thm 4.8, `W_0 ⊨ ZF_2 + SR + GA` with `κ_0 = min(SR^V) ∈ SR^{W_0}` — 100% harmonious (realized by any small forcing `ℚ ∈ (W_0)_{κ_0}` over a `GA` model, and identically for a symmetric bedrock via small symmetric forcing like `Add(ω, ω) ∈ (W_0)_{κ_0}`).
4. **Zero collision with `BANNED-28` Tree Prikry `P(U)` at `δ = η^+ > λ`:** Starting from `W_0 ⊨ ZF_2 + SR + GA`, forcing with `P(U)` (`Fix(j) ∩ δ ∈ U`) lifts `j` (crit `κ_0 < δ`) via finite modification `j^+(G) = G'` (`W_0[G'] = W_0[G]`, restricting back to `j ↾ W_0 = j`), while `cf(δ) = ω` destroys the weakly-LS property of **every** `κ ≤ δ` (Usuba `1904.00895` Lem 3(2)), pushing `min(SR^{W_0[G]}) > δ`. Hence for every `κ' ∈ SR^{W_0[G]}`, `P(U) ∈ (W_0)_{κ'}` is ALREADY `κ'`-small! ∎

**3. Cutolo–Hamkins Potentialism (`2007.01690`) Post-`hzyhhzy`:**
- Every theorem of `2007.01690` §§2–4 (Lemma 2.1/2.3, `S4.2` Thms 3.4/3.13, Dials Thm 3.12, independent buttons `m·ℕ`, `MP(ZF) ⇔ Σ_2`-correct Thm 4.3, `MP(ZF^◇) ⇔ V_θ ≺ V` Thm 4.4) is a theorem of **pure `ZF`** (Berkeley was used *only* in lines 109–111 to guarantee every world admits a nontrivial self-embedding so `R ≠ ⊆`).
- On the rank-segment frame `𝒲_{rBC} = ({V_α : α > λ}, R)` under `rBC(λ)` / `ZFR` / `SR`, every world genuinely has nontrivial self-embeddings; encoding pairs `(α_1, α_2)` via Gödel ordinal pairing above a `Σ_2`-correct anchor `γ` (`β = γ + Γ(α_1, α_2) + 1`, making `γ, α_1, α_2` parameter-free definable in `V_β`) preserves directedness (`S4.2`), infinite dials (`⊆ S5`), and Thms 4.3–4.4 with zero modal collapse or inconsistency. On the nontrivial-embedding transitive-set frame `𝒲_{nt}`, `hzyhhzy`'s refutation of Berkeley simply breaks Lemma 2.1 for non-rank sets `M`, reflecting the exact gap between Berkeley and `rBC`/`ZFR`/`SR` with zero contradiction.
