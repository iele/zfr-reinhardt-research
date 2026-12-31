# Wave 43 Gen-124 — Hereditary Successor-Gap Escape, Complete Kunen-Club Non-Amenability, & `W_δ` Bernstein Splitting (`LW-380`, `v2.19.0-gen124`)

**Milestones:** Historic 200th Lean Module & 380th Structural Lemma — Campaign 3 Culmination on Top-Ceiling B (`ZFR + λ-DC`, `δ := (λ^+)^V`).
**Builds on:** `LW-371`..`LW-379` (`Gen-121`–`Gen-123`): `j_m(κ_α) = κ_{j_m(α)}` (`α ≥ ω`), `j_m(e_δ^{(n)}) = e_δ^{(n)}`, and Direct-Limit Successor-Gap Escape `C_κ, F_κ, j_m[δ] ∉ N_δ(j)`.

---

## 1. Hereditary Downward Closure & Complete Kunen-Club Non-Amenability

Let `δ := (λ^+)^V`. Because `δ` is **regular in `V`** (`cf^V(δ) = δ`), in pure `ZF` (zero choice!) every unbounded subset `B ⊆ δ` in `V` has order-type `otp(B) = δ`, and order-type is monotone under inclusion:
$$B \subseteq A \;\Longrightarrow\; \mathrm{otp}(B \cap \kappa_\beta) \le \mathrm{otp}(A \cap \kappa_\beta).$$

### Theorem 1.1 (Hereditary Successor-Gap Escape — `t1_hereditary_successor_gap_escape`)
If `A ⊆ δ` admits cofinally many stages `β < δ` with `otp(A ∩ κ_β) < κ_β`, and `B ⊆ A` is unbounded in `δ` (`otp(B) = δ`), then `B ∉ N_δ(j)`.
- *Proof:* Suppose `B ∈ N_δ(j)`. By direct-limit reflection (`N_δ(j) = dirlim_{α < δ} N_α(j)`), there is `α_0 < δ` such that for every `β ∈ [α_0, δ)`, `otp(B ∩ κ_β) < κ_β ⇒ otp(B) = otp(B ∩ κ_β)`. Pick `β ∈ [α_0, δ)` with `otp(A ∩ κ_β) < κ_β`. Monotonicity gives `otp(B ∩ κ_β) ≤ otp(A ∩ κ_β) < κ_β`, forcing `δ = otp(B) = otp(B ∩ κ_β) < κ_β < δ`, contradiction.

### Theorem 1.2 (Gap Disjointness & Order-Type Bound for `C_m` — `t1_C_m_gap_disjoint_and_otp_bound`)
Fix `m < ω` and define Kunen's fixed-point club `C_m := {θ < δ : j_m(θ) = θ}`. Let `⟨η_ξ : ξ < δ⟩` enumerate `F_κ \ ω` (`j_m(η_ξ) = η_{j_m(ξ)}`). Given any `α_0 < δ`:
1. Set `γ := sup_{r < ω} j_m^r(α_0) < δ` (using `cf^V(δ) = δ > ω`), so `γ ≥ α_0` and `j_m(γ) = γ`.
2. Set `ξ := γ + κ_m ∈ [α_0, δ)` and `η := η_ξ ∈ F_κ \ ω`.
3. Then `j_m(η) = η_{γ + κ_{m+1}} ≥ η_{ξ+1} > κ_{η+1}`.
4. For every `θ ∈ [η, κ_{η+1})`, monotonicity of `j_m` gives `j_m(θ) ≥ j_m(η) > κ_{η+1} > θ`, so `j_m(θ) ≠ θ`. Thus `C_m ∩ [η, κ_{η+1}) = ∅`.
5. Consequently `C_m ∩ κ_{η+1} = C_m ∩ η ⊆ η`, forcing `otp(C_m ∩ κ_{η+1}) ≤ η < η + 1 < κ_{η+1}`.

### Corollary 1.3 (Complete Kunen-Club Non-Amenability — `t1_complete_kunen_club_non_amenability`)
Combining Theorems 1.1 and 1.2: **NO unbounded subset `B ⊆ δ` in `V` contained in `C_m` can belong to `N_δ(j)`.**
This simultaneously excludes:
- `C_m` itself for every `m < ω`,
- `C_∞ := ⋂_{m < ω} C_m`,
- every external `ω`-club sub-intersection of `C_0` and every external FPF fixed-point witness inside `C_m`, and
- (by the same hereditary Lemma 1.1 applied to `Gen-123`) every unbounded subset of `C_κ`, `F_κ`, or `j_m[δ]`.

---

## 2. `j_m`-Invariance & Two-Sided Bernstein-Style Splitting of `W_δ ∈ N_δ(j)`

Inside `M_δ(j) = (N_δ(j), ∈, j_δ) ⊨ ZFR`, the set-level rank embedding `e_δ^{(1)} := j_δ ↾ V_{δ+1}^{N_δ(j)} ∈ N_δ(j)` defines the `N_δ(j)`-normal measure:
$$W_\delta := \{X \in \mathcal{P}(\delta)^{N_\delta(j)} : \delta \in e_\delta^{(1)}(X)\} \in N_\delta(j) \subseteq V.$$

### Theorem 2.1 (`j_m`-Invariance of `W_δ` — `t1_W_delta_jm_invariance`)
From `j_m(e_δ^{(1)}) = e_δ^{(1)}` (`LW-377`), `j_m(δ) = δ`, and elementarity of `j_m : V ≺ V`:
$$X \in W_\delta \iff \bigl(X \in \mathcal{P}(\delta)^{N_\delta(j)} \wedge \delta \in e_\delta^{(1)}(X)\bigr) \iff \bigl(j_m(X) \in \mathcal{P}(\delta)^{N_\delta(j)} \wedge \delta \in e_\delta^{(1)}(j_m(X))\bigr) \iff j_m(X) \in W_\delta.$$
Hence `j_m(W_δ) = W_δ` for **every** `m < ω`.

### Theorem 2.2 (Moved-Half Cofinality — `t1_moved_half_cofinality`)
For every unbounded `X ∈ 𝒫(δ)^{N_δ(j)}` (in particular every `X ∈ W_δ`) and every `m < ω`, the moved half `X \ C_m = {θ ∈ X : j_m(θ) > θ}` is **unbounded in `δ`**.
- *Proof:* If `X \ C_m ⊆ α_0 < δ`, then the tail `X \ α_0` belongs to `N_δ(j)`, is unbounded in `δ`, and satisfies `X \ α_0 ⊆ C_m`, contradicting Corollary 1.3.

### Theorem 2.3 (Fixed-Half Cofinality & Two-Sided Bernstein Splitting — `t1_fixed_half_unbounded_of_jm_fixed_omega_closed`, `t1_two_sided_bernstein_splitting`)
For every `j_m`-invariant, `ω`-closed, unbounded `X ∈ 𝒫(δ)^{N_δ(j)}` (e.g., every `j_m`-fixed club in `N_δ(j)`, which automatically lies in `W_δ` by normality of `W_δ`):
1. **Fixed half unbounded:** Given `α_0 < δ`, pick `x_0 ∈ X` with `x_0 ≥ α_0`. Then `s := sup_{r < ω} j_m^r(x_0) < δ` (by `cf^V(δ) = δ > ω`) lies in `X ∩ C_m` with `s ≥ α_0`.
2. **Moved half unbounded:** By Theorem 2.2, `X \ C_m` is unbounded in `δ`.
3. **Fixed half escapes:** `X ∩ C_m ∉ N_δ(j)` by Corollary 1.3.
4. **Moved half escapes:** If `X \ C_m ∈ N_δ(j)`, then by Boolean-difference closure of `N_δ(j)`, `X \ (X \ C_m) = X ∩ C_m ∈ N_δ(j)`, contradicting (3).

Thus `C_m` splits every `j_m`-fixed `ω`-closed unbounded `X ∈ N_δ(j)` into **two disjoint order-type-`δ` Bernstein halves `X ∩ C_m` and `X \ C_m`, neither of which lies in `N_δ(j)`**.

---

## 3. Campaign 3 Synthesis Verdict (`ZFR + λ-DC`)

Campaign 3 (`LW-371`..`LW-380`) establishes a sharp structural barrier around Top-Ceiling B (`ZFR + λ-DC`):
- **What is sealed:** No internal Kunen-style `ω`-club or FPF coding argument using `C_m`, `C_∞`, `C_κ`, `F_κ`, `j_m[δ]`, or any unbounded subset thereof can be executed inside `N_δ(j)`. Moreover, `W_δ ∈ N_δ(j)` is universally `j_m`-invariant yet strictly **blind** to `C_m`: every `j_m`-fixed `ω`-closed set in `W_δ` is Bernstein-split by `C_m` into two cofinal pieces outside `N_δ(j)`.
- **What remains open:** Any genuine pure-`ZFR + λ-DC` inconsistency must bypass `N_δ(j)`-internal ultrafilter arguments and operate **externally in `V`** on the gap between `𝒫(δ)^V \ N_δ(j)` and the `j_m`-fixed normal measure `W_δ ∈ N_δ(j)` (e.g., leveraging `λ-DC` directly across the `V`-side sets `C_m`, `F_κ`, or `j_m[δ]` rather than pulling them into `N_δ(j)`).

---

## 4. Verification Ledger (`Wave43Gen124Cores.lean`, Lean 4.36.0)
| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen124RoleACores.olean Gen124RoleACores.lean` | `COMPILE_EXIT=0` |
| `LEAN_PATH=".:$LEAN_PATH" leanchecker Gen124RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`CoreM`, `Wave43Gen124.*`) | `map1: checked=14, bad=0`, `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |

### Abstraction Boundary
- `Wave43Gen124Cores.lean` proves the pure polymorphic order-theoretic, filter-theoretic, and Boolean-closure proof skeletons with zero imports and strictly `[]` axioms (including explicit decidability hypothesis `hDecC : ∀ θ, C_m θ ∨ ¬ C_m θ` instead of `Classical`).
- The concrete `ZFR + λ-DC` model, Schlutzenberg's tower `⟨M_α(j) : α ≤ δ⟩`, regularity `cf^V(δ) = δ > ω`, `j_m(e_δ^{(1)}) = e_δ^{(1)}` (from `LW-377`), and Mostowski collapse absoluteness remain external to the standalone zero-import Lean kernel file.
