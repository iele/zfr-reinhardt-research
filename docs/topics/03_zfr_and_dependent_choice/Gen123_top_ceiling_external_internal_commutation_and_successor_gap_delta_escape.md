# Wave 43 Gen-123 — External–Internal Two-Embedding Commutation & Rank-`(δ+1)` Direct-Limit Successor-Gap Escape (`LW-377`, `v2.18.0-gen123`)

**Target Repo Path:** `docs/topics/03_zfr_and_dependent_choice/zfr_lambda_dc_commutation_and_delta_escape.md`
**Context:** Top-Ceiling B (`ZFR + λ-DC`, sitting one successor cardinal below `ZFR + λ^+-DC ⊢ False`). Directly builds on `LW-371`..`LW-376` (`Gen-121`–`Gen-122`): shifted finite law `j_m(κ_α) = κ_{1 + j_m(α)}`, infinite-index exact commutation `j_m(κ_α) = κ_{j_m(α)}` (`α ≥ ω`), universal `j_m`-invariance `j_m(η_0) = η_0`, and `U_ρ`-measure-1 unshifted `j_m ↾ N_η(j) : N_η(j) ≺ N_η(j)`.

---

## 1. Lower-Fixes-Higher External–Internal Commutation & Set-Restriction Fixity

Let `⟨M_α(j) : α ≤ δ⟩` be Schlutzenberg's transfinite iterate tower with `M_α(j) = (N_α(j), ∈, j_α)`, `κ_α := crit(j_α)`, and `δ := (λ^+)^V`. Fix `m < ω` and an infinite `j_m`-fixed stage `τ ≥ ω` (`j_m(τ) = τ`), in particular:
- `τ ∈ {ω, η_0, δ}` for **all** `m < ω`, and
- `U_ρ`-measure-1 many `η < δ` for `ρ < κ_m`.

### Theorem 1.1 (Pointwise Commutation & Finite-Iterate Commutation)
Assume Class-Shift Elementarity gives `j_m(j_τ) = j_{1 + j_m(τ)}` on `N_τ(j)` and `j_m^+(M_τ(j)) = M_τ(j)`. Since `τ ≥ ω` and `j_m(τ) = τ`, ordinal absorption yields:
$$1 + j_m(\tau) = 1 + \tau = \tau.$$
Therefore, for every `x ∈ N_τ(j)`:
$$j_m(j_\tau(x)) = j_{1 + j_m(\tau)}(j_m(x)) = j_\tau(j_m(x)).$$
By induction on `n < ω`, every finite iterate `j_τ^n` commutes with `e_{m,τ} := j_m ↾ N_τ(j)`:
$$(j_m \upharpoonright N_\tau(j)) \circ j_\tau^n = j_\tau^n \circ (j_m \upharpoonright N_\tau(j)).$$

### Theorem 1.2 (Set-Level Rank-Embedding Fixity `j_m(e_τ^{(n)}) = e_τ^{(n)}`)
Using `j_m(κ_τ) = κ_{j_m(τ)} = κ_τ` (from `LW-374`), for every `n < ω`:
$$j_m\!\left(V_{\kappa_\tau + n}^{N_\tau(j)}\right) = V_{j_m(\kappa_\tau) + n}^{j_m(N_\tau(j))} = V_{\kappa_\tau + n}^{N_\tau(j)}.$$
Setting `e_τ^{(n)} := j_τ ↾ V_{κ_τ + n}^{N_τ(j)} ∈ N_τ(j) ⊆ V`, elementarity of `j_m` together with `j_m(j_τ) = j_τ` gives:
$$j_m\!\left(e_\tau^{(n)}\right) = j_m(j_\tau) \upharpoonright j_m\!\left(V_{\kappa_\tau + n}^{N_\tau(j)}\right) = j_\tau \upharpoonright V_{\kappa_\tau + n}^{N_\tau(j)} = e_\tau^{(n)}.$$

**Lean formalization:** `t1_iterEndo`, `t1_external_internal_commutation`, `t1_set_restriction_fixity` (`Wave43Gen123Cores.lean`).

---

## 2. Backward Collision with `BANNED-75` Thm 1.1(1)

In `sharp_anti_commutation_and_free_orbits.md` Thm 1.1(1) (`BANNED-75`), any nontrivial embedding `j_0 : V ≺ V` with `crit(j_0) < crit(e)` fails to fix a set-level rank embedding `e` on `V_{crit(e)+1}` once `V_{crit(e)+1}` and `V_{crit(e)+2}` agree with `V`.

Applying Theorem 1.2 at `m = 0, n = 1` gives `j_0(e_τ^{(1)}) = e_τ^{(1)}`. Colliding this backward against `BANNED-75` Thm 1.1(1) immediately refutes:
$$\neg\Big(V_{\kappa_\tau + 1}^{N_\tau(j)} = V_{\kappa_\tau + 1}^V \;\wedge\; V_{\kappa_\tau + 2}^{N_\tau(j)} = V_{\kappa_\tau + 2}^V\Big).$$

**Lean formalization:** `t1_backward_collision_banned75` (`Wave43Gen123Cores.lean`).

---

## 3. Direct-Limit Successor-Gap Order-Type Escape Criterion (`𝒫(δ)^{N_δ(j)} ⊊ 𝒫(δ)^V`)

At `τ = ω`, `otp({κ_n}) = ω < λ`, and at `τ = η_0` under `cf(λ) = ω`, small cofinality witnesses lie below `η_0`. At `τ = δ = (λ^+)^V`, however, `δ = κ_δ` is **regular in `V`**, so small-cofinality witnesses vanish. We instead obtain a strictly sharper **rank-`(δ+1)` drop** in pure `ZF` (zero choice!) via the direct-limit successor-gap criterion.

### Lemma 3.1 (Direct-Limit Reflection of Order-Types)
Let `X ∈ 𝒫(δ)^{N_δ(j)}`. Because `N_δ(j) = dirlim_{α < δ} N_α(j)`, there exists `α_0 < δ` and `X_0 ∈ N_{α_0}(j)` such that `X = i_{α_0, δ}(X_0)`. For every `β ∈ [α_0, δ)`:
- `crit(i_{β, δ}) = κ_β` and `i_{β, δ}(κ_β) = κ_δ = δ`,
- hence `X = i_{β, δ}(X ∩ κ_β)`.

By Mostowski collapse absoluteness and elementarity of `i_{β, δ}`:
$$\mathrm{otp}(X \cap \kappa_\beta) < \kappa_\beta \;\Longrightarrow\; \mathrm{otp}(X) = \mathrm{otp}(i_{\beta, \delta}(X \cap \kappa_\beta)) = i_{\beta, \delta}(\mathrm{otp}(X \cap \kappa_\beta)) = \mathrm{otp}(X \cap \kappa_\beta) < \kappa_\beta < \delta.$$

### Lemma 3.2 (Successor-Gap Inequality)
For any `η ∈ F_κ` (`κ_η = η`), set `β := η + 1 < δ`. Then:
$$\beta = \eta + 1 < j_\eta(\eta) = \kappa_{\eta + 1} = \kappa_\beta = \mathrm{crit}(i_{\beta, \delta}).$$

### Corollary 3.3 (Three Canonical Order-Type-`δ` Subsets Escape `N_δ(j)`)
Each of the following subsets `X ⊆ δ` has `otp(X) = δ` in `V`, so Lemma 3.1 gives `X ∈ 𝒫(δ)^V \ N_δ(j)`:

1. **`C_κ := {κ_α : α < δ} ∈ 𝒫(δ)^V \ N_δ(j)`**:
   For any `α_0 < δ`, pick `η ∈ F_κ` with `η + 1 ∈ [α_0, δ)`. Then `C_κ ∩ κ_{η+1} = {κ_α : α < η + 1}` has order-type `η + 1 < κ_{η+1}`.
2. **`F_κ := {η < δ : κ_η = η} ∈ 𝒫(δ)^V \ N_δ(j)`**:
   Let `⟨η_ξ : ξ < δ⟩` be the increasing enumeration of `F_κ`. Given `α_0 < δ`, pick `ξ < δ` with `η_ξ + 1 ∈ [α_0, δ)`. Then `F_κ ∩ κ_{η_ξ+1}` has order-type `ξ + 1 ≤ η_ξ + 1 < κ_{η_ξ+1}`.
3. **`j_m[δ] ∈ 𝒫(δ)^V \ N_δ(j)` for EVERY `m < ω`**:
   Let `⟨η_ξ : ξ < δ⟩` enumerate `F_κ \ ω`. By `LW-374`, `j_m(F_κ \ ω) = F_κ \ ω`, hence `j_m(η_ξ) = η_{j_m(ξ)}`. Given any `α_0 < δ`:
   - By regularity `cf^V(δ) = δ > ω`, define `γ := sup_{r < ω} j_m^r(α_0) < δ`, so `γ ≥ α_0` and `j_m(γ) = γ`.
   - Set `ξ := γ + κ_m ∈ [α_0, δ)` and `η := η_ξ ∈ F_κ \ ω`.
   - Then `j_m(η) = η_{j_m(γ + κ_m)} = η_{γ + κ_{m+1}} ≥ η_{ξ + 1} > κ_{η + 1}`.
   - Therefore `j_m[δ] ∩ κ_{η+1} = j_m[η]`, whose order-type is `η < η + 1 < κ_{η+1}`.

**Lean formalization:** `t1_successor_gap_beta_lt_kap_beta`, `t1_direct_limit_successor_gap_escape`, `t1_C_kap_escapes_N_delta`, `t1_F_kap_escapes_N_delta`, `t1_jm_range_escapes_N_delta`, `t1_gen123_lw377_master_synthesis` (`Wave43Gen123Cores.lean`).

---

## 4. Residual Throat for `ZFR + λ-DC`

The simultaneous escapes `C_κ, F_κ, j_m[δ] ∉ N_δ(j)` sharply localize what **cannot** happen at the direct-limit rank `(δ+1)` ceiling:
- Because `N_δ(j)` misses the canonical `ω`-club-adjacent coding sets `C_κ`, `F_κ`, and **every** finite-index pointwise image `j_m[δ]`, no Kunen-style `ω`-club or FPF coding argument that assumes `j_m[δ] ∈ 𝒫(δ)^{N_δ(j)}` or `C_κ, F_κ ∈ 𝒫(δ)^{N_δ(j)}` can run **internally** inside `N_δ(j)`.
- Consequently, the surviving open throat on Top-Ceiling B (`ZFR + λ-DC`) is strictly the **external** interaction between `𝒫(δ)^V \ N_δ(j)` (specifically the fixed-point tower `F_κ` and the images `j_m[δ]`) and the `j_m`-fixed rank embeddings `e_δ^{(n)} = j_δ ↾ V_{δ+n}^{N_δ(j)} ∈ N_δ(j)`.

---

## 5. Verification Ledger (`Wave43Gen123Cores.lean`, Lean 4.36.0)
| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen123RoleACores.olean Gen123RoleACores.lean` | `COMPILE_EXIT=0` |
| `LEAN_PATH=".:$LEAN_PATH" leanchecker Gen123RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`CoreM`, `Wave43Gen123.*`) | `map1: checked=19, bad=0`, `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |

### Abstraction Boundary
- `Wave43Gen123Cores.lean` proves the pure polymorphic algebraic, order-theoretic, and contradiction skeletons with zero imports and strictly `[]` axioms.
- Constructing the concrete `ZFR + λ-DC` iterate tower `⟨M_α(j) : α ≤ δ⟩`, proving Class-Shift Elementarity `j_m(j_τ) = j_{1+j_m(τ)}`, deriving `j_m(V_{κ_τ+n}^{N_τ(j)}) = V_{κ_τ+n}^{N_τ(j)}`, verifying `BANNED-75` Thm 1.1(1) in `ZF`, and verifying Mostowski collapse absoluteness / `cf^V(δ) = δ > ω` for `γ = sup_r j_m^r(α_0)` remain external to the standalone Lean kernel file.
