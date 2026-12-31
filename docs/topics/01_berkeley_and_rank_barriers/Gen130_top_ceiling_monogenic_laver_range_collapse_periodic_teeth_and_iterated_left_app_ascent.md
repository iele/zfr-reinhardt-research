# Wave 45 Gen-130 — Monogenic Laver Range-Fixity Collapse, Ordinal-Addition Periodic Teeth & Iterated Left-Application Ascent (`LW-398`, `v2.25.0-gen130`)

**Milestones:** Historic 400th Structural Lemma / 550th Note / 140th Standalone Core Triple Milestone.
**Campaign:** Campaign 4 Round 3 on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`, `A_s^* = {γ_k : k < ω}`).
**Builds on:** `Wave 45 Gen-129` (`LW-395`..`LW-397`: infinite composition-semigroup ceiling `B = t1_teamMaxHorizon F`, Laver preimage-floor & critical-point ejection, and the toy `ω · 2` 2-generator triple `(Q_1, Q_2, Q_1 · Q_2)` with `N(Q_1) = N(Q_2) = 0 < 1 = N(Q_1 · Q_2)`).

---

## 1. Monogenic 1-Generator Laver Range-Fixity Collapse

### Theorem 1.1 (`t1_monogenic_self_app_fix_on_range_iff`)
For any injective `q_0 : Ord → Ord` and its Laver self-application `q_0^sq := q_0 · q_0` (`∀ x, q_0(q_0(x)) = q_0^sq(q_0(x))`), on every point `y = q_0(α) ∈ ran(q_0)`:
$$q_0^{\mathrm{sq}}(q_0(\alpha)) = q_0(\alpha) \iff q_0(\alpha) = \alpha.$$
- *Proof:* `(→)` rewrites `q_0(q_0(α)) = q_0^sq(q_0(α)) = q_0(α)` and cancels `q_0` by injectivity. `(←)` chains `q_0^sq(q_0(α)) = q_0(q_0(α)) = q_0(α)`.

### Corollary 1.2 (`t1_monogenic_horizon_invariant_on_range`)
If `t1_isHorizon q_0 γ N_0` and `γ_{N_0} ∈ ran(q_0)` (`∃ α, q_0(α) = γ_{N_0}`), then **`t1_isHorizon q_0^sq γ N_0`**:
- For `j < N_0`, `q_0(γ_j) = γ_j` gives `q_0^sq(γ_j) = q_0^sq(q_0(γ_j)) = q_0(γ_j) = γ_j`.
- At `N_0`, `q_0^sq(γ_{N_0}) = γ_{N_0}` would force `q_0(α) = α`, hence `α = γ_{N_0}` and `q_0(γ_{N_0}) = γ_{N_0}`, contradiction.

Thus **no** monogenic 1-generator self-application `q_0 · q_0` can jump the horizon on `ran(q_0)`.

---

## 2. Ordinal-Addition Periodic Tooth-Movement Law Above Fixed `δ`

In real `ZF + rBC(δ)`, elementary embeddings preserve ordinal addition (`q(a + b) = q(a) + q(b)`), which is strictly right-monotone (`b_1 < b_2 ⇒ a + b_1 < a + b_2`). This destroys the discrete contiguous fixed-interval trick separating toy `ω · 2` shifts from real rank-into-rank embeddings.

### Theorem 2.1 (`t1_post_delta_crit_tooth_moved`, `t1_no_contiguous_fixed_interval_of_length_gt_crit`)
Whenever `q(δ) = δ` and `c < q(c)` (`c = crit(q) < δ`):
$$q(\delta + c) = q(\delta) + q(c) = \delta + q(c) > \delta + c.$$
Hence `q(δ + c) ≠ δ + c`, refuting any contiguous fixed interval `[δ, β]` with `δ + c ≤ β`.

### Corollary 2.2 (`t1_periodic_delta_blocks_moved_teeth`)
Defining `t1_mulOrd add zero δ m` (`δ · 0 = zero`, `δ · (m+1) = δ · m + δ`), if `q(0) = 0` and `q(δ) = δ`, then by induction on `m < ω`:
$$q(\delta \cdot m) = \delta \cdot m \quad\wedge\quad \delta \cdot m + c < q(\delta \cdot m + c).$$
Every `δ`-block `[δ · m, δ · (m+1))` contains a strictly moved tooth `δ · m + c`.

---

## 3. Iterated Left-Application Critical-Point Ascent & Simultaneous Preimages

Let `W : Nat → Ord → Ord` be the iterated left-application orbit `W(0) = q_2`, `q_1(W(r, x)) = W(r+1, q_1(x))` with `crit(W(r+1)) = q_1(crit(W(r)))`.

### Theorem 3.1 (`t1_iter_left_app_crit_ascent`)
1. `∀ r < ω, crit(W(r)) = q_1^r(crit(W(0)))`.
2. Whenever `∀ r < ω, crit(W(r)) < q_1(crit(W(r)))`, the critical points strictly ascend: `∀ r < ω, crit(W(r)) < crit(W(r+1))`.

### Theorem 3.2 (`t1_iter_left_app_fix_iff`, `t1_iter_left_app_simultaneous_preimages`)
For injective `q_1`, induction on `r < ω` gives:
$$W(r, q_1^r(\alpha)) = q_1^r(\alpha) \iff q_2(\alpha) = \alpha.$$
Consequently, for `W(r)` to fix any finite list of distinct target ordinals `γ_0, ..., γ_m ∈ ran(q_1^r)`, `Fix(q_2)` must **already** contain `m + 1` pairwise distinct preimages `α_0, ..., α_m` with `q_1^r(α_j) = γ_j`.

---

## 4. Verification Ledger (`Wave45Gen130Cores.lean`, Lean 4.36.0)
| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen130RoleACores.olean Gen130RoleACores.lean` | `COMPILE_EXIT=0` |
| `LEAN_PATH=".:$LEAN_PATH" leanchecker Gen130RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`CoreM`, `Wave45Gen130.*`) | `map1: checked=22, bad=0`, `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |

Temporary `Gen130RoleACores.olean` is removed after verification per instructions.

### Abstraction Boundary
- `Wave45Gen130Cores.lean` formalizes the pure polymorphic monogenic self-application, ordinal-addition tooth-movement, and iterated left-application ascent/preimage skeletons over an arbitrary `Ord : Type` with zero imports and strictly `[]` axioms.
- Real set-theoretic embeddings `q : V_τ ≺ V_τ`, preservation of ordinal addition, Laver's left-application identity, and `crit(W(r+1)) = q_1(crit(W(r)))` remain external to this standalone zero-import Lean kernel file.
