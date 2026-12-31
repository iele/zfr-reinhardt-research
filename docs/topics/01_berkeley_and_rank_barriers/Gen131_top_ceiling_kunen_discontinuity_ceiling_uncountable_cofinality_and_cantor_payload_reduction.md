# Wave 46 Gen-131 — Exact Kunen-Discontinuity Ceiling & Uncountable-Cofinality Law for Off-Range Monogenic Laver Self-Application Jumps (`LW-401`, `v2.26.0-gen131`)

**Campaign:** Campaign 4 Phase 2 Round 1 on Top-Ceiling C (`ZF + rBC(λ) + DC_ω`).
**Builds on:** `Wave 45 Gen-130` (`LW-398`..`LW-400`: `Fix(q_0 · q_0) ∩ ran(q_0) = Fix(q_0)` and the discrete off-range jump `γ_0 = 1 ∉ ran(t2_q0)`).

Let `q_0 : Ord → Ord` be strictly monotone and inflationary (`∀ x, x ≤ q_0(x)`), preserving `0` and `succ`, with Laver self-application `q_0^sq := q_0 · q_0`. Suppose `y` is an off-range jump (`q_0(y) ≠ y` and `q_0^sq(y) = y`, hence `y ∉ ran(q_0)`), and let `Θ := min {η : y < q_0(η)}` so `y < q_0(Θ)` and `∀ ξ < Θ, q_0(ξ) ≤ y` (hence `q_0(ξ) < y` by `y ∉ ran(q_0)`).

---

## 1. Strict Limit-Ordinality of the Discontinuity Ceiling `Θ`

### Theorem 1.1 (`t1_lt_of_below_ceiling`, `t1_discontinuity_ceiling_not_zero`, `t1_discontinuity_ceiling_not_succ`)
1. **Strictness below `Θ`:** Since `y ∉ ran(q_0)`, `q_0(ξ) ≤ y` sharpens to `q_0(ξ) < y` for all `ξ < Θ`.
2. **`Θ ≠ 0`:** If `Θ = 0`, then `y < q_0(0) = 0 ≤ y`, contradiction.
3. **`∀ ξ, Θ ≠ succ(ξ)`:** If `Θ = succ(ξ)`, then `ξ < Θ` gives `q_0(ξ) < y`, while `y < q_0(succ(ξ)) = succ(q_0(ξ))` gives `y ≤ q_0(ξ)`, contradiction.

Therefore `Θ` is a **limit ordinal**.

---

## 2. Cofinal `q_0`-Fixed-Point Accumulation & Kunen-Jump Sandwich

### Theorem 2.1 (`t1_cofinal_fixed_points_below_ceiling`)
In `ZF`, `y ∈ Fix(q_0 · q_0) ∩ q_0(Θ) = q_0(Fix(q_0) ∩ Θ)`. Hence if `Fix(q_0) ∩ Θ` were bounded below `Θ` by some `η_0 < Θ`, elementarity would force `y ≤ q_0(η_0)`, contradicting `q_0(η_0) < y`. Therefore `Fix(q_0) ∩ Θ` is **strictly cofinal in `Θ`**:
$$\forall \eta_0 < \Theta,\; \exists \zeta \in [\eta_0, \Theta),\; q_0(\zeta) = \zeta.$$

### Corollary 2.2 (`t1_ceiling_kunen_sandwich`)
For every `ξ < Θ`, pick a fixed point `ζ ∈ [ξ, Θ)` with `q_0(ζ) = ζ`. Then `ξ ≤ ζ = q_0(ζ) < y`. By least-upper-boundness of the limit ordinal `Θ`:
$$\Theta \;\le\; y \;<\; q_0(\Theta) \qquad (\text{hence } \Theta < q_0(\Theta)).$$
Thus `Θ` itself is **strictly moved by `q_0`** despite cofinal `q_0`-fixed points accumulating below `Θ`.

---

## 3. Sub-Critical / `ω`-Cofinality Exclusion at `Θ`

### Theorem 3.1 (`t1_no_subcrit_cofinal_seq_at_ceiling`)
If `Θ` admitted any cofinal sequence `f : Idx → Ord` (`∀ i, f(i) < Θ`) whose image supremum is preserved by `q_0` (`∀ u, (∀ i, q_0(f(i)) ≤ u) → q_0(Θ) ≤ u` — automatic whenever `Idx` represents an ordinal `μ < crit(q_0)`, in particular `μ = ω`), then `∀ i, q_0(f(i)) ≤ y` forces `q_0(Θ) ≤ y`, contradicting `y < q_0(Θ)`.

Hence **`cf^V(Θ) ≥ crit(q_0) > ω`**.

---

## 4. Payload Reduction on `cantorBlock` When `N(q_0) ≥ 1`

### Theorem 4.1 (`t1_cantor_block_jump_reduces_to_payload`)
When `q_0(M) = M`, `q_0^sq(M) = M`, and `q_0, q_0^sq` preserve the injective map `mulAdd_k(ξ) := M · k + ξ`:
$$\bigl(q_0(M \cdot k + \xi_k) \neq M \cdot k + \xi_k \;\wedge\; q_0^{\mathrm{sq}}(M \cdot k + \xi_k) = M \cdot k + \xi_k\bigr) \iff \bigl(q_0(\xi_k) \neq \xi_k \;\wedge\; q_0^{\mathrm{sq}}(\xi_k) = \xi_k\bigr).$$

---

## 5. Verification Ledger (`Wave46Gen131Cores.lean`, Lean 4.36.0)
| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen131RoleACores.olean Gen131RoleACores.lean` | `COMPILE_EXIT=0` |
| `LEAN_PATH=".:$LEAN_PATH" leanchecker Gen131RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`CoreM`, `Wave46Gen131.*`) | `map1: checked=8, bad=0`, `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |

Temporary `Gen131RoleACores.olean` is removed after verification per instructions.

### Abstraction Boundary
- `Wave46Gen131Cores.lean` formalizes the pure polymorphic limit-ordinality, cofinal fixed-point accumulation, Kunen-jump sandwich, sub-critical cofinality exclusion, and `cantorBlock` payload reduction skeletons over an arbitrary `Ord : Type` with zero imports and strictly `[]` axioms (using explicit `hExOrBdd` instead of `Classical`).
- The concrete `ZF + rBC(δ)` embedding `q_0`, elementarity of bounded fixed-point caps `hCapTransfer`, continuity of `q_0` at cofinalities `< crit(q_0)`, and injectivity/preservation of `M · k + ξ` remain external to this standalone zero-import Lean kernel file.
