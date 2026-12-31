# Wave 46 Gen-134 — Role A (`LW-410`, `v2.29.0-gen134`)

**Campaign 4 Phase 2 Round 4 Culmination · 410th Structural Lemma & 210th Lean Module Milestone!**
**Top-Ceiling C (`ZF + rBC(δ) (+ DC_ω)` + `cf^V(δ) > ω`)**
**Lean Module:** `lean/standalone_cores/Wave46Gen134Cores.lean` (`namespace Wave46Gen134`, standalone zero imports, `342` lines, `15,713` B)
**Verification:** `lean -DwarningAsError=true` exit `0`, `leanchecker` exit `0`, `Lean.collectAxioms` `map1: checked=68, bad=0`, `map2: checked=0, bad=0`, `AUDIT_EXIT=0`, `NO_FORBIDDEN_TOKENS`

## 1. Main Theorems Proved (`t1_*`)

### 1.1 Pure-`ZF` Canonical Finite-Set Ordinal Maximum & Zero-`DC_ω` Countable-Digit-Union Boundedness
- `t1_listSup`, `t1_listSup_lt_delta`, `t1_le_listSup_of_mem`: Using the canonical total `ZF` binary union operation `maxOp : Ord → Ord → Ord` (`α ∪ β`) with `a ≤ maxOp a b`, `b ≤ maxOp a b`, and `a < δ ∧ b < δ ⇒ maxOp a b < δ`, any finite list `L` of sub-`δ` ordinals has a canonical upper bound `< δ` (zero `DC_ω`, zero classical decidability of `<`).
- `t1_cofGtOmega_bounds_countable_finite_lists`: Under `CofGtOmega δ`, any countable sequence `digits : Nat → List Ord` with all entries `< δ` admits a single uniform bound `η_star < δ` such that `∀ k c, List.Mem c (digits k) → le c η_star`.

### 1.2 Base-`δ` Finite-Quotient-Set Pure-`ZF` Refutation (`⊢ False`, Zero `DC_ω`)
- `t1_cfGtOmega_rBC_finite_quotient_set_refutation`: If `γ k = combine (Q k) (ζ k)` (`δ · Q_k + ζ_k` with `ζ_k < δ`) has quotients `Q k` taking values in any finite ordinal list `F_quot : List Ord`, then `CofGtOmega δ` bounds `ζ k ≤ η_star < δ`, `rBC(δ)` finite-tuple ordinal pinning produces `q : Emb` with `η_star < crit(q)` fixing all of `F_quot`, and hence `q` fixes every `combine (Q k) (ζ k)`, contradicting `twoMaps_no_rank_seq_fixing` (`False`, zero `DC_ω`).

### 1.3 Hereditary Base-`δ` Cantor Hull, Sub-`ε_1(h)` Single-Anchor Refutation & Infinite `ε`-Anchor Spectrum
- `t1_CantorTerm` (`set_option genInjectivity false`): Finite-tower hereditary base-`δ` Cantor normal form AST with constructors `digit`, `anchor`, `add`, and `expDelta`, accompanied by `t1_evalTerm`, `t1_termDigits`, and `t1_termAnchors`.
- `t1_term_fixed_of_pin`: Structural induction shows that if `q` fixes `δ`, commutes with `addOp` and `expOp`, fixes all ordinals `≤ η_star`, and fixes all anchors in `F_eps`, then `q` fixes every term whose digits are bounded by `η_star` and whose anchors lie in `F_eps`.
- `t1_cfGtOmega_rBC_finite_anchor_hull_refutation`: No sequence `r_k` subject to `twoMaps_no_rank_seq_fixing` can be represented by hereditary base-`δ` Cantor terms whose digits are `< δ` and whose anchors all lie in a single finite list `F_eps : List Ord`.
- `t1_cfGtOmega_rBC_sub_next_epsilon_refutation`: Specialization to `F_eps = [h]` (spanning `[0, ε_1(h))` where `ε_1(h) = sup_{n<ω} exp_δ^n(h + 1)`), proving `False` (zero `DC_ω`).
- `t1_mandatory_infinite_anchor_spectrum`: For **every** finite list `F_eps : List Ord`, `¬ ∀ k a, List.Mem a (t1_termAnchors (terms k)) → List.Mem a F_eps` — forcing an infinite spectrum of distinct `ε`-anchors above `h`.

## 2. Abstraction Boundary & Unverified Hypotheses

- **Kernel-verified in Lean 4 (`[]`):** All `List.Mem` helpers, `t1_listSup` bounds, countable-finite-list boundedness under `CofGtOmega`, `t1_CantorTerm` induction, the finite-quotient-set refutation, the finite-anchor hull / sub-`ε_1(h)` refutations, and the mandatory infinite anchor spectrum theorem.
- **External `ZF` / set-theoretic inputs (not formalized in this standalone file):**
  1. `rBC(δ)` Hessenberg ordinal-tuple pinning (`∀ finite F ⊆ Ord, ∀ η < δ, ∃ q ∈ E_θ(h, δ), η < crit(q) < δ ∧ ∀ a ∈ F, q(a) = a`).
  2. `cf^V(δ) > ω` (`CofGtOmega δ`) at regular Rank-Berkeley / `1-ext(κ) + TR(κ)` cardinals `δ = κ`.
  3. Commutation of elementary embeddings `q ∈ E_θ(h, δ)` with ordinal addition, base-`δ` exponentiation, and `combine (Q, ζ) = δ · Q + ζ`.
  4. The `twoMaps_no_rank_seq_fixing` barrier for `q ∈ E_θ(h, δ)` on `γ_k` / `r_k`.
