# Wave 37 Gen-59 — Track 2 Research Note (`LW-186`)

**Title:** Pointwise Cross-Range Disjointness, Exact Range Intersection `ran(ℓ_1) ∩ ran(ℓ_2) = ℓ_1[A(ℓ_1, ℓ_2)]`, Strict Range-Inclusion Antichain Rigidity, Triviality of `G_3(id_{V_{λ+2}})`, & Constructive `𝔽_2`-Linear Boolean 1-Cocycle Cohomology on `F_3(k_0)`  
**Lean 4 Artifact:** `./Gen59Track2Cores.lean` (`namespace Wave37Gen59`, zero imports, zero axioms)  
**Verification:** `lean -DwarningAsError=true` (exit 0), `Lean.collectAxioms` (`TOTAL=12 BAD=0`, all `[]`), `leanchecker Gen59Track2Cores` (exit 0)

---

## 1. The 4-Line Pointwise Cross-Range Rigidity Law

For any two fiber lifts `ℓ_1, ℓ_2 ∈ F_3(k_0)` extending the same `k_0 : V_{λ+2} → V_{λ+2}` (meaning `a ∈ X ↔ k_0(a) ∈ ℓ_i(X)` for all `a ∈ V_{λ+2}`, `X ∈ V_{λ+3}`), with subset extensionality on `V_{λ+3}`:

$$\ell_1(X) = \ell_2(Y) \implies X = Y \;\land\; \ell_1(X) = \ell_2(X).$$

**Proof (4 lines, zero `∈`-induction, zero Choice, not even injectivity of `k_0`):**
For every `a ∈ V_{λ+2}`,
$$a \in X \iff k_0(a) \in \ell_1(X) \iff k_0(a) \in \ell_2(Y) \iff a \in Y.$$
By subset extensionality, `X = Y`, and hence `ℓ_1(X) = ℓ_2(Y) = ℓ_2(X)`.

---

## 2. Summary of the 8 Pure-`ZF` Zero-Axiom Theorems

All 8 theorems are formalized inside `namespace Wave37Gen59` in `Gen59Track2Cores.lean` using only `t2_`-prefixed helpers:

| # | Theorem | Core Content |
|---|---------|--------------|
| 1 | `pointwise_cross_range_collision_forces_equal_inputs_in_fiber_F3_k0` | `ℓ_1(X) = ℓ_2(Y) → X = Y ∧ ℓ_1(X) = ℓ_2(X)` (implies automatic injectivity when `ℓ_1 = ℓ_2`). |
| 2 | `disagreement_witnesses_are_mutually_omitted_from_entire_opposite_lift_ranges` | If `ℓ_1(X) ≠ ℓ_2(X)`, then `ℓ_1(X) ∉ ran(ℓ_2)` and `ℓ_2(X) ∉ ran(ℓ_1)`. |
| 3 | `exact_range_intersection_of_two_fiber_lifts_equals_image_of_agreed_algebra` | `W ∈ ran(ℓ_1) ∩ ran(ℓ_2) ↔ ∃ X, ℓ_1(X) = ℓ_2(X) ∧ ℓ_1(X) = W`. |
| 4 | `one_sided_range_inclusion_antichain_rigidity_on_fiber_F3_k0` | Strict Antichain Theorem: `ran(ℓ_1) ⊆ ran(ℓ_2) → ∀ X, ℓ_1(X) = ℓ_2(X)`. |
| 5 | `identity_base_fiber_automorphism_group_is_trivial_and_no_k0_lift_is_surjective` | (a) Every `σ ∈ F_3(id_{V_{λ+2}})` satisfies `σ = id_{V_{λ+3}}`; (b) whenever `k_0` omits `a_0`, no `ℓ ∈ F_3(k_0)` fixing `∅` can hit `{a_0}`. |
| 6 | `boolean_cocycle_lives_purely_in_nonrange_corona_and_is_complement_invariant` | Using constructive `t2_cocycleDiff X u := ¬ (u ∈ ℓ_1(X) ↔ u ∈ ℓ_2(X))`: every `k_0(b)` is excluded, and `compl (compl X) = X` yields bidirectional complement invariance `t2_cocycleDiff X u ↔ t2_cocycleDiff (compl X) u` with zero excluded middle. |
| 7 | `three_lift_triangle_cochain_subadditivity_and_agreement_transitivity` | Pointwise agreement transitivity, triangle cocycle support law, shift invariance under `ℓ_2(X) = ℓ_3(X)`, and `A(ℓ_1, ℓ_2) ∩ A(ℓ_2, ℓ_3) ⊆ A(ℓ_1, ℓ_3)`. |
| 8 | `uniform_V2_many_mutually_omitted_range_elements_when_two_lifts_differ` | From one disagreement `a_0 ∈ ℓ_1(X_0) \ ℓ_2(X_0)`, the `V_{λ+2}`-indexed family `W(B) = G_fiber(B) ∩ X_*` embeds all of `V_{λ+2}` injectively via `B ↦ ℓ_1(W(B))` into `ran(ℓ_1) \ ran(ℓ_2)`, proving `\|ran(ℓ_1) \ ran(ℓ_2)\| ≥ \|V_{λ+2}\|` (and symmetrically `\|ran(ℓ_2) \ ran(ℓ_1)\| ≥ \|V_{λ+2}\|`). |

---

## 3. Structural Consequences Inside `M_2 = L(V_{λ+3})[P_0]`

- **Strict Antichain of Lift Ranges:** `{ℓ[V_{λ+3}] : ℓ ∈ F_3(k_0)}` is a strict antichain under inclusion `⊆`. No distinct fiber lift can ever have its range contained in another's.
- **Exact Intersection Equals Agreed Image:** `ran(ℓ_1) ∩ ran(ℓ_2) = ℓ_1[A(ℓ_1, ℓ_2)] = ℓ_2[A(ℓ_1, ℓ_2)]`.
- **Full `V_{λ+2}`-Wide Symmetric Range Difference:** Whenever `ℓ_1 ≠ ℓ_2` in `F_3(k_0)`, each lift misses at least `|V_{λ+2}|`-many distinct elements from the other's range.
- **Trivial Base-Identity Fiber:** `G_3(id_{V_{λ+2}}) = {id_{V_{λ+3}}}`.

---

## 4. Verification Log

- **Compile:** `/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true -o Gen59Track2Cores.olean Gen59Track2Cores.lean` → exit 0, no warnings/errors.
- **Axiom Audit (`map₁` + `map₂`):** `Lean.collectAxioms` over all 12 `Wave37Gen59.*` constants → `TOTAL=12 BAD=0` (every constant reports `[]`).
- **Kernel Check:** `PATH=/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH LEAN_PATH=$(pwd) /home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker Gen59Track2Cores` → exit 0.
- **Hygiene Grep:** Zero code occurrences of any forbidden token.
