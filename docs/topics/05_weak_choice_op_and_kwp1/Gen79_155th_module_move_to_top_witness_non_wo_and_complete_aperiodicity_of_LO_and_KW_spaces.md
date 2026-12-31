# Wave 37 Gen-79 — Track 1 (`LW-245`, `v1.74.0-gen79`)

**155th Lean 4 Module & 245+ Live Structural Lemmas Double Milestone**

## Deliverables
- `Gen79Track1Cores.lean` (standalone, zero imports, `namespace Wave37Gen79 ... end Wave37Gen79`)
- `gen79_track1_note.md` (this note)

## Summary of Mathematical Results

### 1. Constructive Move-to-Top Linear-Order Injection `X ↪ LO(X)` & Tagged-Top KW Injection `X ↪ KW_{γ+1}(X)`
- Any strict linear ordering `<_0` on `X` (`irrefl`, `trans`, `trich`) induces **constructive decidable equality** `x = a ∨ x ≠ a` purely from `trich x a` (zero `Classical`, zero `by_cases`).
- For each `a ∈ X`, the move-to-top relation
  $$u <^{(a)} v \iff (u \neq a \land v = a) \;\lor\; (u \neq a \land v \neq a \land u <_0 v)$$
  is proved to be a strict linear ordering on `X` with `a` as its unique maximum (`∀ u, u ≠ a → u <^{(a)} a` and `∀ u, ¬(a <^{(a)} u)`), and relationally injective: `(∀ u v, u <^{(a)} v ↔ u <^{(b)} v) → a = b`.
  This gives `X ↪ LO(X)` and `(LO(X) ≠ ∅ ∧ WO(LO(X))) → WO(X)`.
- Over an extensional `PowerSetModel` on `γ + 1`, the tagged-top family
  $$F^{(a)}(x) = F_0(x) \cup \{\gamma \mid x = a\}$$
  is injective `X ↪ P(γ+1)` for each `a ∈ X`, and `(∀ x, F^{(a)}(x) = F^{(b)}(x)) → a = b`, giving `X ↪ KW_{γ+1}(X)` and `(KW_γ(X) ≠ ∅ ∧ WO(KW_{γ+1}(X))) → WO(X)`.

### 2. Complete Aperiodicity (`∀ m < n < ω, j^m(R) ≠ j^n(R)`) of Every Witness
- Every strict linear ordering on `{0, …, q}` has a **unique minimum** `r_* ≤ q` (constructive induction on `q`, zero `omega`).
- Using the constructive cyclic shift `t1_cycSucc q` (`r ↦ (r + 1) mod (q + 1)` on `{0, …, q}`, zero `propext`), for every `q ≥ 1` no strict linear ordering on `{0, …, q}` is preserved by `t1_cycSucc q`: invariance would force `t1_cycSucc q r_* = r_*`, contradicting `t1_cycSucc q r_* ≠ r_*`.
- Consequently, every `R ∈ LO(V_{λ+2})` and (via the equivariant induced ordering `toLO : KW → LO`) every `F ∈ KW_{k(V_{λ+2})}(V_{λ+2})` satisfies complete aperiodicity:
  $$\forall m < n < \omega,\; j^m(R) \neq j^n(R) \qquad\text{and}\qquad \forall m < n < \omega,\; j^m(F) \neq j^n(F).$$

### 3. Dedekind-Infinitude & Non-Well-Orderability Above `α_WO`
- Every nonempty `j`-invariant subset `F ⊆ LO(V_{λ+2})` is **Dedekind-infinite** (`n ↦ j^n(R₀)` is injective `Nat → LO`) and admits **no `j`-invariant well-ordering** (a `j`-fixed least element contradicts `j(m_min) ≠ m_min`).
- For every `α ≥ α_WO`, monotonicity of `¬WO` along `V_{α_WO} ↪ V_α` combined with move-to-top and tagged-top WO reflection yields `¬WO(V_α) ∧ ¬WO(LO(V_α)) ∧ ¬WO(KW_{γ+1}(V_α))`.

## Public Theorems (`Wave37Gen79`, all `t1_`-prefixed)
1. `t1_move_to_top_is_strict_linear_order`
2. `t1_move_to_top_injective_and_reflects_WO`
3. `t1_tagged_top_kw_injective_and_reflects_WO`
4. `t1_finite_strict_lo_has_unique_min`
5. `t1_cyclic_shift_moves_min_and_aperiodic`
6. `t1_complete_aperiodicity_LO_and_KW`
7. `t1_invariant_subset_dedekind_infinite_no_inv_WO`
8. `t1_non_WO_LO_and_KW_above_alpha_WO`

## Verification Log (Lean `v4.36.0`)
- `/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true Gen79Track1Cores.lean`: **exit `0`** (zero warnings, zero errors)
- `leanchecker Gen79Track1Cores`: **exit `0`**
- `Lean.collectAxioms` audit over both `env.constants.map₁` and `env.constants.map₂`: **`AUDIT DONE: checked=121 bad=0`** (strictly `[]` on every declaration in `Wave37Gen79`)
- Static hygiene scan: **0 forbidden tokens** (caught and eliminated `propext` from `Nat.mod_*` and `Nat.zero_lt_sub_of_lt` by replacing them with constructive `t1_cycSucc` and `t1_zero_lt_sub_of_lt`); `set_option genInjectivity false in` immediately precedes all 3 `inductive` declarations.
