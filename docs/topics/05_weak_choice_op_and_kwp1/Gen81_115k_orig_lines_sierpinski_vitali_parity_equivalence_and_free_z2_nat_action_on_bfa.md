# Wave 37 Gen-81 — Track 1 Note (`LW-251`, `v1.76.0-gen81`)

**Target**: Constructive Sierpiński–Vitali Bit-Flip Parity Equivalence (`BFA(P(W)) ⟺ AC_2(D_W)`), Infinite-Column Injection (`P(Nat) ↪ P(Nat)/E_0`, `P(P(λ)) ↪ BFA(P(λ))`), and Free `(ℤ/2ℤ) × ℕ` Action on Bit-Flip-Anticoherent Parity Characters Under `ZFR` & `KM + TR` (MO `#512602`).

**Lean File**: `Gen81Track1Cores.lean` (859 lines, standalone `namespace Wave37Gen81 ... end Wave37Gen81`, **0 imports**, **0 axioms (`[]`)**).

---

## 1. The 8 `t1_`-Prefixed Public Theorems

| # | Public Theorem | Mathematical Content |
|---|---|---|
| 1 | `Wave37Gen81.t1_bfa_iff_ac2_parity` | Constructive equivalence `Nonempty (BFAChar M) ↔ Nonempty (AC2HalfSelector M)` via `t1_bfa_to_ac2` and `t1_ac2_to_bfa`, with pointwise round-trip equalities on every `S : PW` (zero `Classical`, `by_cases`, `funext`, `propext`). |
| 2 | `Wave37Gen81.t1_twist_injective_into_bfa` | Given base character `χ₀ : BFAChar M`, twisting by `E_0`-invariant `Bool`-predicates (`t1_twist χ₀ φ S = t1_bxor (χ₀ S) (φ S)`) maps distinct `φ₁, φ₂` injectively into `BFAChar M` (both pointwise cancellation and lifted disagreement witness `∃ S, ...`). |
| 3 | `Wave37Gen81.t1_max_square_pair_injective` | Zero-`omega` constructive injectivity of max-square pairing `t1_pair : Nat → Nat → Nat` (`k < m ↦ m² + k`, `m ≤ k ↦ k² + k + m`), proved via exact square-shell bounds `M² ≤ t1_pair m k < (M + 1)²` and manual `t1_nat_add_left_cancel`. |
| 4 | `Wave37Gen81.t1_colset_infinite_disagreement_and_not_e0` | Column-set map `t1_colSet A = {t1_pair m k | A m = true}` gives constructive `P(Nat) ↪ P(Nat)/E_0`: if `A m₀ = true` and `B m₀ = false`, then for every `Bmax : Nat` there exists `n = t1_pair m₀ (Bmax + 1) > Bmax` with `t1_colSet A n ∧ ¬ t1_colSet B n`, hence `¬ t1_BoundedDiff (t1_colSet A) (t1_colSet B)`. |
| 5 | `Wave37Gen81.t1_v_lambda2_embeds_into_bfa` | Given `χ₀ : BFAChar M` and a scale-`λ` column encoding `ScaleLambdaEncoding Lam PW M`, `F ↦ t1_twist χ₀ (E.encode F)` injects `P(P(λ))` (modeled as `PW → Bool`) constructively into `BFA(P(λ))`, pulling back any order/well-ordering on `BFA(P(λ))` to `P(P(λ))`. |
| 6 | `Wave37Gen81.t1_jtilde_preserves_bfa_and_iter` | Over `CriticalShiftModel PW M` (`j empty = empty`, `j (toggle S n) = toggle (j S) (n + 1)`), the pullback `t1_jtilde C χ S = χ (j S)` preserves `BFAChar M`, and its iterate satisfies `(t1_jtilde_iter C n χ).fn S = χ.fn (t1_iter j n S)`. |
| 7 | `Wave37Gen81.t1_jtilde_single_point_disagreement` | For every `χ : BFAChar M` and `q ≥ 1` with `j^q(K_sub q) = toggle (K_sub q) 0`: at `empty`, `(j̃^q χ)(empty) = χ(empty) ≠ bnot (χ(empty))`; at `K_sub q`, `(j̃^q χ)(K_sub q) = bnot (χ(K_sub q)) ≠ χ(K_sub q)`. |
| 8 | `Wave37Gen81.t1_free_z2_nat_action_on_bfa` | Defines the `(ℤ/2ℤ) × ℕ` monoid action `t1_z2_nat_act C ε n χ = bnot^ε (j̃^n χ)` on `BFAChar M`, verifies identity and composition laws pointwise, and proves complete **freeness**: for all `(ε₁, m) ≠ (ε₂, n)` and every `χ`, either `empty` (when `ε₁ ≠ ε₂`) or `K_sub |n - m|` (when `ε₁ = ε₂`, `m ≠ n`, using `j^m(toggle (K_sub q) 0) = toggle (j^m(K_sub q)) m`) separates `(ε₁, m) · χ` from `(ε₂, n) · χ`. |

---

## 2. Proof Notes & Design Choices

- **Constructive `BFA ⟺ AC_2(D_W)` without `funext`/`propext`/`Classical`**:
  - Extensional power-set models `PowerSetModel W PW` are formulated as `inductive` types (no `structure`, with `set_option genInjectivity false in` immediately above all 7 `inductive` declarations).
  - `FiniteDiffParity M p S T` tracks the exact `Bool` parity `p` of finite toggle chains; `t1_bfa_parity_eval` proves `χ(T) = bxor p (χ(S))` by induction.
  - Because `BFAChar M → AC2HalfSelector M` lives in `Type` rather than `Prop`, `t1_bfa_iff_ac2_parity` packages `Nonempty (BFAChar M) ↔ Nonempty (AC2HalfSelector M)` together with both pointwise round-trip equalities, while the constructive maps `t1_bfa_to_ac2` and `t1_ac2_to_bfa` are exposed directly.
- **Scale-`λ` Corollary (`ZFR` / `KM + TR`)**:
  - Theorem 5 reduces non-well-orderability of `BFA(P(λ))` constructively to non-well-orderability of `P(P(λ))` whenever `BFA(P(λ)) ≠ ∅` (implied by `AC_2(D_λ)`, `OP(P(λ)/~_even)`, or `KWP_1(P(λ)/~_even)`), so `¬WO(BFA(P(λ)))` and `ℵ(BFA(P(λ))) ≥ ℵ(V_{λ+2}) > Θ(V_{λ+1}) > λ⁺` follow immediately in set theory from the formalized injection.
- **Free `(ℤ/2ℤ) × ℕ` Action**:
  - For `ε₁ = ε₂` and `m < n`, writing `n = m + q` (`q ≥ 1`) gives `j^{m+q}(K_sub q) = j^m(toggle (K_sub q) 0) = toggle (j^m(K_sub q)) m`, so `χ(j^{m+q}(K_sub q)) = bnot (χ(j^m(K_sub q)))`. Thus no `χ ∈ BFA(P(K))` can be fixed (even up to global sign flip `bnot`) by any nontrivial shift `j^q` (`q ≥ 1`), refuting all `j`-/`S_Laver`-stabilized `BFA(P(K))`, `AC_2(D_K)`, `OP(P(K)/~_even)`, and `KWP_1(P(K)/~_even)` witnesses.

---

## 3. Lean 4 (`v4.36.0`) Verification Summary

- **Compiler check**:
  ```
  /home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true Gen81Track1Cores.lean
  ```
  Result: exit `0`, zero warnings, zero errors.
- **`Lean.collectAxioms` audit** across both `env.constants.map₁` and `env.constants.map₂` (`Wave37Gen81.*`):
  ```
  AUDIT_RESULT: map1_total=194 map1_bad=0 map2_total=0 map2_bad=0 total=194 bad=0
  AUDIT_EXIT=0
  ```
  Every single one of the 194 declarations in `Wave37Gen81.*` has axiom set `[]`.
- **`leanchecker` verification**:
  ```
  leanchecker Gen81Track1Cores
  LEANCHECKER_EXIT=0
  ```
- **Hygiene scan**: Zero imports; zero code occurrences of `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`, or multi-constructor wildcard matches `| _, _ =>`. All 7 `inductive` declarations are immediately preceded by `set_option genInjectivity false in`.
