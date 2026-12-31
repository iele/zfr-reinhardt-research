# Wave 37 Gen-81 — Track 3 (`LW-253`, `v1.76.0-gen81`) Note

**File:** `Gen81Track3Cores.lean` (696 lines, standalone `namespace Wave37Gen81 ... end Wave37Gen81`, **ZERO imports**)  
**Toolchain:** Lean 4 `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean`)

---

## 1. Summary of Verified Zero-Axiom Formalization (`[]`)

All 3 components of `LW-253` are formalized constructively over zero-`omega`, zero-`Classical`, zero-`funext`, zero-`propext` interfaces:

1. **Constructive Infinite-Column Embeddings & Non-Well-Orderability of Vitali–Fréchet Quotients**
   - Max-square pairing `t3_pair : Nat → Nat → Nat` with shell `t3_shell m k = max(m, k)`:
     - On `m ≤ k`: `t3_pair m k = k * k + m` (covers `[k^2, k^2 + k]`).
     - On `k < m`: `t3_pair m k = m * m + m + 1 + k` (covers `[m^2 + m + 1, m^2 + 2m]`).
     - Proved `t3_pair_inj` and `t3_pair_ge_right` (`k ≤ t3_pair m k`) without `omega`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, or core `Nat.mul_add`/`Nat.add_mul` (which were replaced by pure inductive `t3_mul_succ` and `t3_succ_mul` after the `Lean.collectAxioms` audit flagged `propext` inside `Nat.mul_add`/`Nat.add_mul`!).
   - Infinite-column map `t3_colB (A : t3_BSet Nat) (n) := ∃ m k, A m = true ∧ n = t3_pair m k` injects `2^ω` (`Nat → Bool`, extensional equality `t3_BSetEq`) into both `2^ω / E_0` and `2^ω / ~_even` (`t3_EvenCardDiff`, witnessed by an inductive even-length list `t3_EvenList`).
   - Colliding with `¬WO(2^ω)` (Gen-71 `LW-223`, passed as hypothesis `hnonWO_cantor`) via `t3_nonWO_pullback` yields `¬WO(2^ω / E_0) ∧ ¬WO(2^ω / ~_even) ∧ ¬DC_E0`.
   - At scale `λ_0` (parameterized over any type `L` with an injective `p : L → Nat → L` and `t3_RankAvoids p`, derived constructively from any rank/index map `idx : L → Nat` with `k ≤ idx (p x k)`), `t3_colL p` injects `P(L)` into `P(L) / E_fin` in zero `DC`, yielding `¬WO(P(L) / E_fin) ∧ ¬DC_L`.

2. **Constructive Sierpiński–Vitali Twisting `P(2^ω / E_0) ↪ BFA(2^ω)`**
   - Explicit 4-case `t3_bnot` and `t3_bxor` (zero wildcard multi-constructor matches), with `t3_bxor_bnot_left` and `t3_bxor_right_cancel`.
   - Given any single bit-flip-anticoherent character `χ₀` (`t3_Anticoherent χ₀`: respects `t3_EvenCardDiff` and flips under single-bit `t3_flip S n₀`), twisting `t3_twist χ₀ φ S := t3_bxor (χ₀ S) (φ S)` by any `E_0`-invariant Boolean predicate `φ` (`t3_E0InvPred φ`) produces an anticoherent character and is injective on pointwise equality `t3_PredEq`.
   - Pulling back `WO` along the twist embedding yields `t3_NonWO (t3_Set Nat → Bool) t3_PredEq` from any witness `χ₀` and `¬WO(P(2^ω / E_0))` (and uniformly in the same interface at scale `λ_0`).

3. **Constructive Kuratowski–Tarski Weak Dedekind-Infinitude Ladder**
   - `(X ↠ Nat) → (Nat ↪ P(X))` via fibers `t3_fiber g n x := g x = n` (zero `funext`/`propext`/`Classical`).
   - `(Nat ↪ Y) → (Nat ↪ P(Y))` via singletons `t3_singleton h n y := y = h n`, together with an explicit quotient instantiation `n ↦ t3_colB (fun k => t3_le_dec n k)` embedding `Nat ↪ 2^ω / E_0`.

---

## 2. The 8 `t3_`-Prefixed Public Theorems

1. `t3_col_injects_into_E0_quotient`
2. `t3_nonWO_vitali_frechet_quotients_under_goldberg`
3. `t3_scale_lambda0_col_injects_into_Efin_quotient`
4. `t3_nonWO_lambda0_Efin_quotient_zero_DC`
5. `t3_sierpinski_vitali_twist_embeds_E0_powerset_into_BFA`
6. `t3_nonWO_BFA_and_hartogs_explosion_from_witness`
7. `t3_kuratowski_tarski_surjection_to_powerset_injection`
8. `t3_kuratowski_tarski_singleton_lift_and_quotient_ladder`

---

## 3. Verification Audit Results

- `lean -DwarningAsError=true Gen81Track3Cores.lean` → **exit `0`** (zero errors, zero warnings)
- `leanchecker Gen81Track3Cores` → **exit `0`**
- `Lean.collectAxioms` over **BOTH** `env.constants.map₁` and `env.constants.map₂` for all `Wave37Gen81.*` declarations → **`AUDIT_SUMMARY checked=119 bad=0`** (exit `0`, every declaration has axioms `[]`)
- Forbidden-token hygiene grep (`import `, `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `sorry`, `axiom`, `#print axioms`, `| _, _ =>`) → **0 code hits** (3 comment-only occurrences)

---

## 4. Notable Catch During Verification

On the first `Lean.collectAxioms` pass, 8 declarations showed `[propext]`, all traced back to a single root (`t3_succ_sq_eq` calling prelude `Nat.mul_add`/`Nat.add_mul`, plus `rw` inside `t3_pair_lt_succ_shell_sq`/`t3_shell_eq_of_pair_eq`/`t3_colB_mem_iff`). Replacing those with pure inductive `t3_mul_succ`/`t3_succ_mul` and explicit `Eq.subst` dropped `bad` from `8` to `0` (`checked=119 bad=0`).
