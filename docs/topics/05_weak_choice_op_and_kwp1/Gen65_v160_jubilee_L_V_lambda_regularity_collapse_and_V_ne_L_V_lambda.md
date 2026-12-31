# Wave 37 Gen-65 (`LW-203` — `v1.60.0` & 65th Gen Double Jubilee) — Track 1 Pure-ZF & Lean 4 Research Note

**Deliverables:**
- Lean 4 core file: `./Gen65Track1Cores.lean` (compiled to `./Gen65Track1Cores.olean`)
- Namespace: `Wave37Gen65` (all helper definitions prefixed with `t1_`)
- Toolchain: Lean `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true`)
- Axiom audit: **72 / 72** `Wave37Gen65.*` constants checked via `Lean.collectAxioms` across both `env.constants.map₁` and `env.constants.map₂` — **`bad=0` (all `[]`)**
- Kernel check: `leanchecker Gen65Track1Cores` exited `0` (`COMPILE AND LEANCHECKER OK`)

---

## Helper Definitions (`t1_*`)

| Name | Definition | Role |
|---|---|---|
| `t1_max`, `t1_le_max_left`, `t1_le_max_right` | Structural recursion on `Nat` | Zero-axiom maximum with left/right bounds. |
| `t1_fiberA` | `fun x a => π (xiMin x) a = x` | Least-ordinal first-occurrence fiber of `x ∈ L(V_λ)` in `P(V_λ)`. |
| `t1_lexOrder` | `ltOrd (xiMin x1) (xiMin x2) ∨ (xiMin x1 = xiMin x2 ∧ ltPow ...)` | Lexicographic strict linear order on `L(V_λ)`. |
| `t1_globalKwp1` | `Sum.inl ξ ↦ ξ = xiMin x`, `Sum.inr η ↦ F1 (t1_fiberA ...) η` | Global `KWP₁` injection `LSet ↪ P(Ord0 ⊕ Ord1)`. |
| `t1_inStab` | `∃ M, ∀ m, M ≤ m → actP (e m) p = p` | Persistent Laver stabilizer `𝒮_Laver`. |
| `t1_LTermExt`, `t1_evalLTermExt` | Inductive tree (`genInjectivity false`) & evaluator | Extended constructible hull over `V_λ ∪ λ ∪ {λ} ∪ {S_{κ_r} : r < ω}`. |

---

## The 8 Verified Pure-`ZF` Zero-Axiom Theorems (`LW-203`)

### 1. `canonical_L_V_lambda_surjection_induces_zero_choice_injection_into_ord_times_nonempty_powerset`
Constructively (zero Choice, zero `funext`) proves that the map `x ↦ (xiMin x, t1_fiberA π xiMin x)` sends `L_β(V_λ)` injectively into `Ord × (P(V_λ) \ {∅})`.

### 2. `linear_order_on_powerset_of_V_lambda_induces_global_linear_order_on_every_set_in_L_V_lambda`
**Global-to-Local Collapse of `Set-OP` in `L(V_λ)`:**
Any strict linear order `ltPow` on inhabited subsets of `V_λ` (combined with `(Ord, ltOrd)`) induces a strict linear order `t1_lexOrder` (irreflexive, transitive, connected) on every stage `L_β(V_λ)`.

### 3. `kwp1_injection_on_powerset_of_V_lambda_induces_global_kwp1_on_every_set_in_L_V_lambda`
**Global-to-Local Collapse of `Set-KWP₁` in `L(V_λ)`:**
Any injection `F1 : P(V_λ) ↪ P(Ord1)` induces an injection `t1_globalKwp1 : LSet ↪ P(Ord0 ⊕ Ord1)`.

### 4. `laver_power_stabilization_of_minimal_ordinal_and_base_witness_fixes_constructed_element_in_L_V_lambda`
When the least ordinal `ξ_*` is fixed by `e m` for `m ≥ M1` and the base witness `a_* ∈ V_λ` is fixed for `m ≥ M2`, setting `M := t1_max M1 M2` gives `actL (e M) (π ξ_* a_*) = π ξ_* a_*`.

### 5. `lambda_is_regular_inside_L_V_lambda_under_zfr_no_sub_lambda_sequence_in_L_V_lambda_is_cofinal`
**Regularity of `λ` Inside `L(V_λ)` (`cf^{L(V_λ)}(λ) = λ`):**
If `c = π ξ_* a_* ∈ L(V_λ)` were a cofinal map from `μ < κ_{M1} < λ` into `λ`, taking `M := t1_max M1 M2` fixes `c` and every `η < μ`, hence fixes every value `evalSeq c η < λ`. By `LW-194`/`LW-197`, `e M` has zero fixed points in `[κ_M, λ)`, forcing `evalSeq c η < κ_M` for all `η < μ` — contradicting cofinality at `κ_M < λ`.

### 6. `critical_omega_sequence_of_reinhardt_embedding_is_omitted_from_L_V_lambda`
Specializing Theorem 5 to `μ = ω < κ_0` (`M1 = 0`) proves that the critical sequence `⟨κ_n : n < ω⟩` of a Reinhardt embedding `j` cannot lie in `L(V_λ)`.

### 7. `zfr_unconditionally_proves_V_ne_L_V_lambda_at_rank_lambda_plus_one`
**Unconditional `ZFR ⊢ V ≠ L(V_λ)`:**
Since `K_set ∈ V_{λ+1}` coding `⟨κ_n⟩` is omitted from `L(V_λ)` (Theorem 6), we get `∃ X : V_{λ+1}, ¬ inL_V_lambda X` and `¬ (∀ X : V_{λ+1}, inL_V_lambda X)` unconditionally in `ZFR` (zero `DC`, zero `AC`).

### 8. `extension_of_persistent_laver_stabilizer_to_all_L_lambda_V_lambda_and_all_sub_critical_jump_suprema`
Extends `LW-200` from `L_{κ_0}(V_λ)` to the entire constructible hull over `V_λ ∪ λ ∪ {λ} ∪ {S_{κ_r} : r < ω}`, proving by structural induction on `t1_LTermExt` that every element lies inside `t1_inStab` (`𝒮_Laver`).

---

## Verification Summary

- **Compilation:** `lean -DwarningAsError=true -o Gen65Track1Cores.olean Gen65Track1Cores.lean` — exit `0`.
- **Kernel checker:** `leanchecker Gen65Track1Cores` — exit `0` (`COMPILE AND LEANCHECKER OK`).
- **Axiom check:** `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` — `Checked 72 Wave37Gen65 constants; bad=0`.
- **Hygiene:** Zero imports, zero forbidden constructs/tactics in code.
