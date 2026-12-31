# Wave 41 Gen-117 — Role A Deep-Drill Report (`LW-359`, `v2.12.0-gen117`)

- **Target**: Layer-2 deep-drill on `P_ω = ⋂_{n<ω} V_{λ+3}^{W_n}` in `W = L(E)[Q_0]` (`E = V_{λ+2}^W`, `Q_0 ∈ V_{λ+3}^W`, bare `Σ_1-V_{λ+3}`, zero `AC`/`DC_E`).
- **Companion Lean Kernel**: `Gen117RoleACores.lean` (`namespace Wave41Gen117`, zero imports, strictly `[]` axioms).

## 1. Exact Rank-`(λ+3)` Fixed-Point Collapse & `Σ_1 ⇒ Σ_ω` Amplification on `ℒ_ω = L(P_ω)`
1. **Collapse `V_{λ+3}^{ℒ_ω} = P_ω`**:
   - Define `ℒ_ω := L(E ∪ P_ω) = L(P_ω)` (since `E = V_{λ+2}^W ⊆ tc(P_ω)` via singletons `{e} ∈ L_2(E) ⊆ P_ω`).
   - Because `P_ω ∈ W_n = L(E)[Q_n]` for every `n < ω`, `ℒ_ω ⊆ ⋂_{n<ω} W_n`, `V_{λ+2}^{ℒ_ω} = E`, and the monotone closure operator `L_V3 : S ↦ V_{λ+3}^{L(S)}` satisfies `S ⊆ L_V3 S`, monotonicity, and `L_V3 P_n = P_n`.
   - Therefore `P_ω ⊆ L_V3 P_ω ⊆ ⋂_n L_V3 P_n = ⋂_n P_n = P_ω`, proving **`V_{λ+3}^{ℒ_ω} = P_ω`** (`t1_L_Pomega_V3_collapse_eq`), and `k^+` preserves both `P_ω` and its `L_V3`-closure (`t1_j0_restricts_to_L_Pomega`).
2. **`Σ_1 ⇒ Σ_ω` Elementarity Amplification**:
   - Form the **set structure** `𝔄_ω := (E ∪ P_ω ∪ {P_ω}, ∈) ∈ W`. Since `j_{U^*} : W ≺ M^*` is fully `Σ_ω`-elementary, fixes `E` and `P_ω` (`j_{U^*}(𝔄_ω) = 𝔄_ω ∈ M^*`), agrees with `k^+` on `P_ω`, and set-model satisfaction `𝔄_ω ⊨ φ(a⃗)` is `Δ_0`-absolute between transitive `M^* ⊆ W`, we get:
     `W ⊨ (𝔄_ω ⊨ φ(a⃗)) ↔ M^* ⊨ (𝔄_ω ⊨ φ(k^+(a⃗))) ↔ W ⊨ (𝔄_ω ⊨ φ(k^+(a⃗)))`
     for **every** first-order formula `φ` (`t1_sigma1_to_sigma_omega_amplification`).
   - Hence `k^+ ↾ P_ω : V_{λ+3}^{ℒ_ω} ≺_{Σ_ω} V_{λ+3}^{ℒ_ω}` is fully `Σ_ω`-elementary (bypassing the `Σ_3` ban on `V_{λ+3}^W` by restricting to the `j_{U^*}`-fixed core `P_ω`), and `j_0 := j_{U^*} ↾ ℒ_ω : ℒ_ω ≺ ℒ_ω` is a nontrivial elementary self-embedding.

## 2. Non-Canonical Branching `k_0 ≠ s^{*+}` & Measure Exclusion `μ_{k_n} ∉ P_ω`
At `Q_0 = k_0 := k^+ ↾ E ∈ V_{λ+3}^W` (`s^* := k_0 ↾ V_{λ+1}^W ∈ E`):
1. **Non-canonical branching (`t1_noncanonical_branching_k0_ne_sStarPlus`, `t1_pi2_non_injective_at_sStar`)**:
   - The canonical odd-rank lift `s^{*+} : E → E` is definable over `(E, ∈)` from `s^* ∈ E`, so `s^{*+} ∈ V_{λ+3}^{L(E)} ⊆ P_ω ⊆ P_1`.
   - Meanwhile `k_0 ∈ P_0 \ P_1`. Therefore `k_0 ≠ s^{*+}` while both restrict to `s^*` on `V_{λ+1}^W`, proving `π_2` is non-injective at `s^*` under bare `Σ_1-V_{λ+3}`.
2. **Pullback interdefinability & measure exclusion (`t1_measure_recovers_kn_eq`, `t1_measure_in_shell_Sn`, `t1_measure_excluded_from_Pomega`)**:
   - Using `f_B = {(s, y) : s^+(y) ∈ B} ∈ E` (`B ⊆ V_{λ+1}^W`), `y ∈ k_n(B) ↔ f_B^y ∈ μ_{k_n}` makes `k_n` and `(s_n^*, μ_{k_n})` `Δ_0(E)`-interdefinable.
   - Since `s_n^* ∈ E ⊆ P_ω ⊆ P_{n+1}` and `k_n ∈ S_n = P_n \ P_{n+1}`, we obtain `μ_{k_n} ∈ P_n` and `μ_{k_n} ∉ P_{n+1}` (else `recoverK (seedOf n) (μ_{k_n}) = k_n ∈ P_{n+1}`), hence `μ_{k_n} ∈ S_n` and `μ_{k_n} ∉ P_ω` for all `n < ω`.

## 3. Audit of Schlutzenberg `2006.01077` Thm 4.2 / Thm 8.2 on `(ℒ_ω, j_0)`
Let `λ̄ := κ_ω(k^+) ≤ λ` and `M_2^{(ω)} := ℒ_ω[j_0 ↾ V_{λ̄+4}^{ℒ_ω}] ⊆ W`.
- **Trivial case (`λ̄ < λ`)**: Then `V_{λ̄+4}^{ℒ_ω} ⊆ V_{λ+2}^W = E ∈ ℒ_ω`, so `j_0 ↾ V_{λ̄+4}^{ℒ_ω} ∈ E ⊆ ℒ_ω`, giving `M_2^{(ω)} = ℒ_ω` trivially with **no** new consistency strength at `λ̄ + 4`.
- **Non-trivial case (`λ̄ = λ`)**: What holds automatically is that `V_{λ+2}^{ℒ_ω} = V_{λ+2}^W = E`, `ℒ_ω` inherits flat pairing on `E`, `j_0 ↾ V_{λ+4}^{ℒ_ω} ∈ W` is a set-level elementary embedding (since `j_{U^*}` is definable in `W` from `U^* ∈ V_{λ+4}^W`), and `j_0(P_ω) = P_ω`.
- **Exact obstruction / open hypothesis**: Concludings `V_{λ+4}^{M_2^{(ω)}} = V_{λ+4}^{ℒ_ω}` and `M_2^{(ω)} ⊨ ZF + (V_{λ+4} ≺ V_{λ+4})` from `2006.01077` Thm 4.2 / Thm 8.2 at even `λ + 2` requires checking that `P_ω = V_{λ+3}^{ℒ_ω}` satisfies the required `ω`-sequence / even-rank closure (specifically whether `^ω(V_{λ+2}^W) ⊆ P_ω` and whether `j_0 ↾ P_ω` induces the exact measure `U^* ∩ P_ω` needed for Replacement in `ℒ_ω[j_0 ↾ V_{λ+4}^{ℒ_ω}]`). **Thus Gödel-II refutation of `L(E_0)[k]` / `L(E_1)[k] ⊨ Σ_1-V_{λ+3}` is NOT yet closed** until that `^ω E`-closure / Replacement condition for `M_2^{(ω)}` is verified.

## 4. Lean 4 Zero-Axiom Verification (`Gen117RoleACores.lean`)
| # | Theorem | Role |
|---|---|---|
| 1 | `t1_L_Pomega_V3_collapse_eq` | `V_{λ+3}^{L(P_ω)} = P_ω` |
| 2 | `t1_j0_restricts_to_L_Pomega` | `k^+` preserves `L_V3(P_ω)` |
| 3 | `t1_sigma1_to_sigma_omega_amplification` | `Σ_1 ⇒ Σ_ω` amplification via `j_{U^*}(𝔄_ω) = 𝔄_ω` |
| 4 | `t1_noncanonical_branching_k0_ne_sStarPlus` | `k_0 ≠ s^{*+}` |
| 5 | `t1_pi2_non_injective_at_sStar` | Non-injectivity of `π_2` at `s^*` |
| 6 | `t1_measure_recovers_kn_eq` | `recoverK (seedOf n) (μ_{k_n}) = k_n` |
| 7 | `t1_measure_in_shell_Sn` | `μ_{k_n} ∈ S_n = P_n \ P_{n+1}` |
| 8 | `t1_measure_excluded_from_Pomega` | `μ_{k_n} ∉ P_ω` |
| 9 | `t1_gen117_roleA_amplification_synthesis` | Master synthesis bundling (1)–(8) |

| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen117RoleACores.olean Gen117RoleACores.lean` | `COMPILE_EXIT=0` |
| `leanchecker Gen117RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`map₁` / `map₂` for `Wave41Gen117.*`) | `map1: checked=50, bad=0` · `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |
