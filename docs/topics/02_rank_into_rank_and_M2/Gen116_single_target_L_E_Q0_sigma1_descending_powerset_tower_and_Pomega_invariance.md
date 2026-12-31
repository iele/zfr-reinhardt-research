# Wave 41 Gen-116 — Role A Deep-Drill Report (`v2.11.0-gen116`)

- **Target**: Pure-`ZF` `Σ_1 / Σ_2-V_{λ+3}` cliff in constructible single-parameter adjunctions `W = L(E)[Q_0]` (`E = V_{λ+2}^W`, `Q_0 ∈ V_{λ+3}^W`, zero `AC`, zero `DC_E`).
- **Companion Lean Kernel**: `Gen116RoleACores.lean` (`namespace Wave41Gen116`, zero imports, strictly `[]` axioms).

## 1. Context: Why `LW-66` Part (1) Vacuously Collapses
- `LW-66` Part (1) assumed `∃ c_0 ∈ V_{λ+3}^W (WF(c_0) ∧ ∀ X ∈ V_{λ+3}^W, X ∈ M(c_0))` without `DC_E`.
- In `ZF`, any `c_0 ∈ V_{λ+3}^W` induces a choice-free surjection `π : E ↠ M(c_0)` (e.g., via term evaluation over `L_γ(E)[Q_0]` for `γ < Θ^W(E)`). Cantor diagonalization `D = {e ∈ E : e ∉ π(e)} ∈ V_{λ+3}^W \ M(c_0)` refutes `hBounded` outright (`⊢ False`) in every `ZF` model, forcing `η^*(W) ≥ Θ^W(E)`.

## 2. Attack A1 — Descending Tower `W_n = L(E)[Q_n]`, `P_n = V_{λ+3}^{W_n}`, `P_ω = ⋂_n P_n` (Bare `Σ_1-V_{λ+3}`, Zero `DC_E`)
Setup: `U^* = {A ∈ V_{λ+3}^W : s^* ∈ k^+(A)}` yields the well-founded internal ultrapower `j_{U^*} : W ≺ M^* = L(E)[Q_1]` (`Q_1 = k^+(Q_0)`) with `j_{U^*} ↾ V_{λ+3}^W = k^+`, `j_{U^*}(E) = E`, `V_{λ+2}^{M^*} = E`, and `Q_0 ∈ V_{λ+3}^W \ M^*`. Set `k_1^+ := j_{U^*}(k^+)`, `Q_n := (k^+)^n(Q_0)`, `W_n := L(E)[Q_n]`, `P_n := V_{λ+3}^{W_n} = V_{λ+3}^W ∩ W_n`, `P_ω := ⋂_{n<ω} P_n`, and `S_n := P_n \ P_{n+1}`.

1. **Exact shift recursion**: By elementarity of `j_{U^*}`, `k_1^+(k^+(X)) = j_{U^*}(k^+(X)) = k^+(k^+(X))` for all `X ∈ V_{λ+3}^W`. By induction on `n`, `(k_1^+)^n(Q_1) = (k^+)^{n+1}(Q_0) = Q_{n+1}` (`t1_k1_iter_matches_kplus_shift`).
2. **Equivariance & antitone tower**: Since `j_{U^*}(W_n) = W_{n+1}` and `j_{U^*}` fixes `E`, we have `X ∈ P_n ↔ k^+(X) ∈ P_{n+1}` for all `n < ω` and `X ∈ V_{λ+3}^W`. Since `W_1 = M^* ⊆ W_0 = W`, elementarity propagates `W_{n+1} ⊆ W_n`, hence `P_{n+1} ⊆ P_n` and `m ≤ n → P_n ⊆ P_m` (`t1_tower_antitone`).
3. **Strict drop & disjoint shell sequence**: From `Q_0 ∈ P_0 \ P_1` and equivariance, induction yields `Q_n ∈ S_n = P_n \ P_{n+1}` for every `n < ω` (`t1_Q_in_shell`) and `k^+[S_n] ⊆ S_{n+1}` (`t1_kplus_maps_shell_to_succ`). Antitonicity forces the shells `S_n` to be strictly pairwise disjoint (`t1_shells_disjoint`), so `n ↦ Q_n` is injective (`t1_Q_orbit_injective`).
4. **The `ω`-intersection `P_ω` and `j_{U^*}(P_ω) = P_ω`**:
   - Because `⟨Q_n : n < ω⟩ ∈ W` and `(V_{λ+3}^W, ∈) ∈ W` is a set in `W`, first-order truth over `(V_{λ+3}^W, ∈)` is definable in `W`. Since `X ∈ W_n` is `Σ_2` over `V_{λ+3}^W` (`Φ(X, Q_n, E)`), both the sequence `⟨P_n : n < ω⟩` and `P_ω = ⋂_{n<ω} P_n ∈ V_{λ+4}^W` are sets in `W`.
   - Equivariance plus `P_1 ⊆ P_0` yield `k^+[P_ω] ⊆ P_ω` (`t1_kplus_preserves_Pomega`) and exact shift-invariance `(∀ n, X ∈ P_{n+1}) ↔ X ∈ P_ω` (`t1_Pomega_shift_invariant`). Since `j_{U^*}(ω) = ω` and `j_{U^*}(P_n) = P_{n+1}`, this gives `j_{U^*}(P_ω) = P_ω`, so `P_ω ∈ W_n` for all `n < ω` (hence `P_ω ∈ W_ω := ⋂_n W_n`).
   - Every `Q_n` escapes `P_ω` (`t1_Q_escapes_Pomega`).
5. **Assessment — Does Attack A1 kill `W = L(E)[Q_0]`?**
   - **No immediate contradiction from `j_{U^*}(P_ω) = P_ω` alone.** Clearly `V_{λ+3}^{L(E)} ⊆ P_ω`, and `j_{U^*} ↾ L(E) : L(E) ≺ L(E)` is definable in `W` from `(E, U^*)`, with `k^+ ↾ V_{λ+1}^W = s^* ∈ E ⊆ L(E)`. The sequence `Q_ω = ⟨Q_n : n < ω⟩` does **not** lie in `P_ω` (since `Q_0 = Q_ω(0) ∉ W_1`); its tail `k^+(Q_ω) = ⟨Q_{n+1} : n < ω⟩` lies in `W_1 \ W_2`. Thus `P_ω` can be strictly larger than `V_{λ+3}^{L(E)}` only via elements definable in every `L(E)[Q_n]` (e.g., `j_{U^*}`-fixed points), and `k^+ ↾ P_ω` being in `W` does not force `k^+ ↾ E ∈ W_ω`.

## 3. Attack A2 — `Σ_2-V_{λ+3}` Without `DC_E` (Exact `Π_2`-Shield Diagnosis)
- The constructible-adjunction membership predicate `Φ(X, P, E) ≡ "X ∈ L(E)[P]"` is `Σ_2` over `V_{λ+3}^W` (without `DC_E`).
- Under `k^+ : V_{λ+3}^W ≺_{Σ_2} V_{λ+3}^W`, for any fixed `X, P ∈ V_{λ+3}^W`, `Φ(X, P, E) ↔ Φ(k^+(X), k^+(P), E)` — which is already implied by `j_{U^*} : W ≺ M^*`.
- **Quantifier-complexity barrier (`Π_2` shield)**: For a full sentence or formula with parameters, `Σ_2`-elementarity is equivalent to `Π_2`-elementarity (`¬Σ_2 ≡ Π_2`), preserving all `Σ_2` and `Π_2` properties between `Q_0` and `Q_1 = k^+(Q_0)`. However, the non-exhaustion statement
  $$\psi(P) \equiv \exists X \in V_{\lambda+3}^W,\; X \notin L(E)[P] \equiv \exists X,\; \neg \Phi(X, P, E)$$
  is strictly **`Σ_3`** (`∃∀∃`), and its negation `∀ X ∈ V_{λ+3}^W, X ∈ L(E)[P]` is strictly **`Π_3`**.
- **Verdict**: Bare `Σ_2-V_{λ+3}` without `DC_E` cannot directly transfer `Q_0 ∉ L(E)[Q_1]` into a `Σ_2` contradiction via `Φ(X, P, E)` alone; closing the `Σ_1 / Σ_2` cliff requires either (i) a genuinely `Π_2` / `Σ_2` invariant distinguishing `Q_0` from `Q_1` (not merely `∃ X, X ∉ L(E)[P]`), or (ii) constructing a `W_ω`-internal obstruction that forces `k^+ ↾ E ∈ W_ω` or breaks `Σ_1-V_{λ+3}` on `P_ω`.

## 4. Lean 4 Zero-Axiom Verification (`Gen116RoleACores.lean`)
| # | Theorem | Role |
|---|---|---|
| 1 | `t1_k1_iter_matches_kplus_shift` | `(k_1^+)^n(Q_1) = (k^+)^{n+1}(Q_0) = Q_{n+1}` |
| 2 | `t1_tower_antitone` | `m ≤ n → P_n ⊆ P_m` |
| 3 | `t1_Q_in_shell` | `Q_n ∈ P_n \ P_{n+1}` for all `n < ω` |
| 4 | `t1_kplus_maps_shell_to_succ` | `k^+[S_n] ⊆ S_{n+1}` |
| 5 | `t1_shells_disjoint` | Pairwise disjointness of `S_n = P_n \ P_{n+1}` |
| 6 | `t1_Q_orbit_injective` | `Q_m = Q_n → m = n` |
| 7 | `t1_kplus_preserves_Pomega` | `k^+[P_ω] ⊆ P_ω` |
| 8 | `t1_Pomega_shift_invariant` | `(∀ n, P_{n+1} X) ↔ P_ω X` (`j_{U^*}(P_ω) = P_ω`) |
| 9 | `t1_Q_escapes_Pomega` | `Q_n ∉ P_ω` for all `n < ω` |
| 10 | `t1_gen116_roleA_tower_synthesis` | Master synthesis bundling the tower theorems |

| Check | Result |
|---|---|
| `lean -DwarningAsError=true -o Gen116RoleACores.olean Gen116RoleACores.lean` | `COMPILE_EXIT=0` |
| `leanchecker Gen116RoleACores` | `CHECKER_EXIT=0` |
| `Lean.collectAxioms` (`map₁` / `map₂` for `Wave41Gen116.*`) | `map1: checked=42, bad=0` · `map2: checked=0, bad=0` (`AUDIT_EXIT=0`) |
| Forbidden-token non-comment `grep` | `NO_FORBIDDEN_TOKENS` |
