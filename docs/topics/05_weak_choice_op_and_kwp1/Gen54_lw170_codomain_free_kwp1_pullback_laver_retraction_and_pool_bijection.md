# Wave 37 Gen-54 Track 1 — `LW-170` (170th Structural Lemma Milestone!)

## Codomain-Free Pullback Dynamics on `Q_λ = P(λ)/E_fin(λ)` & `< crit(j)`-Indexed Candidate Pool Refutation

### Breakthrough Summary
In `LW-167` Theorem 6, pushing a `KWP₁` injection `f : Q_λ → (γ → Bool)` forward along `j` required the fixed-coordinate hypothesis `j(γ) = γ` so that `j(f)` stayed inside `γ → Bool`.

`LW-170` **eliminates `j(γ) = γ` completely** by switching from forward image `f ↦ j(f)` to the pure-`ZF` **pullback operator** `Φ(f) := f ∘ j_Q` (`j_Q := j ↾ Q_λ : Q_λ ↪ Q_λ`):
- For **every** ordinal/type `γ` (moving or fixed), `f_n(x) := f(j_Q^n(x))` remains an injection into the **exact same fixed codomain** `γ → Bool` (Theorem 1).
- On the simultaneous period-2 flip pairs `a, b : Nat → Q` (`a_k ≠ b_k`, `j_Q^{k+1}(a_k) = b_k`), `f_{n_1}` and `f_{n_1 + (k + 1)}` separate constructively at `a_k`, making the entire ω-orbit `n ↦ f ∘ j_Q^n` strictly aperiodic and injective on `Nat` (Theorem 2).
- The exact same pullback preserves strict linear orders (`irrefl`, `trans`, `total`, Theorem 3) and swaps arguments at `(a_k, b_k)` to refute periodicity of every linear-order pullback orbit (Theorem 4).
- Combining forward shift `j_4 := j ↾ LO(Q_λ)` with pullback `Φ` yields a retraction `Φ ∘ j_4 = id` whose idempotent `P := j_4 ∘ Φ` projects onto `ran(j_4)`, making `LO(Q_λ)` constructively Dedekind-infinite (Theorem 5).
- The forward ω-orbit `O := {j_4^n(R_0) : n < ω}` shifts under `j` to the strict proper subset `j(O) = O \ {R_0} ⊂neq O` (Theorem 6).
- By contrast, any `j`-invariant pool injectively indexed by an ordinal `μ < crit(j)` forces a bijection `σ` on `μ` (Theorem 7), ruling out one-sided shifts.
- Finally, **no** aggregation operator `Agg` (majority, Boolean window, or otherwise) that preserves strict linear orders can stabilize `j_Q`: `Agg(R)` still flips on `{a_0, b_0}` (Theorem 8).

### Lean 4 Module
- File: `/working_dir/c_38d95700e4664c5d/Gen54Track1Cores.lean` (`namespace Wave37Gen54`, `t1_`-prefixed helpers)
- Zero imports, zero `structure`, zero `omega`, zero `by_cases`, zero `Classical`, zero `funext`, strictly `[]` zero axioms across all constants in both `env.constants.map₁` and `env.constants.map₂`.
