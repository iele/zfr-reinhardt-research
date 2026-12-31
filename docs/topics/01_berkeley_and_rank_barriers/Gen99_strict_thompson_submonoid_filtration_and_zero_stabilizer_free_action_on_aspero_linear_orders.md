# Wave 37 Gen-99 — Track 3 (`LW-307`, `v1.94.0-gen99`)

## Target Summary

Formalizes the complete ascending normal-form uniqueness and strict infinite filtration of finitely-truncated Richard Thompson submonoids $\langle R_0, \dots, R_M \rangle^+ \subsetneq F^+$ along every `rBC` critical tower, arbitrarily wide same-length (`L = 2`) slice separation on $K_{h_0}$, and the zero-stabilizer free action $\mathrm{Stab}_{F^+}(L_{\mathrm{ord}}) = \{[]\}$ and length separation of $F^+$ on $\mathrm{LO}(V_{\lambda_{\min}+2})$ under Asperó's Question 2.5 ($\mathrm{ZF} + \mathrm{Set\text{-}OP} + \mathrm{rBC}$, zero $\mathrm{DC}$, zero $\mathrm{UA}$, zero $\mathrm{AC}$).

## Part 1: Ascending Normal-Form Uniqueness & Strict Infinite Filtration

Using outer-first evaluation `t3_evalWord (a :: ws) n = t3_step a (t3_evalWord ws n)` (matching the Thompson relation `t3_step (b+1) (t3_step a n) = t3_step a (t3_step b n)` for $a \le b$):

1. **Injectivity of Every Generator Action (`t3_step_injective`)**: For every $a$, `t3_step a` is injective on $\mathbb{N}$.
2. **Complete Ascending Normal-Form Uniqueness (`t3_asc_unique`)**: For any non-empty ascending list $a :: \mathrm{rest}$, `t3_evalWord (a :: rest)` fixes all $n < a$ (`t3_evalWord_asc_lt`) and strictly increases $a$ (`t3_evalWord_cons_gt`). Hence the head $a$ is uniquely determined, and `t3_step_injective` cancels it to yield structural equality $xs = ys$ by induction.
3. **Strict Infinite Filtration (`t3_strict_filtration`)**: Left-insertion `t3_insertAsc` preserves the upper bound `t3_AllLe M` (`t3_insertAsc_allLe`), so `t3_normalize w` satisfies `t3_AllLe M` whenever $w$ does. By `t3_asc_unique`, no word in $\langle R_0, \dots, R_M \rangle^+$ can have the same spine action as $[M+1]$, proving $R_{M+1} \notin \langle R_0, \dots, R_M \rangle^+$ for all $M \in \mathbb{N}$.
4. **Same-Length (`L = 2`) Slice Separation (`t3_len2_slice_distinct`, `t3_shelf_len2_slice_distinct`)**: All pairs $[a, b]$ with $0 \le a \le b$ are already ascending, so distinct pairs yield distinct maps on $\mathbb{N}$ and, lifted via `t3_ShelfModel`, distinct actions $R_a \circ R_b$ on the critical spine $\kappa$.

## Part 2: Zero-Stabilizer Free Action of $F^+$ on $\mathrm{LO}(V_{\lambda_{\min}+2})$

Using the `Nat.mod`-free cyclic decrement/increment operators `t3_decMod m` and `t3_incMod m` on $\{0, \dots, m + 1\}$:

1. **Cyclic Identity (`t3_decMod_pow_eq_incMod`)**: By full cycle periodicity (`t3_decMod_cycle`) and injectivity (`t3_decMod_inj`), iterating `t3_decMod k` exactly $k + 1$ times on any $x \le k + 1$ equals `t3_incMod k x`, which is fixed-point-free (`t3_incMod_ne_self`).
2. **Zero-Stabilizer Free Action (`t3_free_action_zero_stabilizer`)**: For any non-empty word $w = a :: ws$ of length $k + 1$, evaluating the residue map `res k` in `t3_FreeLOActionModel` gives `res k (t3_evalLO act w L) = t3_incMod k (res k L) ≠ res k L`, so `t3_evalLO act w L ≠ L` for every $L \in \mathrm{LO}$.
3. **Length Separation (`t3_free_action_length_sep`)**: For any words $w_1, w_2$ with $|w_1| \neq |w_2|$, setting $m = |w_1| + |w_2|$ ensures $|w_1|, |w_2| < m + 2$, and exponent injectivity (`t3_iter_decMod_exp_inj` via `t3_decMod_iter_no_fix`) yields `t3_evalLO act w₁ L ≠ t3_evalLO act w₂ L`.

## Public Theorems (`namespace Wave37Gen99`)

| # | Theorem | Role | Axioms |
|---|---------|------|--------|
| 1 | `Wave37Gen99.t3_step_injective` | Injectivity of `t3_step a` on `Nat` | `[]` |
| 2 | `Wave37Gen99.t3_asc_unique` | Uniqueness of ascending normal forms | `[]` |
| 3 | `Wave37Gen99.t3_strict_filtration` | $R_{M+1} \notin \langle R_0, \dots, R_M \rangle^+$ for all $M$ | `[]` |
| 4 | `Wave37Gen99.t3_len2_slice_distinct` | Pairwise distinctness of `[a, b]` ($a \le b$) on `Nat` | `[]` |
| 5 | `Wave37Gen99.t3_shelf_len2_slice_distinct` | Pairwise distinctness lifted to `t3_ShelfModel` spine `κ` | `[]` |
| 6 | `Wave37Gen99.t3_decMod_pow_eq_incMod` | `(t3_decMod k)^{k+1} x = t3_incMod k x` for $x \le k + 1$ | `[]` |
| 7 | `Wave37Gen99.t3_free_action_zero_stabilizer` | $\mathrm{Stab}_{F^+}(L) = \{[]\}$ on `t3_FreeLOActionModel` | `[]` |
| 8 | `Wave37Gen99.t3_free_action_length_sep` | Distinct-length words separate every $L \in \mathrm{LO}$ | `[]` |

## Verification

- File: `/working_dir/c_89a755aba91342b5/Gen99Track3Cores.lean` (standalone, zero imports, `set_option genInjectivity false in` on both `inductive` types).
- Compiler: `lean -DwarningAsError=true -o Gen99Track3Cores.olean Gen99Track3Cores.lean` → `LEAN_OK` (exit `0`).
- Kernel checker: `leanchecker Gen99Track3Cores` → `LEANCHECKER_OK` (exit `0`).
- Axiom audit (`Lean.collectAxioms` across `env.constants.map₁` and `map₂` for prefix `Wave37Gen99`): `SUMMARY: total=159 bad=0` (exit `0`).
- Hygiene grep: `HYGIENE_OK` (zero forbidden tokens).
