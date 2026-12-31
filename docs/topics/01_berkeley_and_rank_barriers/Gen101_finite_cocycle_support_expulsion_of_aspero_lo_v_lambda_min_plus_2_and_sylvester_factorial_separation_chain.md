# Wave 38 Gen-101 (Opening Century II) — Track 3 (`LW-313`, `v1.96.0-gen101`)

## Target Summary

Formalizes the finite-cocycle-support expulsion of Asperó's $\mathrm{LO}(V_{\lambda_{\min}+2})$ and $\mathrm{AC}_\omega^{\mathrm{fin}}(V_{\lambda_{\min}+2})$:
$$\mathrm{LO}(V_{\lambda_{\min}+2}) \cap \bigcup_{N < \omega} \mathrm{Def}\!\left((V_{\lambda_{\min}+4}, \in), \, V_{\lambda_{\min}} \cup \bigcup_{q=2}^{N} A_q^*(h_0) \cup (\lambda_{\min}+4)\right) = \emptyset$$
along every rank-Berkeley (`rBC`) embedding $h_0 : V_{\lambda_{\min}+4} \prec V_{\lambda_{\min}+4}$ in pure $\mathrm{ZF} + \text{0-proto-rBC}$ (zero $\mathrm{DC}$, zero $\mathrm{UA}$, zero $\mathrm{AC}$), together with the $\omega$-indexed Euclid–Sylvester factorial separation chain $b_0 = 2, \; b_{n+1} = b_n! + 1$.

## Part 1: Simultaneous Factorial Fixation & Finite-Cocycle-Support Expulsion

1. **Simultaneous Fixation Below $N$ (`t3_fact_divides_iter_fix`)**: Using zero-axiom structural divisibility `t3_dvd_fact` (built on pure `t3_mul_add`, `t3_mul_assoc`, `t3_mul_comm` to avoid stdlib `propext`), every modulus $q = k + 2 \le N$ divides $N!$, so iterating `t3_decMod k` exactly `t3_fact N` times fixes every residue $r \le k + 1$.
2. **Fixed-Point-Free Shift Above $N!$ (`t3_fact_pos_no_fix`, `t3_fact_shift_eq_incMod`)**: Whenever `t3_fact N < k + 2`, iterating `t3_decMod k` exactly `t3_fact N` times leaves zero fixed residues. In particular, at modulus $q = N! + 1$ ($k = \mathrm{pred}(N!)$), `(t3_decMod k)^{N!} = t3_incMod k`, which is fixed-point-free.
3. **Expulsion of $\mathrm{LO}(V_{\lambda_{\min}+2})$ and $\mathrm{AC}_\omega^{\mathrm{fin}}(V_{\lambda_{\min}+2})$ (`t3_expel_LO_finite_cocycle_support`, `t3_expel_ACw_fin_cocycle_support`)**: If an ordering $L$ (or finite-set choice selector $F$) is definable from parameters in $V_{\tilde\lambda}$ plus finite cocycle supports up to modulus $N$, then $g := (h_0^{(d)})^{N!}$ fixes it, forcing the canonical minimum/selected cell in $A_{N!+1}^*(h_0)$ to be fixed by `t3_incMod (pred (N!))`, contradicting `t3_fact_shift_eq_incMod`.

## Part 2: Euclid–Sylvester Factorial Separation Chain

Define `t3_sylvesterFact`: $b_0 = 2$, $b_{n+1} = \mathrm{succ}(b_n!)$:
- **Strict Growth & Lower Bound (`t3_sylvesterFact_strict_mono`, `t3_sylvesterFact_le_mono`)**: $2 \le b_n < b_{n+1}$ for all $n \in \mathbb{N}$, and $i \le n \implies b_i \le b_n$.
- **$\omega$-Indexed Separation Barrier (`t3_sylvesterFact_separation_barrier`)**: At every stage $n \in \mathbb{N}$, $M_n := b_n!$ simultaneously fixes all cells of $A_{b_i}^*(h_0)$ for every $i \le n$, while acting as $+1 \bmod b_{n+1}$ (with zero fixed points) on $A_{b_{n+1}}^*(h_0)$.

## Public Theorems (`namespace Wave38Gen101`)

| # | Theorem | Role | Axioms |
|---|---------|------|--------|
| 1 | `Wave38Gen101.t3_fact_divides_iter_fix` | `(t3_decMod k)^{N!} r = r` for $k + 2 \le N$ | `[]` |
| 2 | `Wave38Gen101.t3_fact_pos_no_fix` | `(t3_decMod k)^{N!} r ≠ r` for $N! < k + 2$ | `[]` |
| 3 | `Wave38Gen101.t3_fact_shift_eq_incMod` | Exact fixed-point-free `+1` shift at modulus $N! + 1$ | `[]` |
| 4 | `Wave38Gen101.t3_expel_LO_finite_cocycle_support` | No `L ∈ LO` definable from finite cocycle support $\le N$ | `[]` |
| 5 | `Wave38Gen101.t3_expel_ACw_fin_cocycle_support` | No `F ∈ AC_ω^{fin}` definable from finite cocycle support $\le N$ | `[]` |
| 6 | `Wave38Gen101.t3_sylvesterFact_strict_mono` | $2 \le b_n < b_{n+1}$ for all $n$ | `[]` |
| 7 | `Wave38Gen101.t3_sylvesterFact_le_mono` | $i \le n \implies b_i \le b_n$ | `[]` |
| 8 | `Wave38Gen101.t3_sylvesterFact_separation_barrier` | $M_n = b_n!$ fixes all $b_i$ ($i \le n$) & shifts $b_{n+1}$ fixed-point-freely | `[]` |

## Verification

- File: `/working_dir/c_89a755aba91342b5/Gen101Track3Cores.lean` (standalone, zero imports, `set_option genInjectivity false in` on both `inductive` types).
- Compiler: `lean -DwarningAsError=true -o Gen101Track3Cores.olean Gen101Track3Cores.lean` → `LEAN_OK` (exit `0`).
- Kernel checker: `leanchecker Gen101Track3Cores` → `LEANCHECKER_OK` (exit `0`).
- Axiom audit (`Lean.collectAxioms` across `env.constants.map₁` and `map₂` for prefix `Wave38Gen101`): `SUMMARY: total=97 bad=0` (exit `0`).
- Hygiene grep: `HYGIENE_OK` (zero forbidden tokens).
