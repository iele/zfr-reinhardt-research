# Wave 37 Gen-26 (Track 1 / `LW-86`): Zero-Choice PWO Gluing, `K_H < \Theta(V_{\kappa+1})` Gap, `AC_{\lambda^+}` Ulam-Matrix Stationary Clash, & Non-`OD` Escape Calibration

## 1. Complete Zero-Axiom Audit of `one_extendible_totally_reinhardt_boundaries.md` Theorems 3B, 3C, & 3D

Completing the audit initiated in Gen-24 and Gen-25 (`LW-80`, `LW-83`) across the full theorem suite of [`one_extendible_totally_reinhardt_boundaries.md`](one_extendible_totally_reinhardt_boundaries.md):

1. **Theorem 3B — Exact Choice Isolation & Zero-Choice PWO Gluing (`pwo_gluing_surj_onto_sup`, `ac_omega_cover_packing_fixes_seed`, `oneExt_KH_ne_thetaK1`):**
   - Gluing a countable sequence of partial rank surjections $\mathrm{rk}_n : X \to \alpha_n$ onto $\sup_{n<\omega} \alpha_n$ over $\omega \times X$ is **100% zero-Choice** (`pwo_gluing_surj_onto_sup`).
   - $\mathsf{AC}_\omega(V_{\kappa+2})$ enters solely to select prewellorderings $\langle R_n : n < \omega \rangle$ witnessing $\operatorname{cf}(\Theta(V_{\kappa+1})) > \omega$, and $\mathsf{AC}_\omega(V_{\kappa+1})$ enters solely to pick preimages $A_n \in g^{-1}(\{\beta_n\})$ before packing into one $A^* \in V_{\kappa+1}$, establishing $\Theta(V_\kappa) < K_H \le \sup_n \beta_n < \Theta(V_{\kappa+1})$ and $K_H \neq \Theta(V_{\kappa+1})$.

2. **Theorem 3C & Theorem 3D — Rank-`+1` Cliff & Ulam-Matrix Stationary Clash (`rank_plus_one_code_refuted`, `crit_not_in_range`, `kunen_stationary_partition_clash`, `oneExt_ac_lambda_plus_refuted`):**
   - Theorem 3C (`1-ext(κ) + TR_2(κ) ⊢ ⊥` / `1-ext(κ) + TR(κ+1) ⊢ ⊥`) holds in pure `ZF` via `oneExtCodeSet(κ, p) ∈ V_{κ+2}`.
   - Theorem 3D (`1-ext(κ) + TR(κ) + AC_{λ^+} ⊢ ⊥`): under $\mathsf{AC}_{\lambda^+}$, Ulam-matrix Solovay splitting partitions $\lambda^+ \cap \operatorname{cof}(\omega)$ into $\lambda$ pairwise disjoint stationary sets $\vec{T} = \langle T_\nu : \nu < \lambda \rangle$; at any fixed $\gamma \in C \cap T'_{\kappa_0}$ ($\operatorname{cf}(\gamma) = \omega < \kappa_0 \implies j(\gamma) = \gamma$), disjointness of $\vec{T}' = j(\vec{T})$ forces $j(\nu) = \kappa_0$, contradicting `crit_not_in_range`.

3. **Non-`OD_{V_{\kappa+1}}` External-Parameter Escape Calibration (`external_param_escape_survives`):**
   Explains why general $1\text{-ext}(\kappa) + \mathsf{TR}(\kappa)$ escapes all four refutations: $V_{\kappa+1}$ vs. $V_{\kappa+2}$ rank separation blocks 3C, $\mathrm{oneExtSeed}(\kappa, p) \in [K_H, \Theta(V_{\kappa+1})) \setminus \mathrm{OD}_{V_{\kappa+1}}(V_H)$ blocks 2 and 3A without $V = \mathrm{HOD}_{V_{\kappa+1}}$, and dropping $\mathsf{AC}_{\lambda^+}$ removes Ulam-matrix stationary splitting in 3D.

## 2. Lean 4 Kernel Verification

All 8 main theorems in `Wave37Gen26.Track1` ([`Wave37Gen26Cores.lean`](../../../lean/standalone_cores/Wave37Gen26Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
