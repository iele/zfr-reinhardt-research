# Wave 37 Gen-34 (Track 2 / `LW-111`): Direct `V_{λ+1}`-Surjection Indexing Shortcut in Pure Choiceless `ZF` `M₂`, Embedding Monoid Cancellation, & `Σ₁` Braid Intersections

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen34Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. Direct `V_{λ+1}`-Surjection Indexing Shortcut (Dropping Both `B` and `δ_ξ ∈ Fix(J'_{k₀})`)

Verifying the exact fixed domain $D_{\mathrm{fix}} = V_{\lambda+1}$ across $\mathcal{F}_3(s_0)$ (`M2_disjoint_image_and_twin_section.md` lines 23–33):
1. **Unconditional Simultaneous Fixity Across ALL `< θ_{λ+2}` Bounded Slices in Pure `ZF` `M₂` (`direct_V1_indexing_fiber_pullback`, `direct_V1_surjection_simultaneous_fix`):**
   Because every $h \in \mathcal{F}_3(s_0)$ satisfies $h^+(u) = s_0^+(u) = k_0^+(u)$ for **every** $u \in V_{\lambda+1}$, for **any** $\theta_{\lambda+3}$-bounded slice $S \subseteq \operatorname{Fix}(J'_{k_0}) \cap [\omega, \beta_*)$ ($S \in M_2$, $\beta_* < \theta_{\lambda+3}$) of order type $\mu := \operatorname{otp}(S) < \theta_{\lambda+2} = \Theta(V_{\lambda+1})^{\mathcal{L}_3}$, picking **one** $R_* \in \mathrm{PWO}(V_{\lambda+2})$ ($\operatorname{otp}(R_*) \ge \beta_*$) and **one** surjection $f_\mu : V_{\lambda+1} \twoheadrightarrow \mu$ ($f_\mu \in V_{\lambda+2}$) in **pure choiceless `ZF`** defines
   $$G_S := \big\{(u, y) \in V_{\lambda+1} \times V_{\lambda+2} : y \in R_*^{\langle \alpha_{f_\mu(u)} \rangle}\big\} \in V_{\lambda+3}.$$
   Putting $\gamma_{\#(G_S)} \in W_b$ and $G_S \in \operatorname{ran}(h^+)$ into $\mathcal{S}^*(s)$ yields $h^+((C_S^*)_u) = k_0^+(R_*^{\langle \alpha_{f_\mu(u)} \rangle})$ for every $u \in V_{\lambda+1}$, so surjectivity of $f_\mu$ forces **$\ell_{h^*, \gamma}(\alpha_\xi) = \alpha_\xi$ for every $\xi < \mu$ unconditionally** — **dropping paired $B$, $\delta_\xi \in \operatorname{Fix}(J'_{k_0})$, `λ-DC`, and `AC` simultaneously**.
2. **Exact Ceiling (`exact_fix_domain_determines_theta_ceiling`):**
   Because $D_{\mathrm{fix}} = V_{\lambda+1}$ rather than $V_{\lambda+2}$, direct indexing reaches $\Theta(V_{\lambda+1})^{\mathcal{L}_3} = \theta_{\lambda+2} < \theta_{\lambda+3} = \Theta(V_{\lambda+2})^{\mathcal{L}_3}$ with $\beta_* < \theta_{\lambda+3}$.

## 2. Embedding Monoid Fibers & `Σ₁` Braid Structure Cores

1. **Pure-`ZF` Left Cancellation, Commuting Cofinal `crit` Equality, & Compositional Root-Chain WF (`ld_left_cancellation_circ_and_dot`, `commuting_cofinal_crit_eq`, `no_infinite_comp_root_chain`, `embedding_monoid_fibers_and_commutators.md`):**
   `(M1)` $(a \cdot b) \circ a = a \circ b$ plus left injectivity of $\circ$ yields left cancellation for both $\circ$ and $\cdot$; commuting $j, k \in \mathcal{E}_\zeta^{\mathrm{cof}}$ satisfy $\operatorname{crit}(j) = \operatorname{crit}(k)$; and strict descent of $r_m(\kappa_0)$ forbids infinite compositional root chains.
2. **Braid Intersection Identity & RK-Monotonicity Obstruction (`theorem1B1_intersection`, `lemma1B4_rk_monotonicity_obstruction`, `sigma1_vlambda3_and_braid_structure.md`):**
   $(j \cdot k)(j[V_\varepsilon]) \cap (j \cdot k)[V_\varepsilon] = (j \circ k)[V_\varepsilon]$, and $U \le_{\mathrm{RK}} W$ with $\neg(U < U)$ blocks $W < U$.
