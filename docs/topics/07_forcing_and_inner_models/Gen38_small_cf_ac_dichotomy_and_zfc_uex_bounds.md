# Wave 37 Gen-38 (`LW-123`): Pure-`ZF` Small-Cofinality `¬AC_μ` Dichotomy on `θ_{λ+3}` in `M₂` & ZFC Extendible / Ultraexacting Cliff Bounds

**Module:** [`Wave37Gen38Cores.lean`](../../../lean/standalone_cores/Wave37Gen38Cores.lean) (Section 2, Theorems 9–16)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Mainline $M_2 = \mathcal{L}_3[i \upharpoonright V_{\lambda+4}]$ Breakthrough: Small-Cofinality `¬AC_μ` Dichotomy

Building directly on `LW-111` (every $\theta_{\lambda+3}$-bounded slice $S \subseteq \mathrm{Fix}(J'_{k_0})$ of $\operatorname{otp}(S) = \mu < \theta_{\lambda+2} = \Theta(V_{\lambda+1})^{M_2}$ is simultaneously fixed in pure choiceless `ZF` $M_2$) and `LW-120` ($\mathsf{AC}_\gamma \land (\gamma \times X \hookrightarrow X) \implies \operatorname{cf}(\Theta(X)) > \gamma$), we establish the sharp **pure-`ZF` small-cofinality dichotomy** for $\theta_{\lambda+3} = \Theta(V_{\lambda+2})^{M_2}$:

1. **Zero-Choice Index Surjection (`surj_times_self_embed_gives_idx_embed`):** Whenever $\mu < \theta_{\lambda+2}$, there exists in $M_2$ a surjection $\pi_\mu : V_{\lambda+1} \twoheadrightarrow \mu$. Combining $\pi_\mu$ with pure-`ZF` pairing $V_{\lambda+1} \times V_{\lambda+2} \hookrightarrow V_{\lambda+2}$ yields an explicit zero-Choice surjection $V_{\lambda+2} \twoheadrightarrow \mu \times V_{\lambda+2}$.
2. **Constructive Failure of $\mathsf{AC}_\mu$ at Small Cofinality (`small_cf_theta3_refutes_ac_mu_on_surj_fibers`):** If $\mu = \operatorname{cf}^{M_2}(\theta_{\lambda+3}) < \theta_{\lambda+2}$ via a cofinal sequence $c : \mu \to \theta_{\lambda+3}$, then the $\mu$-indexed family of non-empty surjection fibers $\mathcal{S}_\xi = \{f : V_{\lambda+2} \twoheadrightarrow c(\xi)\}$ admits **no choice function in $M_2$**—any choice function $G$ composes with $y \mapsto (\pi_\mu(\mathrm{fst}(y)), \mathrm{snd}(y))$ to surject $V_{\lambda+2}$ onto $\theta_{\lambda+3}$, contradicting $\theta_{\lambda+3} = \Theta(V_{\lambda+2})^{M_2}$.
3. **Pure-`ZF` Slice Fixity vs. $\neg\mathsf{AC}_{\operatorname{otp}(S)}$ Dichotomy (`pure_zf_m2_slice_fixity_or_ac_failure_dichotomy` & `ac_below_theta2_forces_all_slices_fixed`):** For **every** slice $S \subseteq \mathrm{Fix}(J'_{k_0})$ of $\operatorname{otp}(S) = \mu < \theta_{\lambda+2}$ in pure-`ZF` $M_2$, **either** $S$ is $\theta_{\lambda+3}$-bounded and simultaneously fixed by a single Bonus R-2 lift $\ell_{h^*,\gamma}$, **or** $S$ is cofinal in $\theta_{\lambda+3}$ and constructively witnesses $M_2 \models \neg\mathsf{AC}_{\operatorname{otp}(S)}$ on $\mathrm{PWO}(V_{\lambda+2})$. In particular, under $\mathsf{AC}_{<\theta_{\lambda+2}}^{M_2}$, $\operatorname{cf}^{M_2}(\theta_{\lambda+3}) \ge \theta_{\lambda+2}$ and **100% of slices of $\operatorname{otp} < \theta_{\lambda+2}$ are bounded and simultaneously fixed**.

## 2. Chapter 7 Audit: ZFC Extendible & Ultraexacting Cliff Bounds

We audited [`extendible_and_ultraexacting_zfc_bounds.md`](extendible_and_ultraexacting_zfc_bounds.md), [`ultraexacting_cardinals_and_zfc_consistency.md`](ultraexacting_cardinals_and_zfc_consistency.md), and the tail of [`canonical_model_and_tower_sealing.md`](canonical_model_and_tower_sealing.md), machine-checking four zero-axiom cores:
- `zfc_cliff_extendible_uex_gives_ext_in_Vlambda` (Thm 3A-1 Step 3: $\text{extendible} < \text{ultraexacting}$ produces a proper class of extendibles inside $V_\lambda$),
- `zfc_cliff_universal_prikry_destruction` (Thm 3A-3: Prikry forcing over a normal measure on $\kappa_0$ destroys all $\omega_1$-strongly compact cardinals $< \kappa_0$),
- `zfc_cliff_sharp_pcf_ceiling` (§2(a)(2): $1$-exact $j : X \prec V_\zeta$ at $\lambda$ satisfies $\sup(X \cap \lambda^+) \le \beta_0 < \lambda^+$),
- `zfc_cliff_aut_R_homogeneity_wall` (§3(3): $\mathrm{Aut}(\mathbb{R})$-invariance vs. $<\theta$ smallness obstruction in Woodin's $\mathbb{Q}_\delta = \mathbb{Q}_\lambda * \dot{\mathbb{R}}$).
