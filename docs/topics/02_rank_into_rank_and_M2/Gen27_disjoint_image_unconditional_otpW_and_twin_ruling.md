# Wave 37 Gen-27 (Track 2 / `LW-90`): `LW-23` Unconditional Disjoint-Image Lemma (`\operatorname{otp}(W) \ge \theta_{\lambda+2}` Across All Regimes), Patched `(V_{\lambda+2}, G)^\#` Order Chain, & Twin-Section Ruling Cores

## 1. Referee-Upheld Upgrades from `M2_disjoint_image_and_twin_section.md` & `twin_section_ruling.md` (`LW-23`)

Auditing [`M2_disjoint_image_and_twin_section.md`](M2_disjoint_image_and_twin_section.md) against its official ruling [`audits/twin_section_ruling.md`](audits/twin_section_ruling.md) (`LW-23`, upgrading `LW-21`):

1. **Two-Line Disjoint-Image Lemma & Unconditional `\operatorname{otp}(W) \ge \theta_{\lambda+2}` (`disjoint_image_lemma`):**
   On $\mathcal{F}_3(s_0)$ where $h$ and $k_0$ agree on $V_{\lambda+1}$ ($s_0^+$), extensionality forces $k_0(B) \in \operatorname{ran}(h) \iff h(B) = k_0(B)$, removing the $B \in \mathrm{Eq}(U)$ hypothesis of `LW-19`/`LW-21` and upgrading $\operatorname{otp}(W) \ge \theta_{\lambda+2}$ from Regime I to **all regimes of $M_2$ unconditionally**.
2. **Patched `(V_{\lambda+2}, G)^\#` Silver Remarkability Chain (`patched_defect1_order_chain`):**
   Records the referee-corrected strict order chain $\Theta_2^{(G)} < \iota_0^{(2)}(G) < \eta_G^{(2)} < \theta_{\lambda+3} < \gamma_0$ (via Silver remarkability $\pi_\omega \upharpoonright (\iota_0^{(2)}(G)+1) = \mathrm{id}$).
3. **Prosecutor P2(1)–(2) & Twin-Section Bonuses R-1 / R-2 (`p2_range_fixity_identity`, `p2_mu_map_injective`, `bonus_R1_W_Cstar_not_subset_W`, `bonus_R2_nonfixed_R_alpha_collapse`, `subcase_2B_zeta1_not_fixed_by_J0`):**
   Machine-checks $\operatorname{ran}(\ell \upharpoonright \gamma_*) \cap \mathrm{Fix}(J'_{k_1}) = \mathrm{Fix}(\ell) \cap \gamma_*$, injectivity of $h \mapsto \mu_h$ on $S_{\{\gamma_\#\}, \gamma}(s_0)$, Regime I twin-section non-inclusion $W_{C^*} \setminus W \neq \emptyset$, non-fixed $G = R_\alpha$ order-type collapse $\operatorname{otp}(C^*) = \alpha \land \ell(\alpha) = \alpha$ for $\alpha \in \mathrm{Fix}(J'_{k_0}) \cap \theta_{\lambda+3}$, and Subcase 2B movement $J'_{k_0}(\zeta_1) \neq \zeta_1$.

## 2. Lean 4 Kernel Verification

All 7 theorems in `Wave37Gen27.Track2` ([`Wave37Gen27Cores.lean`](../../../lean/standalone_cores/Wave37Gen27Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
