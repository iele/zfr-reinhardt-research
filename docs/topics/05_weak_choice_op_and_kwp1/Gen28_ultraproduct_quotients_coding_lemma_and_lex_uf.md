# Wave 37 Gen-28 (Track 1 / `LW-92`): Ultraproduct Quotients `Q = (\prod_n \kappa_n)/\mathcal{U}`, DPT Higher Solovay `\neg\mathsf{KWP}_1`, Unconditional Even-`\varepsilon` Coding-Lemma Lower Bound, & Lex-UF Linearization

## 1. Ultraproduct Quotients `Q` & `Q_{\mathrm{fin}}` (`ultraproduct_quotients_and_kwp1_calibration.md`)

1. **Supremum Seed & Shift-Cofinality Non-Well-Orderability (`bsup_not_in_range`, `shift_cofinality_fixed_theta_kill`):**
   At $b_{\sup} = [\langle \sup j[\kappa_n] \rangle]_{\mathcal{U}} = \sup_{j(Q)} j[Q] \notin j[Q]$, the shift isomorphism $\bar\sigma : Q_{\mathcal{U}_k} \xrightarrow{\sim} j(Q_{\mathcal{U}_{k+1}})$ forces $j(\theta_{k+1}) = \theta_k$, stabilizing $j(\theta) = \theta$ by well-foundedness; cofinality of $j(\vec{q})$ above $b_{\sup}$ then collides with $j(q_\beta) < b_{\sup}$, proving $\neg\exists\operatorname{cf}(Q)$, $\neg\mathrm{WO}(Q)$, and $\neg\exists\operatorname{tcf}(Q_{\mathrm{fin}})$ in both $L(V_{\lambda+1}) \models I_0(\lambda)$ and pure `ZFR`.
2. **DPT Higher Solovay Kill & Four-Wall Calibrations (`dpt_stem_overwrite_constant_kill`, `wall1_no_cofinality_linear_order_core`, `wall2_product_meager_collapse_core`):**
   Machine-checks Mathias stem-overwrite constancy refuting $Q, Q_{\mathrm{fin}} \hookrightarrow \mathcal{P}(\gamma)$, linear orders in $\mathcal{P}(\lambda^+)$ with no cofinality (Wall 1), and $2^{\aleph_0}$-meager Kuratowski–Ulam failure on $\mathcal{C} \times \mathcal{C}$ (Wall 2).

## 2. Unconditional Even-`\varepsilon` `I(\lambda, \varepsilon)` Coding-Lemma Lower Bound & Lexicographic UF Linearization

1. **Bypassing Goldberg Q10.4 (`coding_lemma_cantor_kill_even_eps`, `wo_vlambda_parity_pullback_selector`):**
   Inside $M = \mathrm{HOD}_{V_{\varepsilon+1}, \langle f, \psi \rangle}$ for any even $\varepsilon \ge \lambda$ with $I(\lambda, \varepsilon)$, combining $f_M : V_{\varepsilon+2}^M \hookrightarrow \mathcal{P}(\eta)^M$ ($\eta < \theta_{\varepsilon+2}$) with Goldberg's Coding Lemma surjection $V_{\varepsilon+1} \twoheadrightarrow \mathcal{P}(\eta)^M$ contradicts Cantor's diagonal theorem in $M$, while $\mathrm{WO}(V_\lambda)$ pulls back $E_0^{\mathrm{even}}$-selectors on $2^\omega$ to $[\lambda]^\omega / E_{\mathrm{fin}}^{\mathrm{even}}$.
2. **Lexicographic Ultrafilter Linearization (`lex_uf_linearization_transitive`):**
   Verifies transitivity across all three $\min(\xi_1, \xi_2)$ branches of the `ZF + WO(V_λ)` linear ordering of $(\prod_n L_n)/E_0$ via a well-ordered family of non-principal ultrafilters on $\omega$ ([`linear_orders_op_bqo_and_aronszajn.md`](linear_orders_op_bqo_and_aronszajn.md) Thm 1.2(1)).

## 3. Lean 4 Kernel Verification

All 8 main theorems in `Wave37Gen28.Track1` ([`Wave37Gen28Cores.lean`](../../../lean/standalone_cores/Wave37Gen28Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
