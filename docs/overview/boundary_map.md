# Exact Boundary Map & Advances Over the Literature

This note summarizes the precise upper and lower boundaries currently trapping choiceless large cardinals—from $V_{\lambda+3} \prec V_{\lambda+3}$ and rank-Berkeley cardinals (`rBC`) through `ZF + Reinhardt` (`ZFR`), `ZFR + λ-DC`, `KM + TR`, and `1-ext(κ) + TR(κ)`—together with the concrete mathematical and formalization advances proved in this repository.

---

## 1. The Four-Axis Single-Step Boundary Sandwich

Across four independent axes, the currently open zone is trapped between a believed-consistent lower bound (typically realized inside $L(V_{\lambda+1}) \models I_0(\lambda)$ or canonical/symmetric models) and a pure-`ZF` inconsistency upper bound separated by a single step:

| Axis | Lower Bound (Consistent / Unrefuted) | Pure-`ZF` Inconsistency Upper Bound | Remaining Gap |
| :--- | :--- | :--- | :--- |
| **1. Rank Elementarity** | $V_{\lambda+2} \prec V_{\lambda+2}$ (`I_0(λ)`, even with $\lambda\text{-DC}$ in $L(V_{\lambda+1})$) | Arbitrary transitive $M \prec M$ (`No-Berkeley`; $L_\omega(A)$-, $V_\omega(A)$-, $V_\alpha(A)$-proto-Berkeley verified in [`VerifyProtoBerkeley.lean`](../../lean/proto_berkeley_cliff/VerifyProtoBerkeley.lean)) | **1 powerset step** above `I_0` ($V_{\lambda+2} \to V_{\lambda+3}$); **+2 rank gap** below `No-Berkeley` |
| **2. Reflection & Berkeley Cliff** | `ZFR ⊢ BCP_rank([Ord]^{<ω})` (finite sets of ordinals); `1-ext(κ) + TR(κ)` on $V_{\kappa+1}$ | **`ZF ⊢ ¬BCP_rank([Ord]^ω)`** & atomic-predicate version ([`CountableOrdBCP.lean`](../../lean/proto_berkeley_cliff/CountableOrdBCP.lean)); **`ZF ⊢ ¬(1-ext(κ) + TR_2(κ))`** & **`¬(1-ext(κ) + TR(κ+1))`** | **Finite $[\mathrm{Ord}]^{<\omega}$ vs. countable $[\mathrm{Ord}]^\omega$**; **$\mathcal{P}(\kappa)$ vs. $\mathcal{P}^2(\kappa)$** |
| **3. Dependent Choice (`DC`)** | **`ZFR + λ-DC`** ($\iff \kappa_0\text{-DC} \iff (<\lambda^+)\text{-DC}$, [`ChoicelessAlgebraicCores.lean`](../../lean/standalone_cores/ChoicelessAlgebraicCores.lean)) | **`ZFR + λ^+-DC`** (even `ZFR + AC_{λ^+}`, `WO(V_{λ+1})`, or `1-ext(κ) + TR(κ) + AC_{λ^+}`) | **1 successor cardinal step** ($\lambda\text{-DC}$ vs. $\lambda^+\text{-DC}$) |
| **4. Inner-Model Rigidity** | General $V \models 1\text{-ext}(\kappa)+\mathsf{TR}(\kappa)$; $M_2$ Regime I with $\operatorname{otp}(W) \in [\theta_{\lambda+2}, \Theta_3)$ | **`1-ext(κ) + TR(κ) + (V = HOD_{V_{κ+1}})`** (incl. `V = L(V_{κ+1})`); $M_2$ Regime I with $\operatorname{otp}(W) < \theta_{\lambda+2}$ | External non-$\mathrm{OD}_{V_{\kappa+1}}$ parameters; Door I-a/I-b window in $M_2$ |

Schematically, the open corridor sits tightly between $I_0(\lambda)$ and immediate pure-`ZF` refutations:

$$V_{\lambda+2} \prec V_{\lambda+2} \;\;<\;\; \Big[\; V_{\lambda+3} \prec V_{\lambda+3} \;\le\; \mathsf{rBC}(\lambda) \;\le\; \mathsf{ZFR} \;\Big/\; \mathsf{ZFR}+\lambda\text{-DC} \;\Big/\; \mathsf{KM}+\mathsf{TR} \;\le\; 1\text{-ext}(\kappa)+\mathsf{TR}(\kappa) \;\Big] \;\;<\;\; \bot$$

*(Note: `ZFR + λ-DC` and `KM + TR` branch in orthogonal directions rather than forming a single linear order, yet every theory inside the bracket remains open—neither refuted in `ZF` nor proved consistent relative to any `ZFC` large cardinal axiom.)*

---

## 2. Concrete Advances Relative to Published Literature

Audited against Goldberg (`2006.01084`, `2106.05916`, `2107.13119`, `2201.11557`, `CanonicalModel.pdf`), Schlutzenberg (`2002.01215`, `2006.01077`), Bagaria–Koellner–Woodin (`1705.05921`), Dimonte–Iannella–Lücke (JSL 2024), Dimonte–Poveda–Thei (`2408.05973`, `2509.18991`), and `hzyhhzy/large-cardinal-research`:

1. **Unconditional $\operatorname{cf}(\lambda_{\min}) = \omega$ in Pure `ZF` (Machine-Verified):**
   Every first-order model of `ZF` (including nonstandard models, with zero `AC`/`DC`/`SR`/`TR`) satisfies a universal floor $\lambda(j) \ge \lambda_{\min}$, zero-fixity gap $[\operatorname{crit}(j), \lambda_{\min}) \cap \operatorname{Fix}(j) = \emptyset$, and unconditional $\operatorname{cf}(\lambda_{\min}) = \omega$ for the least rank-Berkeley cardinal $\lambda_{\min}$ ([`LeastRankBerkeley.lean`](../../lean/first_order_zf/LeastRankBerkeley.lean), 2,287 lines).
2. **Exact Finite-vs.-Countable `No-Berkeley` Cliff (Machine-Verified):**
   Pure first-order `ZF` refutes $\mathsf{BCP}_{\mathrm{rank}}([\mathrm{Ord}]^\omega)$ and its strictly stronger atomic-predicate variant `PredRankBerkeleyCountableOrd` ([`CountableOrdBCP.lean`](../../lean/proto_berkeley_cliff/CountableOrdBCP.lean), 1,063 lines), tightly bracketing `ZFR ⊢ BCP_rank([Ord]^{<ω})` and `KM + TR ⊢ ∀A ∃δ rBC_A(δ)`.
3. **Unconditional `KWP_1` Lower Bound at $\varepsilon = \lambda$ (Bypassing Goldberg Q10.4) & Ultraproduct Calibration:**
   From $I(\lambda, \varepsilon)$ alone (zero rank-reflecting cardinal), pure `ZF` proves $\forall \eta < \theta_{\varepsilon+2}\,(V_{\varepsilon+2} \not\hookrightarrow \mathcal{P}(\eta))$ for **all even $\varepsilon \ge \lambda$** via the inner-model Coding Lemma in $\mathrm{HOD}_{V_{\varepsilon+1},\{f,\psi\}}$ ([`rbc_tr_and_zfr_vs_kwp1.md`](../topics/05_weak_choice_op_and_kwp1/rbc_tr_and_zfr_vs_kwp1.md)). Together with the exact $\mathrm{Ord}$-complete ultrafilter characterization, shift-cofinality non-well-orderability of $Q = (\prod_n \kappa_n)/\mathcal{U}$, $I_0(\lambda)$ non-smoothness in $L_1(V_{\lambda+1})$, and the DPT higher Solovay proof of $Q, Q_{\mathrm{fin}} \not\hookrightarrow \mathcal{P}(\gamma)$ (`¬KWP_1`), this maps the exact boundary of `KWP_1` ([`ultraproduct_quotients_and_kwp1_calibration.md`](../topics/05_weak_choice_op_and_kwp1/ultraproduct_quotients_and_kwp1_calibration.md)).
4. **Sharp `1-ext(κ) + TR(κ)` Boundaries in Pure `ZF`:**
   Pure `ZF` refutes `1-ext(κ) + TR(κ) + (V = HOD_{V_{κ+1}})` (including `V = L(V_{κ+1})`), `1-ext(κ) + TR_2(κ)`, `1-ext(κ) + TR(κ+1)`, and `1-ext(κ) + TR(κ) + AC_{λ^+}`, while `AC_ω(V_{κ+2})` forces strict $\Theta(V_\kappa) < K_H \le \sup_n \beta_n < \Theta(V_{\kappa+1})$ ([`one_extendible_totally_reinhardt_boundaries.md`](../topics/04_second_order_and_tr/one_extendible_totally_reinhardt_boundaries.md)).
5. **Post-$I_0$ Fine Structure in $M_2 = L(V_{\lambda+3})[i \upharpoonright V_{\lambda+4}]$:**
   Pure `ZF` filter self-internality refutation ($\Phi \not\triangleleft \Phi$, verified axiom-free in [`ChoicelessAlgebraicCores.lean`](../../lean/standalone_cores/ChoicelessAlgebraicCores.lean)), the 2-line Disjoint-Image Lemma $k_0(B) \in \operatorname{ran}(h) \iff h(B) = k_0(B)$, unconditional $\operatorname{otp}(W) \ge \theta_{\lambda+2}$, and the Regime I self-closed twin-section $(C^*, W_{C^*})$ strictly escaping `M_0` ([`M2_disjoint_image_and_twin_section.md`](../topics/02_rank_into_rank_and_M2/M2_disjoint_image_and_twin_section.md), [`M2_lambda_dc_regimeI_obstructions.md`](../topics/02_rank_into_rank_and_M2/M2_lambda_dc_regimeI_obstructions.md)).
6. **Global `ZF_2` / `ZFR` Rigidity & Forcing Results:**
   Sharp $V_{\theta+2} \subseteq N$ anti-commutation threshold, ordinal anti-absorption $(k \circ i)^n \neq i^n$, $\mathrm{HEF}(j) = N_\omega(j)$ and pairwise Power-Set failure $\mathrm{HEF}(j) \cap \mathrm{HEF}(k) \not\models \mathrm{Power\ Set}$, global Case-(R) forced enumeration collapse, `ZFR + (C_Θ^{>λ_min} ∩ Reg ≠ ∅) ⊢ Con(KM + R)`, and positive lifting of `ZFR (+ λ-DC)` via $\mathrm{Add}(\omega, \kappa_0) \hookrightarrow \mathrm{Add}(\omega, \kappa_1)$ answering Schlutzenberg `2002.01215` Q2.4 ([`virtual_and_generic_reinhardt_berkeley_embeddings.md`](../topics/07_forcing_and_inner_models/virtual_and_generic_reinhardt_berkeley_embeddings.md)).

---

## 3. Formalization & Obstruction Ledger

- **Lean 4.33.1 Verification Suite:** 32 original modules (39,765 lines) + 39 unmodified MIT upstream base modules (6,313 lines) = **71 modules (46,078 lines)**, zero `sorry`, zero custom axioms, full `leanchecker --fresh` replay. See [`lean/README.md`](../../lean/README.md).
- **Obstruction Catalog:** 87 calibrated barriers with explicit `ZFC` / `I_0` / canonical-model / truncation countermodels recorded in [`obstruction_catalog.md`](obstruction_catalog.md).
