# Choiceless Large Cardinals: Boundaries, Obstructions, & Lean 4 Formalizations

[![Lean 4.33.1](https://img.shields.io/badge/Lean-4.33.1-blue.svg)](lean/lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

A mathematical and formal-verification study of **choiceless large cardinals**—from $V_{\lambda+2} \prec V_{\lambda+2}$ (`I_0`) and $V_{\lambda+3} \prec V_{\lambda+3}$ through **rank-Berkeley cardinals (`rBC`)**, **Reinhardt cardinals (`ZFR` / `ZFR + λ-DC`)**, and second-order **Super/Totally Reinhardt cardinals (`ZF_2 + SR`, `KM + TR`, `1-ext(κ) + TR(κ)`)**—extending the first-order `ZF` Lean 4 framework of [`hzyhhzy/large-cardinal-research`](https://github.com/hzyhhzy/large-cardinal-research).

> **Honest Status:** Neither the inconsistency nor the relative consistency of `ZF + (V_{λ+3} ≺ V_{λ+3})`, `ZF + rBC(λ)`, `ZFR`, `ZFR + λ-DC`, `KM + TR`, or `ZF + 1-ext(κ) + TR(κ)` is settled here—**all remain open**. This repository collects the standalone pure-`ZF` theorems proved along the boundary, **32 original Lean 4.33.1 kernel-verified modules (39,765 lines)**, and a comprehensive thematic atlas of **87 calibrated obstructions** and **178 research notes**.

---

## Where the Open Frontier Sits

Across four independent axes, the open zone is bracketed within a single step between believed-consistent lower bounds and pure-`ZF` refutations (full details in [`docs/overview/boundary_map.md`](docs/overview/boundary_map.md)):

| Axis | Lower Bound (Consistent / Unrefuted) | Pure-`ZF` Inconsistency Upper Bound | Remaining Gap |
| :--- | :--- | :--- | :--- |
| **Rank Elementarity** | $V_{\lambda+2} \prec V_{\lambda+2}$ (`I_0(λ)` in $L(V_{\lambda+1})$) | Arbitrary transitive $M \prec M$ (`No-Berkeley`; proto-Berkeley in [`VerifyProtoBerkeley.lean`](lean/proto_berkeley_cliff/VerifyProtoBerkeley.lean)) | **+1 powerset** ($V_{\lambda+2} \to V_{\lambda+3}$); **+2 rank gap** below `No-Berkeley` |
| **Reflection & Berkeley Cliff** | `ZFR ⊢ BCP_rank([Ord]^{<ω})`; `1-ext(κ) + TR(κ)` on $V_{\kappa+1}$ | **`ZF ⊢ ¬BCP_rank([Ord]^ω)`** ([`CountableOrdBCP.lean`](lean/proto_berkeley_cliff/CountableOrdBCP.lean)); **`ZF ⊢ ¬(1-ext(κ) + TR_2(κ))`** & **`¬(1-ext(κ) + TR(κ+1))`** | **Finite $[\mathrm{Ord}]^{<\omega}$ vs. countable $[\mathrm{Ord}]^\omega$**; **$\mathcal{P}(\kappa)$ vs. $\mathcal{P}^2(\kappa)$** |
| **Dependent Choice (`DC`)** | **`ZFR + λ-DC`** ($\iff \kappa_0\text{-DC} \iff (<\lambda^+)\text{-DC}$) | **`ZFR + λ^+-DC`** (even `ZFR + AC_{λ^+}` / `WO(V_{λ+1})`) | **1 successor cardinal** ($\lambda\text{-DC}$ vs. $\lambda^+\text{-DC}$) |
| **Inner-Model Rigidity** | General $V \models 1\text{-ext}(\kappa) + \mathsf{TR}(\kappa)$; $M_2$ Regime I ($\operatorname{otp}(W) \ge \theta_{\lambda+2}$) | **`1-ext(κ) + TR(κ) + (V = HOD_{V_{κ+1}})`** (incl. `V = L(V_{κ+1})`); $M_2$ with $\operatorname{otp}(W) < \theta_{\lambda+2}$ | External non-$\mathrm{OD}_{V_{\kappa+1}}$ parameters; $M_2$ Door I-a / I-b |

---

## Repository Structure

```text
.
├── README.md                                  # Overview, boundary summary, & entry points
├── LICENSE
├── NOTICE.md                                  # Attribution for unmodified MIT upstream Lean base files
├── docs/                                      # Research monograph & thematic atlas (178 notes + overview catalogs)
│   ├── README.md                              # Master table of contents
│   ├── overview/                              # Main theorems, boundary map, obstruction catalog, & methodology
│   │   ├── main_results.md                    # Standalone proved theorems, Lean highlights, & verdicts
│   │   ├── boundary_map.md                    # Exact 4-axis boundary sandwich & advances over literature
│   │   ├── obstruction_catalog.md             # 87 calibrated structural obstructions & countermodels
│   │   ├── structural_lemmas.md               # Proved pure-ZF structural lemmas
│   │   ├── methodology.md                     # ZFC / I_0 calibration & adversarial audit standards
│   │   └── syntheses/                         # 12 cross-cutting synthesis memos & panel cross-examinations
│   └── topics/                                # Research notes organized purely by mathematical subject
│       ├── 01_berkeley_and_rank_barriers/     # No-Berkeley, proto-Berkeley, least rBC (cf = ω), BCP([Ord]^ω)
│       ├── 02_rank_into_rank_and_M2/          # V_{λ+2}..V_{λ+4}, M_2 fine structure, fibers, Stone spaces, trees
│       ├── 03_zfr_and_dependent_choice/       # Global ZFR, ZFR + λ-DC, HEF(j), FPF/Almost-UA, anti-commutation
│       ├── 04_second_order_and_tr/            # ZF_2/KM, SR, TR, 1-ext + TR, Club-TR, set exhaustion
│       ├── 05_weak_choice_op_and_kwp1/        # OP, KWP_1, SVC, ultraproducts (∏ κ_n)/U, non-WO ultrafilters
│       ├── 06_combinatorics_and_compactness/  # PCF/scales, mutual stationarity, Chang, strong/supercompactness, games
│       ├── 07_forcing_and_inner_models/       # Forcing obstructions, canonical/symmetric models, HOD, virtual embeddings
│       └── 08_algebra_topology_and_logic/     # Laver algebras, Boolean/Maharam, Borel eq., categories, proof theory
├── lean/                                      # Lean 4.33.1 formalization suite (71 modules, 46,078 lines, zero Mathlib)
│   ├── README.md                              # Module inventory & build instructions
│   ├── verify.py                              # Deterministic build + axiom audit + leanchecker --fresh replay
│   ├── first_order_zf/                        # 9 end-to-end first-order ZF modules (9,926 lines; incl. LeastRankBerkeley)
│   ├── extendible_cliff/                      # 5 end-to-end 1-extendible cliff & downward-barrier modules (6,049 lines)
│   ├── proto_berkeley_cliff/                  # 3 end-to-end proto-Berkeley & CountableOrdBCP modules (5,574 lines)
│   ├── standalone_cores/                      # 15 zero-import pure-ZF core modules (18,216 lines)
│   └── upstream_berkeley_base/                # 39 verbatim MIT upstream modules from hzyhhzy/large-cardinal-research
└── scripts/                                   # Python finite countermodel & verification probes
    ├── rbc_finite_probe/
    ├── reinhardt_lab/
    └── verification_probes/
```

---

## Key Proved Highlights

1. **Unconditional $\operatorname{cf}(\lambda_{\min}) = \omega$ in Pure `ZF` ([`LeastRankBerkeley.lean`](lean/first_order_zf/LeastRankBerkeley.lean), 2,287 lines):**
   Machine-verified across every first-order model of `ZF` (including nonstandard models, zero choice): the least rank-Berkeley cardinal satisfies a universal floor $\lambda(j) \ge \lambda_{\min}$, zero-fixity gap, and unconditional $\operatorname{cf}(\lambda_{\min}) = \omega$.
2. **Exact Finite-vs.-Countable `No-Berkeley` Cliff ([`CountableOrdBCP.lean`](lean/proto_berkeley_cliff/CountableOrdBCP.lean), 1,063 lines):**
   Machine-verified across every first-order model of `ZF`: pure `ZF` refutes $\mathsf{BCP}_{\mathrm{rank}}([\mathrm{Ord}]^\omega)$ and its strictly stronger atomic-predicate variant—sharply bracketing `ZFR ⊢ BCP_rank([Ord]^{<ω})` and `KM + TR ⊢ ∀A ∃δ rBC_A(δ)`.
3. **Unconditional `KWP_1` Lower Bound at $\varepsilon = \lambda$ & Ultraproduct Calibration ([Chapter 5](docs/topics/05_weak_choice_op_and_kwp1/README.md)):**
   Proves $\forall \eta < \theta_{\varepsilon+2}\,(V_{\varepsilon+2} \not\hookrightarrow \mathcal{P}(\eta))$ for **all even $\varepsilon \ge \lambda$** from $I(\lambda, \varepsilon)$ alone (bypassing Goldberg Q10.4), characterizes $\mathrm{Ord}$-complete ultrafilters ($\aleph(\mathcal{P}(X))$-complete $\iff \mathrm{Ord}$-complete $\implies \neg\mathsf{KWP}_1$), proves uniform non-well-orderability and absence of cofinal well-ordered subsets for $Q = (\prod_n \kappa_n)/\mathcal{U}$, rules out $Q \hookrightarrow \mathcal{P}(\lambda)$ in $L_1(V_{\lambda+1})$ under $I_0(\lambda)$, and proves $Q, Q_{\mathrm{fin}} \not\hookrightarrow \mathcal{P}(\gamma)$ (`¬KWP_1`) in the Dimonte–Poveda–Thei higher Solovay model.
4. **Sharp `1-ext(κ) + TR(κ)` Boundaries ([Chapter 4](docs/topics/04_second_order_and_tr/README.md)):**
   Pure `ZF` refutes `1-ext(κ) + TR(κ) + (V = HOD_{V_{κ+1}})` (including `V = L(V_{κ+1})`), `1-ext(κ) + TR_2(κ)`, `1-ext(κ) + TR(κ+1)`, and `1-ext(κ) + TR(κ) + AC_{λ^+}`, while `DC_ω` forces $\Theta(V_\kappa) < K_H \le \sup_n \beta_n < \Theta(V_{\kappa+1})$.
5. **Post-$I_0$ Fine Structure in $M_2$ & Global `ZFR` Rigidity ([Chapters 2–3](docs/topics/02_rank_into_rank_and_M2/README.md), [`ChoicelessAlgebraicCores.lean`](lean/standalone_cores/ChoicelessAlgebraicCores.lean)):**
   General filter self-internality refutation ($\Phi \not\triangleleft \Phi$, zero axioms), 2-line Disjoint-Image Lemma, unconditional $\operatorname{otp}(W) \ge \theta_{\lambda+2}$, Regime I twin-section $(C^*, W_{C^*})$, sharp $V_{\theta+2} \subseteq N$ anti-commutation threshold, ordinal anti-absorption, $\mathrm{HEF}(j) = N_\omega(j)$ pairwise Power-Set breakdown, global Case-(R) forced enumeration collapse, and $\kappa_0\text{-DC} \iff \lambda\text{-DC}$ in `ZFR`.

See [`docs/overview/main_results.md`](docs/overview/main_results.md) and [`docs/README.md`](docs/README.md) to explore the full corpus.

---

## Reproducible Lean 4.33.1 Verification

```bash
# Build all 71 Lean 4.33.1 modules (39 upstream + 32 original), audit axioms, and run leanchecker --fresh replay
python3 lean/verify.py --replay
```

## Upstream Attribution

The 39 unmodified Lean files in [`lean/upstream_berkeley_base/`](lean/upstream_berkeley_base/) are reproduced verbatim under the MIT License from [`hzyhhzy/large-cardinal-research`](https://github.com/hzyhhzy/large-cardinal-research). See [`NOTICE.md`](NOTICE.md) for full details.
