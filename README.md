# Choiceless Large Cardinals: Boundaries, Obstructions, & Lean 4 Formalizations

[![Lean 4.33.1](https://img.shields.io/badge/Lean-4.33.1-blue.svg)](lean/lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

A mathematical and formal-verification study of **choiceless large cardinals**—from $V_{\lambda+2} \prec V_{\lambda+2}$ (`I_0`) and $V_{\lambda+3} \prec V_{\lambda+3}$ through **rank-Berkeley cardinals (`rBC`)**, **Reinhardt cardinals (`ZFR` / `ZFR + λ-DC`)**, and second-order **Super/Totally Reinhardt cardinals (`ZF_2 + SR`, `KM + TR`, `1-ext(κ) + TR(κ)`)**—extending the first-order `ZF` Lean 4 framework of [`hzyhhzy/large-cardinal-research`](https://github.com/hzyhhzy/large-cardinal-research).

> **Honest Status:** Neither the inconsistency nor the relative consistency of `ZF + (V_{λ+3} ≺ V_{λ+3})`, `ZF + rBC(λ)`, `ZFR`, `ZFR + λ-DC`, `KM + TR`, or `ZF + 1-ext(κ) + TR(κ)` is settled here—**all remain open**. This repository collects the standalone pure-`ZF` theorems proved along the boundary, **401 original Lean 4 kernel-verified modules (363,256 lines; 440 total Lean modules = 369,569 lines)**, and a comprehensive thematic atlas of **87 calibrated obstructions**, **760 live structural lemmas (`LW-01`..`LW-760`)**, and **910 research notes**.

---

## Where the Open Frontier Sits

Across four independent axes, the open zone is bracketed within a single step between believed-consistent lower bounds and pure-`ZF` refutations (full details in [`docs/overview/boundary_map.md`](docs/overview/boundary_map.md)):

| Axis | Lower Bound (Consistent / Unrefuted) | Pure-`ZF` Inconsistency Upper Bound | Remaining Gap |
| :--- | :--- | :--- | :--- |
| **Rank Elementarity** | $V_{\lambda+2} \prec V_{\lambda+2}$ (`I_0(λ)` in $L(V_{\lambda+1})$) | Arbitrary transitive $M \prec M$ (`No-Berkeley`; proto-Berkeley in [`VerifyProtoBerkeley.lean`](lean/proto_berkeley_cliff/VerifyProtoBerkeley.lean)) | **+1 powerset** ($V_{\lambda+2} \to V_{\lambda+3}$); **+2 rank gap** below `No-Berkeley` |
| **Reflection & Berkeley Cliff** | `ZFR ⊢ BCP_rank([Ord]^{<ω})`; `1-ext(κ) + TR(κ)` on $V_{\kappa+1}$ | **`ZF ⊢ ¬BCP_rank([Ord]^ω)`** & **`ZF ⊢ ¬CofinalFixCountableOrd`** ([`CountableOrdBCP.lean`](lean/proto_berkeley_cliff/CountableOrdBCP.lean), [`CofinalFixCountableOrd.lean`](lean/proto_berkeley_cliff/CofinalFixCountableOrd.lean), [`StrictMonoGpair.lean`](lean/proto_berkeley_cliff/StrictMonoGpair.lean), [`TailPredCountableOrd.lean`](lean/proto_berkeley_cliff/TailPredCountableOrd.lean), [`CofinalWindowPredCountableOrd.lean`](lean/proto_berkeley_cliff/CofinalWindowPredCountableOrd.lean), [`InfiniteOverlapCountableOrd.lean`](lean/proto_berkeley_cliff/InfiniteOverlapCountableOrd.lean), [`OrbitAndCoarseProximityCountableOrd.lean`](lean/proto_berkeley_cliff/OrbitAndCoarseProximityCountableOrd.lean), [`ProtoCoarseCoverAndZFRSurvivalBoundary.lean`](lean/proto_berkeley_cliff/ProtoCoarseCoverAndZFRSurvivalBoundary.lean)); **`ZF ⊢ ¬(1-ext(κ) + TR_2(κ))`** & **`¬(1-ext(κ) + TR(κ+1))`** | **Finite $[\mathrm{Ord}]^{<\omega}$ vs. countable $[\mathrm{Ord}]^\omega$**; **$\mathcal{P}(\kappa)$ vs. $\mathcal{P}^2(\kappa)$** |
| **Dependent Choice (`DC`)** | **`ZFR + λ-DC`** ($\iff \kappa_0\text{-DC} \iff (<\lambda^+)\text{-DC}$); $L(E_0(\lambda))[k]$ ($\neg\mathrm{DC}_E$) | **`ZFR + λ^+-DC`** (even `ZFR + AC_{λ^+}` / `WO(V_{λ+1})`); **`L(E)[P_0] + DC_E + Σ_2-V_{λ+3}`** (`LW-26`) | **1 successor cardinal** ($\lambda\text{-DC}$ vs. $\lambda^+\text{-DC}$); $\mathrm{DC}_E$ vs. $\neg\mathrm{DC}_E$ |
| **Inner-Model Rigidity** | General $V \models 1\text{-ext}(\kappa) + \mathsf{TR}(\kappa)$; $M_2$ Regime I ($\operatorname{otp}(W) \ge \theta_{\lambda+2}$) | **`1-ext(κ) + TR(κ) + (V = HOD_{V_{κ+1}})`** (incl. `V = L(V_{κ+1})`); $M_2$ with $\operatorname{otp}(W) < \theta_{\lambda+2}$ | External non-$\mathrm{OD}_{V_{\kappa+1}}$ parameters; $M_2$ Door I-a / I-b |

---

## Repository Structure

```text
.
├── README.md                                  # Overview, boundary summary, & entry points
├── LICENSE
├── NOTICE.md                                  # Attribution for unmodified MIT upstream Lean base files
├── docs/                                      # Research monograph & thematic atlas (670 notes + overview catalogs)
│   ├── README.md                              # Master table of contents
│   ├── overview/                              # Main theorems, boundary map, obstruction catalog, & methodology
│   │   ├── roadmap.md                         # 5-rung Top-Down Strength-Descent Roadmap & seal criteria
│   │   ├── main_results.md                    # Standalone proved theorems, Lean highlights, & verdicts
│   │   ├── boundary_map.md                    # Exact 4-axis boundary sandwich & advances over literature
│   │   ├── obstruction_catalog.md             # 87 calibrated structural obstructions & countermodels
│   │   ├── structural_lemmas.md               # 760 proved pure-ZF structural lemmas (LW-01..LW-760)
│   │   ├── methodology.md                     # ZFC / I_0 calibration & adversarial audit standards
│   │   └── syntheses/                         # 12 cross-cutting synthesis memos & panel cross-examinations
│   └── topics/                                # Research notes organized purely by mathematical subject
│       ├── 01_berkeley_and_rank_barriers/     # No-Berkeley, proto-Berkeley, least rBC (cf = ω, Y_∞ = ∅), Case (b) collapse & height explosion
│       ├── 02_rank_into_rank_and_M2/          # V_{λ+2}..V_{λ+4}, M_2 fine structure, LD_1 Laver collapse, Door I-a, Ψ injection & weak Dedekind
│       ├── 03_zfr_and_dependent_choice/       # Global ZFR, ZFR + λ-DC, HEF(j) 2-parameter shadow algebra, FPF/Almost-UA, anti-commutation
│       ├── 04_second_order_and_tr/            # ZF_2/KM, SR, TR, 1-ext + TR, Club-TR, set exhaustion
│       ├── 05_weak_choice_op_and_kwp1/        # OP, KWP_1, SVC, ultraproducts (∏ κ_n)/U, non-WO ultrafilters
│       ├── 06_combinatorics_and_compactness/  # PCF/scales, mutual stationarity, Chang, strong/supercompactness, games
│       ├── 07_forcing_and_inner_models/       # Forcing obstructions, canonical/symmetric models, HOD, virtual embeddings
│       └── 08_algebra_topology_and_logic/     # Laver algebras, Boolean/Maharam, Borel eq., categories, proof theory
├── lean/                                      # Lean 4.33.1+ formalization suite (440 modules, 369,569 lines, zero Mathlib)
│   ├── README.md                              # Module inventory & build instructions
│   ├── verify.py                              # Deterministic build + axiom audit + leanchecker --fresh replay
│   ├── first_order_zf/                        # 29 end-to-end first-order ZF modules (26,328 lines)
│   ├── extendible_cliff/                      # 111 end-to-end first-order ZF 1-extendible cliff modules (121,932 lines)
│   ├── proto_berkeley_cliff/                  # 11 end-to-end proto-Berkeley, CountableOrdBCP, CofinalFix, StrictMonoGpair, TailPred, CofinalWindowPred, InfiniteOverlap, & Orbit modules (12,320 lines)
│   ├── standalone_cores/                      # 250 zero-import pure-ZF core modules (202,676 lines)
│   └── upstream_berkeley_base/                # 39 verbatim MIT upstream modules from hzyhhzy/large-cardinal-research
└── scripts/                                   # Python finite countermodel & verification probes
    ├── rbc_finite_probe/
    ├── reinhardt_lab/
    └── verification_probes/
```

---

## Key Proved Highlights

1. **Unconditional $\operatorname{cf}(\lambda_{\min}) = \omega$, Empty Preimage Core $Y_\infty = \emptyset$ (First-Order `ZF`), Case (b) Collapse, & Height Explosion ([`LeastRankBerkeley.lean`](lean/first_order_zf/LeastRankBerkeley.lean), [`LeastRankBerkeleyPostP4.lean`](lean/first_order_zf/LeastRankBerkeleyPostP4.lean), [`Wave37Gen9Cores.lean`](lean/standalone_cores/Wave37Gen9Cores.lean)):**
   Machine-verified across every first-order model of `ZF` (`Bk.ModelsZFAxioms`): $\lambda(j) \ge \lambda_{\min}$, zero-fixity gap, $\operatorname{cf}(\lambda_{\min}) = \omega$, zero set-fixed nonempty embedding subsets, and **unconditional $\omega$-preimage-core emptiness $Y_\infty = \emptyset$ with strict infinite descent $Y_{m+1} \subsetneq Y_m$** (`LW-34`), plus unconditional fixed-point collapse $e_1(s)^m(d_1(U_{e_1})) = d_1(U_{e_1})$ in Case (b) ($\lambda_{\min} < \alpha_1^* < \Gamma_1$) and global witness height explosion $\tau_0 \ge K_1$ when $L_0^{(n)} < L^*_{1,0}$ (`LW-37`).
2. **Exact Finite-vs.-Countable `No-Berkeley`, `CofinalFix`, & Infinite-Exception `TailPred` Cliff ([`CountableOrdBCP.lean`](lean/proto_berkeley_cliff/CountableOrdBCP.lean), [`CofinalFixCountableOrd.lean`](lean/proto_berkeley_cliff/CofinalFixCountableOrd.lean), [`StrictMonoGpair.lean`](lean/proto_berkeley_cliff/StrictMonoGpair.lean), [`TailPredCountableOrd.lean`](lean/proto_berkeley_cliff/TailPredCountableOrd.lean), 3,588 lines):**
   Machine-verified across every first-order model of `ZF`: pure `ZF` refutes $\mathsf{BCP}_{\mathrm{rank}}([\mathrm{Ord}]^\omega)$, its atomic-predicate variant, and even cofinal-term fixity $\mathrm{CofinalFixCountableOrd}(\delta)$ via parameter-free Gödel square prefix-tuple coding (`LW-53`)—sharply bracketing `ZFR ⊢ BCP_rank([Ord]^{<ω})` and `KM + TR ⊢ ∀A ∃δ rBC_A(δ)`.
3. **Unconditional `KWP_1` Lower Bound at $\varepsilon = \lambda$ & Ultraproduct Calibration ([Chapter 5](docs/topics/05_weak_choice_op_and_kwp1/README.md)):**
   Proves $\forall \eta < \theta_{\varepsilon+2}\,(V_{\varepsilon+2} \not\hookrightarrow \mathcal{P}(\eta))$ for **all even $\varepsilon \ge \lambda$** from $I(\lambda, \varepsilon)$ alone (bypassing Goldberg Q10.4), characterizes $\mathrm{Ord}$-complete ultrafilters, and proves $Q, Q_{\mathrm{fin}} \not\hookrightarrow \mathcal{P}(\gamma)$ (`¬KWP_1`) in DPT higher Solovay models.
4. **Sharp `1-ext(κ) + TR(κ)`, `L(E)[P_0] + DC_E`, & 1-Generator Laver Algebra Collapse ([Chapters 2 & 4](docs/topics/04_second_order_and_tr/README.md), [`Wave37Gen6Cores.lean`](lean/standalone_cores/Wave37Gen6Cores.lean), [`Wave37Gen8Cores.lean`](lean/standalone_cores/Wave37Gen8Cores.lean)):**
   Pure `ZF` refutes `1-ext(κ) + TR(κ) + (V = HOD_{V_{κ+1}})`, `1-ext(κ) + TR_2(κ)`, `1-ext(κ) + TR(κ+1)`, `1-ext(κ) + TR(κ) + AC_{λ^+}`, and internal $\Sigma_2\text{-}V_{\lambda+3}$ in every $L(E)[P_0] \models \mathrm{ZF} + \mathrm{DC}_E$ (`LW-26`), while bare $\Sigma_1\text{-}V_{\lambda+3}$ in $L(E)[k]$ forces $k^+(w(k)) = k \star w(k)$ and $p_n = (k^+)^n(k) = k_n$ (`LW-32`).
5. **Post-$I_0$ Fine Structure in $M_2$ & Global `ZFR` / `HEF(j)` 2-Parameter Shadow Algebra ([Chapters 2–3](docs/topics/02_rank_into_rank_and_M2/README.md), [`ChoicelessAlgebraicCores.lean`](lean/standalone_cores/ChoicelessAlgebraicCores.lean), [`Wave37Gen9Cores.lean`](lean/standalone_cores/Wave37Gen9Cores.lean)):**
   Full Door I-a coverage via non-fixed PWOs $G = R_\alpha$ (`LW-30`), pure-`ZF` power-set injection $\Psi : \mathcal{T}^*(s_0, k_0) \hookrightarrow \mathcal{P}(J'_{k_0}(\mu))^{\mathcal{L}_3}$, strict linear order $<_{\mathcal{T}^*}$, weak Dedekind-infinitude $\aleph^*(\mathcal{T}^*) > \operatorname{cf}^{M_2}(\theta_{\lambda+2})$ at $\mu = \theta_{\lambda+2}$ (`LW-36`), and exact 2-parameter mutual-application law $\tilde{k}_r^+(\tilde{k}_s) = \widetilde{(k^+(k))}_s$ ($r \ge s$) vs. $\widetilde{((j_{r,s}^+(k))^+(k))}_s$ ($r < s$) inside $\mathrm{HEF}(j)$ (`LW-35`).

See [`docs/overview/main_results.md`](docs/overview/main_results.md) and [`docs/README.md`](docs/README.md) to explore the full corpus.

---

## Reproducible Lean 4.33.1+ Verification

```bash
# Build all 440 Lean 4 modules (39 upstream + 401 original), audit axioms, and run leanchecker --fresh replay
python3 lean/verify.py --replay
```

## Upstream Attribution

The 39 unmodified Lean files in [`lean/upstream_berkeley_base/`](lean/upstream_berkeley_base/) are reproduced verbatim under the MIT License from [`hzyhhzy/large-cardinal-research`](https://github.com/hzyhhzy/large-cardinal-research). See [`NOTICE.md`](NOTICE.md) for full details.
