# ZFR / Choiceless Large Cardinal Research Corpus (Waves 1–37 + Final Distillation & Kill-Shot — Paused)

[![Lean 4.33.1](https://img.shields.io/badge/Lean-4.33.1-blue.svg)](lean/lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

A systematic, two-ended mathematical and formal-verification investigation into the consistency vs. inconsistency of **`ZF + Reinhardt` (`ZFR`)**, **`ZF + Rank-Berkeley` (`rBC`)**, and the surrounding choiceless large cardinal hierarchy (`V_{λ+2} ≺ V_{λ+2}`, `V_{λ+3} ≺ V_{λ+3}`, `ZFR + λ-DC`, `ZF_2 + Super Reinhardt`, `ZF_2 + Totally Reinhardt`), inspired by and extending [`hzyhhzy/large-cardinal-research`](https://github.com/hzyhhzy/large-cardinal-research).

> **Honest Research Status (2026-12-30):** Neither the inconsistency nor the relative consistency of `ZF + Reinhardt` (`ZFR`), `ZF + Rank-Berkeley` (`rBC`), `V_{λ+3} ≺ V_{λ+3}`, `ZFR + λ-DC`, `ZF_2 + TR`, or `1-ext(κ) + TR(κ)` has been settled here — **all remain open**. Start with **[`DISTILLED_CORE.md`](DISTILLED_CORE.md)** for the **5 standalone core theorems**, the **Final `ZFR + λ-DC` Kill-Shot verdicts**, the **Dedicated `ZF_2 + TR` Campaign (T1–T3 + Cracks 1–2 & Residual Strike)**, and the **Final Clean-Sheet `ZFR ⊢ ⊥` Audit (6/6 killed)**. The full archive preserves **87 calibrated barriers (`BANNED-01` – `BANNED-87`)**, **178 structured mathematical reports** (119 Core Wave 2–36 reports + 45 Wave 37 Gen-1–Gen-5 reports + 2 Final `ZFR + λ-DC` Kill-Shot reports + 6 `ZF_2 + TR` T1–T3, Crack 1–2, & Residual Strike reports + 2 Clean-Sheet `ZFR ⊢ ⊥` Local/Global Root reports + 4 milestone syntheses), a frozen **[`LIVE_WEAPONS.md`](LIVE_WEAPONS.md)** registry (`LW-01` – `LW-25`), and **32 original Lean 4.33.1 machine-verified modules (39,765 lines; 71 modules / 46,078 lines including 39 untouched MIT upstream base files; zero `sorry`, zero custom axioms, `leanchecker --fresh` replayed)**.

---

## Repository Structure

```text
.
├── README.md
├── DISTILLED_CORE.md                   # START HERE: 5 distilled core theorems, literature audit, Lean highlights, & Kill-Shot / TR verdicts
├── LICENSE
├── NOTICE.md                           # Attribution for unmodified MIT upstream base files
├── DEAD_AND_DONE_BLACKLIST.md          # Canonical registry of BANNED-01 .. BANNED-87 (Waves 1–36)
├── LIVE_WEAPONS.md                     # Frozen Wave 1–37 Gen-5 registry of ESCAPED-ZFC pure-ZF weapons (LW-01..25)
├── ANTI_FRIENDLY_FIRE_PROTOCOL.md      # Wave 37 4-rule Inventor / ZFC Prosecutor / Referee protocol
├── synthesis/                          # 4 milestone synthesis & seminar reports
│   ├── reinhardt_two_ended_synthesis.md
│   ├── zfr_wave8_synthesis.md
│   ├── zfr_wave9_synthesis.md
│   └── zfr_wave12_seminar_synthesis.md
├── reports/                            # 174 detailed probe, audit, evolutionary, Kill-Shot, TR, & Clean-Sheet reports
│   ├── wave2_*.md .. wave36_core/      # 119 Core Wave 2–36 reports
│   ├── wave37_gen1/ .. wave37_gen5/    # 45 Wave 37 Gen-1–Gen-5 reports (5 gens × 9 reports; LW-11..25)
│   ├── final_killshot/                 # 2 Final ZFR + λ-DC Kill-Shot obstruction reports (Strikes A & B)
│   ├── tr_campaign/                    # 6 Dedicated ZF_2 + TR reports (Routes T1–T3 + Cracks 1–2 & Residual Strike)
│   └── zfr_clean_sheet/                # 2 Final Clean-Sheet ZFR ⊢ ⊥ Local & Global Root audits (6/6 candidates killed)
├── lean/                               # Lean 4.33.1 formalizations (pure core, no Mathlib)
│   ├── README.md
│   ├── verify.py                       # Deterministic build + axiom audit + leanchecker replay
│   ├── standalone/                     # 15 standalone Lean 4.33.1 modules (18,216 lines; incl. DistilledWave37Cores.lean)
│   ├── end2end_zf/                     # 9 original first-order ZF end-to-end modules (9,926 lines; incl. LeastRankBerkeley.lean)
│   ├── wave8_8a/                       # 5 Wave 8-A end-to-end ZF modules (6,049 lines)
│   ├── wave9_9a/                       # 3 Wave 9-A end-to-end ZF modules (5,574 lines; incl. CountableOrdBCP.lean)
│   └── upstream_berkeley_base/         # 39 verbatim MIT base modules from hzyhhzy/large-cardinal-research (6,313 lines)
└── scripts/                            # Exploratory finite countermodel & computational probes (Python)
    ├── rbc_finite_probe/
    └── reinhardt_lab/
```

---

## Highlights of Verified Results

### 1. Machine-Verified Lean 4.33.1 Formalizations (`lean/`, 32 original modules, 39,765 lines)
- **NEW — End-to-End First-Order `ZF` Razor-Edge $[\mathrm{Ord}]^\omega$ Cliff ([`lean/wave9_9a/CountableOrdBCP.lean`](lean/wave9_9a/CountableOrdBCP.lean), 1,063 lines):**
  - Proves across **every first-order model `Bk.ModelsZFAxioms V` of `ZF`** (zero `AC`/`DC`/`KM`): `no_boundedCritCountableOrd` ($\mathrm{ZF} \vdash \neg\mathsf{BCP}_{\mathrm{rank}}([\mathrm{Ord}]^\omega)$) and the strictly stronger atomic-predicate refutation `no_predRankBerkeleyCountableOrd` (381 declarations audited, `leanchecker --fresh` exit 0) — razor-sharp against `ZFR ⊢ BCP([Ord]^{<ω})` and `KM + TR ⊢ ∀A ∃δ rBC_A(δ)`.
- **NEW — End-to-End First-Order `ZF` Least Rank-Berkeley Formalization ([`lean/end2end_zf/LeastRankBerkeley.lean`](lean/end2end_zf/LeastRankBerkeley.lean), 2,287 lines):**
  - Proves across **every first-order model `Bk.ModelsZFAxioms V` of `ZF`** (including nonstandard models, zero `AC`/`DC`/`SR`/`TR`): the universal $\lambda_{\min}$-floor & zero-fixity gap (`least_rBC_universal_floor`) and **unconditional $\operatorname{cf}(\lambda_{\min}) = \omega$** (`least_rBC_cofinality_omega`) from `LeastRankBerkeley lam` alone (628 declarations audited, `leanchecker --fresh` exit 0).
- **NEW — Zero-Import Distilled Wave 37 & `ZFR + λ-DC` Cores ([`lean/standalone/DistilledWave37Cores.lean`](lean/standalone/DistilledWave37Cores.lean), 686 lines):**
  - Verifies `phi_not_internal` ($\Phi \not\triangleleft \Phi$, zero axioms), `disjoint_image_iff` (2-Line Disjoint-Image Lemma, zero axioms), `twin_section_fix_inter` & `range_fixity_of_pullback_fix` (zero axioms), `exact_enum_collapse` & `global_case_R_forced` (zero axioms), and `kappa_dc_equiv_lambda_dc` (`ZFR + κ_0-DC ⟺ ZFR + λ-DC`) (`leanchecker --fresh` exit 0).
- **End-to-End First-Order `ZF` Refutations (`lean/end2end_zf/`, `lean/wave8_8a/`, `lean/wave9_9a/`):**
  - Exact localization of the `No-Berkeley` boundary (`ReinhardtBoundary.lean`, `OrdOmegaR4_1.lean`, `CoarseBerkeley4B1.lean`, `CommutingNoGo6A.lean`): refuting `Ord^ω`-preserving, coarse-Berkeley, and commuting-witness strengthenings directly inside first-order `ZF` (`Bk.ModelsZFAxioms`), while isolating the exact obstruction separating `No-Berkeley` from `rBC(λ)` and `ZFR`.
  - Complete end-to-end first-order `ZF` refutations of `L_ω(A)`-, `V_ω(A)`-, and `V_α(A)`-proto-Berkeley strengthenings (`wave9_9a/Verify9A.lean`, 4,511 lines, zero `CofGtOmega`, internal `gDef` operator).
  - Wave 8-A downward core & Cliff-1 formalization (`wave8_8a/Verify8A.lean`, 6,049 lines).
- **Prior Standalone Core Formalizations (`lean/standalone/`, 14 prior modules, 17,530 lines):**
  - Formalized no-go walls, consistency-window reductions, forcing-obstruction lemmas, anti-covering bounds, and structural-dichotomy cores across Waves 2–10.
- **Verification:** Run `python3 lean/verify.py --replay` (requires Lean 4.33.1 and Python 3.9+, zero Mathlib).

### 2. Distilled Core, Final `ZFR + λ-DC` Kill-Shot, `ZF_2 + TR` Campaign (T1–T3), & Complete 87-Barrier Map
- **[`DISTILLED_CORE.md`](DISTILLED_CORE.md):** Executive distillation of the **5 genuinely standalone theorems**, the **Final `ZFR + λ-DC` Kill-Shot verdicts** ([Strike A](reports/final_killshot/strike_A_zfr_lambda_dc_fpf_uniformization.md), [Strike B](reports/final_killshot/strike_B_lambda_dc_M2_regimeI_decapitation.md)), and the **Dedicated `ZF_2 + TR` Campaign** ([Route T1](reports/tr_campaign/route_T1_cliff_downward_cut.md), [Route T2](reports/tr_campaign/route_T2_set_exhaustion_killshot.md), [Route T3](reports/tr_campaign/route_T3_TR_vs_OP_KWP1.md)).
- **[`DEAD_AND_DONE_BLACKLIST.md`](DEAD_AND_DONE_BLACKLIST.md) (`BANNED-01` – `BANNED-87`) & [`LIVE_WEAPONS.md`](LIVE_WEAPONS.md) (`LW-01` – `LW-25`, frozen):**
  - **Waves 1–12 (`BANNED-01` – `BANNED-15`):** `No-Berkeley` downward weakenings, `hzyhhzy` H1–H5 / Trace obstructions, `SVC`/symmetric-model walls, `ZFC + I_0` & `LSA` outer-model barriers, Krivine realizability walls, `PCF`/anti-covering squeeze.
  - **Waves 13–24 (`BANNED-16` – `BANNED-53`):** Choiceless `BPI`/Tychonoff, category/topos/`V_α`-Collection/`WISC`, higher-rank descriptive set theory, `E`-recursion/`KP`/`HYP`, Laver/left-distributive algebras, Woodin `HOD`/canonical-model `N`/`N_ν` calibration, `hzyhhzy` `2026-12-26` Trace-principle forensic audit, Tukey order & higher cardinal characteristics.
  - **Waves 25–30 (`BANNED-54` – `BANNED-69`):** `HOD_{V_α}` filtrations, Maharam/RVM & complete Boolean algebras, uncountable/Foreman/EF games, approachability/`SSR`/`◇`/`FRP`, linear orders/`OP`/`BQO`, constructive/AFA/weak `ZF` fragments, multi-embedding Ketonen cycles, generic ultrapowers/Foreman duality/`Ω`-logic/arbitrary-size forcing axioms, Silver `GCH`/Galvin–Hajnal/Shelah `cov`/canonization, Rudin Dowker/`CWH`/`PMEA`, higher Borel equivalence relations, Shelah `SCT`/almost-free groups/Galois/Krull, `P_κ(γ)` clubs/`WRP`/`SRP`, `HOD_j`/`ZFR^+`/satisfaction classes/`Aut(M,j)`/Paris models, choiceless functional analysis, proper-class forcing, `α`-recursion/`OTM`/higher sharps, and weak-choice spectra.
  - **Waves 31–36 Pure Set-Theoretic Core (`BANNED-70` – `BANNED-87`):** Exact `DC_ω + DC_ρ({}^ω ρ) + Reinhardt` threshold & 4-wall `ZF_2 + SR` forcing severance; `ZFR + λ-DC` `FPF`/Łoś/Woodin `ℚ_α` rank-2 lifting wall; `SR`/`TR` `No-Berkeley` port & `DC_γ` phase transition; proof theory / interpretability lattice `≤_I` / `KM + CC_coll` solidity; ultrafilters on non-WO `V_{λ+1}`/`V_{λ+2}`; sharp `V_{θ+2} ⊆ N` anti-commutation cutoff & free Ketonen fibers; even-rank `L(V_{λ+2})` tower; rank-`(λ+2)` forcing classification; `Ord`-length iterate intersections `N_∞(j)`; choiceless `I_2^{(m)}(λ)` & extender base-rank obstruction; choiceless `SR`/`VP`/`C^{(n)}`-Reinhardt & Universal Non-Fixity; global embedding roots, ordinal anti-absorption, & pure-`ZF` function hulls `H(j, S)`; odd-rank `L(V_{λ+3})` internal Woodin `I_0` structure; choiceless `WA_n^{ZF}` stratification; eventual-fixity `HEF(j) = N_ω(j)` & pairwise Power-Set breakdown; virtual/generic Reinhardt; choiceless Mutual Stationarity & higher Chang transfer; and 8-way strong compactness / supercompactness splitting & filter extension above `λ`.
  - **Wave 37 Gen-1–Gen-5 (`LW-11` – `LW-25`), Final Kill-Shot, & `ZF_2 + TR` Campaign (T1–T3):** Five adversarial Inventor / ZFC Prosecutor / Referee generations distilled into [`DISTILLED_CORE.md`](DISTILLED_CORE.md), followed by the two-strike `ZFR + λ-DC` Kill-Shot and the three-route `ZF_2 + TR` campaign.

---

## Quick Verification

```bash
# Verify all 71 Lean 4.33.1 modules (39 upstream + 32 original), axiom audit, and leanchecker --fresh replay
python3 lean/verify.py --replay
```

## Upstream Attribution

The 39 unmodified Lean files in [`lean/upstream_berkeley_base/`](lean/upstream_berkeley_base/) are reproduced verbatim under the MIT License from [`hzyhhzy/large-cardinal-research`](https://github.com/hzyhhzy/large-cardinal-research). See [`NOTICE.md`](NOTICE.md) for full details.
