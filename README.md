# ZFR / Choiceless Large Cardinal Research Corpus (Waves 1–36 + Wave 37+ Evolutionary Campaign)

[![Lean 4.33.1](https://img.shields.io/badge/Lean-4.33.1-blue.svg)](lean/lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

A systematic, two-ended mathematical and formal-verification investigation into the consistency vs. inconsistency of **`ZF + Reinhardt` (`ZFR`)**, **`ZF + Rank-Berkeley` (`rBC`)**, and the surrounding choiceless large cardinal hierarchy (`V_{λ+2} ≺ V_{λ+2}`, `V_{λ+3} ≺ V_{λ+3}`, `ZFR + λ-DC`, `ZF_2 + Super Reinhardt`, `ZF_2 + Totally Reinhardt`), inspired by and extending [`hzyhhzy/large-cardinal-research`](https://github.com/hzyhhzy/large-cardinal-research).

> **Honest Research Status:** Neither the inconsistency nor the relative consistency of `ZF + Reinhardt` (`ZFR`) or `ZF + Rank-Berkeley` (`rBC`) has been settled here — **both remain open**. What this repository provides is a **36-wave, adversarial-audited map of 87 completely exhausted & calibrated barriers (`BANNED-01` – `BANNED-87`)**, **159 structured mathematical reports** (119 Core Wave 2–36 probe/audit reports + 36 Wave 37 Gen-1–Gen-4 Inventor/Prosecutor/Referee reports + 4 milestone syntheses), a curated **[`LIVE_WEAPONS.md`](LIVE_WEAPONS.md)** registry of **22 verified `ESCAPED-ZFC` pure-`ZF` theorems (`LW-01` – `LW-22`)**, an **[`ANTI_FRIENDLY_FIRE_PROTOCOL.md`](ANTI_FRIENDLY_FIRE_PROTOCOL.md)** governing our Wave 37+ Inventor/Prosecutor/Referee evolutionary invention campaign, and **29 Lean 4.33.1 machine-verified modules (35,729 lines, zero `sorry`, zero custom axioms, `leanchecker --fresh` replayed)**.

---

## Repository Structure

```text
.
├── README.md
├── LICENSE
├── NOTICE.md                           # Attribution for unmodified MIT upstream base files
├── DEAD_AND_DONE_BLACKLIST.md          # Canonical registry of BANNED-01 .. BANNED-87 (Waves 1–36)
├── LIVE_WEAPONS.md                     # Curated registry of verified ESCAPED-ZFC pure-ZF weapons (LW-01..22)
├── ANTI_FRIENDLY_FIRE_PROTOCOL.md      # Wave 37+ 4-rule Inventor / ZFC Prosecutor / Referee protocol
├── synthesis/                          # 4 milestone synthesis & seminar reports
│   ├── reinhardt_two_ended_synthesis.md
│   ├── zfr_wave8_synthesis.md
│   ├── zfr_wave9_synthesis.md
│   └── zfr_wave12_seminar_synthesis.md
├── reports/                            # 155 detailed probe, audit, & evolutionary reports (Waves 2–37)
│   ├── wave2_*.md
│   ├── round3/
│   ├── waves4_6/
│   ├── wave8/ .. wave12_seminar/
│   ├── wave13_probes/ .. wave31_probes/
│   ├── wave32_core/ .. wave36_core/
│   ├── wave37_gen1/                    # 9 reports (3 Tracks × Inventor / ZFC Prosecutor / Referee; LW-11..13)
│   ├── wave37_gen2/                    # 9 reports (3 Tracks × Inventor / ZFC Prosecutor / Referee; LW-14..16)
│   ├── wave37_gen3/                    # 9 reports (3 Tracks × Inventor / ZFC Prosecutor / Referee; LW-17..19)
│   └── wave37_gen4/                    # 9 reports (3 Tracks × Inventor / ZFC Prosecutor / Referee; LW-20..22)
├── lean/                               # Lean 4.33.1 formalizations (pure core, no Mathlib)
│   ├── README.md
│   ├── verify.py                       # Deterministic build + axiom audit + leanchecker replay
│   ├── standalone/                     # 14 standalone Lean 4.33.1 modules (Waves 2–10)
│   ├── end2end_zf/                     # 8 original first-order ZF end-to-end modules
│   ├── wave8_8a/                       # 5 Wave 8-A end-to-end ZF modules
│   ├── wave9_9a/                       # 2 Wave 9-A end-to-end ZF modules
│   └── upstream_berkeley_base/         # 39 verbatim MIT base modules from hzyhhzy/large-cardinal-research
└── scripts/                            # Exploratory finite countermodel & computational probes (Python)
    ├── rbc_finite_probe/
    └── reinhardt_lab/
```

---

## Highlights of Verified Results

### 1. Machine-Verified Lean 4.33.1 Formalizations (`lean/`, 29 original modules, 35,729 lines)
- **End-to-End First-Order `ZF` Refutations (`lean/end2end_zf/`, `lean/wave8_8a/`, `lean/wave9_9a/`):**
  - Exact localization of the `No-Berkeley` boundary (`ReinhardtBoundary.lean`, `OrdOmegaR4_1.lean`, `CoarseBerkeley4B1.lean`, `CommutingNoGo6A.lean`): refuting `Ord^ω`-preserving, coarse-Berkeley, and commuting-witness strengthenings directly inside first-order `ZF` (`Bk.ModelsZFAxioms`), while isolating the exact obstruction separating `No-Berkeley` from `rBC(λ)` and `ZFR`.
  - Complete end-to-end first-order `ZF` refutations of `L_ω(A)`-, `V_ω(A)`-, and `V_α(A)`-proto-Berkeley strengthenings (`wave9_9a/Verify9A.lean`, 4,511 lines, zero `CofGtOmega`, internal `gDef` operator).
  - Wave 8-A downward core & Cliff-1 formalization (`wave8_8a/Verify8A.lean`, 6,049 lines).
- **Standalone Core Formalizations (`lean/standalone/`, 14 modules):**
  - Formalized no-go walls, consistency-window reductions, forcing-obstruction lemmas, anti-covering bounds, and structural-dichotomy cores across Waves 2–10.
- **Verification:** Run `python3 lean/verify.py --replay` (requires Lean 4.33.1 and Python 3.9+, zero Mathlib).

### 2. The 87-Entry Dead-and-Done Blacklist (`DEAD_AND_DONE_BLACKLIST.md`) & Live Weapons (`LIVE_WEAPONS.md`)
Every wave from Wave 1 through Core Wave 36 was stress-tested against standard `ZFC` calibration models (`ZFC + I_0(λ)`, `V_{κ_0}` small forcing, `L(ℝ) ⊨ AD`, and Goldberg's `CanonicalModel.pdf` `N`) and logged into [`DEAD_AND_DONE_BLACKLIST.md`](DEAD_AND_DONE_BLACKLIST.md) (`BANNED-01` through `BANNED-87`), while verified `ESCAPED-ZFC` pure-`ZF` theorems are preserved in [`LIVE_WEAPONS.md`](LIVE_WEAPONS.md) (`LW-01..10+`):
- **Waves 1–12 (`BANNED-01` – `BANNED-15`):** `No-Berkeley` downward weakenings, `hzyhhzy` H1–H5 / Trace obstructions, `SVC`/symmetric-model walls, `ZFC + I_0` & `LSA` outer-model barriers, Krivine realizability walls, `PCF`/anti-covering squeeze.
- **Waves 13–24 (`BANNED-16` – `BANNED-53`):** Choiceless `BPI`/Tychonoff, category/topos/`V_α`-Collection/`WISC`, higher-rank descriptive set theory, `E`-recursion/`KP`/`HYP`, Laver/left-distributive algebras, Woodin `HOD`/canonical-model `N`/`N_ν` calibration, `hzyhhzy` `2026-12-26` Trace-principle forensic audit, Tukey order & higher cardinal characteristics.
- **Waves 25–30 (`BANNED-54` – `BANNED-69`):** `HOD_{V_α}` filtrations, Maharam/RVM & complete Boolean algebras, uncountable/Foreman/EF games, approachability/`SSR`/`◇`/`FRP`, linear orders/`OP`/`BQO`, constructive/AFA/weak `ZF` fragments, multi-embedding Ketonen cycles, generic ultrapowers/Foreman duality/`Ω`-logic/arbitrary-size forcing axioms (`PFA`/`MRP`/`MM`), Silver `GCH`/Galvin–Hajnal/Shelah `cov`/canonization, Rudin Dowker/`CWH`/`PMEA`/general topology, higher Borel equivalence relations/`E_j` 3-way phase transition, Shelah `SCT`/almost-free groups/Galois/Krull, `P_κ(γ)` clubs/Menas/Matsubara/`WRP`/`SRP`, `HOD_j`/`ZFR^+`/satisfaction classes/`Aut(M,j)`/Paris models, choiceless functional analysis (`HB`/`BA`/`KM`/`ℓ^2`/`C^*`), proper-class forcing (`CFT`/`ETR`/`Add(Ord,1)`/Class-Easton/`Class-DC_μ`), `α`-recursion/`OTM`/Martin's Cone Lemma/higher sharps `X^{#_Y}`, and weak-choice spectra (`KWP_α`/`PP`/`DCB`/`MC_{<μ}`).
- **Waves 31–36 Pure Set-Theoretic Core (`BANNED-70` – `BANNED-87`):** Exact `DC_ω + DC_ρ({}^ω ρ) + Reinhardt` threshold & 4-wall `ZF_2 + SR` forcing severance; `ZFR + λ-DC` `FPF`/Łoś/Woodin `ℚ_α` rank-2 lifting wall; `SR`/`TR` `No-Berkeley` port & `DC_γ` phase transition; proof theory / interpretability lattice `≤_I` / choice-free `KM + CC_coll` solidity / `j` vs `j^2` recovery boundary; ultrafilters on non-WO `V_{λ+1}`/`V_{λ+2}`/`[V_{λ+1}]^{≤λ}` & `Ult_{Def}(V_{λ+2}, W)`; sharp `V_{θ+2} ⊆ N` anti-commutation cutoff & free Ketonen fibers; even-rank `L(V_{λ+2})` inner-model tower & `ℒ_ω` `DC_ω` cliff; rank-`(λ+2)` forcing classification (`CU(S)`/`Add(λ,1)`/`Nm(λ^+)` `T_{Fix}`-lift/higher `ℙ_{max}(λ)`); `Ord`-length iterate intersections `N_∞(j)` + unconditional pure-`ZF_2` well-foundedness of arbitrary `Ord`-length multi-generator applied towers; choiceless `I_2^{(m)}(λ)` agreement/closure ladder, `Σ_1`/`Σ_2` Suzuki cutoff, & extender base-rank obstruction; choiceless Structural Reflection/`VP`/`C^{(n)}`-Reinhardt hierarchy & Universal Non-Fixity; global embedding roots, cross-critical factorizations, ordinal-level anti-absorption, & pure-`ZF` function hulls `H(j, S)`; odd-rank `L(V_{λ+3})` internal Woodin `I_0` structure & `HOD^{ℒ_3}`; choiceless `WA_n^{ZF}` stratification & Woodin/subcompact/high-jump cardinals above `λ`; eventual-fixity inner model `HEF(j) = N_ω(j)`, pairwise Power-Set breakdown, & `SelfEmb_κ`; virtual/generic Reinhardt & `v-BC ≡ κ(ω)` / `j : V ≺ V[G]`; choiceless Mutual Stationarity, unbounded-product scales, global `¬wCG_δ`, & higher Chang transfer; and 8-way strong compactness / supercompactness splitting & filter extension above `λ`.

---

## Quick Verification

```bash
# Verify all 68 Lean 4.33.1 modules (39 upstream + 29 original), axiom audit, and leanchecker --fresh replay
python3 lean/verify.py --replay
```

## Upstream Attribution

The 39 unmodified Lean files in [`lean/upstream_berkeley_base/`](lean/upstream_berkeley_base/) are reproduced verbatim under the MIT License from [`hzyhhzy/large-cardinal-research`](https://github.com/hzyhhzy/large-cardinal-research). See [`NOTICE.md`](NOTICE.md) for full details.
