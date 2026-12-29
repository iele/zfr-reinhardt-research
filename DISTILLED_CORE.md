# Distilled Core Results & Final Audit (`ZFR` / `rBC` / `ZFR + λ-DC`)

> **Campaign Status (2026-12-29): PAUSED AFTER FINAL DISTILLATION & KILL-SHOT.**  
> Routine `LW` expansion was frozen at Wave 37 Gen-5 (`LW-25` in [`LIVE_WEAPONS.md`](LIVE_WEAPONS.md)). After a brutal literature-novelty audit, Lean 4.33.1 machine verification of the cleanest theorems, and a final zero-bloat two-strike Kill-Shot test of `ZFR + λ-DC`, all further offensive waves have been paused.

---

## 0. Honest Bottom Line (Zero Hype)

- **Open Problems Unsettled:** Neither the inconsistency nor the relative consistency of **`ZF + Reinhardt` (`ZFR`)**, **`ZF + Rank-Berkeley` (`rBC`)**, **`ZF + (V_{λ+3} ≺ V_{λ+3})`**, or **`ZFR + λ-DC`** was proved here. All four remain open.
- **Why We Distilled:** Across Waves 1–37 (36 core waves + 5 Wave 37 evolutionary generations + 2 Final Kill-Shot strikes), [`DEAD_AND_DONE_BLACKLIST.md`](DEAD_AND_DONE_BLACKLIST.md) accumulated 87 calibrated barriers (`BANNED-01`–`BANNED-87`) and [`LIVE_WEAPONS.md`](LIVE_WEAPONS.md) accumulated 25 entries (`LW-01`–`LW-25`). Many intermediate `LW` clauses are technical internal-engine lemmas tied to our custom scaffolding rather than standalone theorems of independent mathematical interest.
- **What Survives Pruning:** Below are the **5 genuinely clean, standalone core results** extracted from the entire corpus — each audited against primary literature (Goldberg `2106.05916`, `2201.11557`, `2006.01084`, `UniquenessOfElementaryEmbeddings`, `EvenOrdinalsAndTheKunenInconsistency`, `CanonicalModel.pdf`; Schlutzenberg `2002.01215`, `2006.01077`; Bagaria–Koellner–Woodin `1705.05921`; `hzyhhzy/large-cardinal-research`) — followed by our **Lean 4.33.1 kernel-replayed formalizations** and the **Final `ZFR + λ-DC` Kill-Shot obstruction verdicts**.

---

## 1. The Five Distilled Standalone Core Theorems

### Core 1 — Least Rank-Berkeley Universal Floor & Unconditional $\operatorname{cf}(\lambda_{\min}) = \omega$ (Plain `ZF`)
- **Origin:** `LW-24`(5) (Wave 37 Gen-5 Track B, Referee-strengthened Prosecutor Theorem P4).
- **Statement (pure `ZF`, zero `AC`/`DC`/`SR`/`TR`):** Let $\lambda_{\min}$ be the least rank-Berkeley cardinal of $V$. There exists an ordinal $\beta^*_{\min} \in \mathrm{Ord}$ (obtained via one instance of `ZF` Replacement over $\gamma < \lambda_{\min}$) such that:
  1. *(Universal $\lambda_{\min}$-Floor & Zero-Fixity Gap):* For every closed limit $\tau > \max(\beta^*_{\min}, \lambda_{\min})$ (and in fact every limit $\tau > \max(\beta^*_{\min}, \lambda_{\min}) + \omega$ and every nontrivial $j : V_\tau \prec_{\Sigma_2} V_\tau$ with $\operatorname{crit}(j) < \lambda_{\min}$):
     $$\lambda(j) \ge \lambda_{\min} \qquad\text{and}\qquad \operatorname{Fix}_{\mathrm{Ord}}(j) \cap [\operatorname{crit}(j), \lambda_{\min}) = \emptyset.$$
  2. *(Unconditional $\omega$-Cofinality):* Applying `RankBerkeley`($\lambda_{\min}$) to a single $\Theta$-closed limit $\chi > \max(\beta^*_{\min}, \lambda_{\min})$ inside $V_{\chi + (\lambda_{\min}+1) + 5}$ pins $\chi$ and $\lambda_{\min}$, yielding a restricted $j : V_\chi \prec V_\chi$ with $\operatorname{crit}(j) < \lambda_{\min}$ and $j(\lambda_{\min}) = \lambda_{\min}$, hence $\lambda(j) = \lambda_{\min}$ and **$\operatorname{cf}(\lambda_{\min}) = \omega$**.
- **Honest Literature Audit:** Clean ~10-line pure-`ZF` theorem that is **absent** from Goldberg `2106.05916` / `2201.11557`, Bagaria–Koellner–Woodin `1705.05921`, and `hzyhhzy/large-cardinal-research/berkeley/Rank-Berkeley-Mahlo.md` (which proves that a rank-Berkeley cardinal is a limit of rank-Berkeley cardinals only *above* it, or assumes a fixing embedding). Under `ZFR + λ-DC` (`V_λ ⊨ ZFC`), Kunen already forces $\lambda_{\min} = \lambda$ of cofinality $\omega$, but Core 1 requires **neither `ZFR` nor any choice**.
- **Lean 4.33.1 Status:** **100% End-to-End First-Order `ZF` Machine-Verified** in [`lean/end2end_zf/LeastRankBerkeley.lean`](lean/end2end_zf/LeastRankBerkeley.lean) (2,287 lines):
  - `Bk.ModelsZFAxioms.least_rBC_universal_floor`
  - `Bk.ModelsZFAxioms.least_rBC_cofinality_omega_of_fixing`
  - `Bk.ModelsZFAxioms.least_rBC_cofinality_omega` (unconditional from `LeastRankBerkeley lam` alone, across **every** first-order model of `ZF`, including nonstandard models; 628 declarations audited, only standard Lean axioms, `leanchecker --fresh` exit 0).

---

### Core 2 — Filter Self-Internality Refutation ($\Phi \not\triangleleft \Phi$), Empty-Intersection Fibers, & Stone-Dense Non-Lifting (Pure `ZF`)
- **Origin:** `LW-12`(1)–(3) & `LW-14`(1) (Wave 37 Gen-1 & Gen-2 Track A).
- **Statement (pure `ZF`, zero `AC`/`DC_ω`):** Let $\mathcal{E}_0 = \{s \in V_{\lambda+1} : s^+ \in \mathcal{E}^{\mathrm{nt}}(V_{\lambda+1})\}$, $\mathcal{F}_n(s) = \{k \in \mathcal{E}^{\mathrm{nt}}(V_{\lambda+2}) : k \upharpoonright V_\lambda = s \land k^+ \in \mathcal{E}_n(V_{\lambda+3})\}$, $\mathcal{F}_3(s) = \bigcap_n \mathcal{F}_n(s)$.
  1. *(Filter Self-Internality Refutation $\Phi \not\triangleleft \Phi$):* For any $D \subseteq \mathcal{E}_0$ and any family $\langle \Phi(s) : s \in D \rangle$ of countably complete proper filters on $\mathcal{E}_0$ satisfying $\{t \in \mathcal{E}_0 : \operatorname{crit}(t) < \operatorname{crit}(s)\} \in \Phi(s)$ (with $h(A) := \{s \in D : (s^+)^{-1}[A] \in \Phi(s)\}$), **no** countably complete proper filter $\Phi_0$ on $\mathcal{E}_0$ satisfies $D \in \Phi_0 \land \forall A \subseteq \mathcal{E}_0\,(A \in \Phi_0 \Rightarrow h(A) \in \Phi_0)$.
  2. *(Empty-Intersection Fibers under `ZF + (V_{λ+3} ≺ V_{λ+3})`)*: There exist $s^* \in \mathcal{E}_0$ whose finite-level fibers $\mathcal{F}_0(s^*) \supseteq \mathcal{F}_1(s^*) \supseteq \cdots$ are all nonempty while $\bigcap_{n < \omega} \mathcal{F}_n(s^*) = \emptyset$.
  3. *(Stone-Dense Non-Lifting under `ZF + (V_{λ+4} ≺_{Σ_1} V_{λ+4})`)*: For every $\Delta_0(V_{\lambda+3}, \mathrm{Sat}_{V_{\lambda+3}})$-definable fiber subcollection (and every $\mathcal{L}_3$-definable one in $M_2$), $\operatorname{int}_{\tau_{\mathrm{St}}}(\mathcal{L}_{4,1}(s_0)) = \emptyset$: no lifted $k_0 \in \mathcal{L}_{4,1}(s_0)$ is Stone-isolated in $\mathcal{F}_3(s_0)$.
- **Honest Literature Audit:** Clause (1) generalizes Kunen/Goldberg/Schlutzenberg ultrafilter irreflexivity ($\mu \not\sqsubset \mu$) from ultrafilters to arbitrary countably complete proper filters in 6 lines with zero Choice. Clauses (2)–(3) extend Schlutzenberg's (`2006.01077`) fiber-splitting phenomena at $V_{\lambda+3}$ to Stone-topology density and empty countable intersections in pure `ZF` (without `DC_ω`), strictly escaping `ZFC + I_0(λ)` (`E_3 = ∅`).
- **Lean 4.33.1 Status:** Abstract pure-`ZF` core of Clause (1) verified with **zero axioms** (`phi_not_internal` & `phi_not_internal_neg_empty`) in [`lean/standalone/DistilledWave37Cores.lean`](lean/standalone/DistilledWave37Cores.lean) (`leanchecker --fresh` exit 0).

---

### Core 3 — 2-Line Disjoint-Image Lemma, Unconditional $\operatorname{otp}(W) \ge \theta_{\lambda+2}$, & Regime I Self-Closed Twin-Section `(C^*, W_{C^*})` (Pure `ZF` in $M_2$)
- **Origin:** `LW-23`(1)–(3) (Wave 37 Gen-5 Track A; audited by Prosecutor Theorems P1–P2 and Referee Bonus Theorems R-1 & R-2).
- **Statement (pure `ZF` inside $M_2 = \mathcal{L}_3[i \upharpoonright V_{\lambda+4}]$):**
  1. *(2-Line Disjoint-Image Lemma):* For every $s_0 \in E_3$, $k_0, h \in \mathcal{F}_3(s_0)$, and $B \in V_{\lambda+2}$:
     $$k_0(B) \in \operatorname{ran}(h) \iff h(B) = k_0(B).$$
     Together with flat coding of $V_{\lambda+1}$-indexed families into $V_{\lambda+2}$, this yields exact-agreement Stone-density for arbitrary $B \in V_{\lambda+2}$ and proves **unconditionally across all regimes** that $\operatorname{otp}(W) \ge \theta_{\lambda+2}$ (where $P = S_{W, \gamma_\infty^*}$ is the finite-stage collapse of $\mathcal{L}_{4,1}^{M_2}$).
  2. *(`h ↦ μ_h` Injectivity & Same-Fiber Square `h^+(h) = k_1`):* Via the pure-`ZF` $(V_{\lambda+2}, G)^\#$ ultrapower identity $j_{h, C}^{(2)} = \ell_{h, \gamma} \upharpoonright L_{\Theta_2^{(C)}}(V_{\lambda+2}, C) = i_{\mu_h}^{M_C^{(2)}} \upharpoonright L_{\Theta_2^{(C)}}(V_{\lambda+2}, C)$, the map $h \mapsto \mu_h$ is **injective** on $S_{\{\gamma_\#\}, \gamma}(s_0)$. For every $k_0 \in P(s_0)$ ($k_1 = k_0^+(k_0)$), there exists $h^* \in (\mathcal{F}_3(s_0) \setminus \{k_0\}) \cap \mathcal{S}_T(s_0)$ with $(h^*)^+(h^*) = k_1$, $\mu_{h^*} \neq \mu_{k_0}$, $(h^*)^+(\mu_{h^*}) = \mu_{k_1} = k_0^+(\mu_{k_0})$, and Left-Distributivity range-fixity $\operatorname{ran}(\ell_{h^*, \gamma} \upharpoonright \gamma_*) \cap \operatorname{Fix}(J'_{k_1}) = \operatorname{Fix}(\ell_{h^*, \gamma}) \cap \gamma_*$.
  3. *(Regime I Self-Closed Twin-Section `(C^*, W_{C^*})`)*: Under Regime I ($\forall s \in D_P,\, P(s) = \{k_s\}$, graph $G_P \in V_{\lambda+3}$), $C^* := (h^*)^{-1}[k_0^+(G_P)] \in V_{\lambda+3}$ is a second self-closed global section on $D_P$ with $C^*(s_0) = h^* \notin P(s_0)$, $C^* \upharpoonright k_0(D_P) = (h^*)^+(C^*) = G_P \upharpoonright k_0(D_P)$, and $W_{C^*} = \operatorname{Fix}(\ell_{h^*, \gamma}) \cap J'_{k_0}(W)$ satisfying $C^* = \operatorname{graph}(S_{W_{C^*}, \gamma_\infty^*})$ and $W_{C^*} \setminus W \neq \emptyset \neq W \setminus W_{C^*}$.
- **Honest Literature Audit:** Cleanest original structural package from Wave 37 Track A, building directly on Schlutzenberg's (`2006.01077`) $M_2 = L(V_{\lambda+3})[i \upharpoonright V_{\lambda+4}]$ analysis. Prosecutor Theorem P1 honestly established that the *unfibered* counterparts of `h^+(h) = k_1` and `(V_λ, G)^#` pullback calibrate inside `M_0 = L(V_{λ+1})[j ↾ V_{λ+2}]` (`ZFC + I_0(λ)`), whereas every **same-fiber** clause (`h^* ∈ ℱ_3(s_0) \ {k_0}`, `μ_{h^*} ≠ μ_{k_0}`, `h^*(B) = k_0(B)`, `(C^*, W_{C^*})`) strictly fails in `M_0` (where $\mathcal{F}_1^{M_0}(s_0) = \{s_0\}$). Final Kill-Shot Strike B proved that `(C^*, W_{C^*})` does **not** refute Regime I (see §3).
- **Lean 4.33.1 Status:** Pure-algebraic cores of (1), (2), and (3) (`disjoint_image_iff`, `disjoint_image_iff_mem`, `twin_section_fix_inter`, `range_fixity_of_pullback_fix` — all **zero axioms**) verified in [`lean/standalone/DistilledWave37Cores.lean`](lean/standalone/DistilledWave37Cores.lean) (`leanchecker --fresh` exit 0).

---

### Core 4 — Sharp Anti-Commutation, Ordinal Anti-Absorption, `HEF` Power-Set Breakdown, & Exact Enumeration Collapse (Pure `ZF_2` / `ZFR`)
- **Origin:** `LW-01`, `LW-02`, `LW-06`, `LW-25`(1)(b) (Waves 32–35 & Wave 37 Gen-5 Track C).
- **Statement (pure `ZF` / `ZF_2` / `ZFR`):**
  1. *(Sharp Anti-Commutation):* If $j : V_\alpha \prec V_\alpha$ and $e : V_{\theta+1} \prec N$ satisfy $\operatorname{crit}(j) < \theta = \operatorname{crit}(e)$ and **$V_{\theta+2} \subseteq N$**, then $j(e) \neq e$ (sharp: $V_{\theta+1} \subseteq N$ is `I_0(λ)`-compatible). Consequently $k^+(j) = j \implies \operatorname{crit}(k) > \lambda(j)$ unconditionally.
  2. *(Ordinal-Level Anti-Absorption):* In pure `ZF_2`, no nontrivial $k, i : V \prec V$ satisfy $\operatorname{ran}(i \upharpoonright \mathrm{Ord}) \subseteq \operatorname{Fix}_{\mathrm{Ord}}(k)$; hence $(k \circ i)^n \neq i^n$ and $(i \circ k)^n \neq i^n$ for all $n \ge 1$.
  3. *(Pairwise `HEF` Power-Set Breakdown):* In pure `ZFR`, $\mathrm{HEF}(j) = N_\omega(j) \models \mathrm{ZF} + \neg\mathrm{AC}$; whenever $k^+(j) = j$, $k \upharpoonright V_{\mu+1}^{\mathrm{HEF}(j)} \notin \mathrm{HEF}(j)$ and **$\mathrm{HEF}(j) \cap \mathrm{HEF}(k) \not\models \mathrm{Power\ Set}$** at $X = V_{\lambda(k)}^{\mathrm{HEF}(j)}$.
  4. *(Exact Enumeration Collapse & Global Case-(R) Extinction):* Whenever a $j$-fixed set of ordinals $R$ (with enumeration $e_R$) has $j$ moving some $\alpha \in R$ ($\operatorname{crit}(j) = \kappa_0$, $\lambda(j) = \sup_n \kappa_n$), the least $j_s$-moved element of $R$ collapses unconditionally to $\mu_0(j_s, R) = e_R(\kappa_s)$ and $\sup_s \mu_0(j_s, R) = \sup e_R[\lambda(j)]$; consequently, for every pair $k^+(j) = j$, all global interleaving Cases (L)/(G$_s$) are identically empty (`global_case_R_forced`).
- **Honest Literature Audit:** Clause (1) sharpens Goldberg's commuting-embedding rigidity (`UniquenessOfElementaryEmbeddings`) to the exact $V_{\theta+2} \subseteq N$ rank threshold (with adjacent commuting-witness no-go already formalized end-to-end in `CommutingNoGo6A.lean`). Clauses (2), (3), and (4) are compact, self-contained pure-`ZF_2` theorems not explicitly isolated in Goldberg `2006.01084` / Schlutzenberg `2002.01215`.
- **Lean 4.33.1 Status:** Exact pure-ordinal core of Clause (4) (`exact_enum_collapse`, `iter_enum_bound`, `global_case_R_forced`, **zero axioms**) verified in [`lean/standalone/DistilledWave37Cores.lean`](lean/standalone/DistilledWave37Cores.lean); commuting-witness boundary end-to-end first-order `ZF` verified in [`lean/end2end_zf/CommutingNoGo6A.lean`](lean/end2end_zf/CommutingNoGo6A.lean).

---

### Core 5 — Exact `ZFR + κ_0-DC ⟺ ZFR + λ-DC` Collapse & Six Sharp `ZFR + λ-DC` Obstruction Theorems
- **Origin:** Final Kill-Shot Strikes A & B ([`strike_A_zfr_lambda_dc_fpf_uniformization.md`](reports/final_killshot/strike_A_zfr_lambda_dc_fpf_uniformization.md), [`strike_B_lambda_dc_M2_regimeI_decapitation.md`](reports/final_killshot/strike_B_lambda_dc_M2_regimeI_decapitation.md)).
- **Statement & Scope Correction:**
  - In `ZFR`, $\kappa_0\text{-DC} \iff \lambda\text{-DC} \iff (<\lambda^+)\text{-DC}$ (pushed along $j^n$ and spliced across $\operatorname{cf}(\lambda) = \omega$).
  - *Correction to `BANNED-87` Thm 1.2(3):* Under `ZFR + λ-DC`, Goldberg (`2006.01084` §5) yields global `FEP(λ^+)`, `FPF` Representation, `Almost-UA`, and `U ∩ HOD ∈ HOD` on **every ordinal $\delta \in \mathrm{Ord}$** (not merely bounded $\delta$).
  - Nonetheless, six sharp structural obstruction theorems (§3 below) seal every attempted contradiction from combining `FPF` / `FEP(λ^+)` / `Almost-UA` / `U ∩ HOD ∈ HOD` / `N_ω(j)` / `No-Berkeley` / `M_2 ⊨ λ-DC` with `λ^+` choice failure or Regime I twin-sections, with every mechanism faithfully calibrated inside `ZFC + I_0(λ)` (`L(V_{λ+1})`, `M_0`, `+ V_{λ+1}^#`), `L(ℝ) ⊨ AD`, and Goldberg's `CanonicalModel.pdf` `N`.
- **Lean 4.33.1 Status:** `dc_mono`, `dc_of_cofinal_seq`, `kappa_dc_equiv_lambda_dc` verified in [`lean/standalone/DistilledWave37Cores.lean`](lean/standalone/DistilledWave37Cores.lean) (`leanchecker --fresh` exit 0).

---

## 2. Lean 4.33.1 Verification Highlight Table

All **70 Lean 4.33.1 modules** (**31 original modules = 38,702 lines** + **39 untouched MIT upstream modules = 6,313 lines**, total **45,015 lines**) compile with `-DwarningAsError=true`, **zero `sorry`**, **zero custom axioms** (only standard `propext`, `Classical.choice`, `Quot.sound`), and clean-room **`leanchecker --fresh`** kernel replay:

| Module | Group | Lines | Key Verified Theorems | Kernel Replay |
| :--- | :--- | ---: | :--- | :--- |
| **[`LeastRankBerkeley.lean`](lean/end2end_zf/LeastRankBerkeley.lean)** *(NEW)* | `end2end_zf` | **2,287** | `Bk.ModelsZFAxioms.least_rBC_universal_floor`, `least_rBC_cofinality_omega_of_fixing`, **unconditional `least_rBC_cofinality_omega`** across all first-order models of `ZF` (628 decls audited) | `leanchecker --fresh` **PASS (exit 0)** |
| **[`DistilledWave37Cores.lean`](lean/standalone/DistilledWave37Cores.lean)** *(NEW)* | `standalone` | **686** | `phi_not_internal` (0 axioms), `disjoint_image_iff` (0 axioms), `twin_section_fix_inter` (0 axioms), `exact_enum_collapse` & `global_case_R_forced` (0 axioms), `kappa_dc_equiv_lambda_dc` (124 decls audited) | `leanchecker --fresh` **PASS (exit 0)** |
| [`ReinhardtBoundary.lean`](lean/end2end_zf/ReinhardtBoundary.lean) + 7 core `end2end_zf/` modules | `end2end_zf` | 7,639 | End-to-end first-order `ZF` refutations of `Ord^ω`-preserving (`OrdOmegaR4_1`), coarse-Berkeley (`CoarseBerkeley4B1`), and commuting-witness (`CommutingNoGo6A`) strengthenings | `leanchecker --fresh` **PASS (exit 0)** |
| [`wave8_8a/Verify8A.lean`](lean/wave8_8a/Verify8A.lean) (5 modules) | `wave8_8a` | 6,049 | End-to-end first-order `ZF` Wave 8-A downward barrier & Cliff-1 formalization | `leanchecker --fresh` **PASS (exit 0)** |
| [`wave9_9a/Verify9A.lean`](lean/wave9_9a/Verify9A.lean) (2 modules) | `wave9_9a` | 4,511 | End-to-end first-order `ZF` refutation of $L_\omega(A)$-, $V_\omega(A)$-, and $V_\alpha(A)$-proto-Berkeley strengthenings (zero `CofGtOmega`, internal `gDef`) | `leanchecker --fresh` **PASS (exit 0)** |
| 14 prior `standalone/` modules (Waves 2–10) | `standalone` | 17,530 | Zero-import formalizations of no-go walls, consistency-window reductions, forcing obstructions, anti-covering bounds, and structural dichotomies | `verify.py` + `leanchecker --fresh` **PASS** |

---

## 3. Final `ZFR + λ-DC` Kill-Shot Verdict Summary

Both strikes were executed with **zero `LW` bloat** and strict Rule-1 `ZFC` calibration discipline:

| Strike & Target | Binary Verdict | Exact Verified Obstructions | Exact `ZFC` Calibration |
| :--- | :--- | :--- | :--- |
| **[Strike A](reports/final_killshot/strike_A_zfr_lambda_dc_fpf_uniformization.md):** `ZFR + λ-DC` (`FPF` + global `FEP(λ^+)` + `Almost-UA` + `U ∩ HOD ∈ HOD` + `No-Berkeley` + `N_ω(j)`) vs. `λ^+` Choice-Crash Detonator | **`CLEAN OBSTRUCTION / SURVIVES`** | **Thm 1:** Every $\lambda^+$-complete UF on $T_{\mathrm{lad}}, T_{\mathrm{Bij}}$ is principal ($\neg\mathrm{WO}(T)$ wall); $\forall\delta\in\mathrm{Ord}\,\forall g:\delta\to T\,(\sup\mathrm{ht}[g[\delta]] < \lambda^+)$; `HOD`-regularity & $\|P(\lambda)\cap\mathrm{HOD}\|^V \le \lambda$.<br>**Thm 2:** Pure `ZFR` forces $\sup_n f_j(\beta_n) = \sup_n f_j(\rho_h(D_{\beta_n})) = \omega$, inverting completeness vs. saturation ($\operatorname{crit}(e) < \kappa_{f_j} \uparrow \lambda$), with limit clock-snapback.<br>**Thm 3:** $\lambda < (\lambda^+)^{N_\omega} < \lambda_1 < (\lambda^+)^V = (\lambda_1^+)^{N_\omega}$, $U \cap N_\omega \in N_\omega$, exact $W_\mu$ dichotomy ($W_\mu$ fails even countable completeness in $V$ for all $\mu \in [\lambda, \lambda_1)$, refuting $N_\omega$-UH), and `AC_λ` kills WO-supported $D \in \mu_{k_0}$ already at $V_{\lambda+2} \prec V_{\lambda+2}$. | `L(V_{λ+1})` / `M_0` (`ZFC + I_0(λ)`), `L(V_{λ+1}) + V_{λ+1}^#`, `L(ℝ) ⊨ AD`, Goldberg `CanonicalModel.pdf` `N` (global `FEP(ω_1)` rel. `ZFC` + class extendibles) |
| **[Strike B](reports/final_killshot/strike_B_lambda_dc_M2_regimeI_decapitation.md):** `M_2 ⊨ ZF + λ-DC + (V_{λ+4} ≺ V_{λ+4})` Regime I Decapitation (Q-B1) & Full Contradiction Test (Q-B2) | **Q-B1: `REGIME I SURVIVES (EXACT OBSTRUCTION)`**<br>**Q-B2: `CLEAN OBSTRUCTION / SURVIVES`** | **Prop 1 (Verified Prereq):** $V \models \lambda\text{-DC} + (V_{\lambda+4} \prec V_{\lambda+4}) \implies M_2 \models \lambda\text{-DC}$ (`2006.01077` `cor:first_of_main` Part 2 + `SVC`).<br>**Thm B-1:** Ketonen-rank conservation $\ell_{h^*,\gamma}(\rho_\sqsubset(s_0, h^*)) = \rho_\sqsubset(s_1, k_1) = J'_{k_0}(\rho_\sqsubset(s_0, k_0))$ harmonizes `|P(s_0)| = 1` with $\mathcal{F}_{\min}(s_0)$.<br>**Thm B-2:** $C_h(t)(D_P) = k_t(D_P) \not\ni t$ universally & iterated pullbacks $C_2^* = C_{r_2}^*$ collapse back into $\{C_r^*\}$, disarming `LW-19`(4).<br>**Thm B-3:** `M_2`-`AlmostUA` holds up to $\theta_{\lambda+3}$, yet $\mathrm{LipKet}$ fails on $\mathcal{E}_0$ ($\mu_{k_1} \sqsubset \mu_{k_0}$ reverses), fixed pushforwards collapse via $B_f$, and variable-seed $\tilde{U}_{2A}/\tilde{U}_{2B}$ climb in Ketonen rank.<br>**Prop 2:** Pure-`ZF` $\operatorname{cf}^{M_2}(\zeta_0) \ge \kappa$ upgrade leaves **Door I-a** ($\theta_{\lambda+2} \le \operatorname{otp}(W) < \theta_{\lambda+3}$) and **Door I-b** ($\theta_{\lambda+3} \le \operatorname{otp}(W) < \Theta_3$) unbroken. | `M_0 = L(V_{λ+1})[j ↾ V_{λ+2}]` (`ZFC + I_0(λ)`) for all unfibered / sharp-model / branchless-tree analogs; exact ordinal-domain insulation of `AlmostUA`/`FEP`/`FixChar` |

---

## 4. What Was NOT Achieved (Explicit Ledger)

1. No proof of inconsistency or relative consistency for `ZFR`, `rBC`, `V_{λ+3} ≺ V_{λ+3}`, or `ZFR + λ-DC`.
2. No resolution of Regime I vs. Regimes II–III in $M_2$ (Door I-a and Door I-b remain open).
3. No elimination of the `+2` rank gap between `No-Berkeley` / `I_0(λ)` and `V_{λ+3} ≺ V_{λ+3}` / `rBC(λ)`.
4. Routine continuation of Wave 37 beyond Gen-5 (`LW-26+`) was deliberately halted: without a genuinely new conceptual paradigm outside the 87 catalogued barriers and the 6 `ZFR + λ-DC` obstructions above, further `LW` accumulation has diminishing marginal return.
