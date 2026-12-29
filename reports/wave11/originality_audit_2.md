# Wave 11 Independent Originality & Prior-Art Audit — Proposed Original Route 2

- **Reviewer:** Independent Originality & Prior-Art Reviewer 2
- **Date:** 2026-12-28
- **Audited Proposal (Original Route 2):**
  > *"Higher-Type Transfinite Long Games on $V_{\lambda+1}$ (replacing $\mathbb{R}$ by $V_{\lambda+1}$, game length $\omega$, $\kappa_0$, or $\lambda$) + Wadge / Strong-Partition / Weak-Mahlo Reflection under `ZFR` colliding with Mycielski (1964) / Blass (1975) pure-`ZF` long-game obstructions."*
- **Scope & Hygiene:** Strictly read-only forensic prior-art review + feasibility/self-obstruction gate. `/home/antigravity/large-cardinal-research` was inspected read-only and never modified. No new Lean proofs were built.

---

## Executive Verdict

> ## **FINAL GATE VERDICT: `NO-GO — ALREADY KNOWN IN PRIOR ART AND KILLED BY SMALL FORCING`**

**Proposed Original Route 2 fails BOTH the Originality Gate AND the Feasibility Gate across every single one of its four pillars.** It is simultaneously (a) heavily covered, surveyed, and already largely refuted in prior literature by Woodin (2011), Cramer (2015), Shi (2015), Dimonte (2018), Goldberg (2022, 2024, 2026), Goldberg–Hou (2025), Schlutzenberg (2024), Neeman (2004, 2007), Aguilera (2020), `hzyhhzy` (2026), and our own Waves 5A and 10-B; and (b) outright killed as a refutation strategy by our own **Wave 10-B small-forcing barrier** (`Add(ω, 1) ∈ V_{κ_0}` and `Col(ω, ρ) ∈ V_{κ_0}`).

There is **NO** unstudied, small-forcing-immune sub-problem inside Route 2 capable of colliding with Mycielski (1964) / Blass (1975) to refute `ZFR` or `rBC`. **Zero Wave 11 execution cycles should be allocated to Route 2.**

### Summary Kill Matrix

| Component of Proposed Route 2 | Prior-Art Status (Originality Gate) | Small-Forcing / Feasibility Status | Verdict |
|---|---|---|---|
| **1. Full higher-type games on $V_{\lambda+1}$ (or $2, \omega, \mathbb{R}, V_\lambda$) of length $\omega, \omega_1, \kappa_0, \lambda, \lambda^+$** | **Already killed & known:** Mycielski (1964), Blass (1975), Goldberg [`DetCon.txt`](file:///tmp/reinhardt_lab/wave2_d3/DetCon.txt) (Dec 2026), Wave 5A ([`x1_report.md`](file:///tmp/reinhardt_lab/round5/x1/x1_report.md) Thms X1-C1–C3), Wave 10-B ([`report.md`](file:///tmp/reinhardt_lab/wave10/team10b/report.md)). | **Triple Kill:** (i) $\mathrm{Add}(\omega, 1) \in V_{\kappa_0}$ lifts `ZFR + DC + SR + TR + rBC` while killing full determinacy at **every** length $\alpha \ge \omega$ and **every** move set $|X| \ge 2$ via choice-free padding (§2.1); (ii) deterministic determinacy on $V_{\lambda+1}$ fails outright at **length 2** in `ZFR`; (iii) `Add(ω, 1)` also kills nondeterministic `TA` / `TA(V_λ)` / `TA^+`. | **`DEAD / NO-GO`** |
| **2. Wadge linearity (`SLO`) on $V_{\lambda+1}$** | **Already refuted by small forcing & explicitly stated false in deterministic form:** Woodin (*SEM II*, *JML* 2011, Thm 174) & Dimonte (*BUMI* 2018, Thm 9.7) via a single Cohen real; Goldberg [`cheese_problems.txt`](file:///tmp/reinhardt_lab/wave7/cheese_problems.txt) Problem (10) (2022) & [`DetCon.txt`](file:///tmp/reinhardt_lab/wave2_d3/DetCon.txt#L108) (Dec 2026); Goldberg [`ChoicelessCardinalsContinuum.txt`](file:///tmp/reinhardt_lab/wave7/papers/Goldberg_ChoicelessCardinalsContinuum.txt) §5. | **Killed in pure `ZF` by $\mathrm{Add}(\omega, 1) \in V_{\kappa_0}$:** Complete choice-free proof (§2.3) that a single Cohen real $c$ breaks Wadge (and Lipschitz) `SLO` on $2^\omega$, and transfers directly to Woodin's bounded topology $(V[c]_{\lambda+1}, \tau_b)$ via the canonical continuous retract $\iota(z) = \{\kappa_n : z(n) = 1\}$, $r(x)(n) = \mathbf{1}_{\kappa_n \in x}$ — lifting `ZFR + DC + SR + TR + rBC`. | **`DEAD / NO-GO`** |
| **3. Strong partition cardinals above $\lambda$ + Weak-Mahlo reflection under `ZFR`/`rBC`** | **Already killed / solved:** Woodin (*SEM II* Lemma 212) & Dimonte (2018, Remark 9.8); Goldberg (*APAL* 2024, fn. 6; `cheese_problems.txt` #9(c), #10; VIMT 2024 slides); Goldberg–Hou (June 2025, Ex. 11); `hzyhhzy` [`Rank-Berkeley-Mahlo.md`](file:///home/antigravity/large-cardinal-research/research-notes/Rank-Berkeley-Mahlo.md) (Dec 2026); Wave 10-B + Audit 10-B. | **Killed by $\mathrm{Col}(\omega, \rho) \in V_{\kappa_0}$:** For least regular uncountable $\rho < \kappa_0$, $\mathrm{Col}(\omega, \rho)$ lifts `ZFR`, `SR`, `TR`, `rBC` while splitting $S_\omega^\delta$ for **every** regular uncountable $\delta$ in $V[G]$, killing **all** strong partition cardinals everywhere (§2.2). Weak-Mahlo reflection is already proved, unimprovable to inaccessible (Gödel II), and 100% compatible with small forcing and Apter–Sargsyan partitions. | **`DEAD / NO-GO`** |
| **4. Definable / $\mathrm{OD}$ / $\Pi^1_n(V_{\lambda+1})$ / open / clopen transfinite games vs. Mycielski–Blass** | **Already studied extensively:** Neeman (*Book* 2004; *JML* 2007), Aguilera (*JSL* 2020), Gappo–Müller (`2601.03749`, Jan 2026), Mekler–Shelah–Väänänen (1993), Schlutzenberg (`2402.04065`, Feb 2024), Wave 5A (`x1_report.md` Thms X1-C1, X1-C2). | **Double Failure:** (i) `ZFR` only proves finite-level `PD` at length $\omega$ (even $\mathrm{AD}^{L(\mathbb{R})}$ and $M_\omega^\#$ remain open); (ii) **$\mathrm{OD}(\mathbb{R})$-determinacy of length $\omega_1$ on $\omega$ is CONSISTENT WITH `ZFC`** (Aguilera 2020 *JSL* / Neeman 2007 *JML* + Woodin), so definable long games **cannot** collide with Mycielski–Blass! Meanwhile on $V_{\lambda+1}$, deterministic $\mathrm{OD}$ clopen determinacy already fails at length 2 (`X1-C2`). | **`DEAD / NO-GO`** |

---

## Part I — Exhaustive Forensic Prior-Art Audit

To maintain strict citation hygiene, we explicitly separate **peer-reviewed published theorems** from **unrefereed preprints, slides, problem lists, and internal working notes**.

### 1.1 Woodin, Cramer, Shi, Dimonte, and Cutolo (The $I_0$ / $L(V_{\lambda+1})$ & Singular-Limit Literature)

Every descriptive-set-theoretic analogue of `AD` on $V_{\lambda+1}$ — games, Wadge linearity, strong partition properties, degree determinacy, and perfect-set/Baire regularity — was systematically mapped out over 2011–2025:

1. **Woodin — *Suitable Extender Models II: Beyond $\omega$-Huge*, *J. Math. Log.* 11 (2011), 115–436 [Peer-Reviewed Published]:**
   - **Wadge Lemma on $V_{\lambda+1}$ ALREADY REFUTED by a single Cohen real (Theorem 174; reproduced as Dimonte 2018 Theorem 9.7, [`1707.02613.txt`](file:///tmp/reinhardt_lab/wave2_hist/1707.02613.txt#L3087-L3093)):** Assuming $I_0(\lambda)$ and letting $c$ be a single $V$-generic Cohen real, $I_0(\lambda)$ lifts to $L(V[c]_{\lambda+1})$ while there exist $X, Y \in V[c]_{\lambda+2}$ with
     $$X \notin L_\omega(Y, V[c]_{\lambda+1}) \qquad\text{and}\qquad Y \notin L_\omega(X, V[c]_{\lambda+1}).$$
     This kills not only continuous Wadge reducibility on $V_{\lambda+1}$, but even arbitrary first-order definability over $(V[c]_{\lambda+1}, \in, Y)$ with parameters in $V[c]_{\lambda+1}$.
   - **Strong partition cardinals at $\lambda^+$ ALREADY REFUTED (Lemma 212 & Lemma 180; Dimonte 2018 Remark 9.8 & Prop. 9.9, [`1707.02613.txt`](file:///tmp/reinhardt_lab/wave2_hist/1707.02613.txt#L3094-L3123)):** In `ZF + DC`, any $\omega_1$-sequence of distinct reals kills $\kappa \to (\kappa)^{\omega_1}_2$ everywhere (including $\lambda^+$ under `ZFC + I_0`), and Woodin's Lemma 212 proves a universal strong version of $\lambda^+ \to (\lambda^+)^\omega_\lambda$ is consistently false with $I_0$. Only the weak Rowbottom-like relation $\lambda^+ \to (\lambda^+)^\alpha_{(\lambda, <\lambda)}$ holds in $L(V_{\lambda+1})$ (Woodin Lemma 180).
   - **Higher-type analogue of $\mathrm{AD}_{\mathbb{R}}$:** Woodin explicitly formulated the $V_{\lambda+1}$-level analogue of the minimum model of $\mathrm{AD}_{\mathbb{R}}$ (via $I_0$-like embeddings, *not* deterministic games on $V_{\lambda+1}$).

2. **Cramer — *Inverse Limit Reflection and the Structure of $L(V_{\lambda+1})$*, *J. Math. Log.* 15 (2015), 1550001 [Peer-Reviewed Published]:**
   - Proved the $\lambda$-Perfect Set Property ($\lambda$-PSP) in $L(V_{\lambda+1})$ under $I_0(\lambda)$ — notably **without** any game determinacy on $V_{\lambda+1}$, using inverse-limit reflection and $U(j)$-representability instead — and proved (Theorem 9.5 in Dimonte 2018) that $S_\omega^{\lambda^+}$ has no $V$-stationary split in $L(V_{\lambda+1})$ under $I_0^\#$.

3. **Shi — *Axiom $I_0$ and Higher Degree Theory*, *J. Symbolic Logic* 80 (2015), 970–1021 [Peer-Reviewed Published] (Dimonte 2018 Thm 9.10, [`1707.02613.txt`](file:///tmp/reinhardt_lab/wave2_hist/1707.02613.txt#L3141-L3154)):**
   - Proved that **Zermelo Degree Determinacy** (the $V_{\lambda+1}$ analogue of Martin's Turing/cone determinacy) is consistently false under $I_0(\lambda)$ (after Laver-indestructibility preparation of $\lambda$-supercompact cardinals below $\lambda$).

4. **Dimonte — *I0 and Rank-into-Rank Axioms*, *Boll. Unione Mat. Ital.* 11 (2018), 315–361 (`arXiv:1707.02613`) [Peer-Reviewed Published], plus Dimonte–Iannella–Lücke (`2311.00376v3`, 2024) & Dimonte–Motto Ros (`2511.16188`, Nov 2025) [Preprints]:**
   - Dimonte (2018) §9 explicitly catalogs the systematic *breakdown* of the $L(\mathbb{R}) \leftrightarrow L(V_{\lambda+1})$ determinacy analogy (Wadge, strong partitions, ultrafilter axiom, Zermelo degree determinacy). Dimonte–Iannella–Lücke (2024) and Dimonte–Motto Ros (2025) map the exact boundaries of generalized descriptive regularity ($\lambda$-PSP, $\vec{U}$-Baire property) across $I_3, I_2, I_1, I_0$.

5. **Cutolo — *Berkeley Cardinals and the Structure of $L(V_{\delta+1})$*, *J. Symbolic Logic* 83 (2018), 1143–1160 [Peer-Reviewed Published]:**
   - Already analyzed the choiceless inner model $L(V_{\delta+1})$ at a singular limit $\delta$ of Berkeley cardinals (lifting $I_0$-style structural analysis directly into the choiceless Berkeley regime).

### 1.2 Goldberg and Goldberg–Hou (The Reinhardt / Berkeley / `TA^+` Literature)

Every single choiceless component of Route 2 — Wadge on $V_{\lambda+1}$, strong partition cardinals, games on $V_{\lambda+1}$, and weak-Mahlo reflection — has **already been published, refuted, or explicitly posed as an inner-model consistency problem by Gabriel Goldberg (and coauthors)**:

1. **Goldberg — *Cheese Conference Open Problems* ([`cheese_problems.txt`](file:///tmp/reinhardt_lab/wave7/cheese_problems.txt), Sep 2022) [Unrefereed Problem List]:**
   - **Problem (10) (lines 57–60) — Direct Prior-Art Match:**
     > *"Assume there is a rank Berkeley cardinal $\lambda$. Is there an inner model with a rank Berkeley cardinal in which $\mathrm{AD}$ holds? In which the Ketonen order is linear? In which the Wadge order is linear on subsets of $V_{\lambda+1}$? In which there is a proper class of strong partition cardinals? A proper class of Löwenheim–Skolem cardinals?"*
   - Notice the crucial formulation: Goldberg asks for an **inner model** (consistency), *never* whether `rBC` or `ZFR` *implies* `AD`, Wadge linearity on $V_{\lambda+1}$, or strong partition cardinals — **precisely because small forcing below $\kappa_0$ already kills all three in $V$!**
   - **Problem (9)(c) (line 48):** *"Must there be a proper class of [weakly] Mahlo cardinals?"* — already solved positively in pure `ZF` by `hzyhhzy` (see §1.4 below).

2. **Goldberg — *Even Ordinals and the Kunen Inconsistency*, *Ann. Pure Appl. Logic* 175 (2024) (`arXiv:2106.05916`, [`2106.05916.txt`](file:///tmp/reinhardt_lab/wave7/papers/2106.05916.txt)) [Peer-Reviewed Published], & Goldberg–Hou — *Atomicity and Splitting* ([`AtomicitySplittingReinhardt.txt`](file:///tmp/reinhardt_lab/wave7/AtomicitySplittingReinhardt.txt), June 24, 2025) [Preprint]:**
   - **Footnote 6 of `2106.05916` (p. 3) & Exercise 11 of `AtomicitySplittingReinhardt.txt`:** Explicitly demonstrate that small forcing ($\mathrm{Col}(\omega, \omega_1)$ under `DC`, repaired to $\mathrm{Col}(\omega, \rho)$ in pure `ZFR`/`rBC` by Audit 10-B) lifts choiceless large cardinals while making $S_\omega^\delta$ non-atomic for regular $\delta > \lambda$, thereby destroying all strong partition cardinals above $\lambda$ (as well as Steel's prewellordering of thin sets).
   - **Goldberg–Hou Questions 5.11–5.12:** Ask whether even *higher $\Pi^1_n$-definable* versions of thin-set linearity / periodicity are independent of `ZFR`, while proving $\Pi^1_n$-indescribable ideal periodicity and $\Sigma^1_{2n+1}(V_{\kappa+1})$ separation.

3. **Goldberg — *Choiceless Cardinals and the Continuum Problem* (`arXiv:2201.11557`, expanded revision [`Goldberg_ChoicelessCardinalsContinuum.txt`](file:///tmp/reinhardt_lab/wave7/papers/Goldberg_ChoicelessCardinalsContinuum.txt) §5, lines 990–1160) [Preprint]:**
   - Already established the *only* known Wadge-inspired semi-linearity theorem derivable from choiceless embeddings ($V_{\varepsilon+2} \prec V_{\varepsilon+2}$ / `ZFR`): an embedding-preimage semi-linear ordering on $\mathrm{HOD}_{V_{\varepsilon+1}}$ ($T_{\xi_0} = j^{-1}[T_{\xi_1}]$), proving $(\theta_{\varepsilon+3})^{\mathrm{HOD}_{V_{\varepsilon+1}}} = \delta^{+\mathrm{HOD}}$.

4. **Goldberg — VIMT 2024 Slides (`goldberg-slides.pdf`, June 2024) & ICBS 2025 Slides ([`Goldberg_ChoicelessCardinals.txt`](file:///tmp/reinhardt_lab/wave7/papers/Goldberg_ChoicelessCardinals.txt)) [Unrefereed Slides]:**
   - Already proved in `ZF + DC` that asserting "$\aleph^*(V_\alpha)$ is a strong partition cardinal for every $\alpha \ge \omega$" is outright inconsistent (since $\theta_{\omega+3} = \Theta^+$ is the successor of a regular uncountable cardinal), and surveyed the exact `AD` vs. Reinhardt periodicity parallels and obstructions.

5. **Goldberg / Berkeley IMT Group — *Determinacy Beyond the Continuum* ([`DetCon.txt`](file:///tmp/reinhardt_lab/wave2_d3/DetCon.txt), Dec 26, 2026) [Preprint]:**
   - Explicitly states (lines 19–46, 108):
     - Full deterministic determinacy on $V_{\lambda+1}$ (and even on $\mathcal{P}(2^\omega)$ at length 2 / $\omega$) is outright inconsistent in `ZF + ¬AC` (Mycielski 1964).
     - **"Wadge's lemma itself is false in its deterministic form"** on $V_{\lambda+1}$ (`DetCon.txt`, line 108).
     - Develops the *nondeterministic* replacement (`TA`, `TA(V_\lambda)`, `TA^+`, building on Taranovsky MO #480783, 2024/2025), proving a **nondeterministic** Wadge Lemma (Thm 4.8–4.9) and Moschovakis Coding Lemma (Thm 4.10) on $V_{\lambda+1}$ under `TA(V_\lambda)` — AND shows `TA^+` is consistent with the supercompact/extendible hierarchy (via Goldberg's `CanonicalModel`, already audited in Wave 2 [`wave2_hist_report.md`](file:///tmp/reinhardt_lab/wave2_hist/wave2_hist_report.md) §H1(b)(2) and Wave 5A [`x1_report.md`](file:///tmp/reinhardt_lab/round5/x1/x1_report.md) Thm X1-C3).

### 1.3 Schlutzenberg, Neeman, Aguilera, Gappo–Müller, Mekler–Shelah–Väänänen, Mycielski, Blass, Kleinberg, and Apter–Sargsyan

1. **Schlutzenberg — *Reinhardt Cardinals and Mice* (`arXiv:2402.04065`, Feb 2024) [Preprint]; *The Structure of Universes with Reinhardt Cardinals* (*APAL* 2022) [Peer-Reviewed Published]; Goldberg–Schlutzenberg (*JEMS* 2024) [Peer-Reviewed Published]:**
   - The strongest determinacy consequence currently known from pure `ZFR` is **Projective Determinacy (`PD`)** (length $\omega$ on $\omega$) in $V$ and all set-generic extensions, via iterability of $M_n^\#(X)$ for all $n < \omega$. Even $M_\omega^\#$ and $\mathrm{AD}^{L(\mathbb{R})}$ remain open from pure `ZFR`. **No determinacy of transfinite length $\omega_1, \kappa_0,$ or $\lambda$ has ever been derived from `ZFR`.**
2. **Neeman — *The Determinacy of Long Games* (de Gruyter, 2004) & *Games of Length $\omega_1$*, *J. Math. Log.* 7 (2007), 83–124 [Peer-Reviewed Published]; Aguilera — *Provably $\Delta_1$ Games*, *J. Symbolic Logic* 85 (2020), 1372–1393 [Peer-Reviewed Published]; Gappo–Müller (`arXiv:2601.03749`, Jan 2026) [Preprint]:**
   - Neeman (2004, 2007) established determinacy of definable games of countable length $\omega \cdot \theta$ and **open games of length $\omega_1$** (with $\Pi^1_1$-in-the-codes, projective, or $L(\mathbb{R})$-definable payoffs) in `ZFC` from iterable mice with Woodin / measurable Woodin cardinals.
   - **Crucial Consistency Theorem (Aguilera 2020 *JSL*, Theorem (3), isolating Neeman 2007 + Woodin):** From large cardinals + iterability in the region of measurable Woodin cardinals plus `CH`, **there is a model of `ZFC` containing all reals in which ALL games of length $\omega_1$ on $\omega$ definable from real and ordinal parameters ($\mathrm{OD}(\mathbb{R})$) are determined!**
   - Thus **definable ($\mathrm{OD}(\mathbb{R})$) determinacy of uncountable length $\omega_1$ is CONSISTENT WITH `ZFC`** — it does NOT contradict Mycielski (1964) or Blass (1975)!
3. **Hyttinen–Väänänen (1990) & Mekler–Shelah–Väänänen (1993) [Peer-Reviewed Published]:**
   - Constructed undetermined **open** transfinite Ehrenfeucht–Fraïssé games of length $\omega_1$ in `ZFC`, proving that Gale–Stewart open determinacy **fails** at uncountable length $\omega_1$ even on well-ordered move spaces.
4. **Mycielski (1964), Blass (1975), Kleinberg (1977), Apter–Sargsyan (*JSL* 2004) [Peer-Reviewed Published]:**
   - Mycielski (1964) & Blass (1975) refuted **full** $\mathrm{AD}(\omega_1, \omega)$ and **full** $\mathrm{AD}_{\text{len }\omega_1}(2)$ in pure `ZF` (already formalized choicelessly in Wave 10-B `Wave10BCores.lean`).
   - Kleinberg (1977) proved in pure `ZF` that $\delta \to (\delta)^\omega_2 \implies$ the $\omega$-club filter $F_\omega(\delta)$ is an ultrafilter (making strong partition cardinals instantly vulnerable to splitting $S_\omega^\delta$).
   - Apter–Sargsyan (2004 *JSL*) proved the square-bracket partition relations $\mu \to [\mu]^{<\gamma}_\mu$ at $j$-fixed cardinals — already verified in Wave 10-B to hit a sharp exponent ceiling at $\gamma < \kappa_0$ and a singular round-bracket cliff ($\delta \not\to (\delta)^2_2$ for singular $\delta$), yielding zero contradiction.

### 1.4 Prior Attempts in `hzyhhzy/large-cardinal-research` and Our Own Waves 2 / 5A / 7B / 10-B

Inspecting `/home/antigravity/large-cardinal-research/research-notes/` (read-only) and our internal lab reports confirms that Route 2's ideas have **already been thoroughly explored and exhausted**:

- **[`Rank-Berkeley-Mahlo.md`](file:///home/antigravity/large-cardinal-research/research-notes/Rank-Berkeley-Mahlo.md) (`hzyhhzy`, Dec 2026):** Already proved in pure `ZF` that `rBC` implies a proper class of weakly Mahlo cardinals and a diagonal Mahlo hierarchy, completely resolving Goldberg's `2106.05916` Question 5.2 / `cheese_problems.txt` Problem 9(c). Wave 7 Scout 7B (S4) showed this cannot be pushed to inaccessible cardinals (Gödel's Second Incompleteness Theorem), and Wave 10-B showed it is 100% compatible with small forcing and Apter–Sargsyan partitions.
- **[`28-game-no.zh-CN.md`](file:///home/antigravity/large-cardinal-research/research-notes/main/28-game-no.zh-CN.md) & [`48-terminal-and-mahlo.md`](file:///home/antigravity/large-cardinal-research/research-notes/obstructions/48-terminal-and-mahlo.md) (`hzyhhzy`):** Already tested finite/infinite embedding games $W(H)$ against strong proto-Berkeley variants (refuted in 2 rounds) and documented exact obstructions where Mahlo-level uniformity / virtual-clock games stall on `rBC`.
- **Wave 5A ([`x1_report.md`](file:///tmp/reinhardt_lab/round5/x1/x1_report.md), audited `PASS` in [`audit_456b_report.md`](file:///tmp/reinhardt_lab/round6/audit_456b_report.md)):** Already exhaustively tested open games on $V_{\lambda+1}$ and $V_\zeta$, transfinite Karp/Ehrenfeucht–Fraïssé games on $(V_{\lambda+1}, \in, C)$, finite $j$-cycles (Thm X1-C1), discrete Blackwell games on $V_{\lambda+1}$ (Thm X1-C2), and Taranovsky's `TA` / `TA^+` (Thm X1-C3) against `ZFR` and `rBC` — establishing sharp barriers and zero refutation.
- **Wave 10-B ([`report.md`](file:///tmp/reinhardt_lab/wave10/team10b/report.md) & [`audit_10b.md`](file:///tmp/reinhardt_lab/wave10/audit_10b.md)):** Already proved and formalized the small-forcing barrier (`Add(ω, 1) ∈ V_{κ_0}` and `Col(ω, ρ) ∈ V_{κ_0}`), Apter–Sargsyan fixed-point partitions, choice-free Davis game, and choice-free Mycielski–Blass obstructions.

---

## Part II — Feasibility & Self-Obstruction Audit (Small-Forcing Barrier + Pure-`ZF` Proofs)

Recall the **Small-Forcing Lifting Barrier** (Goldberg–Schlutzenberg, Wave 10-B + Audit 10-B): in pure `ZFR` (and `SR`, `TR`, `rBC`), $\kappa_0 = \operatorname{crit}(j)$ is a strong limit cardinal with $\kappa_0 \ge \Theta(\mathbb{R}) > \omega_1$, and any forcing $\mathbb{P} \in V_{\kappa_0}$ satisfies $j(\mathbb{P}) = \mathbb{P}$ and $j \upharpoonright \mathbb{P} = \mathrm{id}$, hence lifts `ZFR`, `SR`, `TR`, and `rBC` to $V[G]$ (and lifts `ZFR + DC` whenever $\mathbb{P}$ is countable, e.g., $\mathbb{P} = \mathrm{Add}(\omega, 1)$).

We now check all three feasibility questions with complete, choice-free proofs.

### 2.1 Check 1: Does $\mathrm{Add}(\omega, 1) \in V_{\kappa_0}$ Kill Full Determinacy at ALL Lengths $\alpha \ge \omega$ on $2, \omega, \mathbb{R}, V_\lambda, V_{\lambda+1}$?

**YES — TRIPLE KILL (in pure `ZF`, zero Choice, zero `DC`).**

1. **Kill A — Small Forcing + Choice-Free Transfinite Padding (`Add(ω, 1) ∈ V_{κ_0}`):**
   - By Wave 10-B Theorem 1 (Lean-verified in pure `ZF`), adding a single Cohen real $c$ via $\mathrm{Add}(\omega, 1) \in V_{\kappa_0}$ lifts `ZFR`, `ZFR + DC`, `SR`, `TR`, and `rBC` to $V[c]$, while making the Banach–Mazur game $G^{**}(A)$ for $A = (2^\omega)^V$ **undetermined** in $V[c]$.
   - **Choice-free binary encoding of $G^{**}(A)$:** Fix the canonical bijection $e : \omega \xrightarrow{\sim} 2^{<\omega} \setminus \{\emptyset\}$. Define a length-$\omega$ binary game $G_{\mathrm{bin}}(A)$ on $\{0, 1\}^\omega$ in which players alternate outputting bits to encode moves $k \in \omega$ of $G^{**}(A)$ in unary as $1^k 0$ (opponent's intermediate bits during the active player's block are ignored; failing to ever terminate a block with $0$ loses immediately). Any deterministic winning strategy in $G_{\mathrm{bin}}(A)$ deterministically simulates a winning strategy in $G^{**}(A)$ with **zero Choice** (feeding dummy `0`'s for ignored opponent bits). Thus $G_{\mathrm{bin}}(A)$ is an undetermined length-$\omega$ game on $\{0, 1\}$ in $V[c]$.
   - **Choice-free transfinite padding to arbitrary length $\alpha \ge \omega$ and move set $X$ ($|X| \ge 2$):** Pick any two distinct elements $a_0 \neq a_1 \in X$ (e.g., $X \in \{2, \omega, \mathbb{R}, V_\lambda, V_{\lambda+1}\}$ and $\alpha \in \{\omega, \omega_1, \kappa_0, \lambda, \lambda^+\}$). Define the length-$\alpha$ game $G_{\alpha, X}(A)$ on $X^\alpha$: the winner depends *solely* on the first $\omega$ moves $\langle x_n : n < \omega \rangle$ — the first player to play outside $\{a_0, a_1\}$ at a finite stage loses; otherwise, identifying $a_0 \mapsto 0, a_1 \mapsto 1$, I wins iff $\langle x_n : n < \omega \rangle$ wins $G_{\mathrm{bin}}(A)$ (moves at stages $\omega \le \xi < \alpha$ are ignored).
   - If Player I had a deterministic winning strategy $\Sigma : X^{<\alpha}_{\text{even}} \to X$ in $G_{\alpha, X}(A)$, then $\Sigma \upharpoonright \{a_0, a_1\}^{<\omega}_{\text{even}}$ would be a deterministic winning strategy for I in $G_{\mathrm{bin}}(A)$: against any counterplay $\vec b \in \{a_0, a_1\}^\omega$ of Player II, transfinite recursion on $\omega \le \xi < \alpha$ (pure `ZF`, **zero Choice**) uniquely extends the play against $\Sigma$ by having Player II play the constant dummy move $a_0$ at every stage $\omega \le \xi < \alpha$; since $\Sigma$ wins the full length-$\alpha$ run and winning depends only on the first $\omega$ moves, $\Sigma \upharpoonright \{a_0, a_1\}^{<\omega}_{\text{even}}$ wins $G_{\mathrm{bin}}(A)$ — contradiction! Symmetrically for Player II.
   - **Conclusion:** $\mathrm{Add}(\omega, 1) \in V_{\kappa_0}$ kills full deterministic determinacy at **every** length $\alpha \ge \omega$ and **every** move set $|X| \ge 2$ while preserving `ZFR + DC + SR + TR + rBC`.

2. **Kill B — Outright Pure-`ZF` Failure on $V_{\lambda+1}$ (No Forcing Even Needed):**
   - Because $\omega_1 \subseteq V_\lambda \subseteq V_{\lambda+1}$, full deterministic determinacy of length-$\omega$ games on $V_\lambda$ or $V_{\lambda+1}$ implies $\mathrm{AD}(\omega_1, \omega)$, which is refuted in pure `ZF` (Mycielski 1964). Even more sharply, **deterministic determinacy of length-2 clopen games on $V_{\lambda+1}$** already fails in `ZFR` and $\Sigma_1$-$V_{\varepsilon+3}$ (Goldberg [`DetCon.txt`](file:///tmp/reinhardt_lab/wave2_d3/DetCon.txt#L27-L46); Wave 5A Thm X1-C2 [`x1_report.md`](file:///tmp/reinhardt_lab/round5/x1/x1_report.md#L181-L200)).

3. **Kill C — Nondeterministic Taranovsky Determinacy (`TA`, `TA(V_λ)`, `TA^+`):**
   - Since `TA` (and `TA(V_\lambda)`, `TA^+`) implies ordinary `AD` on $\omega$ (`DetCon.txt` line 61), $\mathrm{Add}(\omega, 1) \in V_{\kappa_0}$ **simultaneously kills `TA`, `TA(V_\lambda)`, and `TA^+`** while preserving `ZFR + DC + SR + TR + rBC`.

### 2.2 Check 2: Strong Partition Cardinals Above $\lambda$ & Weak-Mahlo Reflection

1. **Strong Partition Cardinals Killed Everywhere by $\mathrm{Col}(\omega, \rho) \in V_{\kappa_0}$:**
   - As established in Goldberg (`2106.05916` fn. 6), Goldberg–Hou (`AtomicitySplittingReinhardt.txt` Ex. 11), and repaired for pure `ZF` in Audit 10-B ([`audit_10b.md`](file:///tmp/reinhardt_lab/wave10/audit_10b.md#L115-L126)):
     - In pure `ZFR` (and `SR`, `TR`, `rBC`), $\kappa_0 < j(\kappa_0)$ is regular uncountable, so $V \models \exists \rho < j(\kappa_0)\,(\rho > \omega \text{ is regular})$; by elementarity of $j$, the **least regular uncountable cardinal $\rho$ of $V$ satisfies $\rho < \kappa_0$**.
     - Hence $\mathbb{P} = \mathrm{Col}(\omega, \rho) \in V_{\kappa_0}$ lifts `ZFR`, `SR`, `TR`, and `rBC` to $V[G]$.
     - Because $\mathbb{P}$ is well-orderable of cardinality $\rho$ in $V$, for **every** regular cardinal $\delta > \rho$ of $V$, $\mathbb{P}$ preserves regularity of $\delta$ and stationarity of ground-model stationary subsets of $\delta$ (with zero Choice, via $h(\alpha) := \sup_{q \in \mathbb{P}} \min\{\beta > \alpha : q \Vdash \check\beta \in \dot C\} < \delta$). Since $\rho$ becomes countable in $V[G]$ and every regular uncountable cardinal of $V[G]$ is a regular cardinal $\delta > \rho$ of $V$, **every** regular uncountable cardinal $\delta$ of $V[G]$ (including all $\delta > \lambda$, if any exist — cf. Matthews's `cheese_problems.txt` Problem 23) satisfies
       $$(S_\omega^\delta)^{V[G]} = (S_\omega^\delta)^V \sqcup (S_\rho^\delta)^V,$$
       a split into two disjoint stationary sets!
     - By Kleinberg's pure-`ZF` theorem ($\delta \to (\delta)^\omega_2 \implies F_\omega(\delta)$ is an ultrafilter), **$V[G]$ contains NO strong partition cardinals anywhere in the universe** (neither below nor above $\lambda$).
     - *(Exact `DC` nuance from Audit 10-B: $\mathrm{Col}(\omega, \omega_1)$ destroys `DC` unless $V \models \mathrm{AC}_{\omega_1}$, so lifting `ZFR + DC` requires `ZFR + DC + AC_{ω_1}` — e.g. `ZFR + DC_{ω_1}` — whereas in pure `ZFR` / `SR` / `TR` / `rBC`, $\mathrm{Col}(\omega, \rho)$ works unconditionally.)*
2. **Weak-Mahlo Reflection:**
   - Already proved from `rBC` in pure `ZF` by `hzyhhzy` ([`Rank-Berkeley-Mahlo.md`](file:///home/antigravity/large-cardinal-research/research-notes/Rank-Berkeley-Mahlo.md)); cannot be strengthened to strongly inaccessible (Gödel II, Wave 7 Scout 7B S4); and is 100% consistent with both the small-forcing extensions above and Apter–Sargsyan square-bracket partitions.

### 2.3 Check 3: Does $\mathrm{Add}(\omega, 1) \in V_{\kappa_0}$ Kill Wadge Linearity (`SLO`) on $V_{\lambda+1}$ in Pure `ZF`?

**YES — COMPLETELY AIRTIGHT PURE-`ZF` PROOF (Zero `AC`, Zero `DC`, Zero `AC_ω`).**

Woodin (*SEM II* 2011, Thm 174; Dimonte 2018, Thm 9.7) already proved that a single Cohen real $c$ kills even $L_\omega$-definability Wadge reducibility on $V[c]_{\lambda+1}$ under $I_0(\lambda)$. Below we verify directly in **pure `ZF`** (without $I_0$ or any Choice/DC) that $\mathrm{Add}(\omega, 1) \in V_{\kappa_0}$ kills continuous (and Lipschitz) Wadge Semi-Linear Ordering (`SLO`) on **both** $2^\omega$ and $(V[c]_{\lambda+1}, \tau_b)$ while lifting `ZFR + DC + SR + TR + rBC`.

> **Theorem (Pure `ZF` — Single Cohen Real Kills Wadge `SLO` on $2^\omega$ and on $(V_{\lambda+1}, \tau_b)$).**
> Let $V \models \mathsf{ZF}$, and let $c$ be $\mathbb{C}$-generic over $V$ for $\mathbb{C} = \mathrm{Add}(\omega, 1) = (2^{<\omega}, \supseteq)$.
> 1. *(Failure of Wadge `SLO` on $2^\omega$ in $V[c]$)* Define in $V[c]$:
>    $$A := (2^\omega)^V, \qquad B := \bigl\{y \in (2^\omega)^{V[c]} : \exists N < \omega\,\forall n \ge N\,(y(n) = 0)\bigr\} \in \mathbf{\Sigma}^0_2.$$
>    Then in $V[c]$, **neither** $A \le_W B$ **nor** $B \le_W (2^\omega \setminus A)$ holds.
> 2. *(Continuous Retract Transfer to $(V[c]_{\lambda+1}, \tau_b)$)* Let $\lambda$ be any limit ordinal of cofinality $\omega$ in $V$ (e.g., $\lambda = \sup_{n<\omega} \kappa_n$ for a Reinhardt / Rank-Berkeley embedding $j$), and equip $V[c]_{\lambda+1}$ with Woodin's bounded topology $\tau_b$ (basic clopen sets $N_{a, \gamma} = \{x \in V[c]_{\lambda+1} : x \cap V[c]_\gamma = a\}$ for $\gamma < \lambda$). Then there exist $\tilde A, \tilde B \subseteq V[c]_{\lambda+1}$ (with $\tilde B \in \mathbf{\Sigma}^0_2(\tau_b)$) such that in $V[c]$, **neither** $\tilde A \le_W^{\tau_b} \tilde B$ **nor** $\tilde B \le_W^{\tau_b} (V[c]_{\lambda+1} \setminus \tilde A)$ holds.

**Complete Choice-Free Proof:**
- **Part 1(a) ($V[c] \models A \not\le_W B$):** Suppose for contradiction that $f : 2^\omega \to 2^\omega$ is continuous in $V[c]$ with $f^{-1}[B] = A$. Write $B = \bigcup_{N < \omega} F_N$, where $F_N = \{y \in 2^\omega : \forall n \ge N\,(y(n) = 0)\}$ is closed; then $K_N := f^{-1}[F_N]$ is closed in $2^\omega$ and $A = \bigcup_{N < \omega} K_N$. Every $K_N$ is nowhere dense in $V[c]$: if $N_s \subseteq K_N \subseteq A = (2^\omega)^V$ for some $s \in 2^{<\omega}$, then $s \frown c \in N_s \setminus (2^\omega)^V$, contradiction.
  Fix $\mathbb{C}$-names $\langle \dot K_N : N < \omega \rangle$ and $p_0 \in c$ forcing "$A = \bigcup_{N<\omega} \dot K_N$ and each $\dot K_N$ is closed nowhere dense". Work inside $V$, and for each $p \le p_0$ in $\mathbb{C}$ and $N < \omega$, define
  $$C_{p, N} := \bigl\{x \in (2^\omega)^V : p \Vdash_{\mathbb{C}} \check x \in \dot K_N\bigr\}.$$
  1. *Coverage:* For every $x \in (2^\omega)^V$, $p_0 \Vdash \exists N < \omega\,(\check x \in \dot K_N)$, so $(2^\omega)^V = \bigcup_{p \le p_0,\, N < \omega} C_{p, N}$ (an explicit countable union indexed by $\mathbb{C} \times \omega$, canonically well-ordered in pure `ZF`).
  2. *Each $C_{p, N}$ is closed in $(2^\omega)^V$:* If $x \in \overline{C_{p, N}}$ and $p \not\Vdash \check x \in \dot K_N$, some $q \le p$ forces $\check x \notin \dot K_N$; since $q \Vdash "\dot K_N \text{ is closed}"$, some $r \le q$ and $m < \omega$ force $N_{\check x \upharpoonright m} \cap \dot K_N = \emptyset$. Picking $x' \in C_{p, N} \cap N_{x \upharpoonright m}$ yields $r \Vdash \check x' \in \dot K_N \cap N_{\check x \upharpoonright m} = \emptyset$, contradiction.
  3. *Each $C_{p, N}$ is nowhere dense in $(2^\omega)^V$:* If $N_s \subseteq C_{p, N}$, then since $p \Vdash "\dot K_N \text{ is closed nowhere dense}"$, some $q \le p$ and $t \supseteq s$ force $N_{\check t} \cap \dot K_N = \emptyset$; taking $x = t \frown 0^\omega \in N_s \subseteq C_{p, N}$ gives $q \Vdash \check x \in \dot K_N \cap N_{\check t} = \emptyset$, contradiction.
  4. *Choice-free Baire Category contradiction in $V$:* Recursively set $s_0 = \emptyset$ and let $s_{k+1} \supseteq s_k$ be the lexicographically least string in $2^{<\omega}$ such that $N_{s_{k+1}}$ is disjoint from the $k$-th set in the canonical enumeration of $\{C_{p, N} : p \le p_0,\, N < \omega\}$. Then $x^* = \bigcup_k s_k \in (2^\omega)^V \setminus \bigcup_{p \le p_0, N} C_{p, N}$, contradiction!

- **Part 1(b) ($V[c] \models B \not\le_W 2^\omega \setminus A$):** *(Note: reversing the roles of $B$ and $\neg B$ would fail! For the $\mathbf{\Pi}^0_2$ complement $\neg B = \{y : \exists^\infty n\, y(n)=1\}$, $\neg B \le_W \neg A$ actually HOLDS in $V[c]$ by outputting the next bit of $c$ whenever $y(n) = 1$. Picking $B \in \mathbf{\Sigma}^0_2$ is essential.)*
  Suppose for contradiction that $p_0 \in c$ forces "$\dot g : 2^\omega \to 2^\omega$ is continuous and $\forall y \in 2^\omega\,(y \in B \iff \dot g(y) \notin V)$". Work inside $V$, and for each $p \le p_0$ in $\mathbb{C}$, define
  $$E_p := \bigl\{y \in (2^\omega)^V : \exists a \in (2^\omega)^V\;\; p \Vdash_{\mathbb{C}} \dot g(\check y) = \check a\bigr\}.$$
  1. *Coverage of $(2^\omega \setminus B)^V$:* For every $y \in (2^\omega \setminus B)^V$, absoluteness of $B$ gives $p_0 \Vdash \check y \notin B$, so $p_0 \Vdash \dot g(\check y) \in V$; hence there exist $p \le p_0$ and $a \in (2^\omega)^V$ with $p \Vdash \dot g(\check y) = \check a$, giving $(2^\omega \setminus B)^V \subseteq \bigcup_{p \le p_0} E_p$.
  2. *Each $E_p$ is closed in $(2^\omega)^V$:* Let $y \in \overline{E_p}$ and fix $k < \omega$. Suppose $q_0, q_1 \le p$ force $\dot g(\check y)(k) = 0$ and $\dot g(\check y)(k) = 1$ respectively. By continuity of $\dot g$ at $\check y$, there exist $r_i \le q_i$ and $m_i < \omega$ ($i \in \{0, 1\}$) with $r_i \Vdash \forall z \in N_{\check y \upharpoonright m_i}\,(\dot g(z)(k) = i)$. Pick $y' \in E_p \cap N_{y \upharpoonright \max(m_0, m_1)}$ with $p \Vdash \dot g(\check y') = \check a$. Then $r_0 \Vdash \check a(k) = 0$ and $r_1 \Vdash \check a(k) = 1$, forcing $0 = 1$, contradiction! Hence $p$ already decides $\dot g(\check y)(k) = b_k$ for a unique $b_k \in \{0, 1\}$. Defining $a := \langle b_k : k < \omega \rangle \in (2^\omega)^V$ (by Comprehension/Replacement, zero Choice) gives $p \Vdash \dot g(\check y) = \check a$, so $y \in E_p$.
  3. *Each $E_p$ is nowhere dense in $(2^\omega)^V$:* If $N_s \subseteq E_p$, then $y_0 := s \frown 0^\omega \in N_s \cap B^V \subseteq E_p$, so $p \Vdash \dot g(\check y_0) \in V$, contradicting $p \le p_0 \Vdash \check y_0 \in B \implies \dot g(\check y_0) \notin V$.
  4. *Choice-free Baire Category contradiction in $V$:* Then $(2^\omega)^V = B^V \cup (2^\omega \setminus B)^V \subseteq \bigcup_{N < \omega} F_N^V \cup \bigcup_{p \le p_0} E_p$, an explicit countable union of closed nowhere dense sets in $(2^\omega)^V$, contradicting choice-free Baire Category on $(2^\omega)^V$ as in Part 1(a)!

- **Part 2 (Continuous Retract Transfer to $(V[c]_{\lambda+1}, \tau_b)$):**
  - *Crucial topological caveat:* One **cannot** naively embed $2^\omega$ as $\mathcal{P}(\omega) \subseteq V_{\omega+1} \subseteq V_{\lambda+1}$, because in Woodin's bounded topology $\tau_b$, $N_{a, \omega} = \{x \in V_{\lambda+1} : x \cap V_\omega = a\}$ is clopen, making $\mathcal{P}(\omega)$ **discrete**!
  - Instead, fix a cofinal increasing $\omega$-sequence $\langle \kappa_n : n < \omega \rangle \in V$ in $\lambda$ (e.g., the critical sequence of $j$). Define in $V[c]$:
    $$\iota : 2^\omega \to V[c]_{\lambda+1}, \quad \iota(z) := \{\kappa_n : n < \omega,\, z(n) = 1\}; \qquad r : V[c]_{\lambda+1} \to 2^\omega, \quad r(x)(n) := \begin{cases} 1 & \kappa_n \in x, \\ 0 & \kappa_n \notin x. \end{cases}$$
  - Clearly $r \circ \iota = \mathrm{id}_{2^\omega}$. Both maps are continuous in pure `ZF`:
    - For any basic open $N_{a, \gamma} \subseteq V[c]_{\lambda+1}$ ($\gamma < \lambda$), picking least $M$ with $\kappa_M \ge \gamma$ makes $\iota(z) \cap V_\gamma$ depend only on $z \upharpoonright M$, so $\iota^{-1}[N_{a, \gamma}]$ is clopen in $2^\omega$.
    - For any basic clopen $N_s \subseteq 2^\omega$ ($|s| = M$), setting $\gamma := \kappa_M + 1 < \lambda$ makes $r(x) \upharpoonright M$ depend only on $x \cap V_\gamma$, so $r^{-1}[N_s]$ is clopen in $(V[c]_{\lambda+1}, \tau_b)$.
  - Set $\tilde A := r^{-1}[A]$ and $\tilde B := r^{-1}[B] \in \mathbf{\Sigma}^0_2(\tau_b)$. If $F : V[c]_{\lambda+1} \to V[c]_{\lambda+1}$ is $\tau_b$-continuous reducing $\tilde A$ to $\tilde B$ (resp. $\tilde B$ to $V[c]_{\lambda+1} \setminus \tilde A$), then $f := r \circ F \circ \iota : 2^\omega \to 2^\omega$ is continuous and reduces $A$ to $B$ (resp. $B$ to $2^\omega \setminus A$), contradicting Part 1! $\square$

### 2.4 Check 4: Definable / $\mathrm{OD}$ / $\Pi^1_n(V_{\lambda+1})$ / Open / Clopen Long Games — Can Anything Survive Small Forcing and Clash with Mycielski–Blass?

**NO — FOR FOUR INDEPENDENT, AIRTIGHT REASONS:**

1. **Correction of a Subtle Technical Premise (Gale–Stewart Fails at Uncountable Length $\alpha \ge \omega_1$!):**
   - For **length $\omega$**, open determinacy on any well-ordered move set holds in `ZFC` (Gale–Stewart 1953), and open *quasi*-determinacy on *any* move set (including $V_{\lambda+1}$) holds in pure `ZF` (Wave 5A Prop. 0.1).
   - **However, for uncountable length $\alpha = \omega_1$ (or $\kappa_0$, $\lambda$), open determinacy is NOT a theorem of `ZFC`!** At limit stages $< \omega_1$, backward transfinite rank induction breaks down: Hyttinen–Väänänen (1990) and Mekler–Shelah–Väänänen (1993) constructed explicit undetermined open transfinite Ehrenfeucht–Fraïssé games of length $\omega_1$ in `ZFC`, and Neeman (*JML* 2007) proved that even $\Pi^1_1$-open games of length $\omega_1$ on $\omega$ have large-cardinal strength (requiring an iterable model with a measurable Woodin cardinal).

2. **`ZFR` / `rBC` Does NOT Prove Any Definable Long-Game Determinacy:**
   - The current upper frontier of determinacy proved from pure `ZFR` is **Projective Determinacy (`PD`)** at length $\omega$ on $\omega$ (Schlutzenberg `2402.04065`, Feb 2024, via $M_n^\#(X)$ for $n < \omega$). Even $\mathrm{AD}^{L(\mathbb{R})}$ (length $\omega$) and $M_\omega^\#$ remain open from `ZFR`. Bridging from `PD` at length $\omega$ to definable games of length $\omega_1$, $\kappa_0$, or $\lambda$ would require building fully iterable extender models far beyond a measurable Woodin cardinal inside `ZFR` — an unsolved grand-challenge problem of inner model theory, not a feasible refutation route.

3. **Even IF `ZFR` Proved $\mathrm{OD}(\mathbb{R})$-Determinacy of Length $\omega_1$, It STILL Would NOT Clash with Mycielski–Blass!**
   - By **Aguilera (2020 *JSL*, Theorem (3))**, isolating work of **Neeman (2007 *JML*)** and **Woodin**: assuming large cardinals + iterability around measurable Woodin cardinals and `CH`, **there is a model of `ZFC` containing all reals in which ALL $\mathrm{OD}(\mathbb{R})$ games of length $\omega_1$ on $\omega$ are determined!**
   - **Why Mycielski (1964) / Blass (1975) CANNOT refute $\mathrm{OD}$-determinacy of length $\omega_1$:**
     - In Mycielski–Blass's pure-`ZF` refutation of full $\mathrm{AD}_{\omega_1}(2)$, the contradiction combines *two* ingredients: (i) a length-$\omega_1$ $\mathrm{OD}$ game whose winning strategy $\sigma$ yields an injection $\omega_1 \hookrightarrow 2^\omega$ (or well-ordering of $\mathbb{R}$), and (ii) length-$\omega$ determinacy of a **non-$\mathrm{OD}$** game constructed from $\sigma$ (via Davis's game on $\mathrm{ran}(\sigma)$ or diagonalization over all strategies).
     - In `ZFC` models of $\mathrm{OD}(\mathbb{R})\text{-Det}_{\omega_1}$, Player II wins Game (i) via a **non-$\mathrm{OD}$** strategy (from `AC`), and Game (ii) is outside $\mathrm{OD}(\mathbb{R})$ — so **zero contradiction arises**!
     - Moreover, even under `ZFR` (which does not refute $\mathrm{WO}(\mathbb{R})$ or $V_\lambda \models \mathrm{ZFC}$, since Kunen's inconsistency only refutes `AC` at $V_{\lambda+1}$), any $\mathrm{OD}$-determinacy of length $\omega_1$ on $\omega$ or $2$ is already compatible with `ZFC`, hence cannot produce a pure-`ZF` contradiction!

4. **On $V_{\lambda+1}$, Definable Deterministic Games Already Fail Trivially at Length 2 (Without Contradicting `ZFR`), While Surviving $\Pi^1_n(V_{\lambda+1})$ Questions Are Already Known Open Problems:**
   - **Clopen $\mathrm{OD}$ length-2 games on $V_{\lambda+1}$:** Wave 5A Theorem X1-C2 ([`x1_report.md`](file:///tmp/reinhardt_lab/round5/x1/x1_report.md#L181-L200)) already proved in pure `ZF` that under $\Sigma_1$-$V_{\varepsilon+3}$ (hence `ZFR`), the $\mathrm{OD}$ 2-move clopen surjection game $G_{\mathrm{surj}}(\varepsilon)$ has **no deterministic winning strategy AND no discrete Blackwell winning strategy** (only a trivial quasi-strategy / nondeterministic strategy). Thus deterministic determinacy of $\mathrm{OD}$ clopen games on $V_{\lambda+1}$ is already refuted at length 2 without contradicting `ZFR`.
   - **Length-$\omega$ open games on $V_{\lambda+1}$:** Quasi-determinacy holds trivially in pure `ZF` (Wave 5A Prop. 0.1), and Wave 5A Theorem X1-C1 already proved exact EF/Karp game-rank rigidity ($\operatorname{rk}_{\mathrm{EF}} \in \{\lambda, \lambda+1\}$ on finite $j$-cycles) with sharp $\mathbf{\Sigma}^0_2$ witnesses — zero obstruction to `ZFR`.
   - **What survives $\mathrm{Add}(\omega, 1)$?** Only inner-model / $\mathrm{HOD}_{V_{\lambda+1}}$ / $\Pi^1_n(V_{\lambda+1})$-definable structural questions — specifically:
     - Goldberg's [`cheese_problems.txt`](file:///tmp/reinhardt_lab/wave7/cheese_problems.txt#L57-L60) Problem (10) (existence of an *inner model* of `rBC + AD` / Wadge linearity / strong partition cardinals),
     - Goldberg–Hou (June 2025) Questions 5.11–5.12 (whether higher $\Pi^1_n$ thin-set linearity is independent of `ZFR`), and
     - Schlutzenberg (`2402.04065`) (`ZFR` $\stackrel{?}{\vdash}$ $M_\omega^\#$ / $\mathrm{AD}^{L(\mathbb{R})}$).
     Every single one of these is **already published/posed in the prior literature**, and **none** of them points to a Mycielski–Blass contradiction with `ZFR` or `rBC`.

---

## Part III — Final Gate Decision & Concrete Recommendation

- **Verdict:** **`NO-GO — ALREADY KNOWN IN PRIOR ART AND KILLED BY SMALL FORCING`**.
- **Summary Rationale:**
  1. **Zero Originality:** All four pillars (games on $V_{\lambda+1}$, Wadge on $V_{\lambda+1}$, strong partition cardinals / weak-Mahlo reflection, and definable long games) are exhaustively covered by Woodin (2011), Cramer (2015), Shi (2015), Dimonte (2018), Goldberg (2022–2026), Goldberg–Hou (2025), Schlutzenberg (2024), Neeman (2004–2007), Aguilera (2020), `hzyhhzy` (2026), Wave 5A, and Wave 10-B.
  2. **Killed by Small Forcing:** $\mathrm{Add}(\omega, 1) \in V_{\kappa_0}$ lifts `ZFR + DC + SR + TR + rBC` while simultaneously killing full determinacy at every length $\alpha \ge \omega$ on every move space $|X| \ge 2$, killing `TA` / `TA(V_\lambda)` / `TA^+`, and killing continuous (and Lipschitz) Wadge `SLO` on both $2^\omega$ and $(V_{\lambda+1}, \tau_b)$ via a pure-`ZF` continuous retract. Independently, $\mathrm{Col}(\omega, \rho) \in V_{\kappa_0}$ lifts `ZFR`, `SR`, `TR`, `rBC` while killing every strong partition cardinal in the universe.
  3. **No Definable Escape Hatch:** Definable ($\mathrm{OD}(\mathbb{R})$) determinacy at length $\omega_1$ is consistent with `ZFC` (Aguilera 2020 / Neeman 2007 + Woodin) and cannot clash with Mycielski–Blass; meanwhile `ZFR` does not even reach $\mathrm{AD}^{L(\mathbb{R})}$ yet, and deterministic $\mathrm{OD}$ clopen games on $V_{\lambda+1}$ already fail at length 2 (`X1-C2`).
- **Actionable Recommendation:** **Abort Proposed Original Route 2 immediately.** Do not spend Wave 11 research or Lean formalization cycles on higher-type long games on $V_{\lambda+1}$, Wadge linearity, strong partition cardinals, or weak-Mahlo reflection. Any viable candidate route MUST survive arbitrary small forcing in $V_{\kappa_0}$ (and ideally arbitrary set-forcing / inner-model invariance) AND target an genuinely unstudied structural obstruction above $\lambda$.
