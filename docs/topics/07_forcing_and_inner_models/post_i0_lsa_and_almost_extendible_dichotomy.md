# Team 9-C Technical Report: Pure `ZFR` Consistency-Frontier Assault — Post-$I_0$ `LSA` Fodor Press-Down (Front 3B) & Wall-Evading Outer / Class-Symmetric Models (Front 3A)

**Team:** Team 9-C (Pure `ZFR` Consistency-Frontier Assault)  
**Date:** December 28, 2026  
**Deliverables:**
- Technical report: `report.md`
- Machine-verified Lean 4.33.1 cores: [`Wave9CCores.lean`](../../../lean/standalone_cores/AlmostExtendibleCores.lean) (20 main theorems + 10 `OrdModel` lemmas across 1,346 lines; zero `Classical.choice`, zero `sorry`, zero custom axioms; `-DwarningAsError=true` exit 0; `leanchecker --fresh` exit 0)
- Axiom audit script: `check_axioms.lean`

**Read-Only Safety:** `/home/antigravity/large-cardinal-research` was strictly read-only and never modified (`git status --short` empty).

---

## 0. Unrefereed Preprint Hygiene Ledger

Every 2020–2026 unrefereed preprint or talk slide cited or used in this report is explicitly flagged and strictly separated from peer-reviewed published literature and unconditional pure-`ZF` theorems:

| Source | Publication Status | Exact Role & Dependency Status in This Report |
|---|---|---|
| Goldberg, *Measurable cardinals and choiceless axioms* (`2106.05916.txt`) | **Published** (*Ann. Pure Appl. Logic* 175(1), 2024) | Pure-`ZF` baseline: Cor. 2.3 (L256–259), $(\gamma,\infty)$-extendible / almost extendible (L260–271), Cor. 2.5 (L272–273), Lem. 2.6(1)–(4) (L278–295), Cor. 2.18 (L515–516), Thm. 2.20 (L529–530), Thm. 3.3 & 3.13 (L620–635, L809–820). |
| Woodin, *In search of Ultimate-L* | **Published** (*Bull. Symbolic Logic* 23(1):1–109, 2017) | Thm. 7.24 (no $\mu < \xi$ is $<\xi$-supercompact in $\mathrm{HOD}$ for any $V$-cardinal $\xi \le \Theta$). Foundation of Thm. 3B-A (via `2610.19088` Prop. 3.35), Thm. 3B-B, and Thm. 3B-B Bonus. |
| Goldberg, *The Ultrapower Axiom* (De Gruyter, 2022) & *Strongly compact cardinals and ordinal definability* (*J. Math. Log.* 24(1), 2024) | **Published** | `UA` supercompactness/GCH/HOD structure (`[10, Prop. 8.4.20, Thm. 7.3.34, Lem. 7.4.49, Thm. 6.2.19]`) and Hamkins uniqueness (`[13, Thm. 4.7]`), invoked inside `2610.19088`. |
| Kunen (1971, *JSL*), Erdős–Hajnal (1966), Suzuki (1999, *JSL*), Bukovský (1976) / Namba (1971) / Jech (2003, Thm. 28.10), Schlutzenberg (2025, *J. Math. Log.*) | **Published** | Pure-`ZF` foundations of **Front 3A**: Theorems 3A-1, 3A-2, 3A-3, 3A-4, Theorem 3A-5(a) (set-forcing sharp exclusion), and Theorem 3A-6 (Namba pruned-rank descent & `AC_ω` cofinality bound) are **100% unconditional (zero unrefereed preprints!)**. |
| Goldberg–Sargsyan, *Measures in Nairian models, I* (`2610.19088.txt`, Oct. 13, 2026) | **UNREFEREED PREPRINT (2026)** | Conditional basis for **Front 3B**: Thm. 2.8–2.9 (L331, L427), Lem. 3.9–3.10 (L525–560), Prop. 3.11–3.13 & Cor. 3.14–3.17 (L561–604), Prop. 3.21–Thm. 3.23 (L633–724), Thm. 3.33 & Prop. 3.35 (L870–925), Lem. 4.8(1) (L1124–1134), Def. 4.9 & Lem. 4.10 (L1168–1206). **Theorems 3B-A, 3B-B, and 3B-B Bonus are conditional on this preprint; Theorem 3B-C is pure `ZF` (unconditional!).** |
| Goldberg, *The Ultrapower Axiom and the HOD conjecture* (`Goldberg_HODandUA.txt`, Warsaw, June 22, 2026) | **UNREFEREED TALK SLIDES (2026)** | Source of Front 3B target problem (`HOD_{Ord^ω} ∩ V_Θ ⊨ ZF + rBC?`, L150–153) and open status of `ZF + DC + rBC + UA` (L110–113). |
| Goldberg, *Even ordinals and the Kunen inconsistency* (`EvenOrdinals.txt`, `arXiv:2006.01084`, rev. Mar. 19, 2026) | **UNREFEREED PREPRINT (2020/2026)** | Conditional basis for Corollary 3A-5(b) (`Cor. 6.11`, L2237–2243: $\Sigma_1\text{-}V_{\lambda+3} \implies A^\#$ exists) and Wave 8-B Thm. 3.1 (`Thm. 6.19–6.20`, L2057–2067: `DC` + $I_0$ consistency-strength wall on $N_\Theta$). |
| Goldberg, *Choiceless cardinals and the continuum problem* (`2201.11557.txt`, Jan. 27, 2022) | **UNREFEREED PREPRINT (2022)** | Background identification of rank-reflecting = almost supercompact above $\lambda_0$ (`Thm. 6.1(2)`, L453–460; revised `Prop. 6.1` in `Goldberg_ChoicelessCardinalsContinuum.txt` L1118). Not needed for Thm. 3B-A or 3B-B. |
| Blue–Larson–Sargsyan, *Nairian models* (`2501.18958.txt`, Jan. 31, 2025) & BIMTG, *A canonical model of set theory* (`CanonicalModel.txt`, Dec. 26–27, 2026) | **UNREFEREED PREPRINTS (2025/2026)** | Background context only (`2501.18958` Conj. 1.15 L458–503 for $N_\Theta^- \models \mathrm{ZF}$ in `LSA`; `CanonicalModel.txt` Cor. 2.11 L192 & Prop. 3.12 L861 already resolved in Wave 8). |

---

## Executive Verdict Scorecard

| Front & Target | Brutally Honest Verdict | Key New Results & Exact Remaining Corridor |
|---|---|---|
| **Front 3B — Post-$I_0$ `LSA` $N_\Theta \models? \mathrm{ZF} + \mathrm{rBC}(\lambda)$** (Goldberg Warsaw June 22, 2026 Problem) | **CASE 2 COMPLETELY KILLED ON $C$ (POINTWISE) & ON A $\mathrm{HOD}^V$-CLUB $D$; CASE 1 GENUINELY SURVIVES (ABSTRACT REFUTATION REMAINS OPEN)** | **Thm. 3B-A (conditional on `2610.19088`)** eliminates Case 2 at **EVERY SINGLE** almost extendible cardinal $\kappa \in C \setminus (\lambda+1)$ with **zero nonstationary exceptions** (forcing $\kappa_{W_\kappa} = \kappa$ if regular, $\kappa_{W_{\kappa^+}} = \kappa^+$ if singular, and $\kappa_{W_\delta} \ge \max(C \cap (\delta+1))$ for *every* regular $\delta > \min(C \setminus \lambda)$), where $W_\delta$ becomes **full normal** and extends $\mathcal{C}(\delta)$ in pure `ZF` (**Core 4**). **Thm. 3B-B (conditional on `2610.19088`)** kills Case 2 on a $\mathrm{HOD}^V$-club $D \subseteq \Theta$ for *all* strong-limit cardinals $\gamma$ with $\forall \alpha < \gamma\,(\Theta(\mathcal{P}(\alpha)) < \gamma)$ (including $\mathrm{Lim}(R) \setminus C$), via $(\bar\kappa, \tilde\rho)$-covering + Fodor **inside $\mathrm{HOD}^V \models \mathrm{ZFC}$** (zero hidden $\mathrm{AC}_\Theta$ in $V$!) + Woodin BSL 2017 Thm. 7.24. **Thm. 3B-B Bonus** forbids any $V$-cardinal in $(\mu, \eta]$ under $\eta$-supercompactness in $H$ and proves every $V$-cardinal $\xi \in \Theta^{N_\Theta}, \Theta)$ regular in $N_\Theta$ is measurable in $H$. **Thm. 3B-C (pure `ZF`, unconditional)** proves why Case 1 **cannot** be killed via `2610.19088` Lem. 4.10: $\kappa^+$-measurability forces $\aleph(\kappa^\omega) = \kappa^+$, which via a pure-`ZF` König diagonalizer forces $\sup(D(U) \cap \kappa) < \kappa$ for *every* measure $U$ on *every* ordinal. **Exact open remainder:** abstract refutation of post-$I_0$ `LSA` Case 1 (and non-almost-extendible isolated points $R \setminus \mathrm{Lim}(R)$ for Case 2). |
| **Front 3A — Wall-Evading Outer / Class-Symmetric Models for `V_{λ+2} ≺ V_{λ+2}` & `Σ_1-V_{λ+3}`** | **TOTAL PURE-`ZF` KILL OF ALL $V_{\lambda+1}$-PRESERVING OUTER MODELS OF `ZFC`, EXPANDING LIFTS, $V_{\lambda+2}$-PRESERVING COFINALITY CHANGES, & ALL SET FORCINGS ADDING $V_{\lambda+1}^\#$; EXACT NARROW CORRIDOR ISOLATED** | **Thm. 3A-1 (pure `ZF`, unconditional)** kills **ALL** $V_{\lambda+1}$-preserving outer models $N \supseteq W \models \mathrm{ZFC}$ (set-forcing, class-forcing, class-symmetric, or arbitrary!) for $V_{\lambda+2}^N \prec V_{\lambda+2}^N$. **Thm. 3A-2** proves even for $V_{\lambda+1}$-enlarging $N \supseteq W$, $k \restriction \lambda \notin k(V_{\lambda+1}^W)$ (so any lift fixing $V_{\lambda+1}^W$ must move $k \restriction \lambda$ outside $W$). **Thm. 3A-3** proves for any expanding lift $V_{\lambda+1}^W \subseteq k(V_{\lambda+1}^W)$ that $M_\omega = \bigcup_n k^n(V_{\lambda+1}^W)$ is **well-orderable** (constructive lexicographic order) and **$k$-fixed** ($k(M_\omega) = M_\omega$), killing $k \restriction \lambda \in k^m(V_{\lambda+1}^W)$ for **every** finite $m < \omega$. **Thm. 3A-4** proves $V_{\lambda+2}^N = V_{\lambda+2}^M \implies (\iota^\gamma)^N = (\iota^\gamma)^M$ for all $\gamma, \iota < \theta_{\lambda+2}^M$, locking all cofinalities $< \theta_{\lambda+2}^M$. **Thm. 3A-5** proves in pure `ZF` that **NO** set forcing over $L(X)$ of *any* rank adds $X^\#$ (hence under `EvenOrdinals` Cor. 6.11, **NO** set-generic or set-symmetric extension of $L(V_{\lambda+1})$ satisfies $\Sigma_1\text{-}V_{\lambda+3}$). **Thm. 3A-6** establishes the constructive Bukovský–Namba pruned-rank no-new-$\omega$-seq barrier ($|\theta^\omega| < \kappa$) and pure `ZF + AC_ω` $\mathrm{cf}(\lambda^+) > \omega$. **Exact surviving corridor for $V_{\lambda+2}^N \prec V_{\lambda+2}^N$ over `ZFC`:** strictly $V_{\lambda+1}$-enlarging, **non-$\omega_1$-closed**, **class-sized** symmetric extensions $N \supseteq W$ (violating `SVC` when an extendible $< \lambda$ exists) that collapse $(\lambda^+)^W$ and eject $k \restriction \lambda$ from every finite iterate $k^m(V_{\lambda+1}^W)$ (when expanding) and from $k(V_{\lambda+1}^W)$ always. |

---

# PART I — FRONT 3B: Post-$I_0$ `LSA` Assault on $N_\Theta \models? \mathrm{ZF} + \mathrm{rBC}(\lambda)$

## 1.1 Standing Setup & Audited Foundation (Wave 8-B Baseline)

We work in the setting of Goldberg's Warsaw problem ([`Goldberg_HODandUA.txt`, **UNREFEREED**):
- $V \models \mathrm{ZF} + \mathrm{AD}^+ + V = L(\mathcal{P}(\mathbb{R}))$, with $\Theta = \Theta(\mathbb{R})^V$, $I_\Theta = \bigcup_{\beta < \Theta} \beta^\omega$, $N_\Theta^+ := \mathrm{HOD}_{I_\Theta}^V$, $N_\Theta := N_\Theta^+ \cap V_\Theta$, and $H := \mathrm{HOD}^V \cap V_\Theta \models \mathrm{ZFC}$.
- Assume $N_\Theta \models \mathrm{ZF} + \mathrm{rBC}(\lambda)$ (for some rank Berkeley cardinal $\lambda < \Theta$; without loss of generality, take $\lambda$ to be the least rank Berkeley cardinal of $N_\Theta$, so $\Theta^{N_\Theta} < \lambda$ by the audited Moschovakis Coding Obstruction, Blast 7-3 Thm. M1-2).
- By audited Wave 8-B Theorems 2.1–2.2 (unconditional, zero unrefereed preprints): $N_\Theta \models \mathrm{ZF}$ forces **Regime 5 (`LSA`)** where $\Theta$ is **regular** (and uncountable) in $V$ (hence $I_\Theta = \Theta^\omega$, and $\Theta$ is a regular uncountable cardinal in $\mathrm{HOD}^V \models \mathrm{ZFC}$), **$\Theta$ is strongly inaccessible in $N_\Theta^+$** (in the exact sense of `2610.19088.txt`: no cofinal map $V_\alpha^{N_\Theta^+} \to \Theta$ in $N_\Theta^+$ for any $\alpha < \Theta$), $(N_\Theta)^\omega \subseteq N_\Theta$, and $N_\Theta \models \mathrm{DC}$.
- Therefore **all** of Goldberg–Sargsyan `2610.19088.txt` **§3.2** (standing hypotheses L547–551: $\mathrm{AD}^+ + V = L(\mathcal{P}(\mathbb{R}))$ and $\xi \le \Theta$ strongly inaccessible in $N_\xi^+$) and **§3.4** (standing hypotheses L865–868) apply verbatim at $\xi = \Theta$, **without** needing $\mathrm{AD}_{\mathbb{R}}$ or `HPC`! *(By contrast, §4 of `2610.19088` assumes $\mathrm{AD}_{\mathbb{R}}$ and $\xi < \Theta$, which FAIL in `LSA` at $\xi = \Theta$, so we NEVER invoke §4 Theorems 4.2 or 4.4 at $N_\Theta$ — we only use §3.2, §3.4, and Lem. 4.8(1), which as audited in `audit_8b.md` L152 relies strictly on §3.2!)*

Recall that in `2610.19088` §3.2 (Cor. 3.15, Def. 3.16, Cor. 3.17, L596–604):
- For every regular cardinal $\delta \in \Theta^{N_\Theta}, \Theta)$ of $N_\Theta$, there is a **unique** weakly normal measure $W_\delta \in N_\Theta$ on $\delta$ concentrating on $S_\omega^\delta$, and its completeness $\kappa_{W_\delta}$ computed in $N_\Theta$ equals
  $$\kappa_{W_\delta} \;=\; \min\big\{ (\kappa_{K_\delta^s})^{\mathrm{HOD}_s} : s \in I_\Theta \big\} \;\le\; \delta.$$
- By **Proposition 3.35 + Theorem 3.33(1)** ([`2610.19088.txt`) together with **published Woodin BSL 2017 Theorem 7.24** (since $\xi = \Theta$ is a cardinal in $V$, $\mathrm{HOD}^V \cap V_\Theta$ has no supercompact cardinals), the completeness map $\delta \mapsto \kappa_{W_\delta}$ is **monotone** (Thm. 3.22, L658) and **unbounded in $\Theta$**:
  $$\forall \alpha < \Theta,\;\exists \eta_0 < \Theta,\;\forall \delta \in (\eta_0, \Theta) \cap \mathrm{Reg}^{N_\Theta},\quad \kappa_{W_\delta} \ge \alpha.$$

Recall also the pure-`ZF` facts (machine-verified in [`Wave9CCores.lean`](../../../lean/standalone_cores/AlmostExtendibleCores.lean)):
- **Core 1 ([`almost_extendible_class_closed`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L211-L223)):** In pure `ZF`, the class $C$ of almost extendible cardinals of $N_\Theta$ (which is unbounded below $\Theta$ by published `2106.05916.txt` Cor. 2.3 + Cor. 2.5) is **closed** under arbitrary limit points below $\Theta$, hence **club in $\Theta$** in $V$ and (since $C$ is $\mathrm{OD}^V(\emptyset)$ via parameter-free definability of $N_\Theta$) **club in $\Theta$ in $\mathrm{HOD}^V$**!
- **Core 2 ([`nonlimit_points_never_stationary`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L229-L277)):** For *any* unbounded $R \subseteq \Theta$ (in a limit ordinal $\Theta$ with $\mathrm{cf}(\Theta) > \omega$), $\mathrm{Lim}(R)$ is a club disjoint from $R \setminus \mathrm{Lim}(R)$, so non-limit points of $R$ are **never stationary** in $\Theta$. *(Crucial hygiene check: this immediately shows one CANNOT run a Fodor argument directly on Wave 8-B's non-limit rank-reflecting set $R \setminus \mathrm{Lim}(R)$, which is nonstationary!)*
- **Core 3c ([`completeness_of_filter_no_cofinal`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L371-L398)):** In pure `ZF` (zero Choice), the completeness $\kappa_F$ of *any* filter $F$ admits no cofinal map from any $\alpha < \kappa_F$; hence $\kappa_{W_\delta}$ is always a **regular cardinal** in $N_\Theta$.

---

## 1.2 Theorem 3B-A — Exact Extendibility-Pushforward Kill of Case 2 at EVERY Almost Extendible Cardinal

> **Theorem 3B-A (Conditional on unrefereed `2610.19088.txt` Cor. 3.15, Thm. 3.33, Prop. 3.35 + published `2106.05916` & Woodin BSL 2017 Thm. 7.24).**  
> *Assume $V \models \mathrm{ZF} + \mathrm{AD}^+ + V = L(\mathcal{P}(\mathbb{R}))$ and $N_\Theta \models \mathrm{ZF} + \mathrm{rBC}(\lambda)$. Then:*
> 1. *(Core 3a, [`no_extendible_between_completeness_and_reg`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L303-L328)):* *For **EVERY** regular cardinal $\delta \in (\lambda, \Theta)$ in $N_\Theta$, there is **NO** $(\kappa_{W_\delta}, \infty)$-extendible cardinal $\eta \le \delta$ in $N_\Theta$ (with $\kappa_{W_\delta} < \eta \le \delta$).*
> 2. *(Corollary 3B-A1 / Core 3b, [`almost_extendible_exact_measurability_dichotomy`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L335-L367)):* *For **EVERY SINGLE** almost extendible cardinal $\kappa \in C \setminus (\lambda + 1)$ in $N_\Theta$ (**zero nonstationary exceptions!**):*
>    - *If $\kappa$ is **regular** in $N_\Theta$, then **$\kappa_{W_\kappa} = \kappa$**;*
>    - *If $\kappa$ is **singular** in $N_\Theta$, then $(\kappa^+)^{N_\Theta}$ is regular in $N_\Theta$ (published `2106.05916` Cor. 2.18) and **$\kappa_{W_{\kappa^+}} = (\kappa^+)^{N_\Theta}$**.*
>    *In both cases, letting $\delta_\kappa \in \{\kappa, (\kappa^+)^{N_\Theta}\}$ be the corresponding regular cardinal: **(i)** $W_{\delta_\kappa}$ is a **full normal $\delta_\kappa$-complete ultrafilter extending the club filter $\mathcal{C}(\delta_\kappa)$** and concentrating on $S_\omega^{\delta_\kappa}$ in $N_\Theta$ (Core 4), and **(ii)** $\delta_\kappa$ is **measurable in $\mathrm{HOD}_s^V$ for EVERY $s \in I_\Theta$** (including $\mathrm{HOD}^V$).*
> 3. *(Corollary 3B-A2 / Core 3d, [`almost_extendible_lower_bounds_all_regulars`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L403-L423)):* *For **EVERY** regular cardinal $\delta \in (\min(C \setminus (\lambda + 1)), \Theta)$ in $N_\Theta$, letting $\eta_\delta := \max(C \cap (\delta + 1)) \in C$ (which exists because $C$ is closed), we have $\kappa_{W_\delta} \ge \eta_\delta$ (and strictly $\kappa_{W_\delta} > \eta_\delta$ whenever $\eta_\delta$ is singular).*

### Rigorous Proof & Audit Verification (Zero Circularity, Exact Rank Absoluteness)

1. **Proof of (1) (The 10-Line Pushforward Kill):**
   Fix any regular cardinal $\delta \in (\lambda, \Theta)$ in $N_\Theta$ (hence $\delta > \lambda > \Theta^{N_\Theta}$), and set $\bar\kappa := \kappa_{W_\delta} \le \delta$. Suppose toward a contradiction that $\eta$ is a $(\bar\kappa, \infty)$-extendible cardinal in $N_\Theta$ with $\bar\kappa < \eta \le \delta$.
   - By `2610.19088` Theorem 3.33(1) + Proposition 3.35 applied to $\bar\kappa + 1 < \Theta$, fix $\eta_0 < \Theta$ such that for **every** regular cardinal $\delta' \in (\eta_0, \Theta)$ of $N_\Theta$, $\kappa_{W_{\delta'}} \ge \bar\kappa + 1$.
   - Set $\nu := \max(\delta, \eta_0) + 10 < \Theta$. Note $\delta + 5 < \nu$ and $\eta \le \delta < \nu$.
   - By definition of $(\bar\kappa, \infty)$-extendibility (published `2106.05916.txt`), there exist $\nu' < \Theta$ and an elementary embedding
     $$\pi : V_\nu^{N_\Theta} \prec V_{\nu'}^{N_\Theta} \qquad\text{in } N_\Theta$$
     with $\pi(\bar\kappa) = \bar\kappa$ and $\pi(\eta) > \nu$.
   - Set $\delta^* := \pi(\delta)$. Since $\eta \le \delta < \nu$, $\delta^* = \pi(\delta) \ge \pi(\eta) > \nu > \max(\delta, \eta_0)$, so $\delta^* > \eta_0$ and $\delta^* > \lambda > \Theta^{N_\Theta}$. Furthermore, because $\delta + 5 \in V_\nu^{N_\Theta}$, elementarity gives $\delta^* + 5 = \pi(\delta + 5) \in V_{\nu'}^{N_\Theta}$, so **$\delta^* + 5 < \nu'$**.
   - **Rank-absoluteness check (audited line by line):** Every subset of $\delta$ lies in $V_{\delta+1}^{N_\Theta}$, every ultrafilter $W \subseteq \mathcal{P}(\delta)^{N_\Theta}$ lies in $V_{\delta+2}^{N_\Theta}$, every function $f : A \to \delta$ ($A \subseteq \delta$) and cofinal map $g : \gamma \to \alpha$ ($\alpha \le \delta$) lies in $V_{\delta+3}^{N_\Theta}$, and every sequence $\langle A_\xi : \xi < \gamma \rangle \subseteq W$ ($\gamma \le \bar\kappa \le \delta$) lies in $V_{\delta+4}^{N_\Theta}$. Because $\delta + 5 < \nu$, the first-order statement
     $$\varphi(\delta, W_\delta, \bar\kappa) \;\equiv\; \text{``}\delta \text{ is regular, } W_\delta \text{ is a weakly normal measure on } \delta \text{ concentrating on } S_\omega^\delta, \text{ and } \kappa_{W_\delta} = \bar\kappa\text{''}$$
     holds in $V_\nu^{N_\Theta}$!
   - By elementarity of $\pi : V_\nu^{N_\Theta} \prec V_{\nu'}^{N_\Theta}$ and $\pi(\bar\kappa) = \bar\kappa$, $V_{\nu'}^{N_\Theta} \models \varphi(\delta^*, \pi(W_\delta), \bar\kappa)$.
   - Because $\delta^* + 5 < \nu'$ and $V_{\nu'}^{N_\Theta}$ is a rank initial segment of $N_\Theta$, $\varphi$ is **100% upward absolute** from $V_{\nu'}^{N_\Theta}$ to $N_\Theta$: $\delta^*$ is regular in $N_\Theta$, and $\pi(W_\delta)$ is a weakly normal measure on $\delta^*$ concentrating on $S_\omega^{\delta^*}$ in $N_\Theta$ with completeness $\kappa_{\pi(W_\delta)} = \bar\kappa$.
   - **Uniqueness step (`2610.19088` Cor. 3.15, L596–599):** Because $\delta^* > \Theta^{N_\Theta}$ is regular in $N_\Theta$, $N_\Theta$ has a **unique** weakly normal measure on $\delta^*$ concentrating on $S_\omega^{\delta^*}$, namely $W_{\delta^*}$. Hence **$\pi(W_\delta) = W_{\delta^*}$**, and therefore
     $$\kappa_{W_{\delta^*}} \;=\; \kappa_{\pi(W_\delta)} \;=\; \bar\kappa.$$
   - Yet $\delta^* > \nu > \eta_0$ forces $\kappa_{W_{\delta^*}} \ge \bar\kappa + 1 > \bar\kappa$, **contradiction**! $\square$

2. **Proof of (2) & (3):**
   - If $\kappa \in C \setminus (\lambda+1)$ is regular in $N_\Theta$ and $\bar\kappa := \kappa_{W_\kappa} < \kappa$, then by definition of almost extendibility (`2106.05916` L271), $\kappa$ is $(\bar\kappa, \infty)$-extendible, contradicting (1) with $\delta = \eta = \kappa$. Thus $\kappa_{W_\kappa} = \kappa$.
   - If $\kappa \in C \setminus (\lambda+1)$ is singular in $N_\Theta$, then $\kappa$ is almost supercompact (`2106.05916` Lem. 2.6(1)), so by published `2106.05916` Cor. 2.18 (L515–516), $\mathrm{cf}^{N_\Theta}(\kappa^+) \ge \kappa$. Since $\mathrm{cf}^{N_\Theta}(\kappa^+)$ is regular and $\kappa$ is singular, $\mathrm{cf}^{N_\Theta}(\kappa^+) = \kappa^+$, so $\kappa^+$ is **regular** in $N_\Theta$. Now $\bar\kappa := \kappa_{W_{\kappa^+}} \le \kappa^+$ is a regular cardinal in $N_\Theta$ (Core 3c). If $\bar\kappa < \kappa^+$, then $\bar\kappa \le \kappa$, and since $\kappa$ is singular, strictly $\bar\kappa < \kappa$; thus $\kappa$ is $(\bar\kappa, \infty)$-extendible with $\kappa < \kappa^+$, contradicting (1) with $\delta = \kappa^+$ and $\eta = \kappa$. Hence $\kappa_{W_{\kappa^+}} = \kappa^+$.
   - Part (i) of the conclusion follows from **Core 4** below; Part (ii) follows immediately from `2610.19088` Cor. 3.17 (L604): $\delta_\kappa = \kappa_{W_{\delta_\kappa}} = \min_{s \in I_\Theta} (\kappa_{K_{\delta_\kappa}^s})^{\mathrm{HOD}_s}$, so $(\kappa_{K_{\delta_\kappa}^s})^{\mathrm{HOD}_s} = \delta_\kappa$ for *every* $s \in I_\Theta$.
   - Part (3) is immediate: if $\kappa_{W_\delta} < \eta_\delta \le \delta$, then $\eta_\delta \in C$ is $(\kappa_{W_\delta}, \infty)$-extendible, contradicting (1); and $\kappa_{W_\delta} \neq \eta_\delta$ when $\eta_\delta$ is singular because $\kappa_{W_\delta}$ is regular. $\square$

### Pure-`ZF` Normality & Club-Extension Lemma (Core 4 — Unconditional, Zero Choice!)

> **Lemma 3B-A0 (Pure `ZF`, Zero Choice; Lean Core [`weakly_normal_complete_is_normal_and_extends_club`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L450-L536)).**  
> *Let $\delta$ be a regular cardinal and $W$ a **$\delta$-complete weakly normal** ultrafilter on $\delta$ (containing every tail $\delta \setminus \gamma$ for $\gamma < \delta$). Then in pure `ZF` (zero Choice):*
> 1. *(Full Fodor):* *Every regressive $f : A \to \delta$ ($A \in W$) is constant on a $W$-large subset (bound $f < \gamma < \delta$ on $B \in W$ by weak normality, then apply $\delta$-completeness to $B = \bigcup_{\xi < \gamma} f^{-1}[\{\xi\}]$).*
> 2. *(Full Normality / Diagonal Intersection):* *If $A_\alpha \in W$ for all $\alpha < \delta$, then $\triangle_{\alpha < \delta} A_\alpha := \{\beta < \delta : \forall \alpha < \beta\; \beta \in A_\alpha\} \in W$ (on the complement $E = \{\beta < \delta : \exists \alpha < \beta\; \beta \notin A_\alpha\}$, define $f(\beta) := \min\{\alpha < \beta : \beta \notin A_\alpha\}$ with **zero Choice**; if $E \in W$, (1) gives $\xi < \delta$ with $f \equiv \xi$ on a $W$-large set disjoint from $A_\xi \in W$, contradiction).*
> 3. *(Club Extension):* *Every club $D \subseteq \delta$ belongs to $W$ (apply (2) to $A_\alpha := \{\beta < \delta : \exists \gamma \in (\alpha, \beta)\; \gamma \in D\} \in W$ and intersect with $\delta \setminus \gamma_0$ for $\gamma_0 \in D$).* $\square$

*(Audit highlight: Notice there is **zero** circularity or hidden normality assumption anywhere in Theorem 3B-A! We NEVER assume $W_\delta$ is normal beforehand — we use ONLY weak normality + uniqueness of $W_\delta$ (`2610.19088` Cor. 3.15) to prove $\kappa_{W_{\delta_\kappa}} = \delta_\kappa$, and THEN deduce full normality and club extension from $\delta_\kappa$-completeness via Lemma 3B-A0!)*

---

## 1.3 Theorem 3B-B — `HOD^V` Fodor Press-Down Kill of Case 2 on a Club & Woodin Thm. 7.24 Bonus

Theorem 3B-A kills Case 2 pointwise on the club $C$ of almost extendibles, leaving open whether Case 2 could hold stationarily on **non-almost-extendible** strong-limit cardinals (e.g., $\mathrm{Lim}(R) \setminus C$, where $R$ is the class of almost supercompacts). **Theorem 3B-B eliminates Case 2 on a $\mathrm{HOD}^V$-club for ALL strong-limit cardinals satisfying $\forall \alpha < \gamma\,(\Theta(\mathcal{P}(\alpha))^{N_\Theta} < \gamma)$**, completely bypassing any hidden $\mathrm{AC}_\Theta$ trap in $V$ by running Fodor directly inside $\mathrm{HOD}^V \models \mathrm{ZFC}$!

> **Theorem 3B-B (Conditional on unrefereed `2610.19088.txt` §3.2 + Lem. 4.8(1) + published Woodin BSL 2017 Thm. 7.24; Lean Cores [`covering_transfers_via_cc_extension`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L555-L629) & [`hod_fodor_pressdown_kills_case2_on_club`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L636-L667)).**  
> *Assume $V \models \mathrm{ZF} + \mathrm{AD}^+ + V = L(\mathcal{P}(\mathbb{R}))$ and $N_\Theta \models \mathrm{ZF} + \mathrm{rBC}(\lambda)$. Let $S_2 \subseteq \Theta$ be the set of all ordinals $\gamma \in (\lambda, \Theta)$ such that:*
> - *(a) $\gamma$ is a strong limit cardinal in $N_\Theta$ satisfying the **strict** power-set bound $\forall \alpha < \gamma\; (\Theta(\mathcal{P}(\alpha))^{N_\Theta} < \gamma)$ (this holds automatically for **every** almost supercompact cardinal $\gamma$ in $N_\Theta$ by `2106.05916` Lem. 2.6(2), and for every limit of strong limit cardinals of $N_\Theta$);*
> - *(b) Either $\delta_\gamma := \gamma$ is regular in $N_\Theta$ with $\kappa_{W_\gamma} < \gamma$, OR $\gamma$ is singular in $N_\Theta$, $\delta_\gamma := (\gamma^+)^{N_\Theta}$ is regular in $N_\Theta$, and $\kappa_{W_{\delta_\gamma}} < \gamma$.*
>
> *Then **$S_2 \in \mathrm{HOD}^V$ is NONSTATIONARY in $\Theta$ inside $\mathrm{HOD}^V$** (and hence nonstationary in $V$): there exists a club $D \subseteq \Theta$ in $\mathrm{HOD}^V$ disjoint from $S_2$.*

### Complete Step-by-Step Proof (Audited for Strict Regressivity & Zero Hidden `AC_Θ`)

1. **Definability in $\mathrm{HOD}^V$:** Because $N_\Theta = \mathrm{HOD}_{I_\Theta}^V \cap V_\Theta$ is parameter-free definable in $V$, the set $S_2 \subseteq \Theta$, the map $\gamma \mapsto \delta_\gamma$, and the map $\gamma \mapsto \mu_\gamma := (\kappa_{K_{\delta_\gamma}})^H$ are all **$\mathrm{OD}^V(\lambda)$**, hence belong to **$\mathrm{HOD}^V \models \mathrm{ZFC}$**! Moreover, $\Theta$ is a regular uncountable cardinal in $V$, hence regular uncountable in $\mathrm{HOD}^V$.
2. **Hamkins Uniqueness + Vopěnka Embedding of $H_s \cap \mathcal{P}(\delta_\gamma)$ (`2610.19088` Lem. 4.8(1) & Thm. 3.23):**
   Fix $\gamma \in S_2$ and let $\delta := \delta_\gamma \in \{\gamma, (\gamma^+)^{N_\Theta}\}$, $\bar\kappa := \kappa_{W_\delta} < \gamma$.
   - By `2610.19088` Cor. 3.17, fix $s \in I_\Theta$ such that $(\kappa_{K_\delta^s})^{\mathrm{HOD}_s} = \bar\kappa$. By Prop. 3.21 (L633–635), $H_s := \mathrm{HOD}_s^V \cap V_\Theta$ has the $\bar\kappa$-cover and approximation properties at $\delta$ in $N_\Theta$, and by Lem. 4.8(1) (L1128–1134, using $\Theta(\mathcal{P}(\bar\kappa))^{N_\Theta} < \gamma$), $H_s$ correctly computes all finite successors $(\gamma^{+n})^{N_\Theta}$ ($n < \omega$) and has the $\bar\kappa$-cover and approximation properties below $\lambda_\gamma := (\gamma^{+\omega})^{N_\Theta}$.
   - Let $y \subseteq (\bar\kappa^+)^{H_s} \le (\bar\kappa^+)^{N_\Theta}$ code $H_s \cap H((\bar\kappa^+)^{H_s})$ (using `UA` GCH $(2^{\bar\kappa})^{H_s} = (\bar\kappa^+)^{H_s}$ above the $\delta$-supercompact $\bar\kappa$ in $H_s$). By Hamkins uniqueness (`[13, Thm. 4.7]`) and `[10, Thm. 6.2.19]` exactly as in `2610.19088` Thm. 3.23 (L706–720) and Lem. 4.8(1) (L1132–1134), $Y := \mathcal{P}_{\mathrm{bd}}(\lambda_\gamma) \cap H_s \subseteq \mathrm{HOD}_y^V$.
   - **Strict Vopěnka chain condition $\rho < \gamma$ (carefully checked!):** Let $X := \mathcal{P}((\bar\kappa^+)^{N_\Theta})^{N_\Theta}$. Because $N_\Theta$ is parameter-free definable in $V$, $X$ is $\mathrm{OD}^V((\bar\kappa^+)^{N_\Theta})$ and $y \in X$. Let $\mathbb{B}_X \in \mathrm{HOD}^V$ be the Vopěnka algebra of nonempty $\mathrm{OD}^V$ subsets of $X$. Every antichain $\langle A_\xi : \xi < \tau \rangle \in \mathrm{HOD}^V$ of $\mathbb{B}_X$ induces an $\mathrm{OD}^V$ surjection $X \twoheadrightarrow \tau$ (lying in $N_\Theta$ if $\tau < \Theta$, and forbidden at $\tau = \Theta$ by strong inaccessibility of $\Theta$ in $N_\Theta^+$). Hence $\mathbb{B}_X$ is **$\rho$-cc in $\mathrm{HOD}^V$** where
     $$\rho \;:=\; \Theta\big(\mathcal{P}((\bar\kappa^+)^{N_\Theta})\big)^{N_\Theta} \;<\; \gamma$$
     **strictly**, by Clause (a) since $(\bar\kappa^+)^{N_\Theta} < \gamma$! By Vopěnka's Theorem, $\mathrm{HOD}_y^V = \mathrm{HOD}^V[G_y]$ for $\mathrm{HOD}^V$-generic $G_y \subseteq \mathbb{B}_X$.
3. **$({\bar\kappa}, \tilde\rho)$-Covering Transfer (`covering_transfers_via_cc_extension`):**
   Every $\sigma \in \mathcal{P}_{\bar\kappa}(\delta)^{N_\Theta}$ is covered by some $\tau \in \mathcal{P}_{\bar\kappa}(\delta)^{H_s} \subseteq \mathrm{HOD}^V[G_y]$. Working in $H = \mathrm{HOD}^V \cap V_\Theta \models \mathrm{ZFC}$, fix a $\mathbb{B}_X$-name $\dot g$ for a surjection $\alpha \twoheadrightarrow \tau$ ($\alpha < \bar\kappa$) and $p \in G_y$ forcing functionality. For each $\xi < \alpha$, the fiber $S_\xi := \{\beta < \delta : \exists q \le p\; (q \Vdash \dot g(\check\xi) = \check\beta)\} \in H$ carries a $\mathbb{B}_X$-antichain of witnesses, hence $|S_\xi|^H < \rho$ by $\rho$-cc. Setting $\tilde\tau := \bigcup_{\xi < \alpha} S_\xi \in H$ covers $\sigma$ and is surjected onto by $\alpha \times \rho$ (Core 5a), so $|\tilde\tau|^H \le \max(\bar\kappa, \rho) < \tilde\rho$, where
   $$\tilde\rho \;:=\; \big(\max(\bar\kappa, \rho)^+\big)^H \;<\; \gamma$$
   **strictly** (since $\gamma$ is a limit cardinal of $N_\Theta$, hence a limit cardinal of $H \subseteq N_\Theta$, and $\max(\bar\kappa, \rho) < \gamma$)!
4. **Strict Regressivity & `HOD^V` Fodor Contradiction (`hod_fodor_pressdown_kills_case2_on_club`):**
   Since $\bar\kappa \ge \Theta^{N_\Theta} \ge \omega_1$ (`2610.19088` Prop. 3.12), $H$ has the $(\aleph_1, \tilde\rho)$-cover property at $\delta$. By `2610.19088` Lem. 3.9 (L525–526, with $s = \emptyset$) and Prop. 3.11(3) (L564):
   $$\mu_\gamma \;:=\; (\kappa_{K_\delta})^H \;\le\; \tilde\rho \;<\; \gamma, \qquad\text{and }\; \mu_\gamma \text{ is }\delta\text{-supercompact in } H.$$
   If $S_2$ were stationary in $\Theta$ inside $\mathrm{HOD}^V \models \mathrm{ZFC}$, Fodor's Pressing-Down Lemma **inside $\mathrm{HOD}^V \models \mathrm{ZFC}$** (zero $\mathrm{AC}_\Theta$ in $V$!) applied to the regressive $\mathrm{HOD}^V$-function $\gamma \mapsto \mu_\gamma < \gamma$ would produce a single $\mu^* < \Theta$ and an unbounded subset $T \subseteq S_2$ such that $\mu^*$ is $\delta_\gamma$-supercompact (hence $\gamma$-supercompact) in $H$ for all $\gamma \in T$ — making $\mu^*$ a **supercompact cardinal in $H = \mathrm{HOD}^V \cap V_\Theta$**, contradicting published **Woodin BSL 2017 Theorem 7.24**! $\square$

### Theorem 3B-B Bonus — Direct `V`-Cardinal Obstructions from Woodin BSL 2017 Thm. 7.24

> **Theorem 3B-B Bonus (Conditional on `2610.19088` Prop. 3.11(3) + published Woodin BSL 2017 Thm. 7.24; Lean Cores [`woodin_no_supercompact_forbids_V_cardinal_gap`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L676-L691) & [`woodin_no_supercompact_forces_V_cardinal_measurable`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L696-L714)).**  
> *Assume $V \models \mathrm{ZF} + \mathrm{AD}^+ + V = L(\mathcal{P}(\mathbb{R}))$ and $N_\Theta \models \mathrm{ZF}$.*
> 1. *(No $V$-cardinal in any supercompactness interval):* *Whenever $\mu < \eta < \Theta$ and $\mu$ is $\eta$-supercompact in $H = \mathrm{HOD}^V \cap V_\Theta$, **NO $V$-cardinal $\xi$ lies in $(\mu, \eta]$**! (If $\xi \in (\mu, \eta]$ were a $V$-cardinal, $\mu$ would be $<\xi$-supercompact in $\mathrm{HOD}^V$, directly contradicting Woodin BSL 2017 Thm. 7.24. In particular, any residual isolated Case 2 point $\kappa \in R \setminus \mathrm{Lim}(R)$ collapses ALL of $(\mu, (\kappa^{+\omega})^{N_\Theta}]$ in $V$!)*
> 2. *(Every $N_\Theta$-regular $V$-cardinal is measurable in $H$):* *For **EVERY** $V$-cardinal $\xi \in [\Theta^{N_\Theta}, \Theta)$ that is regular in $N_\Theta$, $(\kappa_{K_\xi})^H = \xi$ — hence **$\xi$ is measurable in $H = \mathrm{HOD}^V$**! (By `2610.19088` Prop. 3.11(3), $\mu := (\kappa_{K_\xi})^H \le \xi$ is $\xi$-supercompact in $H$; Part 1 immediately forbids $\mu < \xi$, forcing $\mu = \xi$.)* $\square$

---

## 1.4 Theorem 3B-C — Pure-`ZF` Hartogs Obstruction Explaining Why Case 1 Survives `2610.19088` Lemma 4.10

By Theorems 3B-A and 3B-B, in any hypothetical post-$I_0$ `LSA` model with $N_\Theta \models \mathrm{ZF} + \mathrm{rBC}(\lambda)$, **Case 1 MUST hold universally on $C \setminus (\lambda + 1)$**: at every $\omega$-limit $\kappa \in C$ of almost extendibles ($\mathrm{cf}^{N_\Theta}(\kappa) = \omega$), $\kappa^+$ is regular and measurable in $N_\Theta$ (and in every $\mathrm{HOD}_s^V$) via $W_{\kappa^+}$, while $(\kappa^+)^{\mathrm{HOD}_s^V} < (\kappa^+)^{N_\Theta}$.

A natural next attack would be to invoke `2610.19088` **Lemma 4.10** (L1173–1187): if there existed *any* measure $U \in N_\Theta$ on an ordinal with $\sup(D(U) \cap \kappa) = \kappa$, then Lemma 4.10 would force $(\kappa^+)^H = (\kappa^+)^{N_\Theta}$, refuting Case 1! **Theorem 3B-C proves in pure `ZF` why this attack is structurally impossible:**

> **Theorem 3B-C (Pure `ZF`, Unconditional — Zero Unrefereed Preprints!; Lean Cores [`no_wellordered_dominating_family_in_product`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L723-L779) & [`hartogs_bound_kills_unbounded_decomposability`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L795-L828)).**
> 1. *(Pure-`ZF` König Diagonalizer):* *For any strictly increasing sequence of regular cardinals $\rho_n \nearrow \kappa$, there is **NO** well-orderable ($\kappa$-indexed) eventually dominating family in $\prod_{n<\omega} \rho_n$: given any $g : \kappa \to \prod_{n<\omega} \rho_n$, $d(n+1) := \min\{\beta < \rho_{n+1} : \forall \alpha < \rho_n\; g_\alpha(n+1) < \beta\} < \rho_{n+1}$ strictly dominates every $g_\alpha$ on a tail of coordinates (zero Choice).*
> 2. *(Hartogs Bound Kills Unbounded Decomposability — ZERO Regularity Needed!):* *Let $\kappa = \sup_{n<\omega} \gamma_n$ ($\gamma_n < \gamma_{n+1}$ cardinals, regular or singular). If $\aleph(\kappa^\omega) = \kappa^+$ (no injection $\kappa^+ \hookrightarrow \kappa^\omega$), then for **EVERY** countably complete ultrafilter $U$ on **ANY** ordinal $\eta$,*
>    $$\sup(D(U) \cap \kappa) \;<\; \kappa.$$

*Proof of (2) (5 lines, pure `ZF`, zero Choice):* Suppose toward a contradiction that $f_n : \eta \to \gamma_n$ witnesses $\gamma_n \in D(U)$ (meaning $|f_n[A]| = \gamma_n$ for every $A \in U$). Define $\Phi : \eta \to \kappa^\omega$ by $\Phi(\xi)(n) := f_n(\xi)$. Because $\eta$ is an ordinal, $X := \Phi[\eta] \subseteq \kappa^\omega$ is **well-orderable** in pure `ZF` ($\min \Phi^{-1}[\{x\}]$), so $\aleph(\kappa^\omega) = \kappa^+$ yields a $\kappa$-indexed enumeration $g : \kappa \twoheadrightarrow X$. For each $n < \omega$, set $B_{n+1} := \{g_\alpha(n+1) : \alpha < \gamma_n\} \subseteq \gamma_{n+1}$ (note $|B_{n+1}| \le \gamma_n < \gamma_{n+1}$ even if $\gamma_{n+1}$ is singular!), and set $A_k := \{\xi < \eta : \forall n \ge k\; f_{n+1}(\xi) \in B_{n+1}\}$. Every $\xi < \eta$ has $\Phi(\xi) = g_\alpha$ for some $\alpha < \gamma_k < \kappa$, so $\eta = \bigcup_{k<\omega} A_k$. By countable completeness of $U$, $A_k \in U$ for some $k < \omega$; then $f_{k+1}[A_k] \subseteq B_{k+1}$ has size $\le \gamma_k < \gamma_{k+1}$, contradicting $\gamma_{k+1} \in D(U)$. $\square$

**Consequence for Case 1 in $N_\Theta$:** At every singular almost extendible $\kappa \in C \setminus (\lambda+1)$ with $\mathrm{cf}^{N_\Theta}(\kappa) = \omega$, Case 1 itself supplies the $\kappa^+$-complete nonprincipal ultrafilter $W_{\kappa^+}$ on $\kappa^+$. By pure-`ZF` Lemma 1A-0(2) (Wave 8-C), a $\kappa^+$-complete nonprincipal ultrafilter on $\kappa^+$ forbids any injection $\kappa^+ \hookrightarrow \mathcal{P}(\kappa)$ — hence forbids $\kappa^+ \hookrightarrow \kappa^\omega$, forcing **$\aleph(\kappa^\omega)^{N_\Theta} = \kappa^+$**. Therefore **Theorem 3B-C guarantees $\sup(D(U) \cap \kappa) < \kappa$ for EVERY measure $U \in N_\Theta$ on EVERY ordinal**, rendering `2610.19088` Lemma 4.10 vacuously inapplicable!

**Brutally Honest Final Assessment of Front 3B:**
- **Eliminated completely:** All non-`LSA` regimes (Wave 8-B), all `ZFC` consistency sources $\le I_0$ (Wave 8-B Thm. 3.1), all $\mathrm{HOD}_{\mathcal{P}(\gamma)} \cap V_\Theta$ (Wave 8-B Cor. 4.2), **all Case 2 points on the entire club $C$ of almost extendibles above $\lambda$** (Theorem 3B-A, zero exceptions), and **all Case 2 points on a $\mathrm{HOD}^V$-club $D$ of strong-limit cardinals satisfying $\forall\alpha<\gamma\,\Theta(\mathcal{P}(\alpha)) < \gamma$** (Theorem 3B-B).
- **Genuinely surviving / open:** Abstract refutation of **post-$I_0$ `LSA` Case 1** (where $\delta_\kappa \in \{\kappa, \kappa^+\}$ is measurable in $N_\Theta$ and in every $\mathrm{HOD}_s^V$ across all of $C \setminus (\lambda+1)$, with $(\kappa^+)^{\mathrm{HOD}_s^V} < (\kappa^+)^{N_\Theta}$ and $\aleph(\kappa^\omega)^{N_\Theta} = \kappa^+$) remains **GENUINELY OPEN**. *(A minor residual open question for Case 2 also persists at isolated non-almost-extendible points $\kappa \in R \setminus \mathrm{Lim}(R)$, though Theorem 3B-A forces $\kappa_{W_{\kappa^+}} \ge \max(C \cap \kappa)$ and Theorem 3B-B Bonus collapses $(\mu, \kappa^{+\omega}]$ in $V$.)*

---

# PART II — FRONT 3A: Wall-Evading Outer / Class-Symmetric Models & Universal Pure-`ZF` Exclusions

All main theorems in Front 3A (**Theorems 3A-1, 3A-2, 3A-3, 3A-4, 3A-5(a), and 3A-6**) are **100% unconditional in pure `ZF` (zero unrefereed preprints!)**; only Corollary 3A-5(b) is conditional on unrefereed `EvenOrdinals` Cor. 6.11.

## 2.1 Theorems 3A-1 & 3A-2 — Pure-`ZF` Kunen $\omega$-Jónsson Kill of ALL $V_{\lambda+1}$-Preserving Outer Models of `ZFC` & Ground-Model Lifts

> **Theorem 3A-1 (Pure `ZF`, Unconditional; Lean Core [`kunen_omega_jonsson_kills_V_lam_plus_2`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L900-L930)).**  
> *Let $W \models \mathrm{ZFC}$ be **ANY** transitive inner model, $\lambda$ an infinite ordinal, and $N \supseteq W$ **ANY** transitive outer model of `ZF` (whether set-generic, **class-generic**, **class-symmetric**, or a non-forcing outer model!) such that **$V_{\lambda+1}^N = V_{\lambda+1}^W$**. Then:*
> $$N \;\models\; \neg \exists k : V_{\lambda+2}^N \prec V_{\lambda+2}^N \qquad (\text{nontrivial with } \lambda = \kappa_\omega(k)).$$

> **Theorem 3A-2 (Pure `ZF`, Unconditional; General Form of Core 9).**  
> *Let $N \models \mathrm{ZF}$ contain an inner model $W \models \mathrm{ZFC}$ (or any $M_0 \in V_{\lambda+2}^N$ with $M_0 \subseteq V_{\lambda+1}^N$ admitting an $\omega$-Jónsson function $f_0 : ([\lambda]^\omega)^{M_0} \to \lambda$ in $V_{\lambda+2}^N$ for all $\lambda$-sized $A \in M_0$, such as $M_0 = V_{\lambda+1}^W$ even when **$V_{\lambda+1}^N \supsetneq V_{\lambda+1}^W$**!). Then **NO** nontrivial $k : V_{\lambda+2}^N \prec V_{\lambda+2}^N$ with $\lambda = \kappa_\omega(k)$ can satisfy **$k \restriction \lambda \in k(M_0)$**! In particular:*
> - *If $k(V_{\lambda+1}^W) = V_{\lambda+1}^W$, then **$k \restriction \lambda \notin W$** (no ground-model $I_0$ embedding $j \restriction \lambda \in W$ can ever lift while fixing $V_{\lambda+1}^W$!).*
> - *If $k \restriction \lambda \in V_{\lambda+1}^W$ (for instance, a lift extending a ground-model $I_0(\lambda)$ embedding), then $k$ MUST eject $k \restriction \lambda$ from $k(V_{\lambda+1}^W)$ — in particular, $V_{\lambda+1}^W \not\subseteq k(V_{\lambda+1}^W)$!*

### Complete Pure-`ZF` Proof (Theorems 3A-1 & 3A-2)

1. Since $W \models \mathrm{ZFC}$ and $\lambda$ is infinite, Erdős–Hajnal (1966) yields in $W$ an $\omega$-Jónsson function $f_0 : ([\lambda]^\omega)^W \to \lambda$ (for every $A \subseteq \lambda$ in $W$ with $|A|^W = \lambda$, $f_0[[A]^\omega \cap W] = \lambda$). Extend $f_0$ by $0$ outside $([\lambda]^\omega)^W$ to a total function $f : ([\lambda]^\omega)^N \to \lambda$ coded via flat pairing inside $V_{\lambda+2}^N$.
2. Let $M_0 := V_{\lambda+1}^W \in V_{\lambda+2}^N$. In $(V_{\lambda+2}^N, \in)$, the first-order statement $\psi(M_0, f, \lambda)$ holds:
   $$\forall A \in M_0\,\forall b \in M_0\,\big((b : \lambda \xrightarrow{\sim} A) \to \forall \beta < \lambda\,\exists s \in [\lambda]^\omega\,(\mathrm{ran}(s) \subseteq A \land f(s) = \beta)\big).$$
3. Suppose $k : V_{\lambda+2}^N \prec V_{\lambda+2}^N$ has $\kappa_0 = \mathrm{crit}(k) < \lambda = \kappa_\omega(k)$ and $k \restriction \lambda \in k(M_0)$ (for Theorem 3A-1, $V_{\lambda+1}^N = V_{\lambda+1}^W$ gives $M_0 = V_{\lambda+1}^N = k(M_0)$, so $k \restriction \lambda \in V_{\lambda+1}^N = k(M_0)$ automatically!).
4. By elementarity of $k$, $(V_{\lambda+2}^N, \in) \models \psi(k(M_0), k(f), \lambda)$. Since $M_0 = V_{\lambda+1}^W$ is closed under taking ranges, $k(M_0)$ is also closed under ranges, so $b := k \restriction \lambda \in k(M_0)$ yields $A := k[\lambda] \in k(M_0)$.
5. Instantiating $\psi(k(M_0), k(f), \lambda)$ at $A = k[\lambda]$, $b = k \restriction \lambda$, and $\beta := \kappa_0 < \lambda$ produces $t \in ([\lambda]^\omega)^N$ with $\mathrm{ran}(t) \subseteq k[\lambda]$ and $k(f)(t) = \kappa_0$.
6. Define $s(n) := \min\{\alpha < \lambda : k(\alpha) = t(n)\}$ (zero Choice!). Since $\mathrm{crit}(k) = \kappa_0 > \omega$, $k(s) = k \circ s = t$. By elementarity of evaluation,
   $$k(f(s)) \;=\; k(f)(k(s)) \;=\; k(f)(t) \;=\; \kappa_0,$$
   contradicting $\kappa_0 = \mathrm{crit}(k) \notin \mathrm{ran}(k)$! $\square$

*(Why $I_0$ escapes: In $W \models \mathrm{ZFC} + I_0(\lambda)$, $W$ is an **outer** model of $L(V_{\lambda+1}^W)$, so $f_0 \in V_{\lambda+2}^W \setminus L(V_{\lambda+1}^W)$ does NOT lie in the domain $V_{\lambda+2}^{L(V_{\lambda+1}^W)}$ of $j$. By contrast, in Theorem 3A-1, $W \subseteq N$ is an **inner** model of $N$, forcing $f_0 \in V_{\lambda+2}^W \subseteq V_{\lambda+2}^N$ into the domain of $k$!)*

---

## 2.2 Theorem 3A-3 — Expanding-Submodel $\omega$-Union Lexicographic Well-Ordering & Kill

What if $V_{\lambda+1}^N \supsetneq V_{\lambda+1}^W$, $k$ is **expanding** on $M_0 := V_{\lambda+1}^W$ ($M_0 \subseteq k(M_0)$), and $k \restriction \lambda$ only enters at some higher finite iterate $M_m := k^m(M_0)$ ($m \ge 2$)? **Theorem 3A-3 kills EVERY finite stage $m < \omega$ in pure `ZF`!**

> **Theorem 3A-3 (Pure `ZF`, Unconditional; Lean Core [`expanding_submodel_omega_union_fixed_and_killed`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L951-L1139)).**  
> *Let $N \models \mathrm{ZF}$, $k : V_{\lambda+2}^N \prec V_{\lambda+2}^N$ nontrivial with $\lambda = \kappa_\omega(k)$, and $M_0 \in V_{\lambda+2}^N$ ($M_0 \subseteq V_{\lambda+1}^N$) be well-orderable in $N$ (with well-ordering $\prec_0$ coded in $V_{\lambda+2}^N$, e.g. $M_0 = V_{\lambda+1}^W$ for $W \models \mathrm{ZFC}$) and closed under function ranges. Define $M_{n+1} := k(M_n)$ and $\prec_{n+1} := k(\prec_n)$ for $n < \omega$, and assume **$M_0 \subseteq M_1 = k(M_0)$**. Set $M_\omega := \bigcup_{n<\omega} M_n \in V_{\lambda+2}^N$. Then:*
> 1. *By induction + elementarity, $M_0 \subseteq M_1 \subseteq M_2 \subseteq \dots$, and coding $\langle M_n : n < \omega \rangle$ into $\widetilde M := \{\langle n, x \rangle_{\mathrm{flat}} : n < \omega \land x \in M_n\} \in V_{\lambda+2}^N$ gives the exact fixed-point identity **$k(M_\omega) = \bigcup_{n<\omega} k(M_n) = \bigcup_{n<\omega} M_{n+1} = M_\omega$**.*
> 2. *Defining the birth stage $\mathrm{birth}(x) := \min\{n < \omega : x \in M_n\}$ and the lexicographic order $x \prec_\omega y \iff \mathrm{birth}(x) < \mathrm{birth}(y) \lor (\mathrm{birth}(x) = \mathrm{birth}(y) = n \land x \prec_n y)$ produces a **strict linear well-ordering $\prec_\omega$ of $M_\omega$** (coded in $V_{\lambda+2}^N$, zero Choice; full `WellFounded`/`Acc` verified constructively in Core 10!).*
> 3. *Therefore $L(M_\omega, \prec_\omega) \models \mathrm{ZFC}$ supplies an $\omega$-Jónsson function $f_0 : ([\lambda]^\omega)^{L(M_\omega, \prec_\omega)} \to \lambda$ extending to $f \in V_{\lambda+2}^N$ for all $\lambda$-sized $A \in M_\omega$. Because $k(M_\omega) = M_\omega$, Theorem 3A-2 applied to $M_\omega$ proves:*
>    $$\forall m < \omega,\qquad k \restriction \lambda \;\notin\; k^m(M_0)!!$$ $\square$

---

## 2.3 Theorem 3A-4 — $V_{\lambda+2}$-Preservation Locks All Cofinalities Below $\theta_{\lambda+2}^M$

A potential wall-evasion strategy for Gitik/Namba singularization over a choiceless ground model $M$ (such as $L(V_{\lambda+1})$ or Schlutzenberg's $M_1$) is to ask whether a $V_{\lambda+2}$-preserving outer model $N \supseteq M$ can change cofinalities (e.g., singularize $(\lambda^+)^M$ or other cardinals $< \theta_{\lambda+2}^M$) without touching $V_{\lambda+2}^M$. **Theorem 3A-4 closes this loophole completely in pure `ZF`:**

> **Theorem 3A-4 (Pure `ZF`, Unconditional; Lean Core [`v_lam_plus_2_preservation_locks_cofinalities`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L838-L887)).**  
> *Let $M \subseteq N$ be transitive models of `ZF`, $\lambda$ an infinite limit ordinal, and suppose **$V_{\lambda+2}^N = V_{\lambda+2}^M$**. Then:*
> 1. *For **ALL** ordinals $\gamma, \iota < \theta_{\lambda+2}^M := \Theta(V_{\lambda+1}^M)^M$, **$ (\iota^\gamma)^N = (\iota^\gamma)^M $** (zero new functions $\gamma \to \iota$!).*
> 2. *Consequently, for **EVERY** ordinal $\iota < \theta_{\lambda+2}^M$, **$\mathrm{cf}^N(\iota) = \mathrm{cf}^M(\iota)$**, every $M$-cardinal $\le \theta_{\lambda+2}^M$ remains a cardinal in $N$, and $\theta_{\lambda+2}^N = \theta_{\lambda+2}^M$.*

*Proof (Zero Choice, Preimage-Relation Coding):* Fix $\gamma, \iota < \theta_{\lambda+2}^M$, and pick surjections $p : V_{\lambda+1}^M \twoheadrightarrow \gamma$ and $q : V_{\lambda+1}^M \twoheadrightarrow \iota$ in $M$. Given *any* function $s : \gamma \to \iota$ in $N$, define its preimage relation $R_s \subseteq V_{\lambda+1}^M \times V_{\lambda+1}^M$ in $N$ by $(x, y) \in R_s \iff s(p(x)) = q(y)$. Via Quine–Rosser flat pairing on $V_{\lambda+1}^M$ ($\lambda$ limit), $R_s$ codes as a subset $\tilde R_s \in V_{\lambda+2}^N = V_{\lambda+2}^M \subseteq M$. Inside $M$, $s$ is uniquely recovered without Choice by
$$s(\alpha) = \beta \;\iff\; \exists x, y \in V_{\lambda+1}^M\;\big(p(x) = \alpha \land q(y) = \beta \land (x, y) \in R_s\big),$$
proving $s \in M$. *(Sharpness check: when $M \models \mathrm{ZFC}$, $\theta_{\lambda+2}^M = ((2^\lambda)^+)^M > (\lambda^+)^M$, locking all cofinalities $< ((2^\lambda)^+)^M$; the strict bound $< \theta_{\lambda+2}^M$ is exact, as cofinality changes at or above $\theta_{\lambda+2}^M$ are not blocked by $R_s$.)* $\square$

---

## 2.4 Theorem 3A-5 — Pure-`ZF` Exclusion of Set Forcings Adding $X^\#$ Over $L(X)$ (Killing $\Sigma_1\text{-}V_{\lambda+3}$)

> **Theorem 3A-5 (Part (a) Pure `ZF`, Unconditional; Part (b) Conditional on unrefereed `EvenOrdinals` Cor. 6.11; Lean Cores [`j_fixes_below_crit`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L1146-L1179) & [`set_forcing_cannot_add_sharp_via_suzuki`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L1188-L1219)).**
> - **(a) (Unconditional Pure `ZF`):** *Let $X$ be any transitive set, $W_0 := L(X) \models \mathrm{ZF}$, and $\mathbb{P} \in W_0$ be **ANY** set forcing of **arbitrary rank** $\mathrm{rk}(\mathbb{P}) \in \mathrm{Ord}$. Then for any $W_0$-generic $G \subseteq \mathbb{P}$ and **EVERY** intermediate model $W_0 \subseteq N \subseteq W_0[G]$ (including all set-sized symmetric extensions!), $N$ contains **NO** definable nontrivial elementary embedding $j : L(X) \prec L(X)$ with $\mathrm{crit}(j) > \mathrm{rk}(\mathbb{P})$. In particular, **NO set forcing over $L(X)$ can add $X^\#$**!*
> - **(b) (Conditional on unrefereed `EvenOrdinals.txt` Cor. 6.11):** *Over $W_0 = L(V_{\lambda+1}^{W_0})$, **NO** set-generic or set-symmetric extension $W_0 \subseteq N \subseteq W_0[G]$ (of ANY rank, whether $V_{\lambda+1}$-preserving OR $V_{\lambda+1}$-enlarging!) can satisfy $\Sigma_1\text{-}V_{\lambda+3}$ ($\exists k : V_{\lambda+3}^N \prec_{\Sigma_1} V_{\lambda+3}^N$, $\lambda$ even).*

*Proof:*
- **(a):** By pure-`ZF` ordinal-rank induction (`j_fixes_below_crit`, zero Choice), any $j : L(X) \prec L(X)$ with $\mathrm{crit}(j) > \mathrm{rk}(\mathbb{P})$ satisfies $j \restriction V_{\mathrm{crit}(j)}^{W_0} = \mathrm{id}$, hence $j(\mathbb{P}) = \mathbb{P}$ and $j[G] = G$ (in fact $p \in G \iff j(p) \in G$). By Silver's lifting criterion (pure-`ZF` Forcing Theorem), $j^+(\tau_G) := j(\tau)_G$ defines a nontrivial elementary embedding $j^+ : W_0[G] \prec W_0[G]$ inside $W_0[G]$ from parameters $(X, \mathbb{P}, G)$ and the defining parameter of $j$, contradicting **Suzuki's Theorem** in $W_0[G]$!
- **(b):** Set $A := V_{\lambda+1}^{W_0} \subseteq V_{\lambda+1}^N$. If $N \models \Sigma_1\text{-}V_{\lambda+3}$, then by `EvenOrdinals` Cor. 6.11 (L2237), $A^\#$ exists in $N \subseteq W_0[G]$, supplying a definable nontrivial $k : L(V_{\lambda+1}^N, A) \prec L(V_{\lambda+1}^N, A)$ with $\mathrm{crit}(k) > \max(\lambda+2, \mathrm{rk}(\mathbb{P}))$ (shifting Silver indiscernibles above $\max(\lambda+2, \mathrm{rk}(\mathbb{P}))$). Since $\mathrm{crit}(k) > \lambda+2$, $k(A) = A$, so $j := k \restriction L(A) : L(A) \prec L(A)$ is definable in $W_0[G]$ with $\mathrm{crit}(j) > \mathrm{rk}(\mathbb{P})$, contradicting (a)! $\square$

---

## 2.5 Theorem 3A-6 — Namba Pruned-Rank No-New-$\omega$-Seq Barrier & `ZF + AC_ω` Cofinality Lock

> **Theorem 3A-6 (Pure `ZF` / `ZF + AC_ω`, Unconditional; Lean Cores [`namba_fusion_rank_no_new_omega_seq`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L1233-L1294) & [`ac_omega_forces_uncountable_cofinality_of_successor`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L1300-L1344)).**
> 1. *(Constructive Bukovský–Namba Pruned-Rank Descent):* *Over `ZFC`, for any regular cardinal $\kappa$ and ordinal $\theta$ with $|\theta^\omega| < \kappa$, standard $\kappa$-splitting Namba forcing $\mathrm{Nm}(\kappa)$ adds **NO new $\omega$-sequences in $\theta^\omega$**. (Proof: Single-value fusion yields $T^* \le T_0$ whose branches continuously code $F(b) \in \theta^\omega$. If every $g \in \theta^\omega$ were $\kappa$-prunable on $T^*$, each node $t \in T^*$ would have $< \kappa$ children failing strict rank drop for each $g$; by regularity of $\kappa$ and $|\theta^\omega| < \kappa$, taking the union over all $g \in \theta^\omega$ still leaves a child strictly dropping $\mathrm{rk}_g$ for ALL $g$ simultaneously, building a branch $b$ with $\mathrm{rk}_{F(b)}(b(n+1)) < \mathrm{rk}_{F(b)}(b(n))$ for all $n < \omega$, contradicting well-foundedness of ordinals.)*
> 2. *(Pure `ZF + AC_ω` Successor Cofinality Bound):* *For every infinite ordinal $\lambda$, $\mathrm{ZF} + \mathrm{AC}_\omega \vdash \mathrm{cf}(\lambda^+) > \omega$ (an $\omega$-cofinal $f : \omega \to \lambda^+$ plus $\mathrm{AC}_\omega$-chosen surjections $e_n : \lambda \twoheadrightarrow f(n)$ surjects $\omega \times \lambda \cong \lambda$ onto $\lambda^+$, yielding an explicit injection $\lambda^+ \hookrightarrow \lambda$ via least preimage).* $\square$

---

## 2.6 Exact Remaining Corridor for Wall-Evading Outer Models Over `ZFC`

Combining Wave 7/8 (`audit_7_3.md`, `team8c/report.md`, `team8b/report.md` Thm. 4.1) with Wave 9-C Theorems 3A-1 through 3A-6 narrows the **ONLY** surviving corridor for building an outer model $N \supseteq W \models \mathrm{ZFC}$ satisfying `ZF + (V_{λ+2}^N ≺ V_{λ+2}^N)` ($\lambda = \kappa_\omega(k)$) to an extraordinarily tight bottleneck:

1. **Must strictly enlarge $V_{\lambda+1}^W$** ($V_{\lambda+1}^N \supsetneq V_{\lambda+1}^W$) — **Theorem 3A-1** (kills ALL $V_{\lambda+1}$-preserving outer models of `ZFC`, set-sized or class-sized!).
2. **Must NOT preserve $(\lambda^+)^W$ as a regular cardinal if $\mathcal{F}_\omega((\lambda^+)^N)$ is $\lambda$-complete** (e.g., under $\mathrm{AC}_{<\lambda}$, Wave 8-C Thm. 1A-2), and singularizing $(\lambda^+)^W$ automatically collapses $(\lambda^+)^W$ to $|\lambda|^N$ and adds subsets of $\lambda$ (Wave 8-C Thm. 1A-1). Conversely, for $\mathrm{Nm}((\lambda^+)^W)$ over strong-limit $\lambda$, **Theorem 3A-6(1)** shows $\theta^\omega$ is preserved for all $\theta < \lambda$ while $(\lambda^+)^W$ collapses (since $|\lambda^\omega| = 2^\lambda \ge \lambda^+$); and **Theorem 3A-6(2)** prevents $\mathrm{cf}^N((\lambda^+)^N) = \omega$ whenever $N \models \mathrm{AC}_\omega$.
3. **Must be NON-$\omega_1$-closed** whenever $N \models \mathrm{AC}_{<\kappa_0}$ (or $\mathrm{cf}^N((\lambda^+)^N) \ge \kappa_0$) — Wave 8-C Thm. 1B-3 + Blast 7-3 Thm. M2-6.
4. **Must be a PROPER-CLASS symmetric extension** (violating `SVC`) whenever $N$ contains an extendible cardinal $< \lambda$ (Blast 7-3 Thm. M2-4, conditional on `2611.05140` + `EvenOrdinals`), or unconditionally for `rBC` (Wave 8-B Thm. 4.1, pure `ZF`!).
5. **Must violently move $V_{\lambda+1}^W$ under $k$:** $k \restriction \lambda \notin k(V_{\lambda+1}^W)$ unconditionally (**Theorem 3A-2**), and if expanding ($V_{\lambda+1}^W \subseteq k(V_{\lambda+1}^W)$), $k \restriction \lambda \notin \bigcup_{n<\omega} k^n(V_{\lambda+1}^W)$ (**Theorem 3A-3**).
6. **Over $L(V_{\lambda+1})$ for $\Sigma_1\text{-}V_{\lambda+3}$:** NO set-generic or set-symmetric extension of ANY rank can add $V_{\lambda+1}^\#$ (**Theorem 3A-5(a)**, pure `ZF`), killing $\Sigma_1\text{-}V_{\lambda+3}$ across the entire set-forcing universe over $L(V_{\lambda+1})$ (Corollary 3A-5(b), conditional on `EvenOrdinals` Cor. 6.11).

**Brutally Honest Verdict on Front 3A:** Every known "easy" outer-model route ($V_{\lambda+1}$-preserving, $V_{\lambda+2}$-preserving below $\theta_{\lambda+2}^M$, $\omega_1$-closed, set-sized symmetric over $L(V_{\lambda+1})$, or expanding lifts with $k \restriction \lambda \in k^m(V_{\lambda+1}^W)$) is **dead**. Only **non-$\omega_1$-closed, $V_{\lambda+1}$-enlarging, proper-class symmetric extensions** (avoiding $k \restriction \lambda \in k(V_{\lambda+1}^W)$) remain unrefuted as a theoretical possibility — and constructing a concrete such forcing remains completely open.

---

## 3. Lean 4.33.1 Machine Verification Log

- **File:** [`Wave9CCores.lean`](../../../lean/standalone_cores/AlmostExtendibleCores.lean) (1,346 lines; 20 main exported theorems + 10 `OrdModel` infrastructure lemmas)
- **Compiler:** `Lean (version 4.33.1, x86_64-unknown-linux-gnu, Release)`
- **Commands & Results:**
  - `/tmp/lean433/lean-4.33.1-linux/bin/lean -DwarningAsError=true -o Wave9CCores.olean Wave9CCores.lean` $\longrightarrow$ **EXIT 0** (zero errors, zero warnings)
  - `LEAN_PATH=/tmp/reinhardt_lab/wave9/team9c lean check_axioms.lean` $\longrightarrow$ **EXIT 0** (18/21 theorems depend on **ZERO axioms**; 3/21 depend ONLY on `[propext]` / `[Quot.sound]`; **ZERO `Classical.choice`, ZERO `sorryAx`, ZERO custom axioms!**)
  - `PATH="/tmp/lean433/lean-4.33.1-linux/bin:$PATH" LEAN_PATH=/tmp/reinhardt_lab/wave9/team9c leanchecker --fresh Wave9CCores` $\longrightarrow$ **EXIT 0** (`LEANCHECKER_FRESH_EXIT_0` — independently verified by the external Lean 4.33.1 kernel checker).

| # | Theorem in [`Wave9CCores.lean`](../../../lean/standalone_cores/AlmostExtendibleCores.lean) | Lines | Axioms | Mathematical Result Formalized |
|---|---|---|---|---|
| 1 | [`almost_extendible_class_closed`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L211-L223) | L211–223 | none | Pure-`ZF` closure of almost extendible class $C$ below $\Theta$ |
| 2 | [`nonlimit_points_never_stationary`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L229-L277) | L229–277 | none | Constructive club $\mathrm{Lim}(R)$ proving $R \setminus \mathrm{Lim}(R)$ is never stationary |
| 3 | [`no_extendible_between_completeness_and_reg`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L303-L328) | L303–328 | none | **Thm. 3B-A(1):** No $(\kappa_{W_\delta}, \infty)$-extendible $\eta \le \delta$ |
| 4 | [`almost_extendible_exact_measurability_dichotomy`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L335-L367) | L335–367 | none | **Cor. 3B-A1:** Exact $\kappa_{W_\kappa}=\kappa$ or $\kappa_{W_{\kappa^+}}=\kappa^+$ on all of $C$ |
| 5 | [`completeness_of_filter_no_cofinal`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L371-L398) | L371–398 | none | Pure-`ZF` regularity of filter completeness $\kappa_F$ |
| 6 | [`almost_extendible_lower_bounds_all_regulars`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L403-L423) | L403–423 | none | **Cor. 3B-A2:** $\kappa_{W_\delta} \ge \max(C \cap (\delta+1))$ for all regulars |
| 7 | [`weakly_normal_complete_is_normal_and_extends_club`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L450-L536) | L450–536 | none | **Lem. 3B-A0:** Full Fodor + normality + club extension (pure `ZF`, zero Choice!) |
| 8 | [`covering_transfers_via_cc_extension`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L555-L629) | L555–629 | none | **Thm. 3B-B:** $(\bar\kappa, \tilde\rho)$-covering transfer through $\rho$-cc forcing |
| 9 | [`hod_fodor_pressdown_kills_case2_on_club`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L636-L667) | L636–667 | none | **Thm. 3B-B:** Fodor in $\mathrm{HOD}^V \models \mathrm{ZFC}$ + Woodin Thm. 7.24 kills $S_2$ |
| 10 | [`woodin_no_supercompact_forbids_V_cardinal_gap`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L676-L691) | L676–691 | none | **Thm. 3B-B Bonus(1):** No $V$-cardinal in $(\mu, \eta]$ under $\eta$-SC in $H$ |
| 11 | [`woodin_no_supercompact_forces_V_cardinal_measurable`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L696-L714) | L696–714 | none | **Thm. 3B-B Bonus(2):** Every $N_\Theta$-regular $V$-cardinal is measurable in $H$ |
| 12 | [`no_wellordered_dominating_family_in_product`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L723-L779) | L723–779 | `[propext]` | **Thm. 3B-C(1):** Constructive pure-`ZF` König diagonalizer in $\prod_n \rho_n$ |
| 13 | [`hartogs_bound_kills_unbounded_decomposability`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L795-L828) | L795–828 | none | **Thm. 3B-C(2):** $\aleph(\kappa^\omega)=\kappa^+ \implies \sup(D(U)\cap\kappa) < \kappa$ |
| 14 | [`v_lam_plus_2_preservation_locks_cofinalities`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L838-L887) | L838–887 | none | **Thm. 3A-4:** Preimage-relation coding locks $(\iota^\gamma)^N=(\iota^\gamma)^M$ & cofinalities |
| 15 | [`kunen_omega_jonsson_kills_V_lam_plus_2`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L900-L930) | L900–930 | `[Quot.sound]` | **Thms. 3A-1 & 3A-2:** Pure-`ZF` Kunen $\omega$-Jónsson kill of $k \restriction \lambda \in k(M_0)$ |
| 16 | [`expanding_submodel_omega_union_fixed_and_killed`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L951-L1139) | L951–1139 | `[propext, Quot.sound]` | **Thm. 3A-3:** Constructive `Acc` lexicographic well-ordering on $M_\omega = k(M_\omega)$ & kill |
| 17 | [`j_fixes_below_crit`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L1146-L1179) | L1146–1179 | none | **Thm. 3A-5:** Constructive pure-`ZF` rank induction $j \restriction V_{\mathrm{crit}} = \mathrm{id}$ |
| 18 | [`set_forcing_cannot_add_sharp_via_suzuki`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L1188-L1219) | L1188–1219 | none | **Thm. 3A-5:** $j(\mathbb{P})=\mathbb{P}$, $j[G]=G$, Silver lift + Suzuki sharp exclusion |
| 19 | [`namba_fusion_rank_no_new_omega_seq`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L1233-L1294) | L1233–1294 | none | **Thm. 3A-6(1):** Constructive Bukovský–Namba pruned-rank well-founded descent |
| 20 | [`ac_omega_forces_uncountable_cofinality_of_successor`](../../../lean/standalone_cores/AlmostExtendibleCores.lean#L1300-L1344) | L1300–1344 | none | **Thm. 3A-6(2):** Pure `ZF + AC_ω` proof of $\mathrm{cf}(\lambda^+) > \omega$ |
