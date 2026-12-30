# Team 10-B Report: Reverse Forcing Out of `ZFR` (Schlutzenberg Problem 19 & Derived Model $D(V, \lambda)$) + Apter–Sargsyan Partition & Long-Game Determinacy Obstructions

**Workspace:** `/tmp/reinhardt_lab/wave10/team10b/`
**Lean 4.33.1 Formalization:** [`Wave10BCores.lean`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean) (25 machine-verified core theorems, **zero `Classical.choice`**, **zero `sorry`**, **zero custom axioms**, `-DwarningAsError=true`, `leanchecker --fresh Wave10BCores` exit 0)
**Target Scope:** Reverse forcing OUTWARD from $V \models \mathrm{ZFR}$ (and `ZFR + DC` / `rBC`), completely outside the `No-Berkeley` paradigm.

---

## 0. Executive Summary & Honest Verdicts

| Investigation Front | Headline Mathematical Verdict | `ZFR` / `rBC` Inconsistency? | Machine-Verified Core(s) (Zero `Classical.choice`) |
| :--- | :--- | :--- | :--- |
| **Attack 1A: Schlutzenberg Problem (19)** (`cheese_problems.txt` #19: $V \models \mathrm{ZFR}$, $\gamma \ge \kappa_\omega(j)$, $G \subseteq \mathrm{Col}(\omega, V_\gamma)$ — does $V[G] \models \mathrm{AD}$?) | **SOLVED IN THE NEGATIVE (literal `V[G]` statement), UNCONDITIONALLY IN PURE `ZF`:** For **every** $V \models \mathrm{ZF}$, **every** infinite $X \in V$ (including $X = V_\gamma$, $\gamma \ge \omega$), and **every** $V$-generic $G \subseteq \mathrm{Col}(\omega, X)$, **$V[G] \models \neg\mathrm{AD}$**! Explicit undetermined Banach–Mazur game on the *intermediate* reals $A = (\omega^\omega)^{V[G_0]} \in V[G]$ via even/odd factorization $V[G] = V[G_0][c]$. Same proof kills `AD` in full $V[G]$ for $\mathrm{Col}(\omega, <V_\lambda)$. | **No** (holds for every $V \models \mathrm{ZF}$; resolves Problem 19 negatively without refuting `ZFR`). | `col_dense_in_fn`, `fn_iso_prod_even_odd`, `surjection_infinite_to_bijection`, `baire_category_baire_space`, `xor_involution_refutes_comeager_ground_reals`, `cohen_generic_diagonalizer_refutes_meager_ground_reals`, `oxtoby_banach_mazur_II_implies_meager`, `oxtoby_banach_mazur_I_implies_comeager_in_cone`, `cohen_extension_refutes_BM_determinacy` |
| **Attack 1A (Generous Reading):** $L(\mathbb{R})^{V[G]} \models? \mathrm{AD}$ | **GENUINELY OPEN.** The witness $(\omega^\omega)^{V[G_0]} \in V[G]$ need NOT lie in $L(\mathbb{R})^{V[G]}$ (indeed in `ZFC + proper class of Woodins`, $L(\mathbb{R})^{V[G]} \models \mathrm{AD}$ while $V[G] \models \neg\mathrm{AD}$). Under pure `ZFR` without `DC`, even $\mathrm{Con}(\mathrm{ZFC} + I_0)$ and Woodin cardinals in `HOD` remain open. | **No.** | — |
| **Attack 1B: Symmetric Derived Model $V(\mathbb{R}^*)$ vs $L(\mathbb{R}^*)$ at $\lambda = \kappa_\omega(j)$ & Lifting $j$** | **TWO SHARP PURE-`ZF` OBSTRUCTIONS:** (1) Under $\mathrm{Col}(\omega, <V_\lambda)$, $\omega_1^{V(\mathbb{R}^*)} = \omega_1^{L(\mathbb{R}^*)} = \lambda$ (since $\kappa_{n+1} \ge \Theta^V(V_{\kappa_n+2})$), so $\langle \kappa_n : n < \omega \rangle \in V \subseteq V(\mathbb{R}^*)$ forces $\mathrm{cf}^{V(\mathbb{R}^*)}(\omega_1) = \omega$, hence **$V(\mathbb{R}^*) \models \neg\mathrm{AD}$** unconditionally! (In contrast, $\langle \kappa_n \rangle$ need not lie in $L(\mathbb{R}^*)$, leaving $L(\mathbb{R}^*) \models? \mathrm{AD}$ open.) (2) Since $\kappa_0$ becomes countable in both $V[G]$ ($\gamma \ge \kappa_0$) and $V(\mathbb{R}^*)$, **$j$ cannot lift** to either model (the $\omega$-case of the 3-line surjection/Moschovakis obstruction). | **No** (mirrors `ZFC + ω Woodins`, where $V(\mathbb{R}^*) \models \mathrm{cf}(\omega_1) = \omega \implies \neg\mathrm{AD}$ while $L(\mathbb{R}^*) \models \mathrm{AD}$). | `ad_implies_omega1_regular_via_code_game`, `surjection_below_crit_impossible` |
| **Attack 2: Apter–Sargsyan (2004), Kleinberg Strong Partitions, Mycielski–Blass Long Games, & `hzyhhzy` Weak-Mahlo Reflection** | **EXACT PARTITION-THEORETIC BOUNDARY PINPOINTED — NO CLASH:** (1) Pure `ZFR` proves $\forall \mu \ge \lambda\, \forall \gamma < \kappa_0,\; \mu \to [\mu]^{<\gamma}_\mu$ (missing $\mu$-many colors) and $\mu \to [\mu]^{<\gamma}_\lambda$, plus Rowbottom-like $\mu \to [\mu]^{<\gamma}_{\kappa_0, <\kappa_0}$ at $j$-fixed $\mu$. (2) Pure `ZF` refutes round-bracket $\delta \to (\delta)^2_2$ at every singular $\delta$, AND refutes $\mathrm{AD}(\omega_1, \omega)$ and $\mathrm{AD}_{\text{len }\omega_1}(2)$ via Davis's choice-free Perfect Set Game. (3) **Small-forcing independence barrier:** Since $\kappa_0 \ge \Theta(\mathbb{R}) > \omega_1$ in pure `ZF`, $\mathrm{Add}(\omega, 1)$ and $\mathrm{Col}(\omega, \omega_1)$ ALWAYS lie in $V_{\kappa_0}$ — lifting `ZFR`/`ZFR+DC`/`SR`/`TR`/`rBC` while destroying `AD` AND destroying every strong partition cardinal $\delta \ge \omega_2^V$ simultaneously! No clash with `hzyhhzy`'s weak-Mahlo reflection above `rBC`. | **No** (`ZFR`, `ZFR + DC`, `SR`, `TR`, `rBC` all survive; small forcing separates them from `AD`, strong partition cardinals $\ge \omega_2^V$, and long games). | `apter_sargsyan_fixed_point_square_bracket`, `apter_sargsyan_all_cardinals_above_lambda`, `apter_sargsyan_fixed_point_rowbottom_and_cf`, `singular_cardinal_refutes_round_bracket_pair`, `davis_perfect_set_I_cantor_embed`, `blockedAt_unique`, `davis_perfect_set_II_no_unblocked_in_A`, `mycielski_omega1_game_yields_wo_reals` |

### Literature Provenance Audit (Explicitly Flagging 2020–2026 Unrefereed Preprints)

- **Peer-reviewed / published references:**
  - Mycielski (1964), *Fundamenta Mathematicae* (pure-`ZF` refutation of $\mathrm{AD}(\omega_1, \omega)$ and $\mathrm{AD}_{\text{len }\omega_1}(2)$).
  - Davis (1964), *Annals of Mathematics Studies* 52 (unfolded Perfect Set Game $G^*(A)$).
  - Kunen (1971), *JSL* 36 (inconsistency of Reinhardt cardinals with `ZFC` via $\omega$-Jónsson functions).
  - Blass (1975), *JSL* 40 (*Equivalence of two strong forms of determinacy*: length-$\omega \cdot 2$ games $\iff \mathrm{AD}_{\mathbb{R}}$, refutation of length-$\omega_1$ games).
  - Kleinberg (1970, 1977), *Infinitary Combinatorics and the Axiom of Determinateness*, LNM 612 (strong partition cardinals $\implies$ measurability and club ultrafilters).
  - Apter–Sargsyan (2004), *JSL* 69(4), 1267–1281 (*Jónsson-like partition relations and $j : V \to V$*).
  - Bagaria–Koellner–Woodin (2019), *BSL* 25 (*Large cardinals beyond choice*).
  - Schlutzenberg (2020), *Journal of Mathematical Logic* (consistency of `ZF` + $j : V_{\lambda+2} \prec V_{\lambda+2}$ from `ZFC + I0`; Hausdorff Medal 2025/2026).
- **2020–2026 UNREFEREED PREPRINTS / WORKSHOP NOTES / SLIDES (explicitly flagged):**
  - **[UNREFEREED PREPRINT]** Schlutzenberg (2020), *Reinhardt cardinals and iterates of $V$*, `arXiv:2002.01215v4`.
  - **[UNREFEREED PREPRINT]** Goldberg (2020), *Even ordinals and the Kunen inconsistency*, `arXiv:2006.01084`.
  - **[UNREFEREED PREPRINT]** Goldberg (2021), *Measurable cardinals and choiceless axioms*, `arXiv:2106.05916v3`.
  - **[UNREFEREED WORKSHOP PROBLEM LIST]** CHEESE Workshop Problem List v. 5 (Sept 11, 2022), `/tmp/reinhardt_lab/wave7/cheese_problems.txt` (source of Schlutzenberg Problem (19)).
  - **[UNREFEREED PREPRINT]** Ikegami–Trang (2023), *Preservation of AD via forcings*, `arXiv:2304.00449v1`.
  - **[UNREFEREED LECTURE SLIDES]** Schlicht (2024), *Forcing over choiceless models (1/4)*, Leeds slides.
  - **[UNREFEREED PREPRINT]** Blue–Larson–Sargsyan (2025), *Nairian models*, `arXiv:2501.18958`.
  - **[UNREFEREED TALK SLIDES]** Goldberg (2025), *Reinhardt cardinals, periodicity, and AD*, Berkeley slides.
  - **[UNREFEREED PREPRINT]** McCallum (2026), *Inconsistency of Reinhardt cardinals with $\mathsf{ZF}$*, `arXiv:2601.10231` (unverified claim; not relied upon).
  - **[UNREFEREED PREPRINT]** Goldberg–Sargsyan (2026), *Measures in Nairian models, I*, `arXiv:2610.19088`.
  - **[UNREFEREED PREPRINT]** Duncan–Goldberg–Karagila (2026), *Large cardinals, small violations of choice*, `arXiv:2611.05140`.
  - **[UNREFEREED GITHUB NOTE]** `hzyhhzy` (Dec 26–27, 2026), `large-cardinal-research` (*No proto-Berkeley cardinal in ZF*, plus research note proving `ZF + rBC` implies a proper class of weakly Mahlo cardinals, addressing Goldberg `2106.05916` Question 5.2).

---

## 1. Attack 1A — Complete Pure-`ZF` Negative Resolution of Schlutzenberg Problem (19)

### 1.1 Exact Problem Statement & Why Naive Approaches Fail

In the September 2022 CHEESE workshop problem list (`cheese_problems.txt`, lines 86–87), Farmer Schlutzenberg asked:

> **Problem (19) (Schlutzenberg):** *Suppose $j : V \to V$ and $\gamma \ge \kappa_\omega(j)$ and $G \subseteq \mathrm{Col}(\omega, V_\gamma)$ is $V$-generic. Does $V[G] \models \mathrm{AD}$?*

Two naive arguments that immediately work in `ZFC` or for single Cohen forcing **FAIL** here:
1. **Why "`V[G] ⊨ AC` kills `AD`" FAILS:** Over $V \models \mathrm{ZFC}$, $\mathrm{Col}(\omega, V_\gamma)$ trivially preserves `ZFC`, hence $V[G] \models \neg\mathrm{AD}$. Over $V \models \mathrm{ZFR}$, however, Goldberg and Usuba (2020; see `2002.01215` Remark 3.22, `2611.05140`) proved that Blass's Small Violation of Choice (`SVC`) fails under `ZFR` (and under a Berkeley cardinal), so **NO set forcing over `ZFR` can force `AC`**. In particular, $V[G]$ STILL satisfies $\neg\mathrm{AC}$ (indeed $\mathcal{P}(V_\gamma)^V$ and $\mathbb{R}^{V[G]}$ remain non-well-orderable in $V[G]$).
2. **Why "Kunen's theorem applied directly to $(\omega^\omega)^V$" FAILS:** Over a Cohen real extension $V[c]$, Kunen's classical argument shows $(\omega^\omega)^V$ fails the Baire property in $V[c]$. But for $G \subseteq \mathrm{Col}(\omega, V_\gamma)$ with $\gamma \ge \omega + 1$, we have $(\omega^\omega)^V \subseteq V_\gamma$, so **$G$ collapses $(\omega^\omega)^V$ to a COUNTABLE set in $V[G]$**! Hence $(\omega^\omega)^V$ is $F_\sigma$, meager, has the Baire property, and has a trivially determined Banach–Mazur game (Player II wins) inside $V[G]$.

### 1.2 Main Theorem (Pure `ZF`, Zero Choice, Zero `DC`, Zero Ground-Model `AD`)

> **Theorem 1 (Complete Negative Resolution of Schlutzenberg Problem 19 — Pure `ZF`):**
> Let $V \models \mathrm{ZF}$ be **any** model of `ZF` (no `AC`, no `DC`, no `AD`, no Reinhardt cardinal required), let $X \in V$ be **any** infinite set (in particular $X = V_\gamma$ for any $\gamma \ge \omega$), and let $G \subseteq \mathrm{Col}(\omega, X)$ be $V$-generic. Then:
> $$V[G] \models \neg\mathrm{AD}.$$
> Explicitly, splitting $G$ into even and odd coordinates $V[G] = V[G_0][G_1]$, the **intermediate reals** $A := (\omega^\omega)^{V[G_0]} \in V[G]$ have an **undetermined** Banach–Mazur game $G^{**}(A)$ in $V[G]$ (and fail the Baire property in $V[G]$).

#### Complete Choice-Free Proof (Verified Step-by-Step in Pure `ZF`)

We check every single step for hidden `AC`, `DC`, `CC`, or Fullness:

- **Step 1 (Dense Equivalence & Even/Odd Product Isomorphism — Pure `ZF`):**
  Let $\mathrm{Col}(\omega, X) = (X^{<\omega}, \supseteq)$ and $\mathrm{Fn}(\omega, X) = \{p : F \to X \mid F \in [\omega]^{<\omega}\}$ ordered by $\supseteq$.
  1. Fix any single $x_0 \in X$ (for $X = V_\gamma$, take $x_0 = \emptyset$). The inclusion $\iota : X^{<\omega} \hookrightarrow \mathrm{Fn}(\omega, X)$ preserves and reflects $\le$ and is **dense** (pad any $p \in \mathrm{Fn}(\omega, X)$ on $\mathrm{bound}(p) \setminus \mathrm{dom}(p)$ with $x_0$). Machine-verified in [`col_dense_in_fn`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L1863-L1911). Hence $G$ generates a $V$-generic filter $\tilde{G} \subseteq \mathrm{Fn}(\omega, X)$ with $V[G] = V[\tilde{G}]$.
  2. Splitting domain coordinates into evens $2n$ and odds $2n+1$ defines an exact order isomorphism $\mathrm{Fn}(\omega, X) \cong \mathrm{Fn}(\omega, X) \times \mathrm{Fn}(\omega, X)$. Machine-verified in [`fn_iso_prod_even_odd`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L1927-L1988).
  3. **Pure-`ZF` Product Lemma (no Fullness/AC!):** Write $\tilde{G} \leftrightarrow G_0 \times G_1$. To verify $G_1$ is $V[G_0]$-generic for $\mathbb{P}_1 = \mathrm{Fn}(\omega, X)$: let $D = \dot{D}^{G_0} \in V[G_0]$ be dense in $\mathbb{P}_1$, forced by $p_0 \in G_0$. In $V$, set
     $$E := \{(q_0, q_1) \in \mathbb{P}_0 \times \mathbb{P}_1 \mid q_0 \perp p_0 \text{ or } (q_0 \le p_0 \land q_0 \Vdash_{\mathbb{P}_0} \check{q}_1 \in \dot{D})\}.$$
     To check $E$ is dense in $\mathbb{P}_0 \times \mathbb{P}_1$ without Fullness/AC: given $(r_0, r_1)$ with $r_0 \not\perp p_0$, take $s_0 \le r_0, p_0$. Because the quantifier in $s_0 \Vdash \exists q \in \check{\mathbb{P}}_1\, (q \le \check{r}_1 \land q \in \dot{D})$ ranges over the **check-name** $\check{\mathbb{P}}_1$, if no $t_0 \le s_0$ and $q_1 \le r_1$ satisfied $t_0 \Vdash \check{q}_1 \in \dot{D}$, then $s_0 \Vdash \check{q}_1 \notin \dot{D}$ for every $q_1 \le r_1$, whence $s_0 \Vdash \forall q \in \check{\mathbb{P}}_1\, (q \le \check{r}_1 \to q \notin \dot{D})$ directly from the definition of $\Vdash^*$ — contradiction! (Fullness is ONLY needed to extract an arbitrary $\mathbb{P}$-name from $\exists x\,\varphi(x)$, NEVER to extract a ground-model element from $\exists x \in \check{S}\,\varphi(x)$!) Thus $E$ is dense in pure `ZF`, so $G_1$ is $W$-generic over $W := V[G_0]$ and $V[G] = W[G_1]$.

- **Step 2 (Collapsing the Second Factor into a Single Cohen Real Over $W := V[G_0]$):**
  In $W = V[G_0]$, $g_0 := \bigcup G_0 : \omega \twoheadrightarrow X$ is a total surjection onto the infinite set $X$ (even if $X$ were Dedekind-finite infinite in $V$!). By pure primitive recursion on $\omega$ skipping repeats ($b(k) = g_0(\min\{m : g_0(m) \notin \{b(0), \dots, b(k-1)\}\})$), $W$ constructs an explicit bijection $b : \omega \xrightarrow{\sim} X$ (machine-verified in [`surjection_infinite_to_bijection`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L2022-L2117)). Post-composing with $b^{-1}$ gives $\mathrm{Fn}(\omega, X) \cong \mathrm{Fn}(\omega, \omega)$ in $W$, into which Cohen forcing $\mathbb{C} = (\omega^{<\omega}, \supseteq)$ embeds densely (`col_dense_in_fn` with $x_0 = 0$). Therefore $G_1$ induces a $W$-generic Cohen filter $H \subseteq \mathbb{C}$ with Cohen real $c = \bigcup H \in (\omega^\omega)^{W[c]} \setminus (\omega^\omega)^W$ such that:
  $$V[G] = W[c].$$

- **Step 3 (Intermediate Reals $A := (\omega^\omega)^W \in W \subseteq V[G]$ Fail the Banach–Mazur Dichotomy in $W[c]$):**
  1. **$A$ is NOT comeager in any basic clopen $[s_0]$** ([`baire_category_baire_space`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L574-L591), [`xor_involution_refutes_comeager_ground_reals`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L774-L809)):
     In $W[c]$, define the tail bitwise-XOR homeomorphism $T_c : \omega^\omega \to \omega^\omega$ by $T_c(x)(i) = x(i)$ for $i < |s_0|$ and $x(i) \oplus c(i)$ for $i \ge |s_0|$. Then $T_c$ is an involution preserving $[s_0]$ that maps $[s_0] \cap A$ into $[s_0] \setminus A$ (if $x \in A$ and $T_c(x) \in A$, then $x \oplus T_c(x) \in A$ agrees with $c$ on all $i \ge |s_0|$, so $c \in A$, contradiction!). If $[s_0] \setminus A$ were meager, then $[s_0] \cap A \subseteq T_c^{-1}([s_0] \setminus A)$ would also be meager, making $[s_0]$ meager — contradicting the pure-`ZF` Baire Category Theorem for $\omega^\omega$. (Notice this 4-line proof works for ANY new real $c \notin W$, not just Cohen!)
  2. **$A$ is NOT meager in $W[c]$** ([`cohen_generic_diagonalizer_refutes_meager_ground_reals`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L912-L942)):
     Suppose $A$ is meager in $W[c]$, witnessed by dense open sets $\langle U_n : n < \omega \rangle \in W[c]$ with $A \cap \bigcap_n U_n = \emptyset$. Code them canonically by $D = \{(n, t) \in \omega \times \omega^{<\omega} \mid [t] \subseteq U_n\} \in W[c]$ (zero choice!). Fix a $\mathbb{C}$-name $\dot{D} \in W$ and $p_0 \in H$ forcing density of every $D_n$. Inside $W$, define the forcing predicate $\mathrm{forces}(r, n, t) \iff r \Vdash_{\mathbb{C}} (\check{n}, \check{t}) \in \dot{D}$. Again, extracting $(r, t)$ with $r \supseteq q$, $t \supsetneq s$, and $r \Vdash (\check{n}, \check{t}) \in \dot{D}$ quantifies ONLY over ground-model check-names $\check{\omega}^{<\omega}$, using ZERO Fullness/AC! By pure primitive recursion along the canonical enumeration $\langle (q_m, n_m) : m < \omega \rangle$ of $\omega^{<\omega} \times \omega$ (choosing the `encodeList`-least valid pair $(r_m, t_m)$ when $q_m \supseteq p_0$), $W$ builds $x = \bigcup_m s_m \in A$ such that for EVERY $n < \omega$, $\{r \supseteq p_0 \mid \exists k,\, r \Vdash (\check{n}, \check{x}\upharpoonright \check{k}) \in \dot{D}\}$ is **dense below $p_0$**. By $W$-genericity of $H \ni p_0$, $x \in A \cap \bigcap_n U_n \neq \emptyset$, contradiction!

- **Step 4 (Choice-Free Oxtoby Banach–Mazur Theorem — ZERO `DC`, ZERO `CC`):**
  Every Banach–Mazur game $G^{**}(A)$ on $\omega^\omega$ (non-empty finite moves in $\omega^{<\omega} \setminus \{\emptyset\} \simeq \omega$) is a Gale–Stewart game on $\omega$. Using greedy maximal-antichain recursion along the canonical enumeration of $\omega^{<\omega} \setminus \{\emptyset\}$ (`greedyStage` / `oxtobyNode` / `oxtobyCode` — ZERO `DC`, ZERO `CC`, ZERO `Classical.choice`!), we prove in pure `ZF`:
  - If Player II wins $G^{**}(A)$, then $A$ is meager ([`oxtoby_banach_mazur_II_implies_meager`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L1525-L1645)).
  - If Player I wins $G^{**}(A)$ with first move $s_0$, then $[s_0] \setminus A$ is meager ([`oxtoby_banach_mazur_I_implies_comeager_in_cone`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L1647-L1771)).
  Combining Steps 3 and 4 ([`cohen_extension_refutes_BM_determinacy`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L1797-L1840)), $G^{**}(A)$ is **undetermined** in $W[c] = V[G]$, so **$V[G] \models \neg\mathrm{AD}$**. $\square$

### 1.3 Immediate Corollaries & Honest Scope Boundary (`V[G]` vs `L(ℝ)^{V[G]}`)

- **Corollary 1.1 (Full Levy Collapse):** For ANY $V \models \mathrm{ZF}$ and ANY $\lambda > \omega$, the full generic extension $V[G]$ by $\mathrm{Col}(\omega, <V_\lambda) = \prod_{\alpha < \lambda}^{\text{fin}} \mathrm{Col}(\omega, V_\alpha)$ (or $\mathrm{Col}(\omega, <\lambda)$) satisfies **$V[G] \models \neg\mathrm{AD}$** unconditionally (split coordinate $\alpha = \omega$: $\mathrm{Col}(\omega, V_\omega) \cong \mathbb{C} \times \mathbb{C}$, so $V[G] = W[c]$!).
- **Corollary 1.2 (Small-Forcing Independence of `AD` from `ZFR` / `ZFR+DC` / `SR` / `TR` / `rBC`):** By Core 2.2 ([`surjection_below_crit_impossible`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L2177-L2192)), every critical point $\kappa_0$ of an elementary embedding satisfies $\kappa_0 \ge \Theta(\mathbb{R}) > \omega_1$ in pure `ZF` (since $\mathbb{R} \twoheadrightarrow \omega_1$ via well-order codes!). Hence $\mathrm{Add}(\omega, 1) \in V_{\kappa_0}$ always lifts $j$ (and preserves `ZFR`, `ZFR + DC`, `SR`, `TR`, `rBC`), while forcing $V[c] \models \neg\mathrm{AD}$!
- **Brutal Honesty on the Generous Reading $L(\mathbb{R})^{V[G]} \models? \mathrm{AD}$:**
  Our proof requires $A = (\omega^\omega)^{V[G_0]}$ to be an **element** of the model. While $A \in V[G]$ holds trivially, $A$ need **NOT** belong to $L(\mathbb{R})^{V[G]}$ (as witnessed by `ZFC + proper class of Woodin cardinals`, where $V[G] \models \neg\mathrm{AD}$ yet $L(\mathbb{R})^{V[G]} \models \mathrm{AD}$ by Woodin's generic absoluteness!). Whether `ZFR` (without `DC`) proves $L(\mathbb{R})^{V[G]} \models \mathrm{AD}$ for $G \subseteq \mathrm{Col}(\omega, V_\gamma)$ ($\gamma \ge \lambda$) remains **genuinely open** — directly linked to Goldberg Question 8(d) (`cheese_problems.txt` #8(d)) and Schlutzenberg `2002.01215` Remark 4.9 (whether `ZFR` implies $\mathrm{Con}(\mathrm{ZFC} + I_0)$ or Woodin cardinals in `HOD`, #9(g)). Note also that even if a higher Reinhardt $k$ with $\mathrm{crit}(k) > \gamma + \omega$ lifts to $k^+ : V[G] \prec V[G]$, the restriction $k^+ \upharpoonright L(\mathbb{R})^{V[G]}$ fixes $\mathbb{R}^{V[G]}$ pointwise and therefore only has $\mathrm{crit}(k^+) \ge \Theta^{L(\mathbb{R})^{V[G]}}$ (by Core 2.2), yielding $(\mathbb{R}^{V[G]})^\#$ rather than $\mathrm{AD}^{L(\mathbb{R})}$.

---

## 2. Attack 1B — Derived Model $D(V, \lambda)$ of `ZFR` & Embedding-Lifting Obstructions

Assume $(V, j) \models \mathrm{ZFR}$, with $\kappa_0 = \mathrm{crit}(j)$ and $\lambda = \kappa_\omega(j) = \sup_{n < \omega} \kappa_n$ (so $\mathrm{cf}^V(\lambda) = \omega$).

### 2.1 Why $\mathrm{Col}(\omega, <V_\lambda)$ (Not $\mathrm{Col}(\omega, <\lambda)$) Must Be Used Over `ZFR`

Over a choiceless model $V \models \mathrm{ZFR}$, if $\mathbb{R}^V$ is not well-orderable in $V$ (which is possible in `ZFR` since the least rank $\alpha_0$ with $\neg\mathrm{WO}(V_{\alpha_0})$ is $j$-fixed, hence can lie below $\kappa_0$, e.g. $\alpha_0 = \omega + 1$), the ordinal Levy collapse $\prod_{\alpha < \lambda}^{\text{fin}} \mathrm{Col}(\omega, \alpha)$ collapses only ordinals $< \lambda$ and fails to collapse $\mathbb{R}^V$ or $V_\alpha$. Thus the choiceless derived-model forcing at $\lambda$ is the finite-support rank collapse $\mathbb{P} = \mathrm{Col}(\omega, <V_\lambda) := \prod_{\alpha < \lambda}^{\text{fin}} \mathrm{Col}(\omega, V_\alpha)$ (used in Schlutzenberg `2002.01215` Remark 4.9), with symmetric reals $\mathbb{R}^* := \bigcup_{\alpha < \lambda} \mathbb{R}^{V[G_\alpha]}$ and symmetric derived model $V(\mathbb{R}^*) \subseteq V[G]$.

### 2.2 Theorem 2: Unconditional Failure of `AD` in $V(\mathbb{R}^*)$ at $\lambda = \kappa_\omega(j)$

> **Theorem 2 (Pure `ZFR` — Singular $\omega_1$ Kills `AD` in $V(\mathbb{R}^*)$):**
> Let $(V, j) \models \mathrm{ZFR}$, $\lambda = \kappa_\omega(j)$, $G \subseteq \mathrm{Col}(\omega, <V_\lambda)$ be $V$-generic, and $\mathbb{R}^* = \bigcup_{\alpha < \lambda} \mathbb{R}^{V[G_\alpha]}$. Then:
> 1. **$\omega_1^{V(\mathbb{R}^*)} = \omega_1^{L(\mathbb{R}^*)} = \lambda$.**
>    *Proof (pure `ZFR`, zero `AC`):* Every $\alpha < \lambda$ is collapsed by $G_{\alpha + 2}$ and coded by a real in $\mathbb{R}^*$, so $\lambda \le \omega_1^{L(\mathbb{R}^*)} \le \omega_1^{V(\mathbb{R}^*)}$. Conversely, if $\lambda$ were countable in $V(\mathbb{R}^*)$, its real code would lie in $V[G_\alpha]$ for some $\alpha < \lambda$, where $\mathbb{P}_\alpha \in V_{\kappa_n}$ for some $n < \omega$. Any $\mathbb{P}_\alpha$-name forcing $\dot{f} : \check{\omega} \twoheadrightarrow \check{\lambda}$ yields in $V$ a surjection $F : \mathbb{P}_\alpha \times \omega \twoheadrightarrow \lambda$ ($F(q, k) = \xi$ if $q \Vdash \dot{f}(\check{k}) = \check{\xi}$), contradicting $\Theta^V(V_{\kappa_n + 2}) \le \kappa_{n+1} < \lambda$ — which follows in 3 lines from [`surjection_below_crit_impossible`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L2177-L2192) applied to the $n$-th iterate $j_{n+1}$ (or pulled back by $j^{n+1}$ to $\kappa_0$)!
> 2. **$\mathrm{cf}^{V(\mathbb{R}^*)}(\omega_1^{V(\mathbb{R}^*)}) = \omega$, hence $V(\mathbb{R}^*) \models \neg\mathrm{AD}$ (and $\neg\mathrm{AC}_\omega(\mathbb{R})$)!**
>    *Proof (pure `ZF`, ZERO `DC`, ZERO `CC`):* Since $\langle \kappa_n : n < \omega \rangle \in V \subseteq V(\mathbb{R}^*)$ is cofinal in $\lambda = \omega_1^{V(\mathbb{R}^*)}$, $\omega_1$ is singular of cofinality $\omega$ in $V(\mathbb{R}^*)$. Yet pure `ZF + AD` proves $\mathrm{cf}(\omega_1) > \omega$ via the 1-move code-picking game (Player I plays $n < \omega$; Player II plays a real code for $\alpha_n$; a winning strategy for II yields a canonical choice sequence $\langle y_n : n < \omega \rangle$, gluing $\sup_n \alpha_n$ into a countable ordinal via Cantor unpairing — machine-verified in [`ad_implies_omega1_regular_via_code_game`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L2144-L2167)!). Therefore **$V(\mathbb{R}^*) \models \neg\mathrm{AD}$** unconditionally!

- **Honest Caveat on $L(\mathbb{R}^*)$:** Unlike $V(\mathbb{R}^*)$, the constructible derived model $L(\mathbb{R}^*)$ does NOT automatically contain the ground-model critical sequence $\langle \kappa_n : n < \omega \rangle \in V$ (exact same phenomenon as Woodin's Derived Model Theorem over `ZFC` at a limit $\lambda$ of $\omega$ Woodin cardinals, where $V(\mathbb{R}^*) \models \mathrm{cf}(\omega_1) = \omega \implies \neg\mathrm{AD}$ while $L(\mathbb{R}^*) \models \mathrm{AD}$!). Thus $L(\mathbb{R}^*) \models? \mathrm{AD}$ (and $L(\Gamma^*, \mathbb{R}^*) \models? \mathrm{AD}^+$) under pure `ZFR` remains genuinely open.

### 2.3 Non-Liftability of $j$ & Collision with Theorem M1-2

In both $V[G]$ ($\gamma \ge \kappa_0$) and $V(\mathbb{R}^*)$ / $L(\mathbb{R}^*)$ ($\lambda > \kappa_0$), $\kappa_0 = \mathrm{crit}(j)$ becomes **countable** (admits a surjection $\omega \twoheadrightarrow \kappa_0$). By Core 2.2 ([`surjection_below_crit_impossible`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L2177-L2192), the 3-line $\omega$-version of the audited 4-line Moschovakis Coding Obstruction `Thm M1-2` from `Blast7_3Cores.lean`), **NO elementary embedding $j^+$ with $\mathrm{crit}(j^+) = \kappa_0$ can exist in $V[G]$, $V(\mathbb{R}^*)$, or $L(\mathbb{R}^*)$** — because $j^+ \upharpoonright \omega = \mathrm{id}_\omega$ forces $\mathrm{ran}(j^+(f)) = \mathrm{ran}(f) = \kappa_0 < j^+(\kappa_0)$. Thus $j$ NEVER lifts across $\mathrm{Col}(\omega, V_\gamma)$ ($\gamma \ge \kappa_0$) or $\mathrm{Col}(\omega, <V_\lambda)$.

---

## 3. Attack 2 — Apter–Sargsyan (2004), Long-Game Determinacy, Strong Partition Cardinals, & `rBC` Weak-Mahlo Reflection

### 3.1 Apter–Sargsyan (2004, *JSL* 69(4), 1267–1281) — Complete Pure-`ZF` Proof & Sharp Exponent Boundary

Working in pure `ZFR` (ZERO Choice), with $\kappa_0 = \mathrm{crit}(j)$ and $\lambda = \kappa_\omega(j)$:

> **Theorem 3 (Apter–Sargsyan 2004 — Pure `ZF` Zero-Choice Proof):**
> 1. **Universal Square-Bracket Infinite-Exponent Partition Above $\lambda$:** For EVERY cardinal $\mu \ge \lambda$ and EVERY ordinal $\gamma < \kappa_0$:
>    $$\mu \to [\mu]^{<\gamma}_\mu \quad \text{(in fact missing } \mu\text{-many colors!)} \qquad\text{and}\qquad \mu \to [\mu]^{<\gamma}_\lambda.$$
>    In particular, every cardinal $\mu \ge \lambda$ is **$\omega$-Jónsson** ($\mu \to [\mu]^\omega_\mu$) and **Jónsson** ($\mu \to [\mu]^{<\omega}_\mu$) — already refuting `AC` via Kunen (1971) ($\mathrm{ZFC} \vdash \forall \mu,\, \mu \not\to [\mu]^\omega_\mu$).
>    *7-line pure-`ZF` proof:*
>    - **Fixed-point case ($j(\mu) = \mu$, $\mu > \kappa_0$):** Take any $f : [\mu]^{<\gamma} \to \mu$ and set $H := j[\mu] \in [\mu]^\mu$. For every $t \in [H]^{<\gamma}$, $t = j[s]$ for a unique $s \in [\mu]^{<\gamma}$; since $\mathrm{otp}(s) < \gamma < \kappa_0$, $j(s) = j[s] = t$, so $j(f)(t) = j(f(s)) \in j[\mu]$. Since $\kappa_0 \notin j[\mu]$ (and indeed $\{j(\beta) + \kappa_0 : \beta < \mu\} \subseteq \mu \setminus j[\mu]$ has order type $\mu$!), $j(f)"[H]^{<\gamma}$ misses $\kappa_0$ (and $\mu$-many colors). Pulling back by elementarity of $j$ gives $H' \in [\mu]^\mu$ with $f"[H']^{<\gamma} \neq \mu$ ([`apter_sargsyan_fixed_point_square_bracket`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L2250-L2258)).
>    - **All cardinals $\mu \ge \lambda$:** If any cardinal $\mu \ge \lambda$ failed $\mu \to [\mu]^{<\gamma}_\mu$, the **least** counterexample $\mu^*$ would be definable in $(V, \in)$ from the $j$-fixed parameters $(\lambda, \gamma)$, forcing $j(\mu^*) = \mu^*$ by elementarity of $j$ — contradicting the fixed-point case! ([`apter_sargsyan_all_cardinals_above_lambda`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L2265-L2295)).
> 2. **Rowbottom-Like Property & Cofinality Exclusion at $j$-Fixed Cardinals:** For every $j$-fixed cardinal $\mu \ge \lambda$ (including $\lambda, \lambda^+, \lambda^{++}, \dots, \lambda^{+\alpha}$ for $\alpha < \kappa_0$) and every $\gamma < \kappa_0$:
>    $$\mu \to [\mu]^{<\gamma}_{\kappa_0, <\kappa_0},$$
>    and consequently $\mathrm{cf}(\mu) \neq \kappa_0$ ([`apter_sargsyan_fixed_point_rowbottom_and_cf`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L2309-L2318)). (At non-fixed cardinals like $\mu = \lambda^{+\kappa_0}$, $\mathrm{cf}(\mu) = \kappa_0$ DOES occur and $\mu \not\to [\mu]^1_{\kappa_0, <\kappa_0}$; no contradiction arises because $\mu \to [\mu]^1_{\theta, <\theta}$ is neither monotone nor antitone in $\theta$!)
> 3. **Sharp Exponent Ceiling at $\kappa_0$:** The proof fails at exponent $\kappa_0$ ($\mu \to [\mu]^{<\kappa_0}_\mu$ does NOT follow from the pullback) because for $s \in [\mu]^{\kappa_0}$, $\mathrm{otp}(j[s]) = \kappa_0 < j(\kappa_0) = \mathrm{otp}(j(s))$, breaking $j(s) = j[s]$.
> 4. **Local Rank-Segment Version (Single $j : V_\beta \prec V_\beta$ & `rBC`):** Even for a single rank-into-rank embedding $j : V_\beta \prec V_\beta$ ($\beta > \lambda_j = \kappa_\omega(j)$ limit), $H = j[\mu^*] \subseteq \mu^* < \beta$ automatically belongs to $V_\beta$ (by Power Set!), so every cardinal $\mu \in [\lambda_j, \beta)$ satisfies $\mu \to [\mu]^{<\gamma}_\mu$ for all $\gamma < \mathrm{crit}(j)$.

### 3.2 Pure-`ZF` Obstructions on Round-Bracket Partitions & Long Games

1. **Exact Cliff Between Square-Bracket and Round-Bracket Relations ([`singular_cardinal_refutes_round_bracket_pair`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L2331-L2388)):**
   In pure `ZF`, **NO singular cardinal $\delta$** (with $\mathrm{cf}(\delta) = \theta < \delta$) can satisfy even the exponent-2 round-bracket partition relation $\delta \to (\delta)^2_2$ (2-color pairs by whether they lie in the same cofinal block of $\theta$; color-0 homogeneity bounds $H$ below $\delta$, while color-1 homogeneity injects $H$ into $\theta < \delta$). Thus Apter–Sargsyan's universal partition property at singular cardinals like $\lambda = \kappa_\omega(j)$ lives strictly on the **square-bracket** side and NEVER crosses into round-bracket $\delta \to (\delta)^2_2$.
2. **Mycielski (1964) / Blass (1975) Pure-`ZF` Refutation of Long Games & Uncountable-Move Games:**
   Pure `ZF` unconditionally refutes both $\mathrm{AD}(\omega_1, \omega)$ (length-$\omega$ games with moves in $\omega_1$) and $\mathrm{AD}_{\text{len }\omega_1}(2)$ (length-$\omega_1$ binary games):
   - In the ordinal-coding game (I names $\alpha < \omega_1$, or plays its first `1` at step $\alpha < \omega_1$; II plays a real code $y \in \mathrm{WO}_\alpha \subseteq 2^\omega$), Player I cannot win, so a Player II winning strategy yields an injection $\sigma : \omega_1 \hookrightarrow 2^\omega$.
   - In Davis's Perfect Set Game $G^*(A)$ on $2^\omega$ (pure `ZF`, ZERO `DC`, ZERO `CC`):
     - A Player I winning strategy gives an explicit injection $\Phi : 2^\omega \hookrightarrow A$ ([`davis_perfect_set_I_cantor_embed`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L2582-L2663)).
     - A Player II winning strategy implies every $x \in A$ is blocked at some finite partial play `hist` ([`davis_perfect_set_II_no_unblocked_in_A`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L2763-L2822)), and each `hist` blocks **at most one** real in $2^\omega$ ([`blockedAt_unique`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L2694-L2752)), making $A$ countable!
   - Applied to $A = \mathrm{ran}(\sigma)$, $A$ is uncountable, so Player I wins $G^*(A)$, yielding a functional-graph injection $2^\omega \hookrightarrow \omega_1$ and a strict linear well-ordering of $2^\omega$ ([`mycielski_omega1_game_yields_wo_reals`](../../../lean/standalone_cores/ReverseForcingBaireCores.lean#L2835-L2911)) — which constructs a non-determined Gale–Stewart game on $\omega$ by transfinite diagonalization of length $\omega_1$, contradicting `AD`!

### 3.3 Why `ZFR` / `ZFR + DC` / `rBC` Do NOT Clash with Kleinberg, Mycielski–Blass, or `hzyhhzy` Weak-Mahlo Reflection

1. **No Strong Partition Cardinals Forced by `ZFR` / `rBC` (Goldberg `2106.05916` Footnote 6 + Kleinberg 1970, 1977):**
   Since $\kappa_0 \ge \Theta(\mathbb{R}) > \omega_1$ in pure `ZF` (Core 2.2), $\mathrm{Col}(\omega, \omega_1) \in V_{\kappa_0}$ is a small forcing below $\mathrm{crit}(j)$ — so it **lifts `ZFR`, `ZFR + DC`, `SR`, `TR`, and `rBC`**. Yet in $V[G]$, because $\mathrm{Col}(\omega, \omega_1)$ is well-orderable of size $\omega_1^V$ (hence $\omega_2^V$-cc in pure `ZF`!), for **every** regular cardinal $\delta \ge \omega_2^V$, $(S_\omega^\delta)^{V[G]} = (S_\omega^\delta)^V \sqcup (S_{\omega_1^V}^\delta)^V$ splits into two disjoint stationary sets! Hence $F_\omega(\delta)$ is NEVER an ultrafilter for any $\delta \ge \omega_2^V$. By Kleinberg's pure-`ZF` theorem ($\delta \to (\delta)^{\omega+\omega}_2 \implies F_\omega(\delta)$ is a normal ultrafilter), **$V[G]$ contains NO strong partition cardinals $\delta \ge \omega_2^V$ at all!**
2. **No Long-Game Determinacy Forced:** By Corollary 1.2, $V[c]$ (for $c \in \mathrm{Add}(\omega, 1) \in V_{\kappa_0}$) lifts `ZFR` / `ZFR + DC` / `SR` / `TR` / `rBC` while violating even ordinary length-$\omega$ determinacy `AD` — hence cannot imply $\mathrm{AD}_{\mathbb{R}}$, $\mathrm{AD}(\omega_1, \omega)$, $\mathrm{AD}_{\text{len }\omega_1}(2)$, or any higher determinacy on $V_\lambda$.
3. **No Clash with `hzyhhzy`'s Pure-`ZF` Weak-Mahlo Reflection Above `rBC` (Dec 2026 [UNREFEREED GITHUB NOTE]):**
   `hzyhhzy` proved in pure `ZF` that `rBC` implies a proper class of weakly Mahlo cardinals (positively answering Goldberg `2106.05916` Question 5.2). Apter–Sargsyan's square-bracket infinite-exponent relations ($\mu \to [\mu]^{<\gamma}_\mu$ on $[\lambda, \infty)$) are completely compatible with a proper class of weakly Mahlo cardinals: square-bracket $\mu \to [\mu]^{<\gamma}_\mu$ neither singularizes regular cardinals nor forces club-filter atomicity nor imposes round-bracket measurability.

---

## 4. Machine-Verification Audit (`Wave10BCores.lean`)

Compiled and kernel-verified under Lean 4.33.1 (`lean -DwarningAsError=true -o Wave10BCores.olean Wave10BCores.lean` and `leanchecker --fresh Wave10BCores`, exit code `0`). Full `#print axioms` audit (`check_axioms.lean`):

| Theorem (`Wave10B.*`) | Mathematical Content | Axioms Used (`#print axioms`) |
| :--- | :--- | :--- |
| `leastNat` | Axiom-free constructive `Nat.find` via kernel `Acc.rec` | `[propext, Quot.sound]` |
| `unpair_pair`, `pair_unpair` | Computable Cantor pairing bijection $\omega \times \omega \simeq \omega$ | `[propext, Quot.sound]` |
| `encodeList_decodeList`, `decodeList_encodeList` | Computable canonical bijection $\omega^{<\omega} \simeq \omega$ | `[propext, Quot.sound]` |
| `baire_category_baire_space`, `cone_not_meager` | Pure-`ZF` Baire Category Theorem for $\omega^\omega$ | `[propext, Quot.sound]` |
| `xor_involution_refutes_comeager_ground_reals` | Tail bitwise-XOR homeomorphism: ground reals never comeager in $[s_0]$ | `[propext, Quot.sound]` |
| `cohen_generic_diagonalizer_refutes_meager_ground_reals` | Pure-`ZF` Cohen diagonalizer in $W$: ground reals not meager in $W[c]$ | `[propext, Quot.sound]` |
| `oxtoby_banach_mazur_II_implies_meager` | Choice-free Oxtoby greedy-antichain proof: II wins $G^{**}(A) \Rightarrow A$ meager | `[propext, Quot.sound]` |
| `oxtoby_banach_mazur_I_implies_comeager_in_cone` | Choice-free Oxtoby proof: I wins $G^{**}(A) \Rightarrow [s_0] \setminus A$ meager | `[propext, Quot.sound]` |
| `cohen_extension_refutes_BM_determinacy` | End-to-end pure-`ZF` refutation of $\mathrm{AD}$ in any Cohen extension $W[c]$ | `[propext, Quot.sound]` |
| `col_dense_in_fn`, `fn_iso_prod_even_odd`, `surjection_infinite_to_bijection` | Pure-`ZF` factorization $\mathrm{Col}(\omega, X) \hookrightarrow_{\text{dense}} \mathrm{Fn}(\omega, X) \cong \mathrm{Fn}(\omega, X)^2$ & $V[G_0] \models \mathrm{Fn}(\omega, X) \cong \mathrm{Fn}(\omega, \omega)$ | `[propext, Quot.sound]` |
| `ad_implies_omega1_regular_via_code_game` | Pure-`ZF` 1-move code game: $\mathrm{AD} \Rightarrow \mathrm{cf}(\omega_1) > \omega$ (kills `AD` in $V(\mathbb{R}^*)$) | `[propext, Quot.sound]` |
| `surjection_below_crit_impossible` | 3-line pure-`ZF` surjection obstruction: $j \upharpoonright X = \mathrm{id}_X \Rightarrow \Theta(X) \le \mathrm{crit}(j)$ | **none** |
| `apter_sargsyan_fixed_point_square_bracket` | Apter–Sargsyan (2004) at $j$-fixed $\mu > \kappa_0$: $\kappa_0 \notin j(f)"[j[\mu]]^\gamma$ | **none** |
| `apter_sargsyan_all_cardinals_above_lambda` | Least-counterexample fixed-point lift to all cardinals $\mu \ge \lambda$ | **none** |
| `apter_sargsyan_fixed_point_rowbottom_and_cf` | Rowbottom-like $\mu \to [\mu]^\gamma_{\kappa_0, <\kappa_0}$ & $\mathrm{cf}(\mu) \neq \kappa_0$ at $j$-fixed $\mu$ | **none** |
| `singular_cardinal_refutes_round_bracket_pair` | Pure-`ZF` refutation of $\delta \to (\delta)^2_2$ for every singular cardinal $\delta$ | **none** |
| `davis_perfect_set_I_cantor_embed` | Davis $G^*(A)$: I wins $\Rightarrow$ explicit injection $2^\omega \hookrightarrow A$ | `[propext, Quot.sound]` |
| `blockedAt_unique`, `davis_perfect_set_II_no_unblocked_in_A` | Choice-free Davis $G^*(A)$: II wins $\Rightarrow$ every $x \in A$ uniquely blocked at some `hist` | `[propext, Quot.sound]` |
| `mycielski_omega1_game_yields_wo_reals` | Mycielski (1964) / Blass (1975): $\mathrm{AD}(\omega_1, \omega) \Rightarrow$ well-ordering of $2^\omega$ | **none** |

**Axiom audit verdict:** **ZERO `Classical.choice`**, **ZERO `sorryAx`**, **ZERO custom axioms** across all 25 theorems; `leanchecker --fresh Wave10BCores` passes with exit code `0`.

---

## 5. Strategic Bottom Line for the Campaign

Reverse forcing out of `ZFR` yields **clean, permanent structural theorems** — most notably a **complete pure-`ZF` negative resolution of the literal statement of Schlutzenberg Problem (19)** ($V[G] \models \neg\mathrm{AD}$ unconditionally for every $V \models \mathrm{ZF}$ and every $G \subseteq \mathrm{Col}(\omega, V_\gamma)$, $\gamma \ge \omega$) and an **unconditional pure-`ZF` refutation of `AD` in the symmetric derived model $V(\mathbb{R}^*)$ at $\lambda = \kappa_\omega(j)$** — while rigorously sealing off the tempting dead end of trying to refute `ZFR` or `rBC` via `AD`, strong partition cardinals, or long-game determinacy (all of which are separated from `ZFR` / `ZFR + DC` / `SR` / `TR` / `rBC` by small forcings in $V_{\kappa_0}$!).
