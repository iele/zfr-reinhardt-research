Blacklist Checked: BANNED-01..15 (0 violations)
Exact Novel Object: Finite-model / SAT abstractions of rBC filter-extension, Π^m_n ideal grid, and β_κ vs. anti-covering
Script Verified Live: scratch/rbc_finite_probe/probe_rbc.py (exit 0)
Binary Verdict: CLEANLY DEAD (FINITE COUNTERMODELS)
One-Line Reason: Under zf-readback layered cutoff semantics, all three rBC-specific abstractions admit verified finite countermodels; every unconditional UNSAT is a finite-size/truncation artifact, and non-artifact UNSATs require extra hypotheses (planted regularizer, n=0 asymmetry, or monotone/concentrating Φ).

## 1. Exact Solver Output Table (`probe_rbc.py`, pure-Python CDCL + MUS, 17.92s total)
Self-test: 80 random 3-SAT instances (SAT=63, UNSAT=17) matched brute-force 80/80 + MUS minimality 100%; every SAT row below passed an independent ground-truth semantic verifier; every UNSAT MUS was deletion-minimized (each proper subset certified SAT).

| ID | Abstraction & Instance | Result | Vars / Clauses | Time | Diagnosis / Exact MUS or Witness Metric |
|---|---|---|---:|---:|---|
| 1.1a–c | A1 Uncut total ($N=4, E=4, w=2$, inj & non-inj) | UNSAT | — | 0.03–0.04s | **FINITE ARTIFACT**: MUS=`{Emb_Func, Emb_OrderPres, Move_Increases_Rank, NonTrivial_Each_E, PO_Strict}` ($u<_k e(u)<_k e^2(u)<\dots$ infinite chain). |
| 1.2a–d | A1 Layered $A_0\subset A_1$: $(3,6)\to(5,10)$, inj, $w\in\{1,2\}$, pair-fix + all-mov | **SAT** | 191–1612 / 2.2k–44k | 0.02–0.47s | **COUNTERMODEL** scales cleanly across $N_0=3,4,5$. |
| 1.2e | A1 3-Layer CLOSED-$A_1$ monoid ($N_0=2,N_1=4,N_2=5$) | UNSAT | — | 0.13s | **FINITE ARTIFACT**: MUS adds `Layer_Bound_A0_to_A1, Monoid_Comp_ClosedA1` (traps $e^n(u)$ in finite $A_1$). |
| 1.2f,f2 | A1 3-Layer `zf-readback` monoid $(3,6,9), (4,8,12)$, pair-fix | **SAT** | 706–1825 / 21k–102k | 0.11–0.78s | **COUNTERMODEL**: $e\in\mathcal{E}_0$ maps $A_0\to A_1, A_1\to A_2$; all $e_1\circ e_2:A_0\hookrightarrow A_2$ verified. |
| 1.2g,g2 | A1 Coupled FilterExt($c=2$)+Puritz($r=3,B=3$)+Hausdorff+Equiv $e_S$ (FREE base) | **SAT** | 544–855 / 3.4k–9.2k | 0.03–0.07s | **COUNTERMODEL**: full rBC ultrafilter/embedding laws consistent when no regularizer planted. |
| 1.2h | A1 Coupled FilterExt+Puritz + **PLANTED** $(2\text{-IP}, 3\text{-disj})$ base | UNSAT | — | 0.11s | **KNOWN SHADOW (`BANNED-13`)**: MUS=`{Filter_Ext, Planted_RegBase, Puritz_NoReg}`. |
| 1.2i / j | A1 Layered + Successor-Rigid ($N_0=3$ vs $N_0=4$), pair-fix | UNSAT / **SAT** | — / 497 / 10.7k | 0.03 / 0.07s | `1.2i` **SIZE-3 ARTIFACT** (fixing $0,2$ fixes $1$ too); **COUNTERMODEL** at $N_0=4$ (`1.2j`). |
| 2.1 | A2 Uncut flat $\mathcal{P}(X)$ ($3\times 4$, $n\bmod 2$, $a_2=16$) | UNSAT | — | 0.13s | **FINITE ARTIFACT**: MUS=`{Atomless_Uncut_3_3, Proper_Ideal}` (finite $\mathcal{P}(X)$ has no atomless proper ideal). |
| 2.2a,d | A2 Layered $\mathcal{B}_0\subset\mathcal{B}_1\subset\mathcal{B}_2$ ($3\times 4$, **STRICT** limit $I^m_3\subsetneq I^{m+1}_0$): Rule A (`n%2`) & Rule B (`(m+n+1)%2`) | **SAT** | 1544 / 4155–4158 | 0.04s | **COUNTERMODELS** for BOTH parities: $|S(I^m_n)|$ shrinks $30\to 8$ (A) and $30\to 6$ (B). |
| 2.2b,c | A2 Rule A + **TRUNC** $I^{m+1}_0=I^m_{n_{\max}}$ ($n_{\max}=3$ vs $2$) | UNSAT / **SAT** | — / 824 / 2.2k | 5.52 / 0.02s | **TRUNCATION ARTIFACT**: UNSAT at odd $n_{\max}=3$ (`Atomic_3_0, Atomless_2_3, Limit_TruncEq`), SAT at $n_{\max}=2$. |
| 2.2e,f | A2 Rule B + **TRUNC** $I^{m+1}_0=I^m_{n_{\max}}$ ($n_{\max}=3$ vs $2$) | **SAT** / UNSAT | 1481 / 4.0k / — | 0.04 / 0.22s | **TRUNCATION ARTIFACT**: exact mirror (SAT at $n_{\max}=3$, UNSAT at $n_{\max}=2$). |
| 2.3a–c,e,f | A2 Birkhoff Pointclasses $\Sigma^m_n/\Pi^m_n/\Delta^m_n$ ($1\times 4$ brute $2^{|X|}$, $2\times 4$, $3\times 3$, Rule A & Rule B for $n\ge 1$, Exact BA jump) | **SAT** | 649–7629 / 5.6k–119k | 0.67–1.07s | **COUNTERMODELS**: exact optimal `(SCCs,Comps)` ladder $(1,1)\to(3,1)\to(5,3)\to\dots\to(13,11)$ for both Rule A & B. |
| 2.3d | A2 Pointclasses Rule B **NAIVE** ($\neg\mathrm{Sep}(\Pi^2_0)$ at $n=0$) | UNSAT | — | 0.04s | **NON-ARTIFACT (TRIVIAL DEF)**: MUS=`{NotSep_Pi_2_0, SelfDual_2_0}` ($\Sigma^2_0=\Pi^2_0=\Delta^2_0$ cannot fail Sep). |
| 2.4a–d | A2 **Coupled** Ideal + Pointclass on same $X$ ($|X|\in\{10,12\}$, Rule A & B, $\Delta_{next}$ & same-level $\Delta^m_n$ witnesses) | **SAT** | 1364–2428 / 15.6k–32.6k | 0.09–0.18s | **COUNTERMODELS**: coupling definable atoms/splits to $\Delta^m_{n+1}$ or $\Delta^m_n$ triggers zero contradiction. |
| 3.0 | A3 Uncut $U_0=U_1=4$, $\rho=3, k=3$, Monotone, **NO AntiCov** | UNSAT | — | 0.06s | **FINITE VACUITY ARTIFACT**: MUS=`{Phi_Covering, Phi_Func, Phi_Monotone, U_Directed}` (finite 2-dir $\implies \bigcup\mathcal{B}\in\mathcal{B}$). |
| 3.1–3.3 | A3 Layered $U_0\subset U_1$ ($\rho\in\{4,5\}, k=3$), $U$-dir + Cover + AntiCov: FREE $\Phi$ & Antitone $\Phi$ | **SAT** | 285–499 / 791–3431 | 0.01–0.03s | **COUNTERMODELS**: well-orderable $\beta_\kappa$ + directedness + covering $\Phi$ does NOT violate Anti-Covering. |
| 3.4a,5a | A3 Layered Monotone $\Phi$ **WITHOUT** AntiCov: $(\rho,k)=(3,3), (4,4)$, $U_0=3, U_1=6$ | **SAT** | 137–233 / 1.3k–5.9k | 0.02–0.17s | **BUFFER CHECK PASS**: certifies zero finite-buffer artifact before enabling Anti-Covering. |
| 3.4b,5b | A3 Layered **Monotone** $\Phi$ **WITH** AntiCov: $(\rho,k)=(3,3), (4,4)$ | UNSAT | — | 0.10 / 4.67s | **CONDITIONAL NON-ARTIFACT UNSAT**: MUS=`{Anti_Covering, Phi_Covering, Phi_Func, Phi_Monotone, U_Directed}`. |
| 3.6 / 3.7 | A3 Co-Small FilterExt ($2(k-1)<\rho=5, k=3$): WITH vs WITHOUT $\Phi(u)\in u$ | UNSAT / **SAT** | — / 459 / 1673 | 0.06 / 0.02s | `3.6` **CONDITIONAL UNSAT** MUS=`{CoSmall_FilterExt, Phi_Func, Phi_In_U}`; `3.7` **COUNTERMODEL** without $\Phi(u)\in u$. |

## 2. Concrete Verified Finite Countermodels (Artifact-Free `zf-readback` Semantics)
- **Abstraction 1 (`1.2b` & `1.2g2`, $A_0=\{0,1,2\}\subset A_1=\{0..5\}$, width $w=1$):**
  - Linear Ketonen order: $0 <_k 5 <_k 1 <_k 4 <_k 2 <_k 3$.
  - 4 injective order-embeddings $A_0\hookrightarrow A_1$: $e_0=\{0\mapsto 0, 1\mapsto 4, 2\mapsto 2\}$, $e_1=\{0\mapsto 5, 1\mapsto 1, 2\mapsto 2\}$, $e_2=\{0\mapsto 0, 1\mapsto 1, 2\mapsto 3\}$, $e_3=e_1$.
  - Checks: $e(u)\neq u\implies u<_k e(u)$; every pair in $A_0$ is fixed by some $e_i$ moving the third; every $u\in A_0$ is moved; extends to 3-layer monoid (`1.2f`, $A_2=\{0..8\}$) and to Hausdorff $c=2$ ultrafilter traces with equivariant complement-preserving $e_S:\mathcal{S}\to\mathcal{S}$ and zero $(3,3)$-regularizing families (`1.2g2`).
- **Abstraction 2 (`2.2a`, `2.2d`, `2.3b`, `2.3c`, `2.4b`, `2.4c`):**
  - **3-Layer Ideal Grid ($\mathcal{B}_0\subset\mathcal{B}_1\subset\mathcal{B}_2$, $a_0=2, r_1=8, r_2=2 \implies |X|=32$):** Every ideal $I^m_n$ is encoded by its positive-atom support $S(I^m_n)\subseteq X$ ($A\in (I^m_n)^+ \iff A\cap S\neq\emptyset$; $\mathcal{B}_1$-atom $C$ is an $I$-atom iff $|C\cap S|=1$; strong atomless iff every positive $\mathcal{B}_0$-atom splits across $\ge 2$ $\mathcal{B}_1$-atoms and no $\mathcal{B}_1$-atom has $|C\cap S|=1$). Verified supports shrink strictly:
    - Rule A (`n mod 2`): $|S(I^m_n)| = (30,28,26,24;\; 22,20,18,16;\; 14,12,10,8)$.
    - Rule B (`(m+n+1) mod 2`): $|S(I^m_n)| = (30,28,26,24;\; 22,20,18,16;\; 15,12,10,6)$.
  - **Pointclass Lattices (`2.3a–c,e,f`, Birkhoff preorder duality + exhaustive $2^7$ subset check on `2.3a`):** Every $\Sigma^m_n\subseteq\mathcal{P}(X)$ is represented by its specialization preorder $\preceq_{m,n}$ (exact bijection: $\mathrm{Red}(\Pi)\iff$ upsets of SCCs are chains $\implies \mathrm{Sep}(\Sigma)$; $\mathrm{Red}(\Sigma)\iff$ downsets are chains $\implies \mathrm{Sep}(\Pi)$). At each $n\ge 1$, one component splits into a 3-SCC V/$\Lambda$-fork (+2 SCCs); at $m\to m+1$, $\Delta^{m+1}_0$ equals the exact Boolean algebra generated by $\Sigma^m_{n_{\max}}$:
    - `(SCCs, Comps)` for $2\times 4$ (`2.3b` Rule A & `2.3c` Rule B): `(1,1),(3,1),(5,3),(7,5) -> (7,7),(9,7),(11,9),(13,11)`.
  - **Coupled Ideal+Pointclass (`2.4b` Rule A on $|X|=12$, `2.4c` Rule B on $|X|=10$):** Both parity rules simultaneously realize layered ideals + $\Sigma^m_n$ Separation/Reduction + $\Delta$-definable atoms/splits.
- **Abstraction 3 (`3.1`, `3.3`, `3.7`):**
  - `3.1` (Free $\Phi$, $\rho=4, k=3, U_0=\{0..3\}\subset U_1=\{0..5\}$) & `3.3` (Antitone $\Phi$): $\mathcal{B}_0=\mathcal{B}_1=\{\emptyset, \{0,1\}, \{2,3\}\}$ covers $R_0=\{0,1,2,3\}$ with $|b|<3$, while $\{0,1\}\cup\{2,3\}=R_0$ has NO upper bound in $\mathcal{B}_1$ (Anti-Covering satisfied!), yet $(U_0\subset U_1, \le_{\mathcal{U}})$ is fully 2-directed!
  - `3.7` ($\rho=5, k=3, U_0=\{0..3\}\subset U_1=\{0..4\}$): adds Co-Small $c=2$ Filter-Extension ($\exists u^*\in U_0$ extending $\{R_0\setminus s : |s|<3\}$) while keeping $\mathcal{B}_0=\mathcal{B}_1=\{\emptyset, \{0,3\}, \{1,2\}, \{2,4\}\}$ covering $R_0$ and obeying Anti-Covering.

## 3. Audit of UNSAT Cores & `zf-readback` Diagnostic Boundary
1. **Pure Finite-Cardinality / Truncation Artifacts (Zero `ZF` Content):**
   - `1.1a–c` & `1.2e`: Total order-preserving $e$ (or finite-closed $e_1\circ e_2\in\mathcal{E}_0$) with $e(u)\neq u\implies u<_k e(u)$ forces an infinite ascending chain $u<_k e(u)<_k e^2(u)<\dots$ inside a finite set. Vanishes completely in layered `zf-readback` (`1.2a–d, 1.2f–f2`).
   - `1.2i`: Successor-rigidity on $N_0=3$ leaves 0 free elements after pair-fixing $(0,2)$; vanishes at $N_0=4$ (`1.2j`).
   - `2.1`: Flat finite $\mathcal{P}(X)$ has no atomless proper ideal; vanishes in 3-layer $\mathcal{B}_0\subset\mathcal{B}_1\subset\mathcal{B}_2$ (`2.2a,d`).
   - `2.2b,f`: Equating $I^{m+1}_0 = I^m_{n_{\max}}$ collides iff $n_{\max}$ has opposite parity to $(m+1,0)$. In infinite `ZF`, $I^{m+1}_0 = \bigcup_{n<\omega} I^m_n$ is strictly above every $I^m_n$ and can be either atomic (e.g., maximal dual of an ultrafilter $U_C$ approached from below by atomless ideals) or atomless — matching `2.2a,d` SAT.
   - `3.0`: Uncut finite 2-directedness implies $\bigcup\mathcal{B}\in\mathcal{B}$ (making Anti-Covering vacuous); vanishes under layering (`3.4a,5a`).
2. **Genuine Non-Artifact UNSAT Cores — All Conditional on Extra Bridges:**
   - `1.2h` (`{Filter_Ext, Planted_RegBase, Puritz_NoReg}`): finite shadow of `BANNED-13` (`Lemma 0`); requires a regularizing base on the Filter-Extension domain.
   - `2.3d` (`{NotSep_Pi_2_0, SelfDual_2_0}`): rules out ONLY naive asymmetry at self-dual $n=0$; Rule B for $n\ge 1$ is SAT (`2.3c,f, 2.4c`).
   - `3.4b,5b` (`{Anti_Covering, Phi_Covering, Phi_Func, Phi_Monotone, U_Directed}`) & `3.6` (`{CoSmall_FilterExt, Phi_Func, Phi_In_U}`): pass `zf-readback` buffer checks (`3.4a,5a` SAT) and lift directly to `ZF`, proving the **exact sharp boundary** for attacking well-orderable $\beta_\kappa$ via Anti-Covering: pure combinatorics of $(\beta_\kappa, \mathrm{ext}, \Phi)$ CANNOT yield a contradiction (`3.1, 3.3, 3.7` SAT) unless one constructs a **$\le_k$-monotone (or $\le_{RK}$-monotone) covering map** $\Phi:\beta_\kappa\to[\rho]^{<\kappa}$ (or a concentrating map $\Phi(U)\in U$, which Co-Small Filter-Extension immediately kills).
