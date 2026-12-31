# Wave 37 Gen-27 (Track 1 / `LW-89`): Goldberg's Weak-Choice (`OP` / `KWP_1`) Frontier — Zero-Axiom `Ord`-Complete Ultrafilter, Hartogs-Limit, & Parity-Selector Cores

## 1. Opening the Chapter 5 (`OP` / `KWP_1`) Lean 4 Formalization Front

Prior to Wave 37 Gen-27, Chapter 5 ([`totally_reinhardt_vs_op_and_kwp1.md`](totally_reinhardt_vs_op_and_kwp1.md), [`rbc_tr_and_zfr_vs_kwp1.md`](rbc_tr_and_zfr_vs_kwp1.md)) had zero formalization coverage in `lean/standalone_cores/`. Gen-27 formalizes 8 strictly zero-axiom (`[]`) foundational and refutation cores across the hierarchy $\mathsf{AC} \iff \mathsf{KWP}_0 \implies \mathsf{KWP}_1 \implies \mathsf{OP} \implies \mathsf{AC}_{\mathrm{fin}}$:

1. **Proto-Berkeley Parity-Selector Refutation of `OP` (`proto_berkeley_parity_kill`):**
   Formalizes Theorem 1 of `totally_reinhardt_vs_op_and_kwp1.md` (`Proto-Berkeley ⊢ ¬OP ∧ ¬KWP_1`): any `j`-preserved parity selector $C \subseteq [\delta]^\omega$ toggling under single-element removal $S \mapsto S \setminus \{\kappa_0\}$ collides with $j(S) = S \setminus \{\kappa_0\}$.
2. **Zero-Choice `Ord`-Complete Ultrafilter Kill of `KWP_1` (`ord_complete_uf_kills_kwp1`):**
   Formalizes Theorem 1(1) of `rbc_tr_and_zfr_vs_kwp1.md`: any non-principal $\gamma$-complete ultrafilter $U$ on $X$ refutes any injection $f : X \hookrightarrow \mathcal{P}(\gamma)$ with **zero Choice** by intersecting coordinate cells $E = \bigcap_{\xi<\gamma} B_\xi \in U$ to collapse $|E| = 1$.
3. **`j`-Ordinal-Extraction & Hartogs-Limit `¬KWP_1` Cores (`j_ordinal_extraction_not_in_range`, `coord_dedup_injective_on_S`, `hartogs_limit_kills_kwp1_core`):**
   Machine-checks coordinate extraction outside $\operatorname{ran}(j)$ from $S_0 = \{\xi < \gamma : j(\xi) \in j(f)(a)\}$ and column deduplication $f : X \hookrightarrow \mathcal{P}(\gamma)$ onto $S \subseteq \gamma$ colliding at a limit of measurable cardinals $\theta = \aleph(X) = \aleph(\mathcal{P}(X))$.
4. **Canonical Lexicographic Order, Fixed-Order 2-Cycle Clash, & Retraction Decomposition (`kwp1_implies_lex_linear_order`, `fixed_order_two_cycle_clash`, `kwp1_equiv_kwp1_star_plus_quotient`):**
   Verifies $\mathsf{KWP}_1 \implies \mathsf{OP}$ on $\mathcal{P}(\gamma)$, refutes any $j$-fixed asymmetric total order on a 2-cycle $j(a) = b, j(b) = a$, and verifies $\mathsf{KWP}_1 \implies \mathsf{KWP}_1^*$.

## 2. Lean 4 Kernel Verification

All 8 main theorems in `Wave37Gen27.Track1` ([`Wave37Gen27Cores.lean`](../../../lean/standalone_cores/Wave37Gen27Cores.lean)) compile under `-DwarningAsError=true` with `Lean.collectAxioms = []` (strictly zero axioms) and pass `leanchecker`.
