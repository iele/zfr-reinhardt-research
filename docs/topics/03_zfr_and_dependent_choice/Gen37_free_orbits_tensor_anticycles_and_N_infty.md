# Wave 37 Gen-37 (Track 1 / `LW-119`): Plateau Terminal-Node Bypass, Free Minimal-Rank Fibers, Universal Tensor Anti-Cycles, & `N_∞` Co-Iteration Obstructions

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen37Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. Plateau Terminal-Node Bypass & Expulsion Stage (`commuting_and_fixed_embedding_nogo.md` Tail)

1. **Plateau Terminal-Node Bypass & Self-Preservation Expulsion Stage (`plateau_terminal_node_bound`, Thm 6A-5 Part 1; `self_preservation_expulsion_stage`, Cor 6A-5a):**
   Descending to a terminal node $w^*$ of the plateau $S_D^A := \{w \in T_D^A : r_e(w) \ge k\}$ drops every child $r_v(w^* \frown u) \le r_e(w^* \frown u) < k = ((v \circ z) \cdot u)(k)$ without Choice; and along the canonical decreasing alphabet hierarchy $X_\alpha$, every $q$ with $\operatorname{crit}(q) = \mu < \alpha^*$ fixes $X_\alpha$ for $\alpha < \mu$ while moving $X_\mu$ ($q \upharpoonright V_Z \in A_\mu \setminus A_{\mu+1}$).

## 2. Free Minimal-Rank Fibers, Tensor Anti-Cycles, & `N_∞` Co-Iteration (`Chapter 3`)

1. **Minimal-Ketonen-Rank Free Single-Measure Fibers & Definable-Rank Ascent (`ketonen_min_fiber_fixed_free`, `definable_rank_strict_ascent_inj`, `sharp_anti_commutation_and_free_orbits.md`):**
   Every minimal-Ketonen-rank measure $U^*$ induces a $j$-invariant single-measure fiber $E(U^*)$ completely free of $j$-fixed points without `AlmostUA` or `λ-DC`, while strictly ascending Ketonen rank $\omega$-chains $\xi_0 < \xi_1 < \cdots$ are injective.
2. **Application Fixed-Point Separation & Universal Tensor Anti-Cycle (`application_fixed_point_strict_sep`, `tensor_anti_cycle_universal`, `multi_embedding_ketonen_cycles.md`):**
   $\operatorname{crit}(j) \le \operatorname{crit}(k)$ with $k(\operatorname{crit}(j)) = \operatorname{crit}(j)$ forces $\operatorname{crit}(j) < \operatorname{crit}(k)$; and left/right tensor factor projections combine with irreflexivity $\neg(W \sqsubset W)$ to refute $U \otimes W \sqsubset W \otimes U$ universally in pure `ZF`.
3. **Extender-Identity Co-Iteration Kill & `SR` Diamond Non-Amalgamation (`extender_identity_kill_coiteration`, `sr_diamond_no_predicate_amalgamation`, `ord_iterate_intersections_N_infty.md`):**
   Agreement $k_1 \circ e_1 = k_2 \circ e_2$ with $k_1(a) = k_2(a) = a$ refutes internal applied co-iteration whenever $e_1(A)$ and $e_2(A)$ disagree at $a$; and injective $\pi = k_1 \circ j_1 = k_2 \circ j_2$ blocks predicate amalgamation of $(V, j_1) \neq (V, j_2)$.
