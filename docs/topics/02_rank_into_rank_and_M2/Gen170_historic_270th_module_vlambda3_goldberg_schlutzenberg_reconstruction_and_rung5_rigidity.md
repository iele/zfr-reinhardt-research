# Wave 60 Gen-170 (`LW-518`, Role A — Historic `Gen-170` & 270th Lean 4 Module Milestone, Rung 5): End-to-End First-Order `ZF` Goldberg–Schlutzenberg Odd-Rank Reconstruction of $j : V_{\lambda+3} \prec V_{\lambda+3}$, Restriction Injectivity, Inner-Model Generator Collapse, & Suzuki Parameter Cliffs (`VLambdaPlusThreePeriodicityAndInnerModelRigidity.lean`)

## 1. Architectural Milestone & Rung 5 Objective

Goldberg and Schlutzenberg (*Periodicity in the cumulative hierarchy*, J. Eur. Math. Soc. 26 (2024), 2091–2126, `arXiv:2006.01103`) discovered a fundamental period-2 phenomenon in pure choiceless `ZF`: a nontrivial elementary embedding $j : V_\alpha \prec V_\alpha$ is first-order definable from parameters over $(V_\alpha, \in)$ if and only if $\alpha$ is an **odd** ordinal ($\alpha = \eta + 2n + 1$ with $\eta = 0$ or limit $\eta$). At limit $\lambda$, $\lambda + 1$ is odd, $\lambda + 2$ is even ($I_1(\lambda)$ embeddings are undefinable over $V_{\lambda+2}$), and $\lambda + 3$ is **odd again**.

The 18th `first_order_zf/` module [`VLambdaPlusThreePeriodicityAndInnerModelRigidity.lean`](../../../lean/first_order_zf/VLambdaPlusThreePeriodicityAndInnerModelRigidity.lean) (`1,425` lines, full-DAG `leanchecker --fresh` PASS — the **270th Lean 4 module** of the repository) formalizes this odd-rank reconstruction and its inner-model consequences end-to-end over `[ZF V]` and `Bk.ModelsZFAxioms` (**zero `AC`, zero `DC`**), resolving **Rung 5** (`V = L(V_{λ+2})[j ↾ V_{λ+3}] + λ-DC`):

1. **Rank-Preserving Lossless Flat-Graph Coding Inside $V_{\lambda+3}$ (`flatGraph2` & `decodeFlatGraph2`):** Avoids the Kuratowski `op ∅ u` rank overshoot into $V_{\lambda+4}$ by encoding pairs in $V_{\lambda+2} \times V_{\lambda+2}$ as subsets of $V_{\lambda+1}$ via `tagSub` and `flatPair2`, placing $J_2 := \mathrm{flatGraph2}(\lambda, j \upharpoonright V_{\lambda+2}) \in V_{\lambda+3}$ (`Bk.flatGraph2_mem_vRank_succ3`, `Bk.decodeFlatGraph2_flatGraph2`).
2. **Goldberg–Schlutzenberg Two-Step Odd-Rank Pullback Reconstruction (`vLambdaPlusThree_odd_rank_reconstructs_from_vRank_succ2`):** Reconstructs $j(X)$ for **every** $X \in V_{\lambda+3}$ deterministically from $j \upharpoonright V_{\lambda+2}$ (or its single flat-coded element $J_2 \in V_{\lambda+3}$).
3. **Unconditional Restriction Injectivity $V_{\lambda+3} \to V_{\lambda+2}$ & Rung 5 Inner-Model Generator Collapse:** Proves that $j \upharpoonright V_{\lambda+2} = j' \upharpoonright V_{\lambda+2} \implies j = j'$ on all of $V_{\lambda+3}$ (`Bk.vLambdaPlusThree_pi2_restriction_injective`) and collapses the Rung 5 canonical inner-model predicate $L(V_{\lambda+2})[j \upharpoonright V_{\lambda+3}] = L(V_{\lambda+2})[j \upharpoonright V_{\lambda+2}]$ (`Bk.vLambdaPlusThree_inner_model_generator_collapse`).
4. **Suzuki Fixed/Sub-Critical Parameter Undefinability & Kunen/Hartogs Choice Cliffs on $V_{\lambda+3}$:** Proves that **no** $j$-fixed parameter $p_0 \in V_{\lambda+3}$ ($j(p_0) = p_0$) and **no** sub-critical parameter $p_0 \in V_{\kappa_0}$ (including $p_0 = \emptyset$, ruling out parameter-free 0-definability) can define $j$ over $(V_{\lambda+3}, \in)$, while refuting $\mathrm{WO}(V_{\lambda+1})$, $\mathrm{WO}(V_{\lambda+2})$, $\mathrm{WO}(V_{\lambda+3})$, and $\mathrm{TransfiniteTreeDC}(\aleph(V_{\lambda+1}))$.

## 2. Two-Step Odd-Rank Reconstruction Formula (`hatLift` + `pullbackCodeFun`)

Let $\lambda$ be a limit ordinal above $\omega^V$ and $j : V_{\lambda+3} \prec V_{\lambda+3}$. Set $g_* := \mathrm{gStar}(\lambda, j) = \mathrm{graph}(V_\lambda, \mathrm{app}(j)) \in V_{\lambda+1}$.

1. **Step 1 — Continuous Rank-$(\lambda+1)$ Lift (`hatLift`):** For $g, A \in V_{\lambda+1}$,
   $$\mathrm{hatLift}(\lambda, g, A) := \bigcup_{\xi \in \lambda} \mathrm{app}(g, A \cap V_\xi).$$
   Theorem `Bk.vLambdaPlusThree_hatLift_gStar_eq_app` proves $\mathrm{hatLift}(\lambda, g_*, A) = j(A)$ for every $A \in V_{\lambda+1}$, because $A = \bigcup_{\xi \in \lambda} (A \cap V_\xi)$, $j(A \cap V_\xi) = j(A) \cap V_{j(\xi)}$ (via `vPlusThree_fixes_vTable_and_maps_vRank`), and $\xi \subseteq j(\xi) \in \lambda$.
2. **Step 2 — Preimage Pullback Code in $V_{\lambda+2}$ (`pullbackCodeFun`):** For $X \in V_{\lambda+3}$ ($X \subseteq V_{\lambda+2}$) and $y \in V_{\lambda+2}$ ($y \subseteq V_{\lambda+1}$),
   $$\mathrm{pullbackCodeFun}(\lambda, X, y) := \bigl\{g \in V_{\lambda+1} \cap \mathrm{Funcs}(V_\lambda, V_\lambda) : \{A \in V_{\lambda+1} : \mathrm{hatLift}(\lambda, g, A) \in y\} \in X\bigr\} \in V_{\lambda+2}.$$
   By `UP IsVModel` compilation (`Bk.vLambdaPlusThree_pullbackCode_push`), elementarity of $j$ maps $\mathrm{pullbackCodeFun}(\lambda, X, y)$ to $\mathrm{pullbackCodeFun}(\lambda, j(X), j(y))$. Testing $g_* \in j(\mathrm{pullbackCodeFun}(\lambda, X, y))$ substitutes $\mathrm{hatLift}(\lambda, g_*, A) = j(A)$, reducing $\{A \in V_{\lambda+1} : j(A) \in j(y)\}$ to $y$ and yielding:
   $$j(X) \;=\; \bigl\{y \in V_{\lambda+2} : g_* \in \mathrm{app}(\mathrm{decodeFlatGraph2}(\lambda, J_2), \mathrm{pullbackCodeFun}(\lambda, X, y))\bigr\}.$$

## 3. Verified Theorem Ledger (`VLambdaPlusThreePeriodicityAndInnerModelRigidity.lean`)

- `Bk.flatGraph2_mem_vRank_succ3` & `Bk.decodeFlatGraph2_flatGraph2`
- `Bk.vLambdaPlusThree_hatLift_gStar_eq_app` & `Bk.ModelsZFAxioms.vLambdaPlusThree_hatLift_gStar_eq_app`
- `Bk.vLambdaPlusThree_pullbackCode_push`
- `Bk.vLambdaPlusThree_odd_rank_reconstructs_from_vRank_succ2` & `Bk.ModelsZFAxioms.vLambdaPlusThree_odd_rank_reconstructs_from_vRank_succ2`
- `Bk.vLambdaPlusThree_pi2_restriction_injective` & `Bk.ModelsZFAxioms.vLambdaPlusThree_pi2_restriction_injective`
- `Bk.vLambdaPlusThree_inner_model_generator_collapse` & `Bk.ModelsZFAxioms.vLambdaPlusThree_inner_model_generator_collapse`
- `Bk.no_vLambdaPlusThree_fixed_param_definable` & `Bk.ModelsZFAxioms.no_vLambdaPlusThree_fixed_param_definable`
- `Bk.no_vLambdaPlusThree_sub_crit_param_definable` & `Bk.ModelsZFAxioms.no_vLambdaPlusThree_sub_crit_param_definable`
- `Bk.no_vLambdaPlusThree_wellOrder_vRank_succ`, `Bk.no_vLambdaPlusThree_wellOrder_vRank_succ2`, `Bk.no_vLambdaPlusThree_wellOrder_vRank_succ3`, `Bk.no_vLambdaPlusThree_transfiniteTreeDC_hartogs_vRank_succ` (& `Bk.ModelsZFAxioms.*` lifts)
