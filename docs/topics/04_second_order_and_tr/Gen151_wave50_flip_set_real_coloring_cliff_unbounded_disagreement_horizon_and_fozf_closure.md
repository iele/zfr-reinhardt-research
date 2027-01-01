# Wave 50 Gen-151 — Role A Deep-Drill Round 4 (`LW-461`, `v2.46.0-gen151`)

**Campaign 2 Phase 2:** Exact Flip-Set Symmetric-Difference Collision Inclusion, Single-Pair Real Separation ($\chi_s(A_q) \neq \chi_s(q^+(A_q))$), Downward `⊢ False` Cliffs (`SingleFlipPairInvariance`, `RealColoringTR2`), & Unbounded Disagreement Horizon  
**Lean Module:** `lean/standalone_cores/Wave50Gen151Cores.lean` (`namespace Wave50Gen151T1`, prefix `t1_`, standalone zero imports)

## Verification Summary
- `lean -DwarningAsError=true -o Gen151RoleACores.olean Gen151RoleACores.lean`: `COMPILE_EXIT=0`
- `LEAN_PATH=".:$LEAN_PATH" leanchecker Gen151RoleACores`: `CHECKER_EXIT=0`
- `CoreM` `Lean.collectAxioms` audit (`Wave50Gen151T1` prefix): `map1: checked=22, bad=0`, `map2: checked=0, bad=0`, `AUDIT_EXIT=0`
- Non-comment forbidden-token `grep`: `NO_FORBIDDEN_TOKENS`
- Temporary `Gen151RoleACores.olean` and `_audit_gen151.lean` removed after audit.

## Verified Theorems (`Wave50Gen151T1`)
1. **Pure Structural Helpers (Zero Axiom Leakage):**
   - `t1_SymDiff`, `t1_chi`, `t1_le_of_not_lt`, `t1_not_le_of_lt`.
2. **Flip-Set Collision Inclusion & Single-Pair Real Separation:**
   - `t1_flip_collision_iff`: pure ultrafilter algebra from the pointwise flip law $\forall x \in M,\ (x \in B \leftrightarrow x \notin A)$, finite intersection closure, complementation, extensional emptiness, and $\emptyset \notin D$ gives $M \in D \implies (A \in D \leftrightarrow B \notin D)$.
   - `t1_collision_in_symdiff`: every collision coordinate $n$ with `moved q ∈ s n` lies inside $\chi_s(A_q) \triangle \chi_s(q^+(A_q))$.
   - `t1_single_pair_real_separation`: from $\exists n,\ \mathrm{moved}(q) \in s(n)$, yields both $\chi_s(A_q) \triangle \chi_s(q^+(A_q)) \neq \emptyset$ and $\neg(\forall n,\ \chi_s(A_q)(n) \leftrightarrow \chi_s(q^+(A_q))(n))$.
3. **Downward `⊢ False` Cliffs & Unbounded Disagreement Horizon:**
   - `t1_refute_single_flip_pair_invariance`: refutes (`⊢ False`) `∃ q, χ_{s*}(A_q) = χ_{s*}(q^+(A_q))`.
   - `t1_refute_real_coloring_tr2`: refutes (`⊢ False`) `∀ χ : P(κ) → P(ω), ∃ q, χ(A_q) = χ(q^+(A_q))` by specializing to `χ = χ_{s*}`.
   - `t1_disagreement_horizon_ge_N`: for any prefix-$N$-passing $q$ with $\exists n,\ \mathrm{moved}(q) \in s(n)$, there exists $n \ge N$ in $\chi_s(A_q) \triangle \chi_s(q^+(A_q))$.
   - `t1_refute_bounded_disagreement`: refutes any bound $n \le B$ on the symmetric difference for a prefix-$(B+1)$-passing $q$.

## Abstraction Boundary
- **Kernel-verified in Lean 4 (`[]` axioms):** All polymorphic ultrafilter-flip, symmetric-difference inclusion, real-separation, downward-cliff, and unbounded-disagreement theorems hold unconditionally over arbitrary `Ord`, `Emb`, `UF`, `SetObj` satisfying their explicit hypotheses.
- **External `ZF + OneExtendible(κ)` set-theoretic inputs (NOT formalized in Lean):** Pointwise flip law $\forall x \in \mathrm{movedSet}(q, \kappa),\ x \in q^+(A_q) \leftrightarrow x \notin A_q$ for the transfinite diagonal set $A_q$ (`OneExtendibleCliff.lean:1450–1533`); ultrafilter closure properties (`hUFInter`, `hUFCompl`, `hUFNoEmpty`); decidability `hDec` of membership in $D_n$; and `¬ Pass κ s* q` (`OneExtendibleSingleSeqCliff.lean`, `hNoPass`).
- **Deliberate scoping note:** Does NOT assert $\min(\chi_s(A_{q_{M_N}}) \triangle \chi_s(q_{M_N}^+(A_{q_{M_N}}))) \ge N$, since off `movedSet` (on $\mathrm{Fix}_\kappa(q)$) whether $A_q$ and $q^+(A_q)$ agree requires an independent proof; only the airtight lower bound on $\sup(\chi_s(A_q) \triangle \chi_s(q^+(A_q))) \ge N$ (`∃ n ≥ N, ...`) is stated and proved.

## End-to-End First-Order `ZF` Closure (`OneExtendibleFlipSymDiffRealCliff.lean`)
All external set-theoretic hypotheses noted above—specifically fixed-point double inclusion $\mathrm{Fix}_\kappa(q) \subseteq A_q \cap q^+(A_q)$ (`Bk.flipSet_fixed_in_both`), the exact set-level Woodin/Solovay partition $A_q \triangle q^+(A_q) = \mathrm{movedSet}(q, \kappa)$ (`Bk.ModelsZFAxioms.flipSet_symDiff_eq_movedSet`), the ultrafilter Boolean `XOR` homomorphism (`Bk.ultra_symDiff_iff`), the exact $2^{\omega^V}$ real-trace collision identity $\chi_s(A_q) \triangle \chi_s(q^+(A_q)) = \{n \in \omega^V \mid \mathrm{movedSet}(q, \kappa) \in s(n)\} \neq \emptyset$ with Cantor-space prefix agreement below $N$ (`Bk.ModelsZFAxioms.oneExtendible_realTrace_flipSet_symDiff`), and the downward $2^{\omega^V}$-real-coloring refutation cliff $\mathsf{ZF} + \mathrm{OneExtendible}(\kappa) + \mathrm{RealColoringTR2}(\kappa) \vdash \bot$ (`Bk.ModelsZFAxioms.no_1extendible_real_coloring_TR2`)—are now **100% formalized and `leanchecker --fresh`-verified across every first-order model of `ZF`** in [`OneExtendibleFlipSymDiffRealCliff.lean`](../../../lean/extendible_cliff/OneExtendibleFlipSymDiffRealCliff.lean).

