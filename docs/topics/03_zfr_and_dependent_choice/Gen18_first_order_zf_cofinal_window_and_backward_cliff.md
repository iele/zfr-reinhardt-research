# Wave 37 Gen-18 (Track 1 / `LW-62`): End-to-End First-Order `ZF` Unbounded-Exception Cofinal-Window Refutation & One-Way Backward Window Calibration

## 1. End-to-End First-Order `ZF` Refutation (`CofinalWindowPredCountableOrd.lean`)

Building on `TailPredCountableOrd.lean` (`LW-59`) and `CofinalFixCountableOrd.lean` (`LW-53`), `CofinalWindowPredCountableOrd.lean` (790 lines, `lean -DwarningAsError=true` and `leanchecker --fresh` exit `0`, `[propext, Classical.choice, Quot.sound]` only) defines `CofinalWindowPredCountableOrd δ` purely via internal `omegaRec` block addition `muBlock M` (requiring zero general ordinal multiplication) and proves `Bk.ModelsZFAxioms.no_cofinalWindowPredCountableOrd`:

- **Principle refuted across all first-order models of `ZF`:** Exceptions to $y \in A \iff q(y) \in A$ are permitted **cofinally all the way up to $\sup(A)$**; preservation is required solely on cofinally many half-open double-block windows $W_k = [\mathrm{muBlock}(M, 2k),\, \mathrm{muBlock}(M, 2k+2))$.
- **Master pair-fixing lemma (`Bk.runSet_window_pair_fixed`):** On each clean double-block window $W_k$, both run-heads $\alpha(2k) = \mathrm{muBlock}(M, 2k)$ (limit ordinal) and $\alpha(2k+1) = \mathrm{muBlock}(M, 2k+1) + \beta_k$ (whose predecessor, when successor, and entire finite run lie strictly inside $W_k$) are fixed by $q$, pinning $q(M) = M$ and $q(\beta_k) = \beta_k$ cofinally often (`evenOdd_cofinal_fix`) and unwinding `betaVal` downward to detonate $\bot$.

## 2. Zero-Axiom (`[]`) One-Way & Shifted-Predicate Calibration (`Wave37Gen18Cores.lean` Section 1)

1. **Forward-only preservation ($y \in A \implies q(y) \in A$) does NOT force fixed points (`forward_only_forces_le_index`, `forward_only_shift_countermodel`):** Forward preservation prevents run compression ($m < n$) so $n \le m$, but the strict shift $n \mapsto n + 1$ satisfies global forward run-preservation with zero fixed points.
2. **Shifted preservation ($y \in A \iff q(y) \in q(A)$) is universal under elementarity:** Holds globally for every $q : V_\tau \prec V_\tau$ (hence consistent with `ZFR` and `ZFC + I_0(\lambda)`).
3. **Backward-only window preservation ($\forall y \in W_k,\, q(y) \in A \implies y \in A$) + run-head hits ($q(\alpha_n) \in A$) detonates $\bot$ (`backward_only_rules_out_interior`, `backward_only_same_index`, `backward_only_cofinal_window_detonation`):** Ordinal non-decreasingness $x \le q(x)$ already supplies $n \le m$ without forward preservation on $\alpha_n + r$ ($r \ge 1$), while backward preservation at predecessor $u \in W_k$ and endpoint $\alpha_n + (n+1) \in W_k$ forces $m = n$, pins $M$ and cofinally many $\beta_k$, and refutes the configuration in 0 axioms (`[]`).
