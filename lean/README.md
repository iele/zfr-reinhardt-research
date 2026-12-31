# Lean 4 Formalization Suite

All formalizations target **Lean 4.33.1+** (pure core Lean, **zero Mathlib dependencies**, **zero `sorry`**, **zero custom axioms** beyond standard Lean metatheory `propext`, `Classical.choice`, `Quot.sound`).

## Directory Layout

| Directory | Files | Lines | Mathematical Scope |
| :--- | ---: | ---: | :--- |
| `first_order_zf/` | 14 | 11,656 | End-to-end first-order `ZF` theorems built directly over `Bk.ModelsZFAxioms`: least rank-Berkeley universal floor and unconditional $\operatorname{cf}(\lambda_{\min}) = \omega$ (`LeastRankBerkeley`), post-P4 zero set-fixed embedding subsets and unconditional empty $\omega$-preimage core $Y_\infty = \emptyset$ with strict infinite descent (`LeastRankBerkeleyPostP4`), P4(a) band cofinality and iterated critical-point pushforward chains (`LeastRankBerkeleyP4Cofinal`), universal non-fixity and strict $\omega^V$-aperiodicity of same-critical-point internal witnesses (`LeastRankBerkeleyNoFixedWitness`), first-crossing `TwinSeries`-free pure-P4(a) $\omega^V$-aperiodicity (`LeastRankBerkeleyFirstCrossing`), choice-free cofinal-critical-point synthesis via $k_*$-fold self-application (`LeastRankBerkeleySelfAppCofinal`), `Ord^ω`-proto-Berkeley (`OrdOmegaProtoBerkeley`), coarse-Berkeley (`CoarseBerkeleyNoGo`), commuting-witness no-go (`CommutingEmbeddingsNoGo`), boundary & rank-preservation infrastructure (`ReinhardtBoundary`, `VHierarchy`, `InternalDef`, `ElemPreserves`, `ElemPreserves2`). |
| `extendible_cliff/` | 5 | 6,049 | End-to-end first-order `ZF` formalization of the sharp $V_{\kappa+1}$ vs. $V_{\kappa+2}$ cliff at every 1-extendible cardinal and downward reflection barriers (`DownwardBarrierCore`, `VRankEmbeddings`, `VModelDefinability`, `OneExtendibleCliff`, `VerifyExtendibleCliff`). |
| `proto_berkeley_cliff/` | 8 | 9,594 | End-to-end first-order `ZF` refutations of infinite-overlap countable-ordinal rank embeddings `InfiniteOverlapCountableOrd` (`InfiniteOverlapCountableOrd`), unbounded-exception cofinal-window predicate preservation `CofinalWindowPredCountableOrd` (`CofinalWindowPredCountableOrd`), infinite-exception tail-cutoff predicate preservation `TailPredRankBerkeleyCountableOrd` (`TailPredCountableOrd`), `BoundedCofinalFixCountableOrd` and $x \in \mathrm{gPair}(\mathrm{succ}(x), y)$ (`StrictMonoGpair`), $\mathrm{CofinalFixCountableOrd}(\delta)$ (`CofinalFixCountableOrd`), $\mathsf{BCP}_{\mathrm{rank}}([\mathrm{Ord}]^\omega)$ and its atomic-predicate strengthening (`CountableOrdBCP`), plus $L_\omega(A)$-, $V_\omega(A)$-, and $V_\alpha(A)$-proto-Berkeley strengthenings (`ProtoBerkeleyCore`, `VerifyProtoBerkeley`). |
| `standalone_cores/` | 33 | 27,625 | Zero-import pure-`ZF` algebraic, combinatorial, determinacy, forcing, and inner-model cores (`ChoicelessAlgebraicCores`, `Wave37Gen6Cores`, `Wave37Gen7Cores`, `Wave37Gen8Cores`, `Wave37Gen9Cores`, `Wave37Gen10Cores`, `Wave37Gen11Cores`, `Wave37Gen12Cores`, `Wave37Gen13Cores`, `Wave37Gen14Cores`, `Wave37Gen15Cores`, `Wave37Gen16Cores`, `Wave37Gen17Cores`, `Wave37Gen18Cores`, `Wave37Gen19Cores`, `Wave37Gen20Cores`, `Wave37Gen21Cores`, `Wave37Gen22Cores`, `Wave37Gen23Cores`, `ReinhardtFrontier`, `ReinhardtRoutes`, `ConsistencyWindowCores`, `DeltaApproxCores`, `GamesDeterminacyCores`, `ForcingLiftingCores`, `CategoryGraphCores`, `DeterminacyHODCores`, `SingularSuccessorCores`, `UltrapowerFactorizationCores`, `AlmostExtendibleCores`, `LaverIterationCores`, `ReverseForcingBaireCores`, `NonstandardCompactnessCores`). |
| `upstream_berkeley_base/` | 39 | 6,313 | Verbatim MIT-licensed upstream base framework from [`hzyhhzy/large-cardinal-research`](https://github.com/hzyhhzy/large-cardinal-research) (`berkeley/lean/`). See [`../NOTICE.md`](../NOTICE.md). |

**Total:** **176 original modules (176,558 lines)** + **39 untouched upstream modules (6,313 lines)** = **215 modules (182,871 lines)**.

## Reproducible Verification

Requires Python 3.9+ and Lean 4 (`lean` and `leanchecker` on `PATH`, or via `LEAN=/path/to/lean LEANCHECKER=/path/to/leanchecker`):

```bash
# Build all modules with -DwarningAsError=true and run kernel axiom audit
python3 lean/verify.py

# Full build + axiom audit + fresh kernel replay via `leanchecker --fresh`
python3 lean/verify.py --replay
```
