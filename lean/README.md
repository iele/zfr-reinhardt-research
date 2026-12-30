# Lean 4.33.1 Formalization Suite

All formalizations target **Lean 4.33.1** (pure core Lean, **zero Mathlib dependencies**, **zero `sorry`**, **zero custom axioms** beyond standard Lean metatheory `propext`, `Classical.choice`, `Quot.sound`).

## Directory Layout

| Directory | Files | Lines | Mathematical Scope |
| :--- | ---: | ---: | :--- |
| `first_order_zf/` | 9 | 9,926 | End-to-end first-order `ZF` theorems built directly over `Bk.ModelsZFAxioms`: least rank-Berkeley universal floor and unconditional $\operatorname{cf}(\lambda_{\min}) = \omega$ (`LeastRankBerkeley`), `Ord^ω`-proto-Berkeley (`OrdOmegaProtoBerkeley`), coarse-Berkeley (`CoarseBerkeleyNoGo`), commuting-witness no-go (`CommutingEmbeddingsNoGo`), boundary & rank-preservation infrastructure (`ReinhardtBoundary`, `VHierarchy`, `InternalDef`, `ElemPreserves`, `ElemPreserves2`). |
| `extendible_cliff/` | 5 | 6,049 | End-to-end first-order `ZF` formalization of the sharp $V_{\kappa+1}$ vs. $V_{\kappa+2}$ cliff at every 1-extendible cardinal and downward reflection barriers (`DownwardBarrierCore`, `VRankEmbeddings`, `VModelDefinability`, `OneExtendibleCliff`, `VerifyExtendibleCliff`). |
| `proto_berkeley_cliff/` | 3 | 5,574 | End-to-end first-order `ZF` refutations of $\mathsf{BCP}_{\mathrm{rank}}([\mathrm{Ord}]^\omega)$ and its atomic-predicate strengthening (`CountableOrdBCP`), plus $L_\omega(A)$-, $V_\omega(A)$-, and $V_\alpha(A)$-proto-Berkeley strengthenings (`ProtoBerkeleyCore`, `VerifyProtoBerkeley`). |
| `standalone_cores/` | 15 | 18,216 | Zero-import pure-`ZF` algebraic, combinatorial, determinacy, forcing, and inner-model cores (`ChoicelessAlgebraicCores`, `ReinhardtFrontier`, `ReinhardtRoutes`, `ConsistencyWindowCores`, `DeltaApproxCores`, `GamesDeterminacyCores`, `ForcingLiftingCores`, `CategoryGraphCores`, `DeterminacyHODCores`, `SingularSuccessorCores`, `UltrapowerFactorizationCores`, `AlmostExtendibleCores`, `LaverIterationCores`, `ReverseForcingBaireCores`, `NonstandardCompactnessCores`). |
| `upstream_berkeley_base/` | 39 | 6,313 | Verbatim MIT-licensed upstream base framework from [`hzyhhzy/large-cardinal-research`](https://github.com/hzyhhzy/large-cardinal-research) (`berkeley/lean/`). See [`../NOTICE.md`](../NOTICE.md). |

**Total:** **32 original modules (39,765 lines)** + **39 untouched upstream modules (6,313 lines)** = **71 modules (46,078 lines)**.

## Reproducible Verification

Requires Python 3.9+ and Lean 4.33.1 (`lean` and `leanchecker` on `PATH`, or via `LEAN=/path/to/lean LEANCHECKER=/path/to/leanchecker`):

```bash
# Build all 71 modules with -DwarningAsError=true and run kernel axiom audit
python3 lean/verify.py

# Full build + axiom audit + fresh kernel replay via `leanchecker --fresh`
python3 lean/verify.py --replay
```
