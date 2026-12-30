# Lean 4.33.1 Formalization Suite

All formalizations target **Lean 4.33.1** (pure core Lean, **zero Mathlib dependencies**, **zero `sorry`**, **zero custom axioms** beyond standard Lean metatheory `propext`, `Classical.choice`, `Quot.sound`).

## Directory Layout

| Directory | Files | Lines | Description |
| :--- | ---: | ---: | :--- |
| `standalone/` | 15 | 18,216 | Self-contained zero-import Lean 4.33.1 core formalizations across Waves 2–10 & Wave 37 distillation (`ReinhardtFrontier`, `ReinhardtRoutes`, `ConsistencyWindow6B`, `W4ACores`, `X1–X3Cores`, `Wave8B/CCores`, `Wave9B/CCores`, `Wave10A/B/CCores`, **`DistilledWave37Cores`**). |
| `end2end_zf/` | 9 | 9,926 | Original end-to-end first-order `ZF` modules built over `Bk.ModelsZFAxioms` (`ReinhardtBoundary`, `VHierarchy`, `InternalDef`, `ElemPreserves`, `ElemPreserves2`, `OrdOmegaR4_1`, `CoarseBerkeley4B1`, `CommutingNoGo6A`, **`LeastRankBerkeley`**). |
| `wave8_8a/` | 5 | 6,049 | Wave 8-A end-to-end first-order `ZF` downward-barrier & Cliff-1 formalization (`DownwardCore8A`, `VRankEmb8A`, `VModelDef8A`, `Cliff1Ext8A`, `Verify8A`). |
| `wave9_9a/` | 3 | 5,574 | Wave 9-A & Route T1 end-to-end first-order `ZF` refutations (`Wave9ACore`, `Verify9A`, **`CountableOrdBCP`** — refuting $\mathsf{BCP}_{\mathrm{rank}}([\mathrm{Ord}]^\omega)$ and atomic-predicate countable-ordinal rank-Berkeley). |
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
