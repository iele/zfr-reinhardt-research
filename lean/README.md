# Lean 4.33.1 Formalization Suite

All formalizations target **Lean 4.33.1** (pure core Lean, **zero Mathlib dependencies**, **zero `sorry`**, **zero custom axioms** beyond standard Lean metatheory `propext`, `Classical.choice`, `Quot.sound`).

## Directory Layout

| Directory | Files | Lines | Description |
| :--- | ---: | ---: | :--- |
| `standalone/` | 14 | 16,849 | Self-contained zero-import Lean 4.33.1 core formalizations across Waves 2–10 (`ReinhardtFrontier`, `ReinhardtRoutes`, `ConsistencyWindow6B`, `W4ACores`, `X1–X3Cores`, `Wave8B/CCores`, `Wave9B/CCores`, `Wave10A/B/CCores`). |
| `end2end_zf/` | 8 | 7,639 | Original end-to-end first-order `ZF` modules built over `Bk.ModelsZFAxioms` (`ReinhardtBoundary`, `VHierarchy`, `InternalDef`, `ElemPreserves`, `ElemPreserves2`, `OrdOmegaR4_1`, `CoarseBerkeley4B1`, `CommutingNoGo6A`). |
| `wave8_8a/` | 5 | 6,049 | Wave 8-A end-to-end first-order `ZF` downward-barrier & Cliff-1 formalization (`DownwardCore8A`, `VRankEmb8A`, `VModelDef8A`, `Cliff1Ext8A`, `Verify8A`). |
| `wave9_9a/` | 2 | 4,511 | Wave 9-A end-to-end first-order `ZF` `L_ω(A)` / `V_ω(A)` / `V_α(A)`-proto-Berkeley refutation (`Wave9ACore`, `Verify9A`). |
| `upstream_berkeley_base/` | 39 | — | Verbatim MIT-licensed upstream base framework from [`hzyhhzy/large-cardinal-research`](https://github.com/hzyhhzy/large-cardinal-research) (`berkeley/lean/`). See [`../NOTICE.md`](../NOTICE.md). |

## Reproducible Verification

Requires Python 3.9+ and Lean 4.33.1 (`lean` and `leanchecker` on `PATH`, or via `LEAN=/path/to/lean LEANCHECKER=/path/to/leanchecker`):

```bash
# Build all 68 modules with -DwarningAsError=true and run kernel axiom audit
python3 lean/verify.py

# Full build + axiom audit + fresh kernel replay via `leanchecker --fresh`
python3 lean/verify.py --replay
```
