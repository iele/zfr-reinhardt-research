# Gen-177 (`LW-539`, Track IV SEAL): Pure-`ZF` Reverse-Calibration of `NoBerkeley`'s Exact Minimal Axiom Threshold (`TwoMapsMinimalThresholdCalibration.lean`)

- **Module**: [`lean/proto_berkeley_cliff/TwoMapsMinimalThresholdCalibration.lean`](../../../lean/proto_berkeley_cliff/TwoMapsMinimalThresholdCalibration.lean) (`205` lines, 11th `proto_berkeley_cliff/` module; `-DwarningAsError=true`, `10/10` public theorems strictly `[propext, Classical.choice, Quot.sound]`, full-DAG `leanchecker --fresh` PASS)
- **Main Verified Theorems (`Bk.ModelsZFAxioms`)**:
  - `no_twoTargetExt_boundedTwinFilterPassing` (`⊢ False`): refutes even localized `BoundedTwinFilterPassingIntI3 δ` ($\delta \subseteq \kappa$) under `TwoTargetExt`.
  - `no_berkeley_minimal_threshold_hierarchy`: unifies the full 4-level pure-`ZF` implication & refutation hierarchy under `TwoTargetExt`: `FilterPassingIntI3 → ListPassingIntI3 → TwinFilterPassingIntI3 → False` and `BoundedTwinFilterPassingIntI3 δ → TwinFilterPassingIntI3 → False`.
  - `no_twoTargetExt_with_global_listPassing_or_filterPassing`: unbounded 1-extendible targets + one closed-rank `d` refute all four principles simultaneously in pure `ZF`.
