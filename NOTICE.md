# Third-Party Attribution & Provenance Notice

## Upstream Base Framework (`lean/upstream_berkeley_base/`)

The 39 unmodified Lean 4 files in [`lean/upstream_berkeley_base/`](lean/upstream_berkeley_base/) are verbatim copies of the first-order ZF formalization framework from:

- **Repository:** [`hzyhhzy/large-cardinal-research`](https://github.com/hzyhhzy/large-cardinal-research) (directory `berkeley/lean/`, upstream MIT License)
- **Role in this repository:** Provides the object-level first-order ZF syntax, model theory, Ketonen ultrafilter order, thin-height machinery, and tableau completeness (`Bk.ZFProves` / `Bk.ZFEntails`) imported by our original end-to-end ZF modules in `lean/end2end_zf/`, `lean/wave8_8a/`, and `lean/wave9_9a/`.

All 29 modules in `lean/standalone/` (14), `lean/end2end_zf/` (8), `lean/wave8_8a/` (5), and `lean/wave9_9a/` (2) — totaling 35,729 lines — together with `DEAD_AND_DONE_BLACKLIST.md`, `synthesis/`, `reports/`, and `scripts/` are original research artifacts produced during our autonomous two-ended investigation of `ZF + Reinhardt` (`ZFR`) and `ZF + Rank-Berkeley` (`rBC`).
