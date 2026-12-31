# Third-Party Attribution & Provenance Notice

## Upstream Base Framework (`lean/upstream_berkeley_base/`)

The 39 unmodified Lean 4 files in [`lean/upstream_berkeley_base/`](lean/upstream_berkeley_base/) (6,313 lines) are verbatim copies of the first-order ZF formalization framework from:

- **Repository:** [`hzyhhzy/large-cardinal-research`](https://github.com/hzyhhzy/large-cardinal-research) (directory `berkeley/lean/`, upstream MIT License)
- **Role in this repository:** Provides the object-level first-order ZF syntax, model theory, Ketonen ultrafilter order, thin-height machinery, and tableau completeness (`Bk.ZFProves` / `Bk.ZFEntails`) imported by our original end-to-end first-order ZF modules in `lean/first_order_zf/`, `lean/extendible_cliff/`, and `lean/proto_berkeley_cliff/`.

## Original Contributions

All **176 original Lean 4.33.1 modules** in `lean/first_order_zf/` (14 modules, 11,656 lines), `lean/extendible_cliff/` (5 modules, 6,049 lines), `lean/proto_berkeley_cliff/` (8 modules, 9,594 lines), and `lean/standalone_cores/` (149 modules, 149,259 lines) — totaling **176,558 lines** — together with `lean/verify.py`, `docs/` (577 research notes, overview catalogs, and chapter guides), and `scripts/` are original research and formalization artifacts released under the MIT License (see [`LICENSE`](LICENSE)).
