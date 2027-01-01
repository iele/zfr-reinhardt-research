# Third-Party Attribution & Provenance Notice

## Upstream Base Framework (`lean/upstream_berkeley_base/`)

The 39 unmodified Lean 4 files in [`lean/upstream_berkeley_base/`](lean/upstream_berkeley_base/) (6,313 lines) are verbatim copies of the first-order ZF formalization framework from:

- **Repository:** [`hzyhhzy/large-cardinal-research`](https://github.com/hzyhhzy/large-cardinal-research) (directory `berkeley/lean/`, upstream MIT License)
- **Role in this repository:** Provides the object-level first-order ZF syntax, model theory, Ketonen ultrafilter order, thin-height machinery, and tableau completeness (`Bk.ZFProves` / `Bk.ZFEntails`) imported by our original end-to-end first-order ZF modules in `lean/first_order_zf/`, `lean/extendible_cliff/`, and `lean/proto_berkeley_cliff/`.

## Original Contributions

All **401 original Lean 4.33.1 modules** in `lean/first_order_zf/` (29 modules, 26,328 lines), `lean/extendible_cliff/` (111 modules, 121,932 lines), `lean/proto_berkeley_cliff/` (11 modules, 12,320 lines), and `lean/standalone_cores/` (250 modules, 202,676 lines) — totaling **363,256 lines** — together with `lean/verify.py`, `docs/` (910 research notes, overview catalogs, and chapter guides), and `scripts/` are original research and formalization artifacts released under the MIT License (see [`LICENSE`](LICENSE)).
