# 89th Structural Audit Report (`LW-477` — Wave 51 Gen-156, Role B): Pointwise vs. Amenable `(V_κ, ∈, A)`-Elementarity, Single Fixed-Cut Bypass, & `WO(V_κ)` vs. `Θ(V_κ)` Cardinal Calibration

- **Release:** `v2.51.0-gen156`
- **Zero-Axiom Standalone Formalization:** [`lean/standalone_cores/Wave51Gen156Cores.lean`](../../../../lean/standalone_cores/Wave51Gen156Cores.lean) (`Wave51Gen156T2`, standalone, zero imports, zero `inductive` wrappers, **`[]` zero axioms** across `map₁` & `map₂`, `leanchecker` PASS)
- **First-Order `ZF` Companion Integration:** [`lean/extendible_cliff/OneExtendibleThetaVkEscapeCliff.lean`](../../../../lean/extendible_cliff/OneExtendibleThetaVkEscapeCliff.lean) (`FirstOrderTRAmenable`, `firstOrderTRAmenable_imp_firstOrderTR`, `oneExtendible_trAmenable_fixed_kappa_recovers_subset`, `no_1extendible_trAmenable_vRank_surjection_covers_seeds`, 61-module `leanchecker --fresh` PASS)

## Audit 1 — Pointwise `x ∈ A ↔ q(x) ∈ A` vs. Amenable `∀ X ∈ V_κ, q(X ∩ A) = q(X) ∩ A`

- Bare pointwise invariance (`∀ x ∈ V_κ, x ∈ A ↔ q(x) ∈ A`, i.e., `FirstOrderTR` from `Gen-154`) does **not** constrain `q(X ∩ A)` outside `ran(q)` (e.g., at `z = crit(q) ∈ q(X) \ ran(q)`).
- Formalized constructively in `Wave51Gen156T2` (`qStep x := x + 1` with `crit = 0 ∉ ran(qStep)`):
  - `pointwise_inv_holds`: `∀ x, AAll x = AAll (qStep x)`.
  - `nonamenable_agrees_on_range`: `∀ x, qXNonAmenable (qStep x) = qXAmenable (qStep x)`.
  - `nonamenable_differs_at_crit`: `qXNonAmenable 0 ≠ qXAmenable 0`.
- By contrast, amenable `(V_κ, ∈, A)`-elementarity (`FirstOrderTRAmenable κ`: `∀ X ∈ V_κ, app q (cap X A) = cap (app q X) A`) forces `app q (cap (vRank η) A) = cap (vRank η) A` on every `q`-fixed cut `η`, transfers across `selfLiftFixed κ q n`, and uniquely recovers `app r_M A = cap (vRank κ) (app p A) = A` once `app r_M κ = κ` (`Wave51Gen156T2.amenable_recovers_at_fixed_kappa`).

## Audit 2 — Common Fixed-Cut Homomorphism Bypass vs. Non-Elementary Cut Union

- `selfLiftFixed κ q n = ⋃_{η ∈ qFixedCuts κ q} w_{η, n}` does not require assuming `V_{η_1} ≺ V_{η_2}` across distinct cuts.
- **Clean bypass verified in `OneExtendibleThetaVkEscapeCliff.lean`**: Any 4 parameters `a, b, c, d ∈ V_κ` (plus ordinal `β₀ ∈ κ`) lie inside one common `q`-fixed limit cut `η = limitOrbitCeiling q (succ ξ) ∈ κ`, transferring bounded `UP IsVModel` homomorphisms (`VRankMapM`, `BasicHomMapM`, `TagSliceMapM`, `OntoOrdMapHomM`) directly to `(vRank (succ κ), κ, vRank κ, selfLiftFixed κ q n)` and then across `ep : V_{κ+1} ≺ V_{H+1}` to `(vRank (succ H), H, vRank H, r_n)`.

## Audit 3 — `WO(V_κ)` vs. `Θ(V_κ)` Cardinal Calibration Trap

- Cross-checked against `docs/topics/04_second_order_and_tr/one_extendible_totally_reinhardt_boundaries.md` (Theorems 1–2):
  - In `ZFC` (where `WO(V_κ)` holds and `|V_κ| = κ`, so `Θ(V_κ) = κ^+`), **already at step `n = 1`**, `b_1 = app (kRank κ κ) D_0` can satisfy `b_1 ≥ κ^+ = Θ(V_κ)` while `b_1 < H` (`Wave51Gen156T2.wo_kappa_does_not_bound_b1`).
  - Furthermore, an arbitrary non-surjective map `g : ω^V → H` (`ω^V ⊆ V_κ`, namely `oneExtSeed κ p` itself!) always covers `{b_i | i ∈ ω^V}` because its range skips ordinals and has small order-type; full ordinal surjectivity `f : W ↠ γ` (`W ⊆ V_κ`, i.e., `sup_i (succ b_i) < Θ(V_κ)`) is what pins the uncollapsed ordinal `b_i` via `IsOntoOrdMap`.
- **Verdict**: `ModelsZFAxioms.no_1extendible_trAmenable_vRank_surjection_covers_seeds` (`sup_{i ∈ ω^V} (succ b_i) ≥ Θ(V_κ)`) is unconditionally true and sharp in pure `ZF`; claiming `sup_i b_i < Θ(V_κ)` from `WO(V_κ)` is refuted as a cardinal-level bug.
