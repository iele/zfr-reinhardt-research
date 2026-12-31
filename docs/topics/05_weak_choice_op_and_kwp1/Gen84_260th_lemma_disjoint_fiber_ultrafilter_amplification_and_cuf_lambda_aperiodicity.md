# Wave 37 Gen-84 — Track 1 (`LW-260`, `v1.79.0-gen84`)

**File**: `/working_dir/c_598ce4704bcbf4fe/Gen84Track1Cores.lean`  
**Namespace**: `Wave37Gen84`  
**Lean Version**: `4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)  
**Imports**: Zero (`0`)  
**Axiom Audit**: `AUDIT_SUMMARY: total=55 bad=0 nonPrefixed=0` (transitive DFS across `env.constants.map₁` and `env.constants.map₂`)  
**Checker**: `lean -DwarningAsError=true` exit `0`; `leanchecker Gen84Track1Cores` exit `0`

---

## 1. Mathematical Summary

### Part A — Universal Disjoint-Fiber Ultrafilter Amplification `UF(ω) → (P(λ) ↪ NPUF(P(λ)))`
- Over any non-principal ultrafilter `U0 : t1_NatNPUF` on `Nat` (killing bounded subsets and subsingletons) and any type `Z`, the vertical fiber pushforward `t1_fiberPush U0 z : t1_GenNPUF (Nat × Z)` satisfies:
  - **`t1_fiberPush_kills_bounded`**: Kills every `Nat`-bounded subset (and hence every singleton `{(n₀, z₀)}`).
  - **`t1_fiberPush_injective`**: For `z₁ ≠ z₂`, the fiber `p.2 = z₁` separates `U_{z₁}` from `U_{z₂}`, giving `Z ↪ NPUF(Nat × Z)` with zero Choice.
- Using the ordinal-split model `λ ≅ ω ⊔ λ` (`t1_Sum Nat α`):
  - **`t1_encPair_injective`**: `t1_encPair n S : t1_Sum Nat α → Bool` encodes `ω × P(λ) ↪ P(λ)` injectively.
  - **`t1_powPush_injective`**: Pushing `U0` forward along `n ↦ t1_encPair n S` yields `t1_powPush U0 S : t1_GenNPUF (t1_Sum Nat α → Bool)` separating any `S₁, S₂` with `∃ x, S₁ x ≠ S₂ x`, establishing `UF(ω) → (P(λ) ↪ NPUF(P(λ)))` (and analogously on `κ_0`).
  - **`t1_zfr_uf_dc_refute`**: Head-on backward-contradiction schema deriving `False` from `U0` plus any `ℵ(NPUF)-DC` collapse hypothesis ruling out `P(λ) ↪ NPUF(P(λ))` (`ZFR + UF(ω) + ℵ(NPUF(P(λ)))-DC ⊢ False` and `ZF_2 + SR(κ_0) + UF(ω) + ℵ(NPUF(P(κ_0)))-DC ⊢ False`, hence also under `BPI`).

### Part B — 5-Line Alternating Critical-Band Aperiodicity of Every `W ∈ CUF(λ)`
- Modeled `λ = [0, κ_0) ⊔ ⨆_{m < ω} [κ_m, κ_{m+1})` via `t1_LamOrd α` (`belowCrit`, `inBand`), with cofinal tails `t1_tailFrom r` and alternating critical-band blocks `t1_bandBlock k` driven by the `Nat.mod`-free countdown predicate `t1_block2q k`.
- **`t1_bandBlock_compl_on_tail`**: On `t1_tailFrom (k + 1)`, `t1_jSet (k + 1) (t1_bandBlock k)` and `t1_bandBlock k` are exact pointwise complements.
- **`t1_cuf_shift_flip`**: `t1_cufMem sys W (t1_bandBlock k) ↔ ¬ t1_cufMem sys (t1_cufJ sys (k + 1) W) (t1_bandBlock k)`.
- **`t1_cuf_aperiodic`**: `∀ m < n, ¬ (∀ A, mem (j^m W) A ↔ mem (j^n W) A)` for every `W ∈ CUF(λ)` (by applying `t1_cuf_shift_flip d (j^m W)` with `n = m + d + 1`).

---

## 2. Public Theorem Inventory (8 / 8 `t1_`-Prefixed)

1. `Wave37Gen84.t1_fiberPush_kills_bounded`
2. `Wave37Gen84.t1_fiberPush_injective`
3. `Wave37Gen84.t1_encPair_injective`
4. `Wave37Gen84.t1_powPush_injective`
5. `Wave37Gen84.t1_zfr_uf_dc_refute`
6. `Wave37Gen84.t1_bandBlock_compl_on_tail`
7. `Wave37Gen84.t1_cuf_shift_flip`
8. `Wave37Gen84.t1_cuf_aperiodic`

---

## 3. Verification Outputs

- `lean -DwarningAsError=true Gen84Track1Cores.lean` → `lean_exit=0`
- `LEAN_PATH=.audit_build84 leanchecker Gen84Track1Cores` → `leanchecker_exit=0`
- Transitive DFS axiom audit (`env.constants.map₁` + `env.constants.map₂`) → `AUDIT_SUMMARY: total=55 bad=0 nonPrefixed=0`, `audit_exit=0`
- Forbidden-token grep → `0` code hits (header comment lines 11–13 only)
