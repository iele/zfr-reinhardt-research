# Wave 37 Gen-86 — Track 1 (`LW-266`, `v1.81.0-gen86`)

**File**: `/working_dir/c_598ce4704bcbf4fe/Gen86Track1Cores.lean`  
**Namespace**: `Wave37Gen86`  
**Lean Version**: `4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)  
**Imports**: Zero (`0`)  
**Axiom Audit**: `AUDIT_SUMMARY: total=33 bad=0 nonPrefixed=0` (transitive DFS across `env.constants.map₁` and `env.constants.map₂`)  
**Checker**: `lean -DwarningAsError=true` exit `0`; `leanchecker Gen86Track1Cores` exit `0`

---

## 1. Mathematical Summary

### Part A — Degree-`1` `P(Ord)` Infinite-Divisibility Collapse & Equivariant `KWP_1` Ghost-Core Expulsion
- Formalized `t1_OrdPowSystem Ord`: well-founded trichotomous irreflexive `(Ord, ltOrd)`, strictly monotone injective `jOrd : Ord → Ord`, elementary `jSet : (Ord → Prop) → (Ord → Prop)` (`jSet S (jOrd α) ↔ S α`), and least-disagreement divisibility propagation `least_disagree_div`.
- **`t1_ord_core_eq_fix`**: Pure `Acc.rec` proof that every infinitely `jOrd`-divisible ordinal is fixed by `jOrd`.
- **`t1_poword_core_eq_fix`**: No infinitely `jSet`-divisible `S : Ord → Prop` can disagree with `jSet S` (otherwise its least disagreement ordinal `α₀` is infinitely `jOrd`-divisible, hence fixed by `jOrd`, contradicting `elem_set`).
- **`t1_kwp1_eq_ghost_expelled`**: For any equivariant `KWP_1` coding `c : U → (Ord → Prop)` (`c (j x) α ↔ jSet (c x) α`) with extensional congruence `jSet_congr`, no infinitely `j`-divisible `x` can have a disagreement ordinal between `c x` and `c (j x)` (`ZFR + UF(ω) + KWP_1^{eq}(CUF_K(λ)) ⊢ False`).

### Part B — Constructive Separation `OP^{eq}(O_U) ∧ ¬KWP_1^{eq}(O_U)` on Bilateral `ℤ`-Orbits
- Defined `t1_Int` (`nonNeg`, `negSucc`), `t1_succInt` (+1), `t1_predInt` (-1), and `t1_ltInt`.
- **`t1_succ_pred_inv`**: Two-sided inverse laws `t1_succInt (t1_predInt z) = z` and `t1_predInt (t1_succInt z) = z`.
- **`t1_int_is_ghost_core`**: `t1_Int = Ghost_∞(t1_succInt)` (every `z` is infinitely `t1_succInt`-divisible via `t1_iter t1_predInt`, while `t1_ltInt z (t1_succInt z)` and `t1_succInt z ≠ z`).
- **`t1_int_op_eq`**: `t1_ltInt` is a verified `t1_succInt`-invariant strict linear order (`OP^{eq}` holds constructively).
- **`t1_orbit_op_eq`**: Transports `OP^{eq}` along any equivariant injection `φ : O → t1_Int` (`φ (j x) = t1_succInt (φ x)`).
- **`t1_op_eq_not_kwp1_eq`**: Explicit zero-axiom witness to `OP^{eq} ⊬ KWP_1^{eq}` on any free bilateral `ℤ`-orbit `O_U` at rank `λ + 2`.

---

## 2. Public Theorem Inventory (8 / 8 `t1_`-Prefixed)

1. `Wave37Gen86.t1_ord_core_eq_fix`
2. `Wave37Gen86.t1_poword_core_eq_fix`
3. `Wave37Gen86.t1_kwp1_eq_ghost_expelled`
4. `Wave37Gen86.t1_succ_pred_inv`
5. `Wave37Gen86.t1_int_is_ghost_core`
6. `Wave37Gen86.t1_int_op_eq`
7. `Wave37Gen86.t1_orbit_op_eq`
8. `Wave37Gen86.t1_op_eq_not_kwp1_eq`

---

## 3. Verification Outputs

- `lean -DwarningAsError=true Gen86Track1Cores.lean` → `lean_exit=0`
- `LEAN_PATH=.audit_build86 leanchecker Gen86Track1Cores` → `leanchecker_exit=0`
- Transitive DFS axiom audit (`env.constants.map₁` + `env.constants.map₂`) → `AUDIT_SUMMARY: total=33 bad=0 nonPrefixed=0`, `audit_exit=0`
- Forbidden-token grep → `0` code hits (header comment lines 11–13 only)
