# Wave 37 Gen-84 — Track 3 (`LW-262`, `v1.79.0-gen84`): Formalization & Audit Note

**Formalization file**: `Gen84Track3Cores.lean` (namespace `Wave37Gen84`, zero imports, all declarations `t3_`-prefixed)  
**Toolchain**: Lean 4 `v4.36.0` (`/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/`)

## Mathematical Results (`LW-262`)

1. **Constructive Disjoint-Fiber Encoding `P(λ_0) ↪ NPUF(P(λ_0))` & Zero-`UA` Refutation (`t3_encFiber_inj`, `t3_pushFiber_is_npuf`, `t3_uf_omega_inj_npuf_pow`, `t3_zero_ua_refutation_rBC`, `t3_zero_ua_bpi_refutation_rBC`)**
   - Models `λ_0 ≅ ω ⊔ λ_0` via `t3_Sum Nat OrdL0` with `t3_encFiber n S : t3_Sum Nat OrdL0 → Bool` (`inl m => Nat.beq m n`, `inr α => S α`).
   - `t3_encFiber_inj`: joint injectivity in both `n` and `S`.
   - `t3_pushFiber_is_npuf`: pushing any finite-list-killing `U0 ∈ NPUF(Nat)` forward along `n ↦ t3_encFiber n S` yields `t3_IsNPUFOn (t3_Sum Nat OrdL0 → Bool)`. Finite-list killing is proved constructively via `t3_npuf_kills_list_of_subsingletons`: by induction on `ts`, each `T ∈ ts` matches `t3_encFiber n S` for at most one `n`, and `U0` kills every subsingleton (`t3_npuf_kills_subsingleton_imp`) without `Classical`.
   - `t3_uf_omega_inj_npuf_pow`: the vertical fiber `fun T => ∀ β, T (inr β) = S₁ β` lies in `U_{S₁}` and fails in `U_{S₂}` whenever `S₁ α ≠ S₂ α`, establishing `UF(ω) → (P(λ_0) ↪ NPUF(P(λ_0)))` with zero Choice.
   - `t3_zero_ua_refutation_rBC` & `t3_zero_ua_bpi_refutation_rBC`: zero-`UA` pullback refutations of `WO(NPUF(P(λ_0)))` and `ℵ(NPUF(P(λ_0)))-DC` in `ZF + rBC(λ_0) + UF(ω)` and `ZF + rBC(λ_0) + BPI`.

2. **Zero-`DC` `rBC(λ_0)` Support-Floor Erasure Duality & Free Bilateral `ℤ`-Orbit (`t3_unshift1_inverts_shift1`, `t3_erasure_duality_corona_vs_bilateral_orbit`, `t3_bilateral_z_orbit_free`)**
   - `t3_unshift1_inverts_shift1`: on `NPUF(K_h)`, `t3_unshift1` (pullback along `Nat.pred`) preserves `t3_IsNPUFNat` and is a two-sided inverse to `t3_shift1` (pullback along `Nat.succ`) modulo `t3_ufEq`.
   - `t3_erasure_duality_corona_vs_bilateral_orbit`: domain-restricted `U ∈ NPUF(K_h)` has `⋃ U = K_h` and satisfies `InRan U → False` (`U ∉ ran(h)` from `κ 0 ∉ ran(h)`), while its `λ_0`-superset extension `Φ_{K_h}(U) = t3_extUF U` satisfies `∀ d, ∃ W_d ∈ NPUF(K_h), t3_iterHUF h_rest d (t3_extUF W_d) ≡ t3_extUF U` (`Φ_{K_h}(U) ∈ ⋂_{d<ω} ran(h^d)`).
   - `t3_bilateral_z_orbit_free`: using zero-`Nat.mod` countdown `2(k+1)`-block parity (`t3_blockParity k`), all forward iterates `t3_iterShift1 m U` and `t3_iterShift1 n U` with `m < n` are strictly distinct modulo `t3_ufEq`.

## Verification Summary

| Check | Command / Scope | Result |
|---|---|---|
| Strict compile | `lean -DwarningAsError=true -o Gen84Track3Cores.olean Gen84Track3Cores.lean` | Exit `0`, zero warnings |
| Kernel check | `leanchecker Gen84Track3Cores` (with `$LEAN_BIN` on `PATH`) | Exit `0` |
| Axiom & prefix audit | `Lean.collectAxioms` over both `env.constants.map₁` and `env.constants.map₂` | `total=115 bad=0 unprefixed=0` (`[]` on every declaration) |

## Public Theorems (All `t3_`-prefixed)

1. `Wave37Gen84.t3_encFiber_inj`
2. `Wave37Gen84.t3_pushFiber_is_npuf`
3. `Wave37Gen84.t3_uf_omega_inj_npuf_pow`
4. `Wave37Gen84.t3_zero_ua_refutation_rBC`
5. `Wave37Gen84.t3_zero_ua_bpi_refutation_rBC`
6. `Wave37Gen84.t3_unshift1_inverts_shift1`
7. `Wave37Gen84.t3_erasure_duality_corona_vs_bilateral_orbit`
8. `Wave37Gen84.t3_bilateral_z_orbit_free`

## Hygiene Notes

- Zero imports; `set_option genInjectivity false in` immediately above both `inductive` declarations (`t3_Sum`, `t3_Mem`).
- Zero uses of `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `Nat.add_sub_cancel`, `Nat.mod`, `Nat.right_distrib`, `Nat.le_step`, `rw` on `Iff`, `#print axioms`, or multi-constructor wildcard matches.
