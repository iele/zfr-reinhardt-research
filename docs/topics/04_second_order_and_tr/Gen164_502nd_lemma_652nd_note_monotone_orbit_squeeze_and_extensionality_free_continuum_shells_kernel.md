# Wave 54 Gen-164 (`v2.59.0-gen164`, Role C — `LW-502`, 652nd Research Document): Strictly Zero-Axiom Monotone Seed-Orbit Squeeze, Choice-Free Orbit Injectivity (`Nat ↪ P`), & Extensionality-Free Disjoint-Shell Continuum Injection (`P(Nat) ↪ P(P)`)

## 1. Scope & Zero-Axiom Constructive Architecture

This note documents the standalone, zero-import, zero-wrapper-`inductive`, strictly zero-axiom (`[]` across 100% of declarations, including zero `Quot.sound`, zero `propext`, zero `funext`, and zero `Classical.choice`) constructive kernel `Wave54Gen164T3` in [`lean/standalone_cores/Wave54Gen164Cores.lean`](../../../lean/standalone_cores/Wave54Gen164Cores.lean), backing the end-to-end first-order `ZF` theorems of [`OneExtendibleAperiodicOrbitAndDedekindInfinitude.lean`](../../../lean/extendible_cliff/OneExtendibleAperiodicOrbitAndDedekindInfinitude.lean) (`LW-500`).

## 2. Proved Zero-Axiom Theorems (`[]`)

1. **Subtraction-Free Monotone Seed-Orbit Squeeze (`t3_monotone_seed_orbit_squeeze`):**
   Given an orbit `orb : Nat → P` (`orb 0 = p0`, `orb (m + 1) = stepP (orb m)`), seed extractor `seed : P → Nat → Nat`, and inflationary ordinal endomorphism `sOrd : Nat → Nat` (`∀ x, x ≤ sOrd x`) satisfying covariance `seed (stepP p) i = sOrd (seed p i)`:
   - For all `i : Nat` and `a ≤ b`, `seed (orb a) i ≤ seed (orb b) i` (by direct induction on `Nat.le` with zero subtraction);
   - Whenever `orb m = orb n` for `m < n` (`m + 1 ≤ n`), squeezing
     $$\mathrm{seed}(\mathrm{orb}(m), i) \;\le\; \mathrm{sOrd}(\mathrm{seed}(\mathrm{orb}(m), i)) = \mathrm{seed}(\mathrm{orb}(m+1), i) \;\le\; \mathrm{seed}(\mathrm{orb}(n), i) = \mathrm{seed}(\mathrm{orb}(m), i)$$
     forces `∀ i : Nat, sOrd (seed (orb m) i) = seed (orb m) i`.
2. **Strict Orbit Injectivity / Choice-Free Dedekind-Infinitude (`t3_witness_orbit_strictly_injective`):**
   If no point along the orbit can have all seeds fixed by `sOrd` (`∀ m, ¬ ∀ i, sOrd (seed (orb m) i) = seed (orb m) i`), then `Nat.lt_trichotomy` immediately yields `∀ m n : Nat, orb m = orb n → m = n` (`Nat ↪ P` with zero Choice) and `∀ m : Nat, ¬ ∀ i : Nat, seed (orb m) i = sOrd (seed (orb m) i)`.
3. **Pairwise Jump-Shell Disjointness, Extensionality-Free Continuum Injection & `Nat`-Surjection (`t3_disjoint_shell_continuum_injection`, `t3_shell_omega_surjection`, `t3_lw502_500th_milestone_orbit_and_continuum_master_kernel`):**
   For any antitone witness filtration `W : Nat → P → Prop` (`a ≤ b → W b p → W a p`), strictly increasing jump stages `stg : Nat → Nat` (`∀ k, stg k < stg (k + 1)`), and witnesses `w : Nat → P` in `shell k p := W (stg k) p ∧ ¬ W (stg (k + 1)) p`:
   - `j ≠ k → shell j p → shell k p → False` (pairwise disjointness via `t3_stg_mono`);
   - Defining $\Phi(X)(p) := \exists k,\ X(k) \land \mathrm{shell}(k, p)$, logical equivalence $\forall p,\ (\Phi(X)(p) \leftrightarrow \Phi(Y)(p))$ implies $\forall k,\ (X(k) \leftrightarrow Y(k))$ (`P(Nat) ↪ P(P)` with zero `propext` and zero `funext`);
   - Every `k : Nat` admits `p = w k` belonging uniquely to `shell k`.

## 3. Verification Output

- `CORE_164_ZERO_AXIOM_AUDIT: total=35 thms=21 bad=0` across `Wave54Gen164T1`, `Wave54Gen164T2`, and `Wave54Gen164T3` (`lean -DwarningAsError=true` + `leanchecker Wave54Gen164Cores` PASS).
