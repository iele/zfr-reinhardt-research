# LW-152: Exact Even-Periodicity `γ(V_α)`-Sandwich, Stationary `γ(V_γ) = γ` Collapse, `KWP₁* ⟹ KWP₂` Wall, and Finite-Orbit Cutoff

- **Module:** `Gen48Track1Cores.lean` (`namespace Wave37Gen48`)
- **Toolchain:** Lean `v4.36.0`, zero imports, `-DwarningAsError=true`, `leanchecker`, `Lean.collectAxioms` = `[]` for all 10 constants.
- **Source Reference:** `docs/topics/05_weak_choice_op_and_kwp1/totally_reinhardt_vs_op_and_kwp1.md` (Theorem 3(2), Axis 3, and Theorem 2(1)).

## Formalized Results (8 Zero-Axiom Theorems)
1. **`kwp1_minimal_coord_monotone_and_hartogs_powerset_upper_bound`**: `γ(V_ε) ≤ γ(V_{ε+1}) < θ_{ε+2}` and `γ(V_{ε+2}) < ℵ(V_{ε+3}) ≤ θ_{ε+4}`.
2. **`strong_limit_lindenbaum_forces_theta_le_gamma_V_even`**: Strong-limit `θ_ε` (`∀ η < θ_ε, ℵ*(P(η)) ≤ θ_ε`) forces `θ_ε ≤ γ(V_ε)`, completing the 6-term even-periodicity sandwich.
3. **`stationary_omega_measurable_limit_forces_exact_kwp1_collapse`**: On `S_{rr,ω}`, `γ(V_γ) < γ⁺` combined with measurable limit below `γ` forces exact equality `γ(V_γ) = γ`.
4. **`kwp1_forces_strict_odd_to_even_hartogs_gap_at_measurable_limit_theta`**: At measurable-limit `θ_{ε+2}`, `KWP₁` rules out `ℵ(V_{ε+1}) = θ_{ε+2}`, forcing `ℵ(V_{ε+1}) < θ_{ε+2}`.
5. **`kwp1_injection_induces_kwp1_star_relational_surjection`**: Functional left-inverse relation `R p x := (f x = p)` induced by any `KWP₁` injection.
6. **`kwp1_star_surjection_induces_kwp2_double_powerset_injection`**: Pure-`ZF` `KWP₁* ⟹ KWP₂` via injective preimage-fiber map `fiber π : X → (P → Prop)` (zero Choice, zero `propext`).
7. **`kwp1_from_kwp1_star_iff_simultaneous_fiber_selector`**: Upgrading `π : P → X` (`KWP₁*`) to a right-inverse injection (`KWP₁`) is strictly equivalent to a simultaneous fiber selector `sel : X → P`.
8. **`finite_orbit_linear_order_cutoff_reduces_to_fixed_power`**: Verifies `iter (iter j m) n x = iter j (m * n) x` and pushes `crit(j) > β` for any finite-orbit linear order `j^m(R) = R`.
