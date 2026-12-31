# Wave 37 Gen-44 (`LW-140`): Backward Collision Against `T₅` (Open-Game Karp-Rank Well-Foundedness) & Uncountable Games / Tukey Characteristics

**Module:** [`Wave37Gen44Cores.lean`](../../../lean/standalone_cores/Wave37Gen44Cores.lean) (Section 1, Theorems 1–8)  
**Axiom Audit:** Strictly `[]` zero axioms (`Lean.collectAxioms = []`, `leanchecker` PASS)

## 1. Backward Collision Attack Against `T₅` (Pure-`ZF` Karp-Rank Well-Foundedness)

1. **Karp-Rank Shift Descent Collision (`backward_collision_karp_rank_shift_descent_kills_fixed_open_game`):** Any $j$-shift mapping a minimal-Karp-rank winning position $p^*$ to a winning image $j(p^*)$ of strictly smaller Karp rank collides head-on with ordinal well-foundedness (`False`).
2. **Root Karp-Rank Fixity (`karp_rank_equivariance_forces_fixed_root_rank`):** Because $j$ is inflationary on ordinals ($\alpha \le j(\alpha)$) and equivariant on canonical minimal Karp ranks ($\mathrm{rk}_G(j(p)) = j(\mathrm{rk}_G(p))$), Karp ranks never descend under $j$, and every $j$-fixed open game's root Karp rank belongs to $\mathrm{Fix}(j)$ (never equaling $\operatorname{crit}(j)$).

## 2. Chapter 6 Audit (Games, Foreman–EF Rigidity, & Tukey Characteristics)

We audited [`games_open_determinacy_and_karp_ranks.md`](games_open_determinacy_and_karp_ranks.md), [`uncountable_games_foreman_and_ef.md`](uncountable_games_foreman_and_ef.md), and [`tukey_order_and_cardinal_characteristics.md`](tukey_order_and_cardinal_characteristics.md), formalizing `open_game_rank_incompatible_with_ii_quasi`, `no_finite_cycle_of_bounded_slices`, `g_bounded_ideal_i_wins_pure_zf`, `l_inf_omega_rigidity_of_v_zeta`, `tukey_galvin_duality_forward`, and `indep_family_size_lambda_injects_powerset`.
