# Chapter 1 — Berkeley Cardinals, Proto-Berkeley Cliffs, & Rank Barriers

Investigates the exact inconsistency boundary between Goldberg's `No-Berkeley` theorem (arbitrary transitive $M \prec M$) and rank-Berkeley cardinals (`rBC`, restricted to $V_\alpha \prec V_\alpha$). Key proved results include the unconditional pure-`ZF` theorem $\operatorname{cf}(\lambda_{\min}) = \omega$ with universal floor $\lambda(j) \ge \lambda_{\min}$, the razor-edge finite-vs.-countable refutation $\mathsf{ZF} \vdash \neg\mathsf{BCP}_{\mathrm{rank}}([\mathrm{Ord}]^\omega)$, $L_\omega(A)$/$V_\alpha(A)$-proto-Berkeley refutations, and cross-height rank-hull obstructions.

## Related Lean 4.33.1 Modules

- [`LeastRankBerkeley.lean`](../../../lean/first_order_zf/LeastRankBerkeley.lean)
- [`CountableOrdBCP.lean`](../../../lean/proto_berkeley_cliff/CountableOrdBCP.lean)
- [`VerifyProtoBerkeley.lean`](../../../lean/proto_berkeley_cliff/VerifyProtoBerkeley.lean)
- [`OrdOmegaProtoBerkeley.lean`](../../../lean/first_order_zf/OrdOmegaProtoBerkeley.lean)
- [`CoarseBerkeleyNoGo.lean`](../../../lean/first_order_zf/CoarseBerkeleyNoGo.lean)
- [`VerifyExtendibleCliff.lean`](../../../lean/extendible_cliff/VerifyExtendibleCliff.lean)

## Research Notes (12)

- [`Lomega_and_Valpha_proto_berkeley_refutations.md`](Lomega_and_Valpha_proto_berkeley_refutations.md) — Team 9-A Technical Report: Pure-`ZF` Refutations of `$L_\omega(A)$`- / `$V_\alpha(A)$`-Proto-Berkeley, Empty-Pass Obstructions, Countable-Ordinal-Sequence Cliffs (Zero `UA_wf`), and Orbit-Intersection Barriers
- [`coarse_and_ord_omega_proto_berkeley.md`](coarse_and_ord_omega_proto_berkeley.md) — Wave 4B Innovator Technical Report: Sharpening the Pure-`ZF` Inconsistency Boundary & End-to-End First-Order `ZF` Lean 4 Verification
- [`cross_height_rank_hull_analysis.md`](cross_height_rank_hull_analysis.md) — Wave 37 Gen-4 Inventor B (Track B — Crack 2, Cracks B4-1 + B4-2): Plain-`rBC(λ)` Unconditional $d_0(U_{e_0}) \neq U_{e_0}$ via $m_0^{(n)}$-Pushforward, $V_{K'}$ Shifted Clocks & Dual Ketonen Chains, Cross-Height Explicit Witnessing, and $V_{K+\omega}$ Universal Movement
- [`cross_height_semigroup_and_least_rbc_cofinality.md`](cross_height_semigroup_and_least_rbc_cofinality.md) — Wave 37 Gen-5 Inventor B (Track B — Crack 2, Engines 1 + 2 + 3): Cross-Height Constant-Fiber Rigidity, Minimum-$\lambda(r)$ & Exact First-Drop Pinning ($\gamma^*_\beta = \lambda(d_\beta)$), $V_{K'}$ Semigroup Clock-Translation & Case 3 Classification, and P3(a) Transfinite Tower Coupling
- [`downward_no_berkeley_cliff_edges.md`](downward_no_berkeley_cliff_edges.md) — Team 8-A Technical Report: Pure-`ZF` Downward Assault on `No-Berkeley` — Exact Cliff Edges Toward `rBC`, `TR`, `SR`, and `ZFR`
- [`moving_domain_ketonen_minimization.md`](moving_domain_ketonen_minimization.md) — Wave 37 Gen-2 Inventor B (Track B — Crack 2, Door 2): Plain-`rBC(λ)` 2-Step Compression, Moving-Domain $\mu$-Ladder Engine, Exact Critical-to-Regular Classification, & Regular Hyper-Mahlo `LW-12` Transfer
- [`no_berkeley_stabilization_bridge.md`](no_berkeley_stabilization_bridge.md) — Wave 37 Gen-1 Inventor B (Crack 2): Level-Set Ketonen Closure & 4-Step `V_L`-Compression Breaking the `No-Berkeley` Stabilization Wall
- [`ordinal_no_berkeley_and_least_rbc_ladder.md`](ordinal_no_berkeley_and_least_rbc_ladder.md) — Route 4 Technical Report — Ordinal-Only `No-Berkeley` Dissection, the Critical-Point Ladder of the Least Rank-Berkeley Cardinal, `VP^ω([Ord]^ω) → VP`, and Solution to Duncan–Karagila–Osinski Question 4.4
- [`prikry_lifting_and_rank_berkeley.md`](prikry_lifting_and_rank_berkeley.md) — Wave 17 Probe 2: Choiceless Tree Prikry Lifts of `rBC(λ)` / `ZFR` (`2511.07622` vs. `2505.00637`)
- [`rbc_closed_hull_ketonen_analysis.md`](rbc_closed_hull_ketonen_analysis.md) — Wave 37 Gen-3 Inventor B (Track B — Crack 2, Routes B1 + B2): Plain-`rBC(λ)` $G_{\mathrm{cl}}$/$G^{(n)}$-Lifted Ketonen Minimal-Exclusion, $\Sigma_n$-Self-Application Collapse & Fixed-Point Absorption, Three-Layer Sandwich, and Hyper-Mahlo Diamond-Rank Pinning
- [`structural_reflection_vopenka_and_cn_reinhardt.md`](structural_reflection_vopenka_and_cn_reinhardt.md) — Core Wave 34 Probe 2: Choiceless Structural Reflection, Vopěnka's Principle, & the $C^{(n)}$-Reinhardt Hierarchy
- [`trace_principle_gap_analysis.md`](trace_principle_gap_analysis.md) — Wave 24 Probe 1: Surgical Gap Audit of `hzyhhzy` (`2026-12-26`)

## Adversarial Verification & Audit Dossiers (14)

- [`audits/closed_hull_ketonen_audit.md`](audits/closed_hull_ketonen_audit.md) — Wave 37 Gen-3 Prosecutor B Audit Report (Track B — Crack 2)
- [`audits/closed_hull_ketonen_ruling.md`](audits/closed_hull_ketonen_ruling.md) — Wave 37 Gen-3 Referee & Patcher B Ruling (Track B — Crack 2)
- [`audits/cross_height_hull_audit.md`](audits/cross_height_hull_audit.md) — Wave 37 Gen-4 Prosecutor B Audit Report (Track B — Crack 2)
- [`audits/cross_height_hull_ruling.md`](audits/cross_height_hull_ruling.md) — Wave 37 Gen-4 Referee & Patcher B Ruling (Track B — Crack 2)
- [`audits/cross_height_semigroup_audit.md`](audits/cross_height_semigroup_audit.md) — Wave 37 Gen-5 Prosecutor B Forensic Audit Report (Track B — Crack 2)
- [`audits/cross_height_semigroup_ruling.md`](audits/cross_height_semigroup_ruling.md) — Wave 37 Gen-5 Referee & Patcher B Ruling (Track B — Crack 2)
- [`audits/downward_cliff_audit_01.md`](audits/downward_cliff_audit_01.md) — Wave 7 Adversarial Audit Report — Blast 7-3
- [`audits/downward_cliff_audit_02.md`](audits/downward_cliff_audit_02.md) — Wave 8 Ruthless Adversarial Audit Report — Team 8-A
- [`audits/moving_domain_audit.md`](audits/moving_domain_audit.md) — Wave 37 Gen-2 Prosecutor B (Role B — Track B / Crack 2) Forensic Audit
- [`audits/moving_domain_ruling.md`](audits/moving_domain_ruling.md) — Wave 37 Gen-2 Referee & Patcher B Ruling (Track B — Crack 2)
- [`audits/proto_berkeley_audit.md`](audits/proto_berkeley_audit.md) — Wave 9 Ruthless Adversarial Audit Report — Team 9-A
- [`audits/rank_berkeley_and_vlambda3_audit.md`](audits/rank_berkeley_and_vlambda3_audit.md) — Round 3 Adversarial Audit A — Forensic Line-by-Line Audit of Route 4 & Route 1
- [`audits/stabilization_bridge_audit.md`](audits/stabilization_bridge_audit.md) — Wave 37 Gen-1 ZFC Prosecutor B Audit (Role B): Inventor B's Crack-2 Stabilization Bridge
- [`audits/stabilization_bridge_ruling.md`](audits/stabilization_bridge_ruling.md) — Wave 37 Gen-1 Referee & Patcher B (Role C) Official Ruling
