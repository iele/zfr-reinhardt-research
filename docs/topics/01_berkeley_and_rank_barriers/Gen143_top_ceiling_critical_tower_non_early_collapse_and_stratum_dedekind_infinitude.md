# Wave 48 Gen-143 — Role A Deep-Drill Round 9 (`LW-437`, `v2.38.0-gen143`)

**Campaign 4 Phase 3:** Critical-Tower Normal Fixed-Point Propagation, Non-Early-Collapse Identity ($\Gamma^* = \delta$), and Zero-Choice Dedekind-Infinitude ($\mathbb{N} \hookrightarrow S_N$)  
**Lean Module:** `lean/standalone_cores/Wave48Gen143Cores.lean` (`namespace Wave48Gen143T1`, prefix `t1_`, standalone zero imports, 250 lines, 10,108 bytes)

## Verification Summary
- `lean -DwarningAsError=true -o Gen143RoleACores.olean Gen143RoleACores.lean`: `COMPILE_EXIT=0`
- `LEAN_PATH=".:$LEAN_PATH" leanchecker Gen143RoleACores`: `CHECKER_EXIT=0`
- `CoreM` `Lean.collectAxioms` audit (`Wave48Gen143T1` prefix): `map1: checked=22, bad=0`, `map2: checked=0, bad=0`, `AUDIT_EXIT=0`
- Non-comment forbidden-token `grep`: `NO_FORBIDDEN_TOKENS`
- Temporary `.olean` and `_audit_gen143.lean` removed after audit.

## Verified Theorems (`Wave48Gen143T1`)
1. **Pure Structural Iteration & Nat Helpers (Zero Axiom Leakage):**
   - `t1_iter`, `t1_iter_add`: $f^{a+b}(x) = f^a(f^b(x))$ by structural induction on $a$.
   - `t1_exists_pos_add_of_lt`: $p < q \implies \exists d,\ (d + 1) + p = q$.
   - `t1_nat_tri`: pure structural trichotomy $p < q \lor p = q \lor q < p$ (no `Nat.lt_or_gt_of_ne`).
2. **Critical-Tower Propagation & Non-Early-Collapse ($\Gamma^* = \delta$):**
   - `t1_crit_tower_fixed_points`: if $j$ commutes with $\xi$ and $\alpha \mapsto \omega^\alpha$, and $\xi(\kappa_0) = \kappa_0 = \omega^{\kappa_0}$, then $\forall n \in \mathbb{N},\ \xi(j^n(\kappa_0)) = j^n(\kappa_0) \land \omega^{j^n(\kappa_0)} = j^n(\kappa_0)$.
   - `t1_crit_tower_psi_closure`: propagates 2-variable $\Psi$-closure $\forall \gamma, \eta < \kappa_n,\ \Psi_\gamma(\eta) < \kappa_n$ along the critical tower $\kappa_n = j^n(\kappa_0)$.
   - `t1_non_early_collapse_lt_delta`: under strict monotonicity of $\xi$, critical-tower fixpoints below $\delta$, and cofinality $\forall \alpha < \delta,\ \exists n,\ \alpha < \kappa_n$, every $\alpha < \delta$ satisfies $\xi(\alpha) < \delta$.
   - `t1_refute_early_collapse`: derives `False` if a limit value equal to $\delta$ is bounded above by $\xi(\gamma)$ for any $\gamma < \delta$.
3. **Zero-Choice $\mathbb{N} \hookrightarrow S_N$ via $j_*$-Orbit Aperiodicity & Phantom Avoidance:**
   - `t1_orbit_preserves_prefix`: if $s_0 \in S_N$ and $j_{\mathrm{seq}}$ preserves $S_N$, then $\forall k \in \mathbb{N},\ j_{\mathrm{seq}}^k(s_0) \in S_N$.
   - `t1_orbit_strictly_aperiodic`: if no $s \in S_N$ is fixed by a positive iterate $j_{\mathrm{seq}}^{d+1}$, then $p \neq q \implies j_{\mathrm{seq}}^p(s_0) \neq j_{\mathrm{seq}}^q(s_0)$.
   - `t1_orbit_avoids_phantom`: if $j_{\mathrm{seq}}(s^*) = s^*$, then $\forall k \in \mathbb{N},\ j_{\mathrm{seq}}^k(s_0) \neq s^*$.
   - `t1_stratum_dedekind_infinite_witness`: packages all three properties ($\forall k,\ j_{\mathrm{seq}}^k(s_0) \in S_N$, injectivity $j_{\mathrm{seq}}^p(s_0) = j_{\mathrm{seq}}^q(s_0) \implies p = q$, and phantom avoidance $\forall k,\ j_{\mathrm{seq}}^k(s_0) \neq s^*$).

## Abstraction Boundary
- **Kernel-verified in Lean 4 (`[]` axioms):** All polymorphic algebraic, order-theoretic, and orbit-aperiodicity theorems above hold unconditionally over arbitrary types `Ord`, `Seq` and predicates satisfying their explicit hypotheses.
- **External `ZF + LeastRankBerkeley(δ) + UA_wf` set-theoretic inputs (NOT formalized in Lean):** Existence of the single embedding $j_* : V_\chi \prec V_\chi$ fixing $(h, \theta, \delta)$ with cofinal critical tower $\kappa_n = j_*^n(\kappa_0) \nearrow \delta$ (`LeastRankBerkeley.lean` Theorem 2); commutation of $j_*$ with the `OD({h, δ})` operators $\xi, \alpha \mapsto \omega^\alpha, \Psi$; prefix-stratum invariance `hStepInS`; phantom fixity `hFixStar` ($j_*(s^*) = s^*$); and non-fixity of positive iterates `hNoFixedPosIter` on real-fork strata $S_N$.
- Note: in `t1_crit_tower_psi_closure`, the hypothesis `hCommPsi` is accepted for interface alignment with `j`-commutation, while the induction step consumes `hStepLift` directly.
