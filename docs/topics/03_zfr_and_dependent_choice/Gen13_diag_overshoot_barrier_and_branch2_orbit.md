# Wave 37 Gen-13 (Track 1 / `LW-47`): Critical-Tower Overshoot Barrier `j_{r,s}(\kappa_0(k)) > \lambda(k)` on `D(k)`, Critical-Orbit Match, Same-`r` Double Collision, Non-Reciprocity, & `Crack C6-2` Branch 2 Orbit in Pure `ZFR` / `ZF_2 + TR`

## 1. Scope & Provenance
- **Target Theory:** Pure first-order `ZFR` (`ZF(j)` with nontrivial $j : V \prec V$, $\mathrm{HEF}(j) = N_\omega(j)$; zero `AC`/`DC`/`CC`) and pure `ZF_2 + TR` (`Crack C6-2` Branch 2).
- **Lean 4 Verification:** All 6 algebraic cores (`diag_locus_crit_overshoots_lambda_k`, `not_in_diag_of_crit_le_lambda`, `diag_locus_critical_orbit_match`, `diag_locus_same_r_double_collision`, `diag_locus_k_does_not_fix_e`, `branch2_orbit_above_mu`) verified with **strictly zero axioms** (`axioms = []`) in [`Wave37Gen13Cores.lean`](../../../lean/standalone_cores/Wave37Gen13Cores.lean) (`-DwarningAsError=true`, `leanchecker --fresh` **PASS**).

## 2. Theorems 13.1A-1 through 13.1A-4 — Constraining the Surviving 2D Diagonal Locus `D(k)`

Recall from `LW-41`/`LW-44` that for $k : V \prec V$ with $k^+(j) = j$ ($\kappa_0(k) > \lambda(j)$, $q^* = f_j(\lambda(k)) \le r^* = f_j(\kappa_0(k))$), all 3-parameter collisions in $\omega^3$ collapse onto $D(k) := \{(r, s) \in \omega^2 : r < q^* \land r < s \land (j_{r,s}^+(k))^+(k) = k\}$. Write $e_{r,s} := j_{r,s}^+(k)$.

1. **Theorem 13.1A-1 (`diag_locus_crit_overshoots_lambda_k`, `not_in_diag_of_crit_le_lambda`, Pure `ZFR`, 0 axioms):**
   *Every $(r, s) \in D(k)$ satisfies $\operatorname{crit}(e_{r,s}) = j_{r,s}(\kappa_0(k)) > \lambda(k) = \sup_{n < \omega} \kappa_n(k)$. Contrapositively, $j_{r,s}(\kappa_0(k)) \le \lambda(k) \implies (r, s) \notin D(k)$.*
   *(Proof:* By `LW-44` `diag_locus_fixes_tower`, $e_{r,s}^+(k) = k \implies e_{r,s}^+(k_{(n)}) = k_{(n)}$ ($\forall n < \omega$); if $\operatorname{crit}(e_{r,s}) < \lambda(k)$, choosing least $n$ with $\operatorname{crit}(e_{r,s}) < \kappa_n(k)$ violates `BANNED-75` Thm 1.1(2) on $k_{(n)} \upharpoonright V_{\kappa_n(k)+1}$, while $\operatorname{crit}(e_{r,s}) = \lambda(k)$ contradicts regularity of $j_{r,s}(\kappa_0(k))$ vs. $\operatorname{cf}(\lambda(k)) = \omega$.)*
2. **Theorem 13.1A-2 (`diag_locus_critical_orbit_match`, Pure `ZFR`, 0 axioms):**
   *Since $k^+(j_{r,s}) = j_{r,s}$, $j_{r,s} \circ k = k \circ j_{r,s}$ on $\mathrm{Ord}$, forcing $\kappa_m(e_{r,s}) = j_{r,s}(\kappa_m(k)) = k^m(j_{r,s}(\kappa_0(k))) = k^m(\operatorname{crit}(e_{r,s}))$ ($\forall m < \omega$) and $\lambda(e_{r,s}) = j_{r,s}(\lambda(k)) = \sup_m k^m(\operatorname{crit}(e_{r,s}))$.*
3. **Theorem 13.1A-3 (`diag_locus_same_r_double_collision`, Pure `ZFR`, 0 axioms):**
   *For $r < s < t$, if $(r, s), (r, t) \in D(k)$, then $e_{r,t} = j_{s,t}^+(e_{r,s})$ simultaneously fixes both $k$ and $j_{s,t}^+(k)$ ($e_{r,t}^+(k) = k \land e_{r,t}^+(j_{s,t}^+(k)) = j_{s,t}^+(k)$).*
4. **Theorem 13.1A-4 (`diag_locus_k_does_not_fix_e`, Pure `ZFR`, 0 axioms):**
   *Non-reciprocity: $k^+(e_{r,s}) = j_{r,s}^+(k_{(1)}) \neq e_{r,s}$ via $\operatorname{crit}(j_{r,s}^+(k_{(1)})) = j_{r,s}(\kappa_1(k)) > j_{r,s}(\kappa_0(k)) = \operatorname{crit}(e_{r,s})$ (note: since $\operatorname{crit}(e_{r,s}) > \lambda(k) > \kappa_0(k)$, this is higher-fixes-lower and does not by itself refute $D(k) \neq \emptyset$).*

## 3. Theorem 13.1B-1 — `Crack C6-2` Branch 2 Attainer Orbit Above `\mu`

**Theorem 13.1B-1 (`branch2_orbit_above_mu`, Pure `ZF_2 + TR`, 0 axioms).**
*For any $\Phi_\kappa(\theta)$-attainer $e'$ fixing $\kappa$ ($\operatorname{crit}(e') = \theta < \lambda(e') < \kappa$) and any $U \in \mathcal{U}_\emptyset(\kappa)$ with $\rho_\kappa(U) \ge \mu$, every iterate $(e')^m(U)$ ($m < \omega$) satisfies $\rho_\kappa((e')^m(U)) = (e')^m(\rho_\kappa(U)) \ge \mu$ (strictly ascending whenever $\theta \le \rho_\kappa(U) < \lambda(e')$).*
