# Wave 43 Gen-121 — Role B Adversarial Prosecutor: The $N_\delta(j)$ Direct-Limit Fixed-Point Jump Fallacy & Constructive $\omega^2 + 1$ Pumping Countermodel (`LW-372`, `v2.16.0-gen121` · 54th Adversarial Audit Report)

**Target:** Top-Ceiling B (`ZFR + λ-DC`, 1 step below `ZFR + λ^+-DC ⊢ False`) — prosecuting the false-kill claim at stage $\delta := (\lambda^+)^V$ of Schlutzenberg's transfinite iterate tower $\langle N_\alpha(j) : \alpha \le \delta \rangle$.
**Lean 4 Kernel Certificate:** `Gen121RoleBCores.lean` (`namespace Wave43Gen121`, 244 lines, 0 imports, 0 axioms).

---

## Audit 1 — Refutation of the Direct-Limit Fixed-Point Jump Fallacy

### The False-Kill Claim
1. For all $1 \le \alpha \le \beta < \delta$, $| \kappa_{\omega \cdot \alpha} |^V = \lambda < \delta$ forces $i_{\omega \cdot \alpha, \omega \cdot \beta}(\delta) = \delta$.
2. At $M_{\omega \cdot \delta} = \varinjlim_{\alpha < \delta}(M_{\omega \cdot \alpha}, i_{\omega \cdot \alpha, \omega \cdot \beta})$, $\kappa_{\omega \cdot \delta} = \sup_{\alpha < \delta} \kappa_{\omega \cdot \alpha} = \delta$.
3. **False inference:** *"Since every transition fixes $\delta$, the constant thread $[0, \delta]$ must collapse to $\sup_{\alpha < \delta} \delta = \delta$, contradicting $\delta = \kappa_{\omega \cdot \delta} = i_{0, \omega \cdot \delta}(\kappa_0) < i_{0, \omega \cdot \delta}(\delta)$."*

### Why It Fails
In a direct limit of ordinals, the transitive-collapse rank of $[0, \delta]$ is the order type of **all** equivalence classes $[\alpha, \xi]$ with $\xi < \delta$, not $\sup_{\alpha < \delta} \delta$. Unstabilized threads like $[0, \kappa_0] = [\alpha, \kappa_{\omega \cdot \alpha}]$ sit strictly above every stabilized ordinal below $\delta$ and strictly below $[0, \delta]$, pumping the collapse rank strictly above $\delta$.

### Constructive $\omega^2 + 1$ Countermodel (`Wave43Gen121`)
- **Ordinal carrier (`t2_OrdW2`):** `fin a b` ($\omega \cdot a + b < \omega^2$) and `top` ($\delta = \omega^2$), with strict lexicographic order `t2_lt` (`t2_lt_irrefl`, `t2_lt_trans`).
- **Transitions (`t2_step`, `t2_iterFrom`, zero `Nat.sub`):**
  - Every transition fixes `top`: `t2_iterFrom_fixes_top`.
  - Critical point `fin m 0 < top` moves strictly upward: `t2_step_crit`.
  - Every transition is strictly monotone: `t2_step_strict_mono`.
  - Every `fin a b` stabilizes from stage `a + 1` onward: `t2_stabilized_from_succ`.
  - The unstabilized thread `(0, fin 0 0)` marches upward: `t2_unstabilized_thread`.
- **Pumping Theorem (`t2_direct_limit_fixed_top_pumps_strictly_above_ω2`):**
  1. $\forall m, k,\; i_{m, m+k}(\mathrm{top}) = \mathrm{top}$.
  2. $\forall a, b,\; (a + 1, \mathrm{fin}\, a\, b) <_{\mathrm{lim}} (0, \mathrm{fin}\, 0\, 0)$ (all of $\omega^2$ sits strictly below the unstabilized thread!).
  3. $(0, \mathrm{fin}\, 0\, 0) <_{\mathrm{lim}} (0, \mathrm{top})$.

---

## Audit 2 — Restricted Powerset $\mathrm{WO}(\mathcal{P}(\lambda) \cap N_\delta)$ vs. $\neg\mathrm{WO}(\mathcal{P}(\lambda)^V)$

- **`t2_restricted_powerset_WO_no_clash`:** An injection $\mathrm{rank} : \mathcal{P}(\lambda) \cap N_\delta \hookrightarrow \mathrm{Ord}$ has zero contradiction with $\neg\mathrm{WO}(\mathcal{P}(\lambda)^V)$ whenever there exists an escaped set $S_0 \in \mathcal{P}(\lambda)^V \setminus N_\delta$ (e.g. $\langle \kappa_n \rangle$ or $j[\lambda]$).

---

## Verification Receipt (`Gen121RoleBCores.lean`)

| Check | Command / Scope | Result |
|---|---|---|
| Compile | `lean -DwarningAsError=true -o Gen121RoleBCores.olean Gen121RoleBCores.lean` (`v4.36.0`) | Exit `0` (0 warnings, 0 errors) |
| Axiom Audit | `Lean.collectAxioms` via `CoreM` (`withEnv`) across `env.constants.map₁` & `map₂` for `Wave43Gen121.*` | `AUDIT map1=72 map2=0 total=72 bad=0` |
| Kernel Check | `leanchecker Gen121RoleBCores` | `LEANCHECKER OK` (exit `0`) |
| Cleanup | Temporary `_audit_gen121.lean` and `Gen121RoleBCores.olean` removed | Done |
| Line Count | `wc -l Gen121RoleBCores.lean` | `244` lines |

**UNVERIFIED / GAPS:** None. All 72 declarations in `Wave43Gen121` are kernel-verified with zero axioms.
