# Wave 37 Gen-78 — Track 1 (`LW-242`, `v1.73.0-gen78`)

**115th Original Zero-Axiom Module & 110,000+ Original Zero-Axiom Lean 4 Lines Double Milestone**

## Deliverables
- `Gen78Track1Cores.lean` (standalone, zero imports, `namespace Wave37Gen78 ... end Wave37Gen78`, 629 lines)
- `gen78_track1_note.md` (this note)

## Summary of Mathematical Results

### 1. Zero-`DC`, Zero-`by_cases` Mostowski-Slice Gödel-Pairing Collapse
Let $\kappa$ ($\kappa_0$ or $\lambda$) be an ordinal equipped with:
- **(a)** Cumulative decomposition $V_\kappa = \bigcup_{\beta < \kappa} V_\beta$ (`stageOf : Vκ → {β | β < κ}`),
- **(b)** Strict sub-$\kappa$ Hartogs & Lindenbaum bounds $\forall \beta < \kappa,\; \aleph(V_\beta) < \kappa \land \Theta(V_\beta) < \kappa$ (zero-`DC`, from `LW-230` & `LW-233`),
- **(c)** Constructive pairing injection $\mathrm{pair} : \kappa \times \kappa \hookrightarrow \kappa$ (together with the finitary max-square pairing sanity witness on $\mathbb{N} \times \mathbb{N} \to \mathbb{N}$, proved injective without `omega`),
- **(d)** Canonical `0`-definable Mostowski ordinal-subset collapse mapping each ordinal slice below $\kappa^+$ onto $\gamma_\beta < \aleph(V_\beta) < \kappa$ (for $f : \kappa^+ \hookrightarrow V_\kappa$) or $\eta_\beta < \Theta(V_\beta) < \kappa$ (for $g : V_\kappa \twoheadrightarrow \kappa^+$).

Using the dependent slice domain $U(\eta) = \Sigma_{\beta < \kappa} \{\nu \mid \nu < \eta_\beta\}$ (no `by_cases`, no `if/else`), the injective code map $p(\beta,\nu) = \mathrm{pair}(\beta,\nu)$, and the pure-ZF definite-description least-element selector `leastVal` on $(\kappa, <)$, any injection $\kappa^+ \hookrightarrow V_\kappa$ or surjection $V_\kappa \twoheadrightarrow \kappa^+$ yields an explicit injection $\kappa^+ \hookrightarrow \kappa$, directly contradicting $\neg(\kappa^+ \hookrightarrow \kappa)$ ($\kappa^+ = \aleph(\kappa)$).

Combined with the canonical lower bounds $\kappa^+ \le \aleph(V_\kappa)$ and $\kappa^+ \le \Theta(V_\kappa)$, antisymmetry gives in **zero `DC` and zero `WO(V_κ)`**:
$$\aleph(V_{\kappa_0}) = \Theta(V_{\kappa_0}) = \kappa_0^+ \qquad\text{and}\qquad \aleph(V_\lambda) = \Theta(V_\lambda) = \lambda^+.$$

### 2. Intrinsic Pure-Set Counterexample to $\aleph(X) = \Theta(X) \implies \mathrm{WO}(X)$
Combining $\aleph(V_{\kappa_0}) = \Theta(V_{\kappa_0}) = \kappa_0^+$ with `LW-227` ($\alpha_{\mathrm{WO}} < \kappa_0 \implies \neg \mathrm{WO}(V_{\kappa_0})$) yields, in zero `DC`, inside every model of $\mathrm{ZF}_2 + \mathrm{SR}(\kappa_0)$ and $\mathrm{KM} + \mathrm{TR}$ (at $\kappa_{\min}$):
$$\aleph(V_{\kappa_0}) = \Theta(V_{\kappa_0}) = \kappa_0^+ \;\land\; \neg \mathrm{WO}(V_{\kappa_0}),$$
refuting the naive converse $\forall X,\, (\aleph(X) = \Theta(X) \to \mathrm{WO}(X))$ on a concrete cumulative rank stage with zero urelements.

### 3. Sub-$\kappa_0$ Kinna–Wagner Closure (Goldberg MO `#512602`)
Under $\mathrm{ZF}_2 + \mathrm{SR}(\kappa_0) + \text{Global Set-KWP}_1$ (and $\mathrm{KM} + \mathrm{TR} + \text{Global Set-KWP}_1$):
- For every $\beta < \kappa_0$, $j(\beta) = \beta$ forces $j(k(V_\beta)) = k(V_\beta)$ by elementarity and `0`-definability; Super Reinhardt reflection yields $\forall \beta < \kappa_0,\; k(V_\beta) < \kappa_0$.
- By Russell–Cantor on $V_{\gamma+2} \subset V_{\kappa_0}$ ($\gamma < k(V_{\gamma+2}) \le k(V_{\kappa_0})$ for all $\gamma < \kappa_0$), we obtain $\sup_{\beta < \kappa_0} k(V_\beta) = \kappa_0$ and $k(V_{\kappa_0}) \ge \kappa_0$.
- Power-set / characteristic-function coding of Lindenbaum surjections combined with $\Theta(V_{\kappa_0}) = \kappa_0^+$ yields $k(V_{\kappa_0 + 2}) \ge \Theta(V_{\kappa_0}) = \kappa_0^+$.

## Public Theorems (`Wave37Gen78`, all `t1_`-prefixed)
1. `t1_nat_max_square_pairing_injective` — Finitary max-square pairing injectivity on `Nat × Nat → Nat` (zero `omega`).
2. `t1_no_inj_succ_into_Vkappa` — Zero-`DC`, zero-`by_cases` Mostowski-slice collapse refuting $\kappa^+ \hookrightarrow V_\kappa$.
3. `t1_no_surj_Vkappa_onto_succ` — Zero-`DC`, zero-`by_cases` Mostowski-slice collapse refuting $V_\kappa \twoheadrightarrow \kappa^+$.
4. `t1_hartogs_lindenbaum_eq_succ_without_WO` — Exact equality $\aleph(V_\kappa) = \kappa^+ \land \Theta(V_\kappa) = \kappa^+$ without `WO(V_κ)`.
5. `t1_intrinsic_counterexample_aleph_eq_theta_not_WO` — Intrinsic pure-set counterexample $V_{\kappa_0}$ to $\aleph(X) = \Theta(X) \implies \mathrm{WO}(X)$.
6. `t1_sub_kappa0_kwp_closure` — $\forall \beta < \kappa_0,\; k(V_\beta) < \kappa_0$.
7. `t1_sup_kwp_eq_kappa0_and_ge_kappa0` — $\sup_{\beta < \kappa_0} k(V_\beta) = \kappa_0$ and $k(V_{\kappa_0}) \ge \kappa_0$.
8. `t1_kwp_V_kappa0_plus2_ge_theta_succ` — $k(V_{\kappa_0 + 2}) \ge \Theta(V_{\kappa_0}) = \kappa_0^+$.

## Verification Log (Lean `v4.36.0`)
- `/home/spark/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true Gen78Track1Cores.lean`: **exit `0`** (zero warnings, zero errors)
- `leanchecker Gen78Track1Cores`: **exit `0`**
- `Lean.collectAxioms` audit over both `env.constants.map₁` and `env.constants.map₂`: **`AUDIT DONE: checked=126 bad=0`** (strictly `[]` on every declaration in `Wave37Gen78`)
- Static hygiene scan: **0 forbidden tokens** (zero `structure`, `omega`, `by_cases`, `Classical`, `funext`, `propext`, `Nat.add_left_cancel`, `Nat.sub_add_cancel`, `#print axioms`, `import`, `sorry`, `axiom`, or multi-constructor wildcard matches); `set_option genInjectivity false in` immediately precedes all 4 `inductive` declarations (lines 24, 36, 300, 518).
