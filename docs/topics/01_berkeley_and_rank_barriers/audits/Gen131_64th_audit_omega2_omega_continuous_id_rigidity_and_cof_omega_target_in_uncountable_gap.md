# 64th Adversarial Audit Report (`LW-402`, Wave 46 Gen-131, `v2.26.0-gen131`)

**Role B:** Adversarial Prosecutor & Countermodeler (Campaign 4 Phase 2 Round 1 — Top-Ceiling C: `ZF + rBC(λ) + DC_ω`)  
**Verdict:**  
- **Autopsy (A):** Every `0`-, `succ`-, and `ω`-continuous endomorphism on `Nat` or `ω²` (`Nat × Nat`) collapses identically to `id` — explaining why `Gen-130`'s toy `t2_q0` (breaks `succ`) and `t2_homShift` (breaks `ω`-continuity) could not live on purely `ω`-cofinal towers.
- **Autopsy (B):** The "Cofinality-`ω` Target Exclusion" false-refutation trap is **REFUTED**: uncountable cofinality applies to the **ceiling preimage** $\Theta(y) = \kappa_0$, **NOT** to the target $y$ inside the gap $[\Theta(y), q_0(\Theta(y))) = [\kappa_0, \kappa_1)$.

---

## 1. Autopsy (A): Complete `id`-Rigidity on `Nat` and `ω²`

- **`t2_nat_zero_succ_rigidity`:** Any $f : \mathbb{N} \to \mathbb{N}$ preserving `0` and `succ` satisfies $\forall n,\ f(n) = n$.
- **`t2_omega2_zero_succ_omegaCont_rigidity`:** Any $F : \mathbb{N} \times \mathbb{N} \to \mathbb{N} \times \mathbb{N}$ preserving `0 = (0, 0)`, `succ (a, b) = (a, b + 1)`, and `ω`-limits (`(∀ n, F (a, n) = (a, n)) → F (a + 1, 0) = (a + 1, 0)`) satisfies $\forall p,\ F(p) = p$ by double induction.
- **Explicit toy-violation witnesses:** `t2_q0_breaks_succ` (`t2_gen130_q0 1 = 2 ≠ 1`) and `t2_homShift_breaks_omegaCont` (`t2_gen130_homShift (0, n) = (0, n)` yet `t2_gen130_homShift (1, 0) = (2, 0) ≠ (1, 0)`).

---

## 2. Autopsy (B): 3-Tier `(Reg-Ceiling Θ = κ_0, Cof-ω Target y = κ_0 + ω)` Model

On `t2_Ord3 := Nat × Nat × Nat` encoding $\kappa_0 \cdot a + \omega \cdot b + n$ under lexicographic order `t2_lex3Lt` / `t2_lex3Le`:
- `t2_theta := (1, 0, 0)` models the regular uncountable critical ceiling $\kappa_0$.
- `t2_y := (1, 1, 0)` models $\kappa_0 + \omega \in [\kappa_0, \kappa_1)$, which has **genuine cofinality `ω`** witnessed by `t2_cofSeq n := (1, 0, n)` (`t2_cofSeq_strictMono`, `t2_cofSeq_below_y`, `t2_y_is_lub_cofSeq`).
- `t2_regQ0`: fixes `(0, b, n)`, shifts `(a + 1, b, n) ↦ (a + 2, b, n)`.
- `t2_regQ0_sq`: fixes `(0, b, n)` and `(1, b, n)`, shifts `(a + 2, b, n) ↦ (a + 3, b, n)`.

Verified properties (zero axioms `[]`):
1. Both preserve `0`, `t2_succ3`, and `ω`-limits at **every** `(a, b)` (`t2_regQ0_zero`/`sq_zero`, `t2_regQ0_succ`/`sq_succ`, `t2_regQ0_omegaCont`/`sq_omegaCont`).
2. `t2_regQ0` is strictly monotone (`t2_regQ0_strictMono`) and satisfies the exact monogenic Laver identity $\forall p,\ q_0(q_0(p)) = q_{0,\mathrm{sq}}(q_0(p))$ (`t2_reg_monogenic_laver_id`).
3. `y = κ_0 + ω` lies strictly inside `[κ_0, κ_1)` (`t2_y_in_gap`), is omitted from `ran(t2_regQ0)` (`t2_y_not_in_ran_regQ0`), is moved by `t2_regQ0` (`t2_regQ0_moves_y`), and is **fixed** by `t2_regQ0_sq` (`t2_regQ0_sq_fixes_y`).

---

## 3. Constructive Zero-Axiom Kernel (`Wave46Gen131`)

In `lean/standalone_cores/Wave46Gen131Cores.lean` (zero imports, zero axioms `[]`, all declarations `t2_`-prefixed):

| Component | Key Declarations | Role in Autopsy |
|---|---|---|
| (A) `id`-rigidity on `Nat`, `ω²` | `t2_nat_zero_succ_rigidity`, `t2_omega2_zero_succ_omegaCont_rigidity`, `t2_gen130_q0`, `t2_q0_breaks_succ`, `t2_gen130_homShift`, `t2_homShift_breaks_omegaCont` | Rules out nontrivial `0`+`succ`+`ω`-continuous maps on `ω²` |
| (B1) 3-tier order & preservation | `t2_Ord3`, `t2_lex3Lt`, `t2_lex3Le`, `t2_succ3`, `t2_regQ0`, `t2_regQ0_sq`, `t2_regQ0_zero`/`sq_zero`, `t2_regQ0_succ`/`sq_succ`, `t2_is_omega_lub`, `t2_regQ0_omegaCont`/`sq_omegaCont`, `t2_regQ0_strictMono` | Exact `0`+`succ`+`ω`-continuous monogenic pair |
| (B2) Cof-`ω` jump & synthesis | `t2_reg_monogenic_laver_id`, `t2_cofSeq`, `t2_cofSeq_strictMono`, `t2_cofSeq_below_y`, `t2_y_is_lub_cofSeq`, `t2_y_in_gap`, `t2_y_not_in_ran_regQ0`, `t2_regQ0_moves_y`, `t2_regQ0_sq_fixes_y`, `t2_gen131_roleB_master_synthesis` | Proves `cf(y) = ω` target still jumps inside `[κ_0, κ_1)` |

---

## 4. Verification Contract

- Checked with `lean -DwarningAsError=true`, `Lean.collectAxioms` across `env.constants.map₁` and `env.constants.map₂` (`bad=0`), and `leanchecker`.
- Temporary `_audit_gen131.lean` and `Gen131RoleBCores.olean` deleted after verification.
