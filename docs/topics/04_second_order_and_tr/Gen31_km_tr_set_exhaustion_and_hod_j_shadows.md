# Wave 37 Gen-31 (Track 1 / `LW-101`): `KM + TR` Second-Order Cliff, Set Exhaustion, & `HOD[j]` Inner-Model Shadows

**Status:** Merged & Lean 4 Kernel-Verified (`Wave37Gen31Cores.lean`, 8/8 strictly zero-axiom `[]` theorems, `leanchecker` PASS).

## 1. `KM + TR` Strict-Drop & Disagreement Cutoff Cores (`km_tr_cliff_and_countable_ord_bcp.md`)

1. **Strict-Drop $\Sigma^1_1$ Refutation (`tr_strict_drop_sigma11`, Thm B1(1)):**
   In `KM + TR_{Σ¹₁}`, downward $\Sigma^1_1$-elementarity $\Theta(e(\kappa)) \implies \Theta(\kappa)$ combined with strict drop $\Theta(\alpha) \implies \exists \beta < \alpha,\, \Theta(\beta)$ produces $\beta < \kappa$ satisfying $\Theta(\beta)$, refuting minimality of $\kappa$.
2. **`K`-Class Fixed-Point Cutoff (`k_class_lt_crit`, §1 & Thm A3):**
   Whenever $e(K_a) = K_a$ and $K_a \le \theta < e(\theta)$, irreflexivity immediately forces $K_a < \theta$ (covering both $a \in \operatorname{Fix}(e) \implies K(a) < \operatorname{crit}(e)$ and Defect `C5-1`: $\kappa^{(\lambda(e))} < \theta < \lambda(e)$).
3. **Global Disagreement Cutoff & `HEF` Escape (`global_disagreement_cutoff_kill`, Thm A1(1); `empty_intersection_hef_escape`, Thm A2):**
   The chain $e'(c) = d(c) = r(d(c)) = r(e'(c)) = e'(t(c))$ refutes $e'(c) < e'(t(c))$; and universal tuple escape $\forall s \in E,\, \gamma(s) \notin \mathrm{HEF}$ locks $E \cap \mathrm{HEF} = \emptyset$.

## 2. `KM + TR` Set Exhaustion & Stage-0 Fixity (`km_tr_set_exhaustion_and_stage0_fixity.md`)

1. **`SR` Exclusion of Truncated $F_{<\alpha}$ (`sr_excludes_truncated_F_ge_theta`, Thm T2-3(1)(b)):**
   For any $\alpha \ge \theta$, weak monotonicity of $e$ together with $e(\alpha) = \alpha$ (from $\operatorname{proj}_1(F_{<\alpha}) = \alpha$) forces $e(\theta) \le \alpha$, ruling out $e(\theta) > \alpha$ ($\theta \notin \mathrm{SR}(F_{<\alpha})$).
2. **Non-Membership $j_r \upharpoonright V_\mu \notin \mathrm{EF}(j)$ (`jr_not_in_ef_at_mu`, Thm T2-5(2)(b)):**
   For $t > r$, $j_t(j_r(\kappa_t)) = \kappa_{t+2}$ whereas $j_r(\kappa_t) = \kappa_{t+1}$; injectivity of $n \mapsto \kappa_n$ (verified via zero-axiom `Nat.succ.inj` induction) proves $j_r \upharpoonright V_\mu$ is moved by every $j_t$ ($t > r$) and thus cannot belong to $\mathrm{EF}(j)$.

## 3. `HOD[j]` & `ZFC` Inner-Model Shadows Under `ZFR` (`hod_j_and_zfc_inner_model_shadow.md`)

1. **$\omega$-Jónsson Extraction Kills $k[\mu] \in M$ (`small_forcing_omega_jonsson_k_img_not_in_M`, Prop 3(1)):**
   If an $\omega$-Jónsson witness $s = k(t)$ hits $k(f)(k(t)) = \kappa_0$, elementarity $k(f)(k(t)) = k(f(t))$ places $\kappa_0 \in \operatorname{ran}(k)$, contradicting $\kappa_0 = \operatorname{crit}(k) \notin \operatorname{ran}(k)$.
2. **No $\operatorname{Fix}(j)$-Set of Fixed Order-Type in $H_1$ (`no_fix_j_set_in_H1`, Prop 3(2)):**
   For the increasing enumeration $\pi_A : \gamma \to A \subseteq \operatorname{Fix}(j)$ with $j(\gamma) = \gamma$, injectivity of $j(\pi_A)$ and $j(\pi_A)(j(\xi)) = \pi_A(\xi)$ establish $j(\pi_A)(\zeta) \in A \iff \zeta \in j[\gamma]$, reducing $A \in H_1$ directly to $j[\gamma] \in H_1$ (and hence $j[\kappa_\omega(j)] \in H_1$, contradicting Prop 3(1)).
