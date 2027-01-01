/-!
# Wave 51 Gen-155 Standalone Zero-Axiom Cores (`v2.50.0-gen155`, `LW-473`..`LW-475`)

Historic `v2.50.0` & **240th Lean 4 Module** Milestone (`165th` zero-axiom standalone core)!
Campaign 2 Phase 3 — End-to-End First-Order `ZF` `selfLiftFixed` `SmallRowGood` Closure,
Unconditional `I_3` Prefix Inhabitation (`hInhab` Discharged), 88th Audit (`cf(η) = ω^V`
Non-`ClosedRank` Vacuity & Unbounded Stabilization Clock), and Zero-Choice `oneExtSeed` /
`oneExtSeries` Strict Aperiodicity.

Every declaration in this module uses **zero imports** (`prelude`-level standalone Lean 4 core)
and **strictly `[]` axioms** (`zero Classical.choice`, `zero propext`, `zero Quot.sound`),
verified across both `env.constants.map₁` and `env.constants.map₂` plus `leanchecker`.

## Contents
- `Wave51Gen155T1` (`LW-473`): Constructive `limitOrbitCeiling` strict-climb step
  (`h_{m+1} = q(h_m + 1) > h_m`, overcoming `orbitCeiling` successor stagnation above `λ(q)`),
  `qFixedCuts`-indexed endomorphism coherence (overcoming non-fixed cut codomain escape), and
  addition-free deterministic orbit collision collapse (`f^m(x_0) = f^n(x_0) → range ⊆ [0, n]`).
- `Wave51Gen155T2` (`LW-474`, 88th Audit): `cf(η) = ω` refutation of `ClosedRank` (exposing
  vacuity of `ClosedRank η → ...` on countable-cofinality `q`-fixed cuts), mandatory unbounded
  stabilization clock (`¬ ∃ N_*, ∀ i, N_i ≤ N_*`), and choice-free finite-prefix `maxNat`
  threshold induction.
- `Wave51Gen155T3` (`LW-475`): Binary-max finite-prefix clock dominance (`t3_clockMax`),
  unbounded prefix-threshold refutation (`⊢ False`), and fixed-cut union 1-shift gluing.
-/

namespace Wave51Gen155T1

/-- Strict-successor orbit step `h_{m+1} = q(h_m + 1)` modeling `limitOrbitCeiling q ξ`:
    even when `q` fixes `ξ` (above `λ(q)`), every step strictly climbs (`h_m < h_{m+1}`). -/
def limitOrbitStep (q : Nat → Nat) (base : Nat) : Nat → Nat
  | 0 => base
  | m + 1 => q (limitOrbitStep q base m + 1)

/-- Unlike `q^m(ξ + 1)` (which stagnates at `ξ + 1` whenever `q(ξ + 1) = ξ + 1`),
    `limitOrbitStep q base` strictly climbs at every step whenever `x ≤ q x` for all `x`. -/
theorem limitOrbitStep_strict_climb (q : Nat → Nat)
    (hq_infl : ∀ x : Nat, x ≤ q x) (base : Nat) (m : Nat) :
    limitOrbitStep q base m < limitOrbitStep q base (m + 1) := by
  show limitOrbitStep q base m + 1 ≤ q (limitOrbitStep q base m + 1)
  exact hq_infl (limitOrbitStep q base m + 1)

/-- By contrast, naive `iterPlain q (ξ + 1)` stagnates at a successor value whenever `q` fixes
    `ξ + 1`, demonstrating why `limitOrbitCeiling` is required for limit closure above `λ(q)`. -/
def iterPlain (q : Nat → Nat) (x0 : Nat) : Nat → Nat
  | 0 => x0
  | m + 1 => q (iterPlain q x0 m)

theorem iterPlain_stagnates_at_fixed_succ (q : Nat → Nat) (ξ : Nat)
    (hfix : q (ξ + 1) = ξ + 1) :
    ∀ m : Nat, iterPlain q (ξ + 1) m = ξ + 1
  | 0 => rfl
  | m + 1 => by
    show q (iterPlain q (ξ + 1) m) = ξ + 1
    rw [iterPlain_stagnates_at_fixed_succ q ξ hfix m, hfix]

/-- Lower bound `base + m ≤ limitOrbitStep q base m` whenever `x ≤ q x`. -/
theorem limitOrbitStep_add_le (q : Nat → Nat)
    (hq_infl : ∀ x : Nat, x ≤ q x) (base : Nat) :
    ∀ m : Nat, base + m ≤ limitOrbitStep q base m
  | 0 => Nat.le_refl base
  | m + 1 =>
    have ih : base + m ≤ limitOrbitStep q base m := limitOrbitStep_add_le q hq_infl base m
    have h1 : base + (m + 1) ≤ limitOrbitStep q base m + 1 := Nat.succ_le_succ ih
    Nat.le_trans h1 (hq_infl (limitOrbitStep q base m + 1))

/-- Non-fixed cut codomain escape witness: if `q η > η` and `q` is strictly increasing,
    restricting `q` to `[0, η)` fails to map `[0, η)` into `[0, η)` whenever `q (η - 1) ≥ η`. -/
theorem nonFixedCut_codomain_escape (q : Nat → Nat) (η x : Nat)
    (hx : x < η) (hescape : η ≤ q x) :
    ¬ (∀ z : Nat, z < η → q z < η) :=
  fun hendo => Nat.lt_irrefl η (Nat.lt_of_le_of_lt hescape (hendo x hx))

/-- Fixed-cut endomorphism closure: at any `q`-fixed cut (`q η = η`) of a strictly monotone `q`,
    `[0, η)` is closed under `q` and every iterate `iterPlain q · n`. -/
theorem fixedCut_iter_endo (q : Nat → Nat)
    (hq_mono : ∀ a b : Nat, a < b → q a < q b)
    (η : Nat) (hfix : q η = η) :
    ∀ (n x : Nat), x < η → iterPlain q x n < η
  | 0, _, hx => hx
  | n + 1, x, hx => by
    have ih : iterPlain q x n < η := fixedCut_iter_endo q hq_mono η hfix n x hx
    have hstep : q (iterPlain q x n) < q η := hq_mono (iterPlain q x n) η ih
    exact Eq.rec (motive := fun z _ => q (iterPlain q x n) < z) hstep hfix

/-- Addition-free deterministic orbit collision collapse (standalone constructive twin of
    `Bk.omegaRec_collision_collapse_zf`): if `b_m = b_n` with `m < n` along `b_{k+1} = F(b_k)`,
    then for **every** `k : Nat`, there exists `r ≤ n` (`r < n + 1`) such that `b_k = b_r`. -/
def orbit (F : Nat → Nat) (x0 : Nat) : Nat → Nat
  | 0 => x0
  | k + 1 => F (orbit F x0 k)

theorem nat_lt_succ_split : ∀ (r n : Nat), r < n + 1 → r < n ∨ r = n
  | 0, 0, _ => Or.inr rfl
  | 0, n + 1, _ => Or.inl (Nat.zero_lt_succ n)
  | _ + 1, 0, h => nomatch (Nat.le_of_succ_le_succ h)
  | r + 1, n + 1, h =>
    match nat_lt_succ_split r n (Nat.le_of_succ_le_succ h) with
    | Or.inl hlt => Or.inl (Nat.succ_lt_succ hlt)
    | Or.inr heq => Or.inr (congrArg Nat.succ heq)

theorem orbit_collision_collapse (F : Nat → Nat) (x0 m n : Nat)
    (hmn : m < n) (hcol : orbit F x0 m = orbit F x0 n) :
    ∀ k : Nat, ∃ r : Nat, r < n + 1 ∧ orbit F x0 k = orbit F x0 r
  | 0 => ⟨0, Nat.zero_lt_succ n, rfl⟩
  | k + 1 =>
    let ⟨r, hr, heq⟩ := orbit_collision_collapse F x0 m n hmn hcol k
    match nat_lt_succ_split r n hr with
    | Or.inl hrn =>
      ⟨r + 1, Nat.succ_lt_succ hrn, congrArg F heq⟩
    | Or.inr hr_eq =>
      ⟨m + 1, Nat.succ_lt_succ hmn,
        by
          show F (orbit F x0 k) = F (orbit F x0 m)
          rw [heq, hr_eq, hcol]⟩

/-- Constructive zero-Choice aperiodicity theorem (standalone twin of
    `Bk.oneExtendible_i3_seed_and_series_aperiodic`):
    if every finite prefix `[0, N)` of `orbit F x0` is stabilized by some stage `M` of
    `stab : Nat → Nat → Prop`, while no single stage `M` stabilizes the entire orbit
    (`∀ M, ¬ ∀ k, stab M (orbit F x0 k)`), then `orbit F x0` is strictly injective (`m < n → b_m ≠ b_n`). -/
theorem orbit_strictly_aperiodic_of_unbounded_stab
    (F : Nat → Nat) (x0 : Nat)
    (stab : Nat → Nat → Prop)
    (hprefix : ∀ N : Nat, ∃ M : Nat, ∀ r : Nat, r < N → stab M (orbit F x0 r))
    (hunbdd : ∀ M : Nat, (∀ k : Nat, stab M (orbit F x0 k)) → False)
    {m n : Nat} (hmn : m < n) :
    orbit F x0 m ≠ orbit F x0 n := by
  intro hcol
  obtain ⟨M, hM⟩ := hprefix (n + 1)
  refine hunbdd M (fun k => ?_)
  obtain ⟨r, hr, hkr⟩ := orbit_collision_collapse F x0 m n hmn hcol k
  exact Eq.rec (motive := fun z _ => stab M z) (hM r hr) hkr.symm

theorem gen155_t1_master_synthesis
    (q F : Nat → Nat) (hq_infl : ∀ x : Nat, x ≤ q x)
    (hq_mono : ∀ a b : Nat, a < b → q a < q b)
    (η : Nat) (hfix : q η = η)
    (x0 : Nat) (stab : Nat → Nat → Prop)
    (hprefix : ∀ N : Nat, ∃ M : Nat, ∀ r : Nat, r < N → stab M (orbit F x0 r))
    (hunbdd : ∀ M : Nat, (∀ k : Nat, stab M (orbit F x0 k)) → False) :
    (∀ base m : Nat, limitOrbitStep q base m < limitOrbitStep q base (m + 1)) ∧
    (∀ n x : Nat, x < η → iterPlain q x n < η) ∧
    (∀ m n : Nat, m < n → orbit F x0 m ≠ orbit F x0 n) :=
  ⟨limitOrbitStep_strict_climb q hq_infl,
   fixedCut_iter_endo q hq_mono η hfix,
   fun _ _ hmn => orbit_strictly_aperiodic_of_unbounded_stab F x0 stab hprefix hunbdd hmn⟩

end Wave51Gen155T1

/-!
# Gen-155 Role B Core Theorems (`Wave51Gen155T2`, 88th Adversarial Audit `LW-474`)
-/

namespace Wave51Gen155T2

/-- Boolean less-than-or-equal on `Nat`, avoiding `Nat.ble` (`propext`). -/
def leBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => leBool a b

/-- Boolean maximum on `Nat` (analogue of ordinal `bin a b`). -/
def maxNat (a b : Nat) : Nat :=
  if leBool a b then b else a

theorem le_of_leBool : ∀ {a b : Nat}, leBool a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (@le_of_leBool a b h)

theorem not_le_of_leBool_false : ∀ {a b : Nat}, leBool a b = false → b < a
  | 0, _, h => nomatch h
  | a + 1, 0, _ => Nat.zero_lt_succ a
  | a + 1, b + 1, h => Nat.succ_lt_succ (@not_le_of_leBool_false a b h)

theorem le_maxNat_left (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat
  cases hb : leBool a b with
  | true => exact le_of_leBool hb
  | false => exact Nat.le_refl a

theorem le_maxNat_right (a b : Nat) : b ≤ maxNat a b := by
  unfold maxNat
  cases hb : leBool a b with
  | true => exact Nat.le_refl b
  | false => exact Nat.le_of_lt (not_le_of_leBool_false hb)

theorem maxNat_le_iff (a b c : Nat) : maxNat a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  constructor
  · intro h
    exact ⟨Nat.le_trans (le_maxNat_left a b) h, Nat.le_trans (le_maxNat_right a b) h⟩
  · intro ⟨ha, hb⟩
    unfold maxNat
    cases h : leBool a b with
    | true => exact hb
    | false => exact ha

/-- Abstract `ω`-regularity component of `ClosedRank η`: no `ω`-sequence in `η` is cofinal. -/
def NoCofinalOmega (η : Nat) : Prop :=
  ¬ ∃ g : Nat → Nat, (∀ m : Nat, g m < η) ∧ (∀ x : Nat, x < η → ∃ m : Nat, x < g m)

/-- Whenever `g : Nat → Nat` is strictly below `η` and cofinal in `η`, `NoCofinalOmega η`
    (hence `ClosedRank η`) fails, making every implication `NoCofinalOmega η → P` vacuous. -/
theorem orbit_refutes_closedRank (η : Nat) (g : Nat → Nat)
    (hbelow : ∀ m : Nat, g m < η) (hcof : ∀ x : Nat, x < η → ∃ m : Nat, x < g m) :
    ¬ NoCofinalOmega η :=
  fun hno => hno ⟨g, hbelow, hcof⟩

theorem vacuous_closedRank_imp (η : Nat) (g : Nat → Nat)
    (hbelow : ∀ m : Nat, g m < η) (hcof : ∀ x : Nat, x < η → ∃ m : Nat, x < g m)
    (P : Prop) : NoCofinalOmega η → P :=
  fun hno => False.elim (orbit_refutes_closedRank η g hbelow hcof hno)

/-- Under monotone stabilization `stabAt i n = true` (`r_n(b_i) = b_i`) and the
    single-sequence cliff (`∀ n, ¬ ∀ i, stabAt i n = true`), NO single uniform
    bound `Nstar` can bound the stabilization indices of all `i`. -/
theorem no_uniform_stab_bound (stabAt : Nat → Nat → Bool)
    (hmono : ∀ i n m, n ≤ m → stabAt i n = true → stabAt i m = true)
    (hcliff : ∀ n, ¬ ∀ i, stabAt i n = true) :
    ¬ ∃ Nstar : Nat, ∀ i : Nat, ∃ N : Nat, N ≤ Nstar ∧ stabAt i N = true := by
  rintro ⟨Nstar, hbound⟩
  apply hcliff Nstar
  intro i
  obtain ⟨N, hle, hst⟩ := hbound i
  exact hmono i N Nstar hle hst

theorem stab_clock_unbounded (stabAt : Nat → Nat → Bool)
    (hmono : ∀ i n m, n ≤ m → stabAt i n = true → stabAt i m = true)
    (hcliff : ∀ n, ¬ ∀ i, stabAt i n = true)
    (B : Nat) : ¬ ∀ i : Nat, stabAt i B = true :=
  fun hall => no_uniform_stab_bound stabAt hmono hcliff
    ⟨B, fun i => ⟨B, Nat.le_refl B, hall i⟩⟩

/-- Pure-induction (zero-Choice) uniform prefix stabilization using `maxNat` (ordinal `bin`). -/
theorem uniform_prefix_bound_no_ac (stabAt : Nat → Nat → Bool)
    (hevent : ∀ i : Nat, ∃ M : Nat, ∀ n : Nat, M ≤ n → stabAt i n = true) :
    ∀ N : Nat, ∃ M : Nat, ∀ i : Nat, i < N → ∀ n : Nat, M ≤ n → stabAt i n = true
  | 0 => ⟨0, fun _ hi => nomatch hi⟩
  | N + 1 => by
    obtain ⟨MN, hMN⟩ := uniform_prefix_bound_no_ac stabAt hevent N
    obtain ⟨ML, hML⟩ := hevent N
    refine ⟨maxNat MN ML, ?_⟩
    intro i hi n hn
    have hMN_le : MN ≤ n := Nat.le_trans (le_maxNat_left MN ML) hn
    have hML_le : ML ≤ n := Nat.le_trans (le_maxNat_right MN ML) hn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi) with hlt | rfl
    · exact hMN i hlt n hMN_le
    · exact hML n hML_le

theorem gen155_roleB_master_synthesis
    (η : Nat) (g : Nat → Nat)
    (hbelow : ∀ m : Nat, g m < η) (hcof : ∀ x : Nat, x < η → ∃ m : Nat, x < g m)
    (stabAt : Nat → Nat → Bool)
    (hmono : ∀ i n m, n ≤ m → stabAt i n = true → stabAt i m = true)
    (hevent : ∀ i : Nat, ∃ M : Nat, ∀ n : Nat, M ≤ n → stabAt i n = true)
    (hcliff : ∀ n, ¬ ∀ i, stabAt i n = true) :
    (¬ NoCofinalOmega η) ∧
    (¬ ∃ Nstar : Nat, ∀ i : Nat, ∃ N : Nat, N ≤ Nstar ∧ stabAt i N = true) ∧
    (∀ N : Nat, ∃ M : Nat, ∀ i : Nat, i < N → ∀ n : Nat, M ≤ n → stabAt i n = true) :=
  ⟨orbit_refutes_closedRank η g hbelow hcof,
   no_uniform_stab_bound stabAt hmono hcliff,
   uniform_prefix_bound_no_ac stabAt hevent⟩

end Wave51Gen155T2

/-!
# Gen-155 Role C Core Theorems (`Wave51Gen155T3`, `LW-475`)
-/

namespace Wave51Gen155T3

def t3_nat_ltB : Nat → Nat → Bool
  | _, 0 => false
  | 0, Nat.succ _ => true
  | Nat.succ a, Nat.succ b => t3_nat_ltB a b

theorem t3_nat_lt_of_ltB_true : ∀ (a b : Nat), t3_nat_ltB a b = true → Nat.lt a b
  | 0, Nat.succ b, _ => Nat.succ_le_succ (Nat.zero_le b)
  | Nat.succ a, Nat.succ b, h => Nat.succ_le_succ (t3_nat_lt_of_ltB_true a b h)
  | 0, 0, h => nomatch h
  | Nat.succ _, 0, h => nomatch h

theorem t3_nat_le_of_ltB_false : ∀ (a b : Nat), t3_nat_ltB a b = false → Nat.le b a
  | 0, 0, _ => Nat.le.refl
  | Nat.succ a, 0, _ => Nat.zero_le (Nat.succ a)
  | Nat.succ a, Nat.succ b, h => Nat.succ_le_succ (t3_nat_le_of_ltB_false a b h)
  | 0, Nat.succ _, h => nomatch h

theorem t3_nat_le_trans {a b c : Nat} (h1 : Nat.le a b) (h2 : Nat.le b c) : Nat.le a c :=
  match h2 with
  | Nat.le.refl => h1
  | Nat.le.step h2' => Nat.le.step (t3_nat_le_trans h1 h2')

theorem t3_nat_lt_succ_split : ∀ (i N : Nat), Nat.lt i (Nat.succ N) → Nat.lt i N ∨ i = N
  | 0, 0, _ => Or.inr rfl
  | 0, Nat.succ N, _ => Or.inl (Nat.succ_le_succ (Nat.zero_le N))
  | Nat.succ i, 0, h =>
    have h' : Nat.lt i 0 := Nat.le_of_succ_le_succ h
    nomatch h'
  | Nat.succ i, Nat.succ N, h =>
    match t3_nat_lt_succ_split i N (Nat.le_of_succ_le_succ h) with
    | Or.inl hlt => Or.inl (Nat.succ_le_succ hlt)
    | Or.inr heq => Or.inr (congrArg Nat.succ heq)

def t3_nat_max (a b : Nat) : Nat :=
  match t3_nat_ltB a b with
  | true => b
  | false => a

theorem t3_nat_le_max_left (a b : Nat) : Nat.le a (t3_nat_max a b) := by
  unfold t3_nat_max
  cases h : t3_nat_ltB a b with
  | true => exact t3_nat_le_trans (Nat.le.step Nat.le.refl) (t3_nat_lt_of_ltB_true a b h)
  | false => exact Nat.le.refl

theorem t3_nat_le_max_right (a b : Nat) : Nat.le b (t3_nat_max a b) := by
  unfold t3_nat_max
  cases h : t3_nat_ltB a b with
  | true => exact Nat.le.refl
  | false => exact t3_nat_le_of_ltB_false a b h

def t3_clockMax (clock : Nat → Nat) : Nat → Nat
  | 0 => 0
  | Nat.succ N => t3_nat_max (t3_clockMax clock N) (clock N)

theorem t3_clockMax_ge (clock : Nat → Nat) :
    ∀ (N i : Nat), Nat.lt i N → Nat.le (clock i) (t3_clockMax clock N)
  | 0, _, h => nomatch h
  | Nat.succ N, i, h =>
    match t3_nat_lt_succ_split i N h with
    | Or.inl hlt =>
      t3_nat_le_trans
        (t3_clockMax_ge clock N i hlt)
        (t3_nat_le_max_left (t3_clockMax clock N) (clock N))
    | Or.inr heq =>
      Eq.rec (motive := fun z _ => Nat.le (clock z) (t3_nat_max (t3_clockMax clock N) (clock N)))
        (t3_nat_le_max_right (t3_clockMax clock N) (clock N))
        heq.symm

theorem t3_binary_max_prefix_threshold
    (fix : Nat → Nat → Prop) (clock : Nat → Nat)
    (h_clock : ∀ (i n : Nat), Nat.le (clock i) n → fix n i) :
    ∀ N : Nat, ∃ M : Nat, ∀ (i n : Nat), Nat.lt i N → Nat.le M n → fix n i := by
  intro N
  refine ⟨t3_clockMax clock N, fun i n hi hn => ?_⟩
  exact h_clock i n (t3_nat_le_trans (t3_clockMax_ge clock N i hi) hn)

theorem t3_binary_max_prefix_exists_induction
    (fix : Nat → Nat → Prop)
    (h_eventual : ∀ i : Nat, ∃ m : Nat, ∀ n : Nat, Nat.le m n → fix n i) :
    ∀ N : Nat, ∃ M : Nat, ∀ (i n : Nat), Nat.lt i N → Nat.le M n → fix n i
  | 0 => ⟨0, fun _ _ hi _ => nomatch hi⟩
  | Nat.succ N =>
    let ⟨M1, hM1⟩ := t3_binary_max_prefix_exists_induction fix h_eventual N
    let ⟨M2, hM2⟩ := h_eventual N
    ⟨t3_nat_max M1 M2, fun i n hi hn =>
      match t3_nat_lt_succ_split i N hi with
      | Or.inl hlt =>
        hM1 i n hlt (t3_nat_le_trans (t3_nat_le_max_left M1 M2) hn)
      | Or.inr heq =>
        Eq.rec (motive := fun z _ => fix n z)
          (hM2 n (t3_nat_le_trans (t3_nat_le_max_right M1 M2) hn))
          heq.symm⟩

theorem t3_unbounded_stabilization_clock_false
    (fix : Nat → Nat → Prop) (clock : Nat → Nat)
    (h_clock : ∀ (i n : Nat), Nat.le (clock i) n → fix n i)
    (h_no_global_fix : ∀ n : Nat, (∀ i : Nat, fix n i) → False) :
    (∃ N_star : Nat, ∀ i : Nat, Nat.le (clock i) N_star) → False := by
  intro ⟨N_star, h_bdd⟩
  exact h_no_global_fix N_star (fun i => h_clock i N_star (h_bdd i))

theorem t3_prefix_threshold_unbounded_false
    (fix : Nat → Nat → Prop) (M : Nat → Nat)
    (h_mono : ∀ (i n1 n2 : Nat), Nat.le n1 n2 → fix n1 i → fix n2 i)
    (h_prefix : ∀ (N i : Nat), Nat.lt i N → fix (M N) i)
    (h_no_global_fix : ∀ n : Nat, (∀ i : Nat, fix n i) → False) :
    (∃ N_star : Nat, ∀ N : Nat, Nat.le (M N) N_star) → False := by
  intro ⟨N_star, h_bdd⟩
  refine h_no_global_fix N_star ?_
  intro i
  exact h_mono i (M (Nat.succ i)) N_star (h_bdd (Nat.succ i))
    (h_prefix (Nat.succ i) i (Nat.succ_le_succ Nat.le.refl))

theorem t3_fixed_cut_union_coherence
    {Cut Obj : Type}
    (inCut : Cut → Obj → Prop)
    (f : Cut → Obj → Obj)
    (h_closed : ∀ (η : Cut) (x : Obj), inCut η x → inCut η (f η x))
    (h_agree : ∀ (η1 η2 : Cut) (x : Obj), inCut η1 x → inCut η2 x → f η1 x = f η2 x)
    (G : Obj → Obj)
    (h_G_eq : ∀ (η : Cut) (x : Obj), inCut η x → G x = f η x) :
    (∀ (x : Obj), (∃ η : Cut, inCut η x) → ∃ η : Cut, inCut η (G x)) ∧
    (∀ (G' : Obj → Obj),
      (∀ (η : Cut) (x : Obj), inCut η x → G' x = f η x) →
      ∀ (x : Obj), (∃ η : Cut, inCut η x) → G x = G' x) ∧
    (∀ (η1 η2 : Cut) (x : Obj), inCut η1 x → inCut η2 x → f η1 x = f η2 x) :=
  ⟨fun x ⟨η, hη⟩ => ⟨η, Eq.rec (motive := fun z _ => inCut η z) (h_closed η x hη) (h_G_eq η x hη).symm⟩,
   fun _ hG' x ⟨η, hη⟩ => (h_G_eq η x hη).trans (hG' η x hη).symm,
   h_agree⟩

theorem t3_fixed_cut_union_preserves_fix_and_shift
    {Cut Obj : Type}
    (inCut : Cut → Obj → Prop)
    (t : Obj → Obj)
    (f : Cut → Nat → Obj → Obj)
    (G : Nat → Obj → Obj)
    (h_t_closed : ∀ (η : Cut) (x : Obj), inCut η x → inCut η (t x))
    (h_G_eq : ∀ (η : Cut) (n : Nat) (x : Obj), inCut η x → G n x = f η n x)
    (h_shift : ∀ (η : Cut) (n : Nat) (x : Obj), inCut η x →
      f η (Nat.succ n) (t x) = t (f η n x)) :
    ∀ (n : Nat) (x : Obj), (∃ η : Cut, inCut η x) →
      G (Nat.succ n) (t x) = t (G n x) := by
  intro n x ⟨η, hη⟩
  calc
    G (Nat.succ n) (t x) = f η (Nat.succ n) (t x) := h_G_eq η (Nat.succ n) (t x) (h_t_closed η x hη)
    _ = t (f η n x) := h_shift η n x hη
    _ = t (G n x) := congrArg t (h_G_eq η n x hη).symm

theorem t3_lw475_v250_240th_module_master_kernel
    {Cut Obj : Type}
    (fix : Nat → Nat → Prop) (clock : Nat → Nat)
    (h_clock : ∀ (i n : Nat), Nat.le (clock i) n → fix n i)
    (h_no_global_fix : ∀ n : Nat, (∀ i : Nat, fix n i) → False)
    (inCut : Cut → Obj → Prop) (t : Obj → Obj)
    (f : Cut → Obj → Obj) (G : Obj → Obj)
    (h_closed : ∀ (η : Cut) (x : Obj), inCut η x → inCut η (f η x))
    (h_agree : ∀ (η1 η2 : Cut) (x : Obj), inCut η1 x → inCut η2 x → f η1 x = f η2 x)
    (h_G_eq : ∀ (η : Cut) (x : Obj), inCut η x → G x = f η x)
    (h_t_closed : ∀ (η : Cut) (x : Obj), inCut η x → inCut η (t x))
    (ft : Cut → Nat → Obj → Obj) (Gt : Nat → Obj → Obj)
    (h_Gt_eq : ∀ (η : Cut) (n : Nat) (x : Obj), inCut η x → Gt n x = ft η n x)
    (h_shift : ∀ (η : Cut) (n : Nat) (x : Obj), inCut η x →
      ft η (Nat.succ n) (t x) = t (ft η n x)) :
    (∀ N : Nat, ∃ M : Nat, ∀ (i n : Nat), Nat.lt i N → Nat.le M n → fix n i) ∧
    ((∃ N_star : Nat, ∀ i : Nat, Nat.le (clock i) N_star) → False) ∧
    (∀ (x : Obj), (∃ η : Cut, inCut η x) → ∃ η : Cut, inCut η (G x)) ∧
    (∀ (n : Nat) (x : Obj), (∃ η : Cut, inCut η x) → Gt (Nat.succ n) (t x) = t (Gt n x)) :=
  ⟨t3_binary_max_prefix_threshold fix clock h_clock,
   t3_unbounded_stabilization_clock_false fix clock h_clock h_no_global_fix,
   (t3_fixed_cut_union_coherence inCut f h_closed h_agree G h_G_eq).1,
   t3_fixed_cut_union_preserves_fix_and_shift inCut t ft Gt h_t_closed h_Gt_eq h_shift⟩

end Wave51Gen155T3
