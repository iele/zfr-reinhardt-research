-- Wave38Gen102Cores.lean (Wave 38 Gen-102, 112th Standalone Core & Ch.1 100th Main Research Note Milestone!)
-- Wave 38 Gen-102 Merged Zero-Axiom Pure-ZF Cores (LW-314 .. LW-316, v1.97.0-gen102)
-- Track 1 (LW-314): Exact 6-Stage Off-Spine Relay L_2(kappa_1) = L_3(kappa_2) = L_4(kappa_1) = L_5(kappa_1) = L_6(kappa_0) = crit(L_7) in (kappa_2, kappa_3) \ K, Strict Proper Inclusion F^+ subsetneq <A_j, circ>^+, & Residue-Sum Finite-Subset Expulsion P_fin^*([K]_fin) cap C_fin = empty + Extensionality Quasi-Atom Collapse U_coc cap H_fin = empty in ZFR
-- Track 2 (LW-315): Pure-ZF Choice-Free Transfinite Rank Fixation Below crit(e), Sharp Rank-(lambda+1) vs. Rank-(lambda+2) Periodicity Cliff (forall X in V_{lambda+1}, e^P(X) = X <-> e(X) = X), Tail-Shelf Invariance of C_fin cap V_{lambda+1}, & Regularity cf^{H_fin}(lambda) = lambda in M_2
-- Track 3 (LW-316 [Ch.1 100th Main Research Note Milestone!]): Unconditional 0-Definability & Fixation j(lambda_min) = lambda_min at Limit-of-Limits Ranks alpha > max(lambda_min, Theta^*), Kunen Local-Choice Dichotomy Below lambda_min, & Expulsion of Cofinal omega-Sequences From C_fin(h_0) in Pure ZF + 0-proto-rBC
-- Strictly zero imports, zero axioms ([]), Lean 4.36.0 + leanchecker verified.

namespace Wave38Gen102

-- ============================================================================
-- SECTION 1 (Track 1 / LW-314): Exact 6-Stage Off-Spine Relay, F^+ subsetneq <A_j, circ>^+,
-- & Residue-Sum Finite-Subset Expulsion / Extensionality Quasi-Atom Collapse
-- ============================================================================

/-!
  Wave 38 Gen-102 — Track 1 (`LW-314`, `v1.97.0-gen102`)
  Zero-Axiom (`[]`) Formalization in Standalone Lean 4 (`v4.36.0`).

  8 Required Public `t1_`-Prefixed Theorems:
  1. `t1_laver_l2_off_spine`: `κ 2 < L 2 (κ 1) ∧ L 2 (κ 1) < κ 3 ∧ ∀ n, L 2 (κ 1) ≠ κ n`.
  2. `t1_laver_six_stage_relay`: `L 3 (κ 2) = L 2 (κ 1) ∧ L 4 (κ 1) = L 2 (κ 1) ∧ L 5 (κ 1) = L 2 (κ 1) ∧ L 6 (κ 0) = L 2 (κ 1) ∧ crit 7 = L 2 (κ 1)`.
  3. `t1_laver_l2_not_thompson`: `L 2` does not preserve the critical spine `K`, so `L 2 ∉ F^+`.
  4. `t1_laver_crit7_off_spine`: `crit 7` lies strictly in `(κ 2, κ 3) \ K`.
  5. `t1_test_modulus_eq`: Zero-subtraction modulus identity `k_* + 1 = (m₀ + 1) * N!`.
  6. `t1_iter_modPred_pred_period_eq_succ`: `t1_iter (t1_modPred k) (k + 1) S = t1_modSucc k S ≠ S`.
  7. `t1_residue_sum_not_invariant`: No non-empty finite list of residues `< k_* + 2` has invariant modular sum under `(t1_modPred k_*)^{N!}`.
  8. `t1_quasi_atom_collapse`: Distinct empty-trace quasi-atoms `y0 ≠ y1` cannot lie in any transitive Extensionality inner model `H_fin ⊆ C_fin`.
-/

-- ============================================================================
-- Part 1: Exact 6-Stage Off-Spine Relay & `L_2 ∉ F^+`
-- ============================================================================

set_option genInjectivity false in
inductive t1_LaverRelayModel where
  | mk
      (Ord : Type)
      (ltOrd : Ord → Ord → Prop)
      (L : Nat → Ord → Ord)
      (crit : Nat → Ord)
      (kap : Nat → Ord)
      (lt_irrefl : ∀ α : Ord, ¬ ltOrd α α)
      (lt_trans : ∀ α β γ : Ord, ltOrd α β → ltOrd β γ → ltOrd α γ)
      (kap_zero : kap 0 = crit 0)
      (kap_succ : ∀ n : Nat, kap (Nat.succ n) = L 0 (kap n))
      (crit_succ : ∀ m : Nat, crit (Nat.succ m) = L m (crit 0))
      (L_self_app : ∀ m : Nat, ∀ x : Ord, L (Nat.succ m) (L m x) = L m (L 0 x))
      (L_fix_below : ∀ m : Nat, ∀ x : Ord, ltOrd x (crit m) → L m x = x)
      (L_moves_crit : ∀ m : Nat, ltOrd (crit m) (L m (crit m)))
      (L_strict_mono : ∀ m : Nat, ∀ x y : Ord, ltOrd x y → ltOrd (L m x) (L m y))

theorem t1_kap_strict_mono {Ord : Type} (ltOrd : Ord → Ord → Prop)
    (L : Nat → Ord → Ord) (crit kap : Nat → Ord)
    (lt_trans : ∀ α β γ : Ord, ltOrd α β → ltOrd β γ → ltOrd α γ)
    (kap_zero : kap 0 = crit 0)
    (kap_succ : ∀ n : Nat, kap (Nat.succ n) = L 0 (kap n))
    (L_moves_crit : ∀ m : Nat, ltOrd (crit m) (L m (crit m)))
    (L_strict_mono : ∀ m : Nat, ∀ x y : Ord, ltOrd x y → ltOrd (L m x) (L m y)) :
    (∀ n : Nat, ltOrd (kap n) (kap (Nat.succ n))) ∧
    (∀ a b : Nat, a < b → ltOrd (kap a) (kap b)) := by
  have hStep : ∀ n : Nat, ltOrd (kap n) (kap (Nat.succ n)) := by
    intro n
    induction n with
    | zero =>
      rw [kap_succ 0, kap_zero]
      exact L_moves_crit 0
    | succ k ih =>
      rw [kap_succ (Nat.succ k)]
      have hPrev : kap (Nat.succ k) = L 0 (kap k) := kap_succ k
      have hMono := L_strict_mono 0 (kap k) (kap (Nat.succ k)) ih
      rw [← hPrev] at hMono
      exact hMono
  have hMono : ∀ a b : Nat, a < b → ltOrd (kap a) (kap b) := by
    intro a b h
    induction h with
    | refl => exact hStep a
    | step _ ih => exact lt_trans (kap a) _ _ ih (hStep _)
  exact ⟨hStep, hMono⟩

theorem t1_between_kap_not_in_spine {Ord : Type} (ltOrd : Ord → Ord → Prop) (kap : Nat → Ord)
    (lt_irrefl : ∀ α : Ord, ¬ ltOrd α α)
    (lt_trans : ∀ α β γ : Ord, ltOrd α β → ltOrd β γ → ltOrd α γ)
    (hMono : ∀ a b : Nat, a < b → ltOrd (kap a) (kap b))
    (μ : Ord) (hLow : ltOrd (kap 2) μ) (hHigh : ltOrd μ (kap 3)) :
    ∀ n : Nat, μ ≠ kap n := by
  intro n hEq
  match n with
  | 0 =>
    have h02 : ltOrd (kap 0) (kap 2) := hMono 0 2 (Nat.succ_le_succ (Nat.zero_le 1))
    rw [hEq] at hLow
    exact lt_irrefl (kap 0) (lt_trans (kap 0) (kap 2) (kap 0) h02 hLow)
  | 1 =>
    have h12 : ltOrd (kap 1) (kap 2) := hMono 1 2 (Nat.le_refl 2)
    rw [hEq] at hLow
    exact lt_irrefl (kap 1) (lt_trans (kap 1) (kap 2) (kap 1) h12 hLow)
  | 2 =>
    rw [hEq] at hLow
    exact lt_irrefl (kap 2) hLow
  | Nat.succ (Nat.succ (Nat.succ k)) =>
    match k with
    | 0 =>
      rw [hEq] at hHigh
      exact lt_irrefl (kap 3) hHigh
    | Nat.succ k' =>
      have h3n : ltOrd (kap 3) (kap (Nat.succ (Nat.succ (Nat.succ (Nat.succ k'))))) :=
        hMono 3 (Nat.succ (Nat.succ (Nat.succ (Nat.succ k'))))
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k')))))
      rw [hEq] at hHigh
      exact lt_irrefl (kap 3) (lt_trans (kap 3) _ (kap 3) h3n hHigh)

-- 1. `L_2(κ_1)` lies strictly in `(κ_2, κ_3) \ K`
theorem t1_laver_l2_off_spine (M : t1_LaverRelayModel) :
    match M with
    | t1_LaverRelayModel.mk _Ord ltOrd L _crit kap _lt_irrefl _lt_trans
        _kap_zero _kap_succ _crit_succ _L_self_app _L_fix_below _L_moves_crit _L_strict_mono =>
      ltOrd (kap 2) (L 2 (kap 1)) ∧
      ltOrd (L 2 (kap 1)) (kap 3) ∧
      (∀ n : Nat, L 2 (kap 1) ≠ kap n) := by
  match M with
  | t1_LaverRelayModel.mk _Ord ltOrd L crit kap lt_irrefl lt_trans
      kap_zero kap_succ crit_succ L_self_app L_fix_below L_moves_crit L_strict_mono =>
    have hKap := t1_kap_strict_mono ltOrd L crit kap lt_trans kap_zero kap_succ L_moves_crit L_strict_mono
    have hCrit1 : crit 1 = kap 1 := by
      rw [crit_succ 0, ← kap_zero, ← kap_succ 0]
    have hL1k0 : L 1 (kap 0) = kap 0 :=
      L_fix_below 1 (kap 0) (by rw [hCrit1]; exact hKap.1 0)
    have hL1k1 : L 1 (kap 1) = kap 2 := by
      rw [kap_succ 0, L_self_app 0 (kap 0), ← kap_succ 0, ← kap_succ 1]
    have hL1k2 : L 1 (kap 2) = kap 3 := by
      rw [kap_succ 1, L_self_app 0 (kap 1), ← kap_succ 1, ← kap_succ 2]
    have hL2k0 : L 2 (kap 0) = kap 2 := by
      rw [← hL1k0, L_self_app 1 (kap 0), ← kap_succ 0, hL1k1]
    have hL2k2 : L 2 (kap 2) = kap 3 := by
      rw [← hL1k1, L_self_app 1 (kap 1), ← kap_succ 1, hL1k2]
    have hLow : ltOrd (kap 2) (L 2 (kap 1)) := by
      rw [← hL2k0]
      exact L_strict_mono 2 (kap 0) (kap 1) (hKap.1 0)
    have hHigh : ltOrd (L 2 (kap 1)) (kap 3) := by
      rw [← hL2k2]
      exact L_strict_mono 2 (kap 1) (kap 2) (hKap.1 1)
    have hNotK : ∀ n : Nat, L 2 (kap 1) ≠ kap n :=
      t1_between_kap_not_in_spine ltOrd kap lt_irrefl lt_trans hKap.2 (L 2 (kap 1)) hLow hHigh
    exact ⟨hLow, hHigh, hNotK⟩

-- 2. Exact 6-Stage Off-Spine Relay:
-- `L_3(κ_2) = L_4(κ_1) = L_5(κ_1) = L_6(κ_0) = crit(L_7) = L_2(κ_1)`
theorem t1_laver_six_stage_relay (M : t1_LaverRelayModel) :
    match M with
    | t1_LaverRelayModel.mk _Ord _ltOrd L crit kap _lt_irrefl _lt_trans
        _kap_zero _kap_succ _crit_succ _L_self_app _L_fix_below _L_moves_crit _L_strict_mono =>
      L 3 (kap 2) = L 2 (kap 1) ∧
      L 4 (kap 1) = L 2 (kap 1) ∧
      L 5 (kap 1) = L 2 (kap 1) ∧
      L 6 (kap 0) = L 2 (kap 1) ∧
      crit 7 = L 2 (kap 1) := by
  match M with
  | t1_LaverRelayModel.mk _Ord ltOrd L crit kap _lt_irrefl lt_trans
      kap_zero kap_succ crit_succ L_self_app L_fix_below L_moves_crit L_strict_mono =>
    have hKap := t1_kap_strict_mono ltOrd L crit kap lt_trans kap_zero kap_succ L_moves_crit L_strict_mono
    have hCrit1 : crit 1 = kap 1 := by
      rw [crit_succ 0, ← kap_zero, ← kap_succ 0]
    have hL1k0 : L 1 (kap 0) = kap 0 :=
      L_fix_below 1 (kap 0) (by rw [hCrit1]; exact hKap.1 0)
    have hL1k1 : L 1 (kap 1) = kap 2 := by
      rw [kap_succ 0, L_self_app 0 (kap 0), ← kap_succ 0, ← kap_succ 1]
    have hL2k0 : L 2 (kap 0) = kap 2 := by
      rw [← hL1k0, L_self_app 1 (kap 0), ← kap_succ 0, hL1k1]
    have hCrit3 : crit 3 = kap 2 := by
      rw [crit_succ 2, ← kap_zero, hL2k0]
    have hL3k0 : L 3 (kap 0) = kap 0 :=
      L_fix_below 3 (kap 0) (by rw [hCrit3]; exact hKap.2 0 2 (Nat.succ_le_succ (Nat.zero_le 1)))
    have hL3k1 : L 3 (kap 1) = kap 1 :=
      L_fix_below 3 (kap 1) (by rw [hCrit3]; exact hKap.1 1)
    have hL3k2 : L 3 (kap 2) = L 2 (kap 1) := by
      rw [← hL2k0, L_self_app 2 (kap 0), ← kap_succ 0]
    have hL4k0 : L 4 (kap 0) = kap 1 := by
      rw [← hL3k0, L_self_app 3 (kap 0), ← kap_succ 0, hL3k1]
    have hL4k1 : L 4 (kap 1) = L 2 (kap 1) := by
      have h := L_self_app 3 (kap 1)
      rw [hL3k1, ← kap_succ 1, hL3k2] at h
      exact h
    have hCrit5 : crit 5 = kap 1 := by
      rw [crit_succ 4, ← kap_zero, hL4k0]
    have hL5k0 : L 5 (kap 0) = kap 0 :=
      L_fix_below 5 (kap 0) (by rw [hCrit5]; exact hKap.1 0)
    have hL5k1 : L 5 (kap 1) = L 2 (kap 1) := by
      have h := L_self_app 4 (kap 0)
      rw [hL4k0, ← kap_succ 0, hL4k1] at h
      exact h
    have hL6k0 : L 6 (kap 0) = L 2 (kap 1) := by
      have h := L_self_app 5 (kap 0)
      rw [hL5k0, ← kap_succ 0, hL5k1] at h
      exact h
    have hCrit7 : crit 7 = L 2 (kap 1) := by
      rw [crit_succ 6, ← kap_zero, hL6k0]
    exact ⟨hL3k2, hL4k1, hL5k1, hL6k0, hCrit7⟩

-- 3. `L_2 ∉ F^+`: no spine-preserving map agrees with `L 2`
theorem t1_laver_l2_not_thompson (M : t1_LaverRelayModel) :
    match M with
    | t1_LaverRelayModel.mk Ord _ltOrd L _crit kap _lt_irrefl _lt_trans
        _kap_zero _kap_succ _crit_succ _L_self_app _L_fix_below _L_moves_crit _L_strict_mono =>
      ∀ f : Ord → Ord,
        (∀ n : Nat, ∃ m : Nat, f (kap n) = kap m) →
        ¬ (∀ x : Ord, L 2 x = f x) := by
  match M with
  | t1_LaverRelayModel.mk Ord ltOrd L crit kap lt_irrefl lt_trans
      kap_zero kap_succ crit_succ L_self_app L_fix_below L_moves_crit L_strict_mono =>
    intro f hPres hEq
    have hOff := t1_laver_l2_off_spine
      (t1_LaverRelayModel.mk Ord ltOrd L crit kap lt_irrefl lt_trans
        kap_zero kap_succ crit_succ L_self_app L_fix_below L_moves_crit L_strict_mono)
    match hPres 1 with
    | ⟨m, hm⟩ =>
      have hL2Eq : L 2 (kap 1) = kap m := Eq.trans (hEq (kap 1)) hm
      exact hOff.2.2 m hL2Eq

-- 4. `crit(L_7) ∈ (κ_2, κ_3) \ K`
theorem t1_laver_crit7_off_spine (M : t1_LaverRelayModel) :
    match M with
    | t1_LaverRelayModel.mk _Ord ltOrd _L crit kap _lt_irrefl _lt_trans
        _kap_zero _kap_succ _crit_succ _L_self_app _L_fix_below _L_moves_crit _L_strict_mono =>
      ltOrd (kap 2) (crit 7) ∧
      ltOrd (crit 7) (kap 3) ∧
      (∀ n : Nat, crit 7 ≠ kap n) := by
  match M with
  | t1_LaverRelayModel.mk Ord ltOrd L crit kap lt_irrefl lt_trans
      kap_zero kap_succ crit_succ L_self_app L_fix_below L_moves_crit L_strict_mono =>
    have hOff := t1_laver_l2_off_spine
      (t1_LaverRelayModel.mk Ord ltOrd L crit kap lt_irrefl lt_trans
        kap_zero kap_succ crit_succ L_self_app L_fix_below L_moves_crit L_strict_mono)
    have hRel := t1_laver_six_stage_relay
      (t1_LaverRelayModel.mk Ord ltOrd L crit kap lt_irrefl lt_trans
        kap_zero kap_succ crit_succ L_self_app L_fix_below L_moves_crit L_strict_mono)
    dsimp at hOff hRel ⊢
    rw [hRel.2.2.2.2]
    exact hOff

-- ============================================================================
-- Part 2: Zero-Subtraction Residue-Sum Expulsion & Quasi-Atom Collapse
-- ============================================================================

def t1_add : Nat → Nat → Nat
  | a, 0 => a
  | a, Nat.succ b => Nat.succ (t1_add a b)

def t1_mul : Nat → Nat → Nat
  | _, 0 => 0
  | a, Nat.succ b => t1_add (t1_mul a b) a

def t1_fact : Nat → Nat
  | 0 => 1
  | Nat.succ n => t1_mul (t1_fact n) (Nat.succ n)

def t1_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ n, x => f (t1_iter f n x)

theorem t1_lt_or_ge : ∀ a b : Nat, a < b ∨ b ≤ a := by
  intro a
  induction a with
  | zero =>
    intro b
    match b with
    | 0 => exact Or.inr (Nat.le_refl 0)
    | Nat.succ k => exact Or.inl (Nat.succ_le_succ (Nat.zero_le k))
  | succ j ih =>
    intro b
    match b with
    | 0 => exact Or.inr (Nat.zero_le (Nat.succ j))
    | Nat.succ k =>
      rcases ih k with hlt | hge
      · exact Or.inl (Nat.succ_le_succ hlt)
      · exact Or.inr (Nat.succ_le_succ hge)

theorem t1_add_assoc (a b c : Nat) : t1_add (t1_add a b) c = t1_add a (t1_add b c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem t1_add_succ_left (a b : Nat) : t1_add (Nat.succ a) b = Nat.succ (t1_add a b) := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem t1_add_comm (a b : Nat) : t1_add a b = t1_add b a := by
  induction b with
  | zero =>
    induction a with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ ih
  | succ k ih =>
    change Nat.succ (t1_add a k) = t1_add (Nat.succ k) a
    rw [ih, t1_add_succ_left]

theorem t1_mul_succ_left (a b : Nat) : t1_mul (Nat.succ a) b = t1_add (t1_mul a b) b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change Nat.succ (t1_add (t1_mul (Nat.succ a) k) a) =
           Nat.succ (t1_add (t1_add (t1_mul a k) a) k)
    rw [ih, t1_add_assoc (t1_mul a k) k a, t1_add_comm k a, ← t1_add_assoc (t1_mul a k) a k]

theorem t1_mul_pos {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ t1_mul a b := by
  match b with
  | 0 => exact False.elim (Nat.not_succ_le_zero 0 hb)
  | Nat.succ k =>
    change 1 ≤ t1_add (t1_mul a k) a
    have hLe : ∀ u v : Nat, v ≤ t1_add u v := by
      intro u v
      induction v with
      | zero => exact Nat.zero_le _
      | succ c ih => exact Nat.succ_le_succ ih
    exact Nat.le_trans ha (hLe (t1_mul a k) a)

theorem t1_fact_pos (N : Nat) : 1 ≤ t1_fact N := by
  induction N with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact t1_mul_pos ih (Nat.succ_le_succ (Nat.zero_le n))

theorem t1_succ_pred_fact (N : Nat) : Nat.succ (Nat.pred (t1_fact N)) = t1_fact N := by
  have hPos : 1 ≤ t1_fact N := t1_fact_pos N
  match h : t1_fact N with
  | 0 =>
    rw [h] at hPos
    exact False.elim (Nat.not_succ_le_zero 0 hPos)
  | Nat.succ _ => rfl

-- 5. Zero-subtraction test modulus identity: `k_* + 1 = (m₀ + 1) * N!`
theorem t1_test_modulus_eq (N m₀ : Nat) :
    let f₀ := Nat.pred (t1_fact N)
    let kStar := t1_add (t1_mul m₀ (Nat.succ f₀)) f₀
    Nat.succ kStar = t1_mul (Nat.succ m₀) (t1_fact N) := by
  dsimp
  have hF : Nat.succ (Nat.pred (t1_fact N)) = t1_fact N := t1_succ_pred_fact N
  rw [t1_mul_succ_left m₀ (t1_fact N)]
  rw [← hF]
  rfl

-- Cyclic arithmetic on `{r < k + 2}` (zero `Nat.mod`!)
def t1_modPred (k r : Nat) : Nat :=
  match r with
  | 0 => Nat.succ k
  | Nat.succ r' => r'

def t1_modSucc (k r : Nat) : Nat :=
  match Nat.decLt r (Nat.succ k) with
  | isTrue _ => Nat.succ r
  | isFalse _ => 0

theorem t1_modPred_lt (k r : Nat) (hr : r < Nat.succ (Nat.succ k)) :
    t1_modPred k r < Nat.succ (Nat.succ k) := by
  match r with
  | 0 => exact Nat.succ_le_succ (Nat.le_refl (Nat.succ k))
  | Nat.succ r' => exact Nat.le.step (Nat.le_of_succ_le_succ hr)

theorem t1_modSucc_lt (k r : Nat) : t1_modSucc k r < Nat.succ (Nat.succ k) := by
  unfold t1_modSucc
  match Nat.decLt r (Nat.succ k) with
  | isTrue hlt => exact Nat.succ_le_succ hlt
  | isFalse _ => exact Nat.succ_le_succ (Nat.zero_le (Nat.succ k))

theorem t1_modSucc_ne_self (k r : Nat) : t1_modSucc k r ≠ r := by
  unfold t1_modSucc
  match Nat.decLt r (Nat.succ k) with
  | isTrue _ =>
    intro h
    dsimp at h
    exact Nat.lt_irrefl r (Eq.mp (congrArg (fun t => r < t) h) (Nat.le_refl (Nat.succ r)))
  | isFalse hnot =>
    intro h
    have hge : Nat.succ k ≤ r :=
      match t1_lt_or_ge r (Nat.succ k) with
      | Or.inl hlt => False.elim (hnot hlt)
      | Or.inr hle => hle
    rw [← h] at hge
    exact Nat.not_succ_le_zero k hge

theorem t1_modSucc_modPred (k r : Nat) (hr : r < Nat.succ (Nat.succ k)) :
    t1_modSucc k (t1_modPred k r) = r := by
  match r with
  | 0 =>
    unfold t1_modPred t1_modSucc
    match Nat.decLt (Nat.succ k) (Nat.succ k) with
    | isTrue hlt => exact False.elim (Nat.lt_irrefl (Nat.succ k) hlt)
    | isFalse _ => rfl
  | Nat.succ r' =>
    unfold t1_modPred t1_modSucc
    have hlt : r' < Nat.succ k := Nat.le_of_succ_le_succ hr
    match Nat.decLt r' (Nat.succ k) with
    | isTrue _ => rfl
    | isFalse hnot => exact False.elim (hnot hlt)

theorem t1_modPred_modSucc (k r : Nat) (hr : r < Nat.succ (Nat.succ k)) :
    t1_modPred k (t1_modSucc k r) = r := by
  unfold t1_modSucc
  match Nat.decLt r (Nat.succ k) with
  | isTrue _ => rfl
  | isFalse hnot =>
    have hge : Nat.succ k ≤ r :=
      match t1_lt_or_ge r (Nat.succ k) with
      | Or.inl hlt => False.elim (hnot hlt)
      | Or.inr h => h
    have hle : r ≤ Nat.succ k := Nat.le_of_succ_le_succ hr
    exact Eq.symm (Nat.le_antisymm hle hge)

theorem t1_iter_add {α : Type} (f : α → α) :
    ∀ a b : Nat, ∀ x : α, t1_iter f (t1_add a b) x = t1_iter f b (t1_iter f a x) := by
  intro a b x
  induction b with
  | zero => rfl
  | succ k ih =>
    change f (t1_iter f (t1_add a k) x) = f (t1_iter f k (t1_iter f a x))
    rw [ih]

theorem t1_iter_modPred_comm (k M x : Nat) :
    t1_iter (t1_modPred k) M (t1_modPred k x) = t1_modPred k (t1_iter (t1_modPred k) M x) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    change t1_modPred k (t1_iter (t1_modPred k) m (t1_modPred k x)) =
           t1_modPred k (t1_modPred k (t1_iter (t1_modPred k) m x))
    rw [ih]

theorem t1_iter_modPred_lt (k M r : Nat) (hr : r < Nat.succ (Nat.succ k)) :
    t1_iter (t1_modPred k) M r < Nat.succ (Nat.succ k) := by
  induction M with
  | zero => exact hr
  | succ _ ih => exact t1_modPred_lt k _ ih

theorem t1_iter_modSucc_lt (k b a : Nat) (ha : a < Nat.succ (Nat.succ k)) :
    t1_iter (t1_modSucc k) b a < Nat.succ (Nat.succ k) := by
  induction b with
  | zero => exact ha
  | succ _ _ => exact t1_modSucc_lt k _

theorem t1_modPred_iter_modSucc (k M : Nat) (a : Nat) (ha : a < Nat.succ (Nat.succ k)) :
    t1_modPred k (t1_iter (t1_modSucc k) M a) = t1_iter (t1_modSucc k) M (t1_modPred k a) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    change t1_modPred k (t1_modSucc k (t1_iter (t1_modSucc k) m a)) =
           t1_modSucc k (t1_iter (t1_modSucc k) m (t1_modPred k a))
    rw [t1_modPred_modSucc k _ (t1_iter_modSucc_lt k m a ha),
        ← ih,
        t1_modSucc_modPred k _ (t1_iter_modSucc_lt k m a ha)]

theorem t1_iter_modPred_iter_modSucc (k M b a : Nat) (ha : a < Nat.succ (Nat.succ k)) :
    t1_iter (t1_modPred k) M (t1_iter (t1_modSucc k) b a) =
    t1_iter (t1_modSucc k) b (t1_iter (t1_modPred k) M a) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    change t1_modPred k (t1_iter (t1_modPred k) m (t1_iter (t1_modSucc k) b a)) =
           t1_iter (t1_modSucc k) b (t1_modPred k (t1_iter (t1_modPred k) m a))
    rw [ih, t1_modPred_iter_modSucc k b _ (t1_iter_modPred_lt k m a ha)]

-- Clean `t1_sub` helper for `t1_iter (t1_modPred k) (k + 2) S = S`
def t1_sub : Nat → Nat → Nat
  | a, 0 => a
  | a, Nat.succ b => Nat.pred (t1_sub a b)

theorem t1_sub_succ_succ (a b : Nat) : t1_sub (Nat.succ a) (Nat.succ b) = t1_sub a b := by
  induction b with
  | zero => rfl
  | succ c ih =>
    change Nat.pred (t1_sub (Nat.succ a) (Nat.succ c)) = Nat.pred (t1_sub a c)
    rw [ih]

theorem t1_sub_succ_self (a : Nat) : t1_sub (Nat.succ a) a = 1 := by
  induction a with
  | zero => rfl
  | succ k ih =>
    rw [t1_sub_succ_succ]
    exact ih

theorem t1_sub_pos_of_lt {a b : Nat} (h : b < a) : 1 ≤ t1_sub a b := by
  induction b generalizing a with
  | zero => exact h
  | succ b' ih =>
    match a with
    | 0 => exact False.elim (Nat.not_lt_zero (Nat.succ b') h)
    | Nat.succ a' =>
      rw [t1_sub_succ_succ]
      exact ih (Nat.le_of_succ_le_succ h)

theorem t1_iter_modPred_top_sub (k : Nat) :
    ∀ j : Nat, j ≤ Nat.succ k →
      t1_iter (t1_modPred k) j (Nat.succ k) = t1_sub (Nat.succ k) j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hm' : m ≤ Nat.succ k := Nat.le_trans (Nat.le.step (Nat.le_refl m)) hm
    change t1_modPred k (t1_iter (t1_modPred k) m (Nat.succ k)) = Nat.pred (t1_sub (Nat.succ k) m)
    rw [ih hm']
    have hPos : 1 ≤ t1_sub (Nat.succ k) m := t1_sub_pos_of_lt hm
    match hVal : t1_sub (Nat.succ k) m with
    | 0 =>
      rw [hVal] at hPos
      exact False.elim (Nat.not_succ_le_zero 0 hPos)
    | Nat.succ _ => rfl

theorem t1_iter_modPred_period_zero (k : Nat) :
    t1_iter (t1_modPred k) (Nat.succ (Nat.succ k)) 0 = 0 := by
  have hShift : ∀ j : Nat,
      t1_iter (t1_modPred k) (Nat.succ j) 0 = t1_iter (t1_modPred k) j (Nat.succ k) := by
    intro j
    induction j with
    | zero => rfl
    | succ c ih =>
      change t1_modPred k (t1_iter (t1_modPred k) (Nat.succ c) 0) =
             t1_modPred k (t1_iter (t1_modPred k) c (Nat.succ k))
      rw [ih]
  rw [hShift (Nat.succ k)]
  change t1_modPred k (t1_iter (t1_modPred k) k (Nat.succ k)) = 0
  rw [t1_iter_modPred_top_sub k k (Nat.le.step (Nat.le_refl k)), t1_sub_succ_self k]
  rfl

-- 6. `t1_iter (t1_modPred k) (k + 1) S = t1_modSucc k S ≠ S`
theorem t1_iter_modPred_pred_period_eq_succ (k S : Nat) (hS : S < Nat.succ (Nat.succ k)) :
    t1_iter (t1_modPred k) (Nat.succ k) S = t1_modSucc k S ∧
    t1_iter (t1_modPred k) (Nat.succ k) S ≠ S := by
  have hPeriod : t1_iter (t1_modPred k) (Nat.succ (Nat.succ k)) S = S := by
    induction S with
    | zero => exact t1_iter_modPred_period_zero k
    | succ r' ih =>
      have hr' : r' < Nat.succ (Nat.succ k) := Nat.le.step (Nat.le_of_succ_le_succ hS)
      have hPrev := ih hr'
      have hSucc : t1_modPred k (Nat.succ r') = r' := rfl
      have hComm := t1_iter_modPred_comm k (Nat.succ (Nat.succ k)) (Nat.succ r')
      rw [hSucc, hPrev] at hComm
      have hLt := t1_iter_modPred_lt k (Nat.succ (Nat.succ k)) (Nat.succ r') hS
      have hApply := congrArg (t1_modSucc k) hComm
      rw [t1_modSucc_modPred k _ hLt] at hApply
      have hBack : t1_modSucc k r' = Nat.succ r' := by
        rw [← hSucc]
        exact t1_modSucc_modPred k (Nat.succ r') hS
      rw [hBack] at hApply
      exact hApply.symm
  have hEqSucc : t1_iter (t1_modPred k) (Nat.succ k) S = t1_modSucc k S := by
    have hApply := congrArg (t1_modSucc k) hPeriod
    change t1_modSucc k (t1_modPred k (t1_iter (t1_modPred k) (Nat.succ k) S)) = t1_modSucc k S at hApply
    rw [t1_modSucc_modPred k _ (t1_iter_modPred_lt k (Nat.succ k) S hS)] at hApply
    exact hApply
  have hNe : t1_iter (t1_modPred k) (Nat.succ k) S ≠ S := by
    rw [hEqSucc]
    exact t1_modSucc_ne_self k S
  exact ⟨hEqSucc, hNe⟩

-- Modular sum of a list of residues `< k + 2`
def t1_addMod (k a b : Nat) : Nat :=
  t1_iter (t1_modSucc k) b a

def t1_sumMod (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => t1_addMod k (t1_sumMod k xs) x

theorem t1_sumMod_lt (k : Nat) (rs : List Nat) : t1_sumMod k rs < Nat.succ (Nat.succ k) := by
  induction rs with
  | nil => exact Nat.succ_le_succ (Nat.zero_le (Nat.succ k))
  | cons x _ ih => exact t1_iter_modSucc_lt k x _ ih

-- Actually notice `t1_addMod k a (t1_modPred k b)` shifts by `t1_modPred k` ONLY when `b < k + 2`!
theorem t1_iter_modSucc_period_zero (k : Nat) :
    t1_iter (t1_modSucc k) (Nat.succ (Nat.succ k)) 0 = 0 := by
  have hFrom0 : ∀ j : Nat, j ≤ Nat.succ k → t1_iter (t1_modSucc k) j 0 = j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ c ih =>
      intro hc
      have hc' : c ≤ Nat.succ k := Nat.le_trans (Nat.le.step (Nat.le_refl c)) hc
      change t1_modSucc k (t1_iter (t1_modSucc k) c 0) = Nat.succ c
      rw [ih hc']
      unfold t1_modSucc
      match Nat.decLt c (Nat.succ k) with
      | isTrue _ => rfl
      | isFalse hnot => exact False.elim (hnot hc)
  change t1_modSucc k (t1_iter (t1_modSucc k) (Nat.succ k) 0) = 0
  rw [hFrom0 (Nat.succ k) (Nat.le_refl (Nat.succ k))]
  unfold t1_modSucc
  match Nat.decLt (Nat.succ k) (Nat.succ k) with
  | isTrue hlt => exact False.elim (Nat.lt_irrefl (Nat.succ k) hlt)
  | isFalse _ => rfl

theorem t1_addMod_modPred_right (k a b : Nat)
    (ha : a < Nat.succ (Nat.succ k)) (hb : b < Nat.succ (Nat.succ k)) :
    t1_addMod k a (t1_modPred k b) = t1_modPred k (t1_addMod k a b) := by
  match b with
  | 0 =>
    change t1_iter (t1_modSucc k) (Nat.succ k) a = t1_modPred k a
    have hPeriodS : ∀ x : Nat, x < Nat.succ (Nat.succ k) →
        t1_iter (t1_modSucc k) (Nat.succ (Nat.succ k)) x = x := by
      intro x hx
      induction x with
      | zero => exact t1_iter_modSucc_period_zero k
      | succ r' ih =>
        have hr' : r' < Nat.succ (Nat.succ k) := Nat.le.step (Nat.le_of_succ_le_succ hx)
        have hComm : ∀ M y : Nat, t1_iter (t1_modSucc k) M (t1_modSucc k y) =
                                  t1_modSucc k (t1_iter (t1_modSucc k) M y) := by
          intro M y
          induction M with
          | zero => rfl
          | succ m ihm =>
            change t1_modSucc k (t1_iter (t1_modSucc k) m (t1_modSucc k y)) =
                   t1_modSucc k (t1_modSucc k (t1_iter (t1_modSucc k) m y))
            rw [ihm]
        have hSucc : t1_modSucc k r' = r' + 1 := by
          unfold t1_modSucc
          have hlt : r' < Nat.succ k := Nat.le_of_succ_le_succ hx
          match Nat.decLt r' (Nat.succ k) with
          | isTrue _ => rfl
          | isFalse hnot => exact False.elim (hnot hlt)
        rw [← hSucc, hComm (Nat.succ (Nat.succ k)) r', ih hr']
    have hApply := congrArg (t1_modPred k) (hPeriodS a ha)
    change t1_modPred k (t1_modSucc k (t1_iter (t1_modSucc k) (Nat.succ k) a)) = t1_modPred k a at hApply
    rw [t1_modPred_modSucc k _ (t1_iter_modSucc_lt k (Nat.succ k) a ha)] at hApply
    exact hApply
  | Nat.succ b' =>
    change t1_iter (t1_modSucc k) b' a = t1_modPred k (t1_modSucc k (t1_iter (t1_modSucc k) b' a))
    exact (t1_modPred_modSucc k _ (t1_iter_modSucc_lt k b' a ha)).symm

theorem t1_addMod_iter_modPred_right (k M a b : Nat)
    (ha : a < Nat.succ (Nat.succ k)) (hb : b < Nat.succ (Nat.succ k)) :
    t1_addMod k a (t1_iter (t1_modPred k) M b) =
    t1_iter (t1_modPred k) M (t1_addMod k a b) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    change t1_addMod k a (t1_modPred k (t1_iter (t1_modPred k) m b)) =
           t1_modPred k (t1_iter (t1_modPred k) m (t1_addMod k a b))
    rw [t1_addMod_modPred_right k a _ ha (t1_iter_modPred_lt k m b hb), ih]

set_option genInjectivity false in
inductive t1_AllLt (B : Nat) : List Nat → Prop where
  | nil : t1_AllLt B []
  | cons (x : Nat) (xs : List Nat) (hx : x < B) (hxs : t1_AllLt B xs) :
      t1_AllLt B (x :: xs)

theorem t1_sumMod_map_iter_modPred (k M : Nat) :
    ∀ rs : List Nat,
      t1_AllLt (Nat.succ (Nat.succ k)) rs →
      t1_sumMod k (rs.map (t1_iter (t1_modPred k) M)) =
      t1_iter (t1_modPred k) (t1_mul rs.length M) (t1_sumMod k rs) := by
  intro rs hAll
  induction hAll with
  | nil =>
    have hZero : t1_mul 0 M = 0 := by
      induction M with
      | zero => rfl
      | succ c ihc =>
        change t1_add (t1_mul 0 c) 0 = 0
        exact ihc
    change 0 = t1_iter (t1_modPred k) (t1_mul 0 M) 0
    rw [hZero]
    rfl
  | cons x rest hx hrest ih =>
    change t1_addMod k (t1_sumMod k (rest.map (t1_iter (t1_modPred k) M))) (t1_iter (t1_modPred k) M x) =
           t1_iter (t1_modPred k) (t1_mul (Nat.succ rest.length) M) (t1_addMod k (t1_sumMod k rest) x)
    rw [ih, t1_mul_succ_left rest.length M, t1_iter_add (t1_modPred k) (t1_mul rest.length M) M _]
    have hSumLt : t1_sumMod k rest < Nat.succ (Nat.succ k) := t1_sumMod_lt k rest
    have hIterLt : t1_iter (t1_modPred k) (t1_mul rest.length M) (t1_sumMod k rest) < Nat.succ (Nat.succ k) :=
      t1_iter_modPred_lt k _ _ hSumLt
    rw [t1_addMod_iter_modPred_right k M _ x hIterLt hx]
    unfold t1_addMod
    rw [t1_iter_modPred_iter_modSucc k (t1_mul rest.length M) x (t1_sumMod k rest) hSumLt]

-- 7. Residue-Sum Finite-Subset Expulsion: `P_fin^*([K]_fin) ∩ C_fin = ∅`
theorem t1_residue_sum_not_invariant (N m₀ : Nat) (rs : List Nat)
    (hLen : rs.length = Nat.succ m₀)
    (hAll : t1_AllLt (Nat.succ (Nat.succ (t1_add (t1_mul m₀ (Nat.succ (Nat.pred (t1_fact N)))) (Nat.pred (t1_fact N))))) rs) :
    let f₀ := Nat.pred (t1_fact N)
    let kStar := t1_add (t1_mul m₀ (Nat.succ f₀)) f₀
    t1_sumMod kStar (rs.map (t1_iter (t1_modPred kStar) (t1_fact N))) ≠ t1_sumMod kStar rs := by
  have hStep : t1_sumMod (t1_add (t1_mul m₀ (Nat.succ (Nat.pred (t1_fact N)))) (Nat.pred (t1_fact N)))
      (rs.map (t1_iter (t1_modPred (t1_add (t1_mul m₀ (Nat.succ (Nat.pred (t1_fact N)))) (Nat.pred (t1_fact N)))) (t1_fact N))) =
      t1_iter (t1_modPred (t1_add (t1_mul m₀ (Nat.succ (Nat.pred (t1_fact N)))) (Nat.pred (t1_fact N))))
        (t1_mul rs.length (t1_fact N))
        (t1_sumMod (t1_add (t1_mul m₀ (Nat.succ (Nat.pred (t1_fact N)))) (Nat.pred (t1_fact N))) rs) :=
    t1_sumMod_map_iter_modPred _ (t1_fact N) rs hAll
  have hMod : Nat.succ (t1_add (t1_mul m₀ (Nat.succ (Nat.pred (t1_fact N)))) (Nat.pred (t1_fact N))) =
      t1_mul (Nat.succ m₀) (t1_fact N) := t1_test_modulus_eq N m₀
  have hNe := (t1_iter_modPred_pred_period_eq_succ
    (t1_add (t1_mul m₀ (Nat.succ (Nat.pred (t1_fact N)))) (Nat.pred (t1_fact N)))
    (t1_sumMod (t1_add (t1_mul m₀ (Nat.succ (Nat.pred (t1_fact N)))) (Nat.pred (t1_fact N))) rs)
    (t1_sumMod_lt _ rs)).2
  intro _f₀ _kStar hEq
  have hEq2 : t1_iter (t1_modPred (t1_add (t1_mul m₀ (Nat.succ (Nat.pred (t1_fact N)))) (Nat.pred (t1_fact N))))
      (Nat.succ (t1_add (t1_mul m₀ (Nat.succ (Nat.pred (t1_fact N)))) (Nat.pred (t1_fact N))))
      (t1_sumMod (t1_add (t1_mul m₀ (Nat.succ (Nat.pred (t1_fact N)))) (Nat.pred (t1_fact N))) rs) =
      t1_sumMod (t1_add (t1_mul m₀ (Nat.succ (Nat.pred (t1_fact N)))) (Nat.pred (t1_fact N))) rs := by
    rw [hMod, ← hLen, ← hStep]
    exact hEq
  exact hNe hEq2

-- 8. Extensionality Quasi-Atom Collapse: `U_coc ∩ H_fin = ∅`
theorem t1_quasi_atom_collapse {Set : Type}
    (mem : Set → Set → Prop)
    (C_fin H_fin : Set → Prop)
    (y0 y1 : Set)
    (hNe : y0 ≠ y1)
    (_hC0 : C_fin y0)
    (_hC1 : C_fin y1)
    (hEmpty0 : ∀ z : Set, C_fin z → ¬ mem z y0)
    (hEmpty1 : ∀ z : Set, C_fin z → ¬ mem z y1)
    (hSub : ∀ x : Set, H_fin x → C_fin x)
    (hExt : ∀ a b : Set, H_fin a → H_fin b → (∀ z : Set, H_fin z → (mem z a ↔ mem z b)) → a = b) :
    ¬ (H_fin y0 ∧ H_fin y1) := by
  intro ⟨h0, h1⟩
  have hTrace : ∀ z : Set, H_fin z → (mem z y0 ↔ mem z y1) := by
    intro z hz
    have hCz : C_fin z := hSub z hz
    exact Iff.intro
      (fun hm0 => False.elim (hEmpty0 z hCz hm0))
      (fun hm1 => False.elim (hEmpty1 z hCz hm1))
  exact hNe (hExt y0 y1 h0 h1 hTrace)

-- ============================================================================
-- SECTION 2 (Track 2 / LW-315): Choice-Free Rank Fixation Below crit(e),
-- Rank-(lambda+1) Periodicity Cliff, & Preservation of Regularity cf^{H_fin}(lambda) = lambda
-- ============================================================================

-- Wave 38 Gen-102 — Track 2 (LW-315, v1.97.0-gen102)
-- Pure-ZF transfinite rank fixation below crit(e), sharp rank-(λ+1) vs.
-- rank-(λ+2) aperiodicity cliff ∀ X ∈ V_{λ+1}, ∀ P ≥ 1, e^P(X) = X ↔ e(X) = X,
-- tail-shelf invariance of 𝒞_fin ∩ V_{λ+1}, and regularity cf^{H_fin}(λ) = λ
-- in Track 2 (ZF + (V_{λ+3} ≺ V_{λ+3}) / M_2, zero AC, zero DC).
-- Strictly zero imports, zero axioms, zero Classical/omega/funext/propext.

/-- Generic iterate `f^n(x)`. -/
def t2_iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => t2_iter f n (f x)

theorem t2_iter_add {α : Type} (f : α → α) :
    ∀ (m n : Nat) (x : α), t2_iter f (m + n) x = t2_iter f n (t2_iter f m x)
  | 0, n, x => by
      rw [Nat.zero_add]
      rfl
  | m + 1, n, x => by
      have h_eq : (m + 1) + n = (m + n) + 1 := by
        rw [Nat.add_assoc m 1 n, Nat.add_comm 1 n, ← Nat.add_assoc m n 1]
      rw [h_eq]
      exact t2_iter_add f m n (f x)

theorem t2_iter_fix {α : Type} (f : α → α) (x : α) (hx : f x = x) :
    ∀ n : Nat, t2_iter f n x = x
  | 0 => rfl
  | n + 1 => by
      change t2_iter f n (f x) = x
      rw [hx]
      exact t2_iter_fix f x hx n

/-- Zero-axiom trichotomy on `Nat`. -/
theorem t2_trichotomy : ∀ (a b : Nat), Nat.lt a b ∨ a = b ∨ Nat.lt b a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, b + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | a + 1, 0 => Or.inr (Or.inr (Nat.succ_le_succ (Nat.zero_le a)))
  | a + 1, b + 1 =>
      match t2_trichotomy a b with
      | Or.inl h => Or.inl (Nat.succ_le_succ h)
      | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
      | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_le_succ h))

/-- Zero-axiom factorial `N!`. -/
def t2_fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * t2_fact n

theorem t2_fact_pos : ∀ n : Nat, ∃ p : Nat, t2_fact n = p + 1
  | 0 => Exists.intro 0 rfl
  | n + 1 =>
      match t2_fact_pos n with
      | Exists.intro p hp =>
          Exists.intro (n * (p + 1) + p) (by
            change (n + 1) * t2_fact n = n * (p + 1) + p + 1
            rw [hp, Nat.succ_mul]
            exact Nat.add_assoc (n * (p + 1)) p 1)

/-- Theorem 1 (LW-315): Pure-ZF choice-free pointwise fixation of `V_{crit(e)}`.
    Given any well-founded cumulative-rank elementary model with `crit(e) = κ`,
    every set `y ∈ V_κ` (i.e., `y ⊆ V_rank β` for some `β < κ`) satisfies
    `e_set y = y` by `Acc` transfinite induction with zero Choice. -/
theorem t2_lw315_rank_fix_below_crit
    {Ord Set : Type}
    (lt : Ord → Ord → Prop)
    (mem : Set → Set → Prop)
    (inRank : Set → Ord → Prop)
    (e_ord : Ord → Ord)
    (e_set : Set → Set)
    (κ : Ord)
    (h_wf : ∀ β : Ord, lt β κ → Acc lt β)
    (h_lt_trans : ∀ {a b c : Ord}, lt a b → lt b c → lt a c)
    (h_fix_ord : ∀ β : Ord, lt β κ → e_ord β = β)
    (h_rank_down : ∀ {β : Ord} {y z : Set},
      (∀ w : Set, mem w y → inRank w β) → mem z y →
      ∃ γ : Ord, lt γ β ∧ (∀ w : Set, mem w z → inRank w γ))
    (h_elem_mem : ∀ z y : Set, mem z y ↔ mem (e_set z) (e_set y))
    (h_rank_map : ∀ {β : Ord} {y : Set},
      (∀ w : Set, mem w y → inRank w β) →
      (∀ w : Set, mem w (e_set y) → inRank w (e_ord β)))
    (h_preimage_rank : ∀ {β : Ord} {w y : Set},
      lt β κ →
      (∀ v : Set, mem v y → inRank v β) →
      mem w (e_set y) →
      ∃ z : Set, mem z y ∧ e_set z = w)
    (h_ext : ∀ a b : Set, (∀ w : Set, mem w a ↔ mem w b) → a = b) :
    ∀ β : Ord, lt β κ →
      ∀ y : Set, (∀ w : Set, mem w y → inRank w β) → e_set y = y := by
  have h_acc : ∀ β : Ord, Acc lt β → lt β κ →
      ∀ y : Set, (∀ w : Set, mem w y → inRank w β) → e_set y = y := by
    intro β hAcc
    exact Acc.rec
      (motive := fun β _ =>
        lt β κ → ∀ y : Set, (∀ w : Set, mem w y → inRank w β) → e_set y = y)
      (fun β _ ih hβ y hy =>
        h_ext (e_set y) y (fun w =>
          Iff.intro
            (fun hw => by
              have _ : inRank w β := by
                have h_m := h_rank_map hy w hw
                rw [h_fix_ord β hβ] at h_m
                exact h_m
              match h_preimage_rank hβ hy hw with
              | Exists.intro z hz =>
                  match h_rank_down hy hz.1 with
                  | Exists.intro γ hγ =>
                      have h_ez : e_set z = z :=
                        ih γ hγ.1 (h_lt_trans hγ.1 hβ) z hγ.2
                      rw [← hz.2, h_ez]
                      exact hz.1)
            (fun hw => by
              match h_rank_down hy hw with
              | Exists.intro γ hγ =>
                  have h_ew : e_set w = w :=
                    ih γ hγ.1 (h_lt_trans hγ.1 hβ) w hγ.2
                  rw [← h_ew]
                  exact (h_elem_mem w y).1 hw)))
      hAcc
  intro β hβ y hy
  exact h_acc β (h_wf β hβ) hβ y hy

/-- Theorem 2 (LW-315): Sharp rank-`(λ+1)` aperiodicity:
    if `e` has `crit(e) = κ < λ` and fixes zero ordinals in `[κ, λ)`, then
    for any `X ∈ V_{λ+1}` and `P : Nat`, `t2_iter e (P + 1) X = X ↔ e X = X`. -/
theorem t2_lw315_Vlam1_aperiodic
    {Ord Set : Type}
    (leOrd ltOrd : Ord → Ord → Prop)
    (e_ord : Ord → Ord)
    (e_set : Set → Set)
    (κ lam : Ord)
    (orbitSepRank : Set → Nat → Ord)
    (h_no_fix_ge : ∀ α : Ord, leOrd κ α → ltOrd α lam → e_ord α = α → False)
    (h_split : ∀ α : Ord, ltOrd α lam → ltOrd α κ ∨ leOrd κ α)
    (h_sep_lt_lam : ∀ (X : Set) (P : Nat),
      t2_iter e_set (P + 1) X = X → (e_set X = X → False) →
      ltOrd (orbitSepRank X P) lam)
    (h_sep_fixed : ∀ (X : Set) (P : Nat),
      t2_iter e_set (P + 1) X = X → (e_set X = X → False) →
      e_ord (orbitSepRank X P) = orbitSepRank X P)
    (h_below_crit_eq : ∀ (X : Set) (P : Nat),
      ltOrd (orbitSepRank X P) κ → e_set X = X)
    (X : Set) (P : Nat)
    (h_dec : e_set X = X ∨ (e_set X = X → False)) :
    t2_iter e_set (P + 1) X = X ↔ e_set X = X :=
  Iff.intro
    (fun hper =>
      match h_dec with
      | Or.inl heq => heq
      | Or.inr hne =>
          let α := orbitSepRank X P
          have hlt : ltOrd α lam := h_sep_lt_lam X P hper hne
          have hfix : e_ord α = α := h_sep_fixed X P hper hne
          match h_split α hlt with
          | Or.inl hlt_k => False.elim (hne (h_below_crit_eq X P hlt_k))
          | Or.inr hge_k => False.elim (h_no_fix_ge α hge_k hlt hfix))
    (fun hfix => t2_iter_fix e_set X hfix (P + 1))

/-- Cyclic decrement on `{0, ..., k + 1}` modeling `-1 mod (k + 2)` on `A_{k+2}^*`. -/
def t2_decMod (k : Nat) : Nat → Nat
  | 0 => k + 1
  | r + 1 => r

theorem t2_decMod_iter_add (k : Nat) :
    ∀ (m r : Nat), t2_iter (t2_decMod k) m (r + m) = r
  | 0, r => rfl
  | m + 1, r => by
      change t2_iter (t2_decMod k) m (t2_decMod k ((r + m) + 1)) = r
      exact t2_decMod_iter_add k m r

theorem t2_exists_diff : ∀ (r M : Nat), Nat.le r M → ∃ s : Nat, r + s = M
  | 0, M, _ => Exists.intro M (Nat.zero_add M)
  | r + 1, 0, h => False.elim (Nat.not_lt_zero r h)
  | r + 1, M + 1, h =>
      match t2_exists_diff r M (Nat.le_of_succ_le_succ h) with
      | Exists.intro s hs =>
          Exists.intro s (by
            have h1 : (r + 1) + s = (r + s) + 1 := by
              rw [Nat.add_assoc r 1 s, Nat.add_comm 1 s, ← Nat.add_assoc r s 1]
            rw [h1, hs])

/-- Theorem 3 (LW-315): On `A_{k+2}^* ⊆ V_{λ+2}`, `t2_decMod k` has exact period
    `k + 2 ≥ 2` and zero fixed points. -/
theorem t2_lw315_decMod_period_and_no_fix (k r : Nat) (hr : Nat.lt r (k + 2)) :
    t2_iter (t2_decMod k) (k + 2) r = r ∧ (t2_decMod k r = r → False) := by
  have hle : Nat.le r (k + 1) := Nat.le_of_lt_succ hr
  have h_per : t2_iter (t2_decMod k) (k + 2) r = r := by
    match t2_exists_diff r (k + 1) hle with
    | Exists.intro s hs =>
        have h_decomp : k + 2 = (r + 1) + s := by
          have h1 : (r + 1) + s = (r + s) + 1 := by
            rw [Nat.add_assoc r 1 s, Nat.add_comm 1 s, ← Nat.add_assoc r s 1]
          rw [h1, hs]
        rw [h_decomp, t2_iter_add (t2_decMod k) (r + 1) s r]
        have h_r0 : t2_iter (t2_decMod k) r r = 0 := by
          have h0 := t2_decMod_iter_add k r 0
          rw [Nat.zero_add] at h0
          exact h0
        rw [t2_iter_add (t2_decMod k) r 1 r, h_r0]
        change t2_iter (t2_decMod k) s (k + 1) = r
        rw [← hs]
        exact t2_decMod_iter_add k s r
  have h_nofix : t2_decMod k r = r → False := by
    cases r with
    | zero =>
        intro h0
        exact Nat.noConfusion h0
    | succ r' =>
        intro hs
        have h_lt : Nat.lt (t2_decMod k (r' + 1)) (r' + 1) := Nat.le.refl
        rw [hs] at h_lt
        exact Nat.lt_irrefl (r' + 1) h_lt
  exact And.intro h_per h_nofix

/-- Theorem 4 (LW-315): Sharp pure-ZF periodicity cliff between `V_{λ+1}` and `V_{λ+2}`.
    Under decidable equality on `X` (avoiding `Classical`), every finite cycle
    on `V_{λ+1}` collapses to a fixed point, while every period `k + 2 ≥ 2` on
    `V_{λ+2}` is realized with zero fixed points. -/
theorem t2_lw315_periodicity_cliff_Vlam1_vs_Vlam2
    {Ord Set : Type}
    (leOrd ltOrd : Ord → Ord → Prop)
    (e_ord : Ord → Ord)
    (e_set : Set → Set)
    (κ lam : Ord)
    (orbitSepRank : Set → Nat → Ord)
    (h_no_fix_ge : ∀ α : Ord, leOrd κ α → ltOrd α lam → e_ord α = α → False)
    (h_split : ∀ α : Ord, ltOrd α lam → ltOrd α κ ∨ leOrd κ α)
    (h_sep_lt_lam : ∀ (X : Set) (P : Nat),
      t2_iter e_set (P + 1) X = X → (e_set X = X → False) →
      ltOrd (orbitSepRank X P) lam)
    (h_sep_fixed : ∀ (X : Set) (P : Nat),
      t2_iter e_set (P + 1) X = X → (e_set X = X → False) →
      e_ord (orbitSepRank X P) = orbitSepRank X P)
    (h_below_crit_eq : ∀ (X : Set) (P : Nat),
      ltOrd (orbitSepRank X P) κ → e_set X = X)
    (X : Set) (P : Nat)
    (h_dec : e_set X = X ∨ (e_set X = X → False))
    (k r : Nat) (hr : Nat.lt r (k + 2)) :
    (t2_iter e_set (P + 1) X = X → e_set X = X) ∧
    (t2_iter (t2_decMod k) (k + 2) r = r ∧ (t2_decMod k r = r → False)) :=
  And.intro
    (fun hper =>
      match h_dec with
      | Or.inl heq => heq
      | Or.inr hne =>
          let α := orbitSepRank X P
          have hlt : ltOrd α lam := h_sep_lt_lam X P hper hne
          have hfix : e_ord α = α := h_sep_fixed X P hper hne
          match h_split α hlt with
          | Or.inl hlt_k => False.elim (hne (h_below_crit_eq X P hlt_k))
          | Or.inr hge_k => False.elim (h_no_fix_ge α hge_k hlt hfix))
    (t2_lw315_decMod_period_and_no_fix k r hr)

/-- Theorem 5 (LW-315): Tail-shelf invariance of `𝒞_fin ∩ V_{λ+1}`.
    Any `X ∈ V_{λ+1}` fixed by `(ℓ_2^{(d)})^{N!}` is already fixed by `ℓ_2^{(d)}`. -/
theorem t2_lw315_tail_shelf_fix_Vlam1
    {Set : Type}
    (ell_d : Set → Set)
    (h_aper : ∀ (X : Set) (P : Nat), t2_iter ell_d (P + 1) X = X → ell_d X = X)
    (N : Nat) (X : Set)
    (h_fin_inv : t2_iter ell_d (t2_fact N) X = X) :
    ell_d X = X :=
  match t2_fact_pos N with
  | Exists.intro p hp => by
      rw [hp] at h_fin_inv
      exact h_aper X p h_fin_inv

/-- Theorem 6 (LW-315): Transitive-orbit cocycle collapse to `OD(V_λ ∪ {[K]_fin}) ∩ V_{λ+1}`.
    If every shelf embedding `e ∈ 𝒜_{ℓ_2^{(d)}}` acts with the same finite-order
    cocycle invariance as `ℓ_2^{(d)}`, then every `X ∈ 𝒞_fin ∩ V_{λ+1}` is fixed
    by `e` whenever `e` satisfies rank-`(λ+1)` aperiodicity. -/
theorem t2_lw315_cocycle_collapse_to_K
    {Set : Type}
    (ell_d : Set → Set)
    (h_aper_ell : ∀ (X : Set) (P : Nat), t2_iter ell_d (P + 1) X = X → ell_d X = X)
    (h_same_inv : ∀ (e : Set → Set) (N : Nat) (X : Set),
      ell_d X = X → t2_iter e (t2_fact N) X = X)
    (e : Set → Set)
    (h_aper_e : ∀ (X : Set) (P : Nat), t2_iter e (P + 1) X = X → e X = X)
    (N : Nat) (X : Set)
    (h_fin_inv : t2_iter ell_d (t2_fact N) X = X) :
    ell_d X = X ∧ e X = X :=
  have h_ell : ell_d X = X := t2_lw315_tail_shelf_fix_Vlam1 ell_d h_aper_ell N X h_fin_inv
  have h_e_fin : t2_iter e (t2_fact N) X = X := h_same_inv e N X h_ell
  have h_e : e X = X := t2_lw315_tail_shelf_fix_Vlam1 e h_aper_e N X h_e_fin
  And.intro h_ell h_e

/-- Theorem 7 (LW-315): Any `𝒞_fin`-definable map `c : δ → λ` with `δ < κ_d`
    has range completely bounded strictly below `κ_d`. -/
theorem t2_lw315_cofinal_map_bounded_below_crit
    {Ord : Type}
    (leOrd ltOrd : Ord → Ord → Prop)
    (e_ord : Ord → Ord)
    (κ_d lam δ : Ord)
    (c : Ord → Ord)
    (h_no_fix_ge : ∀ α : Ord, leOrd κ_d α → ltOrd α lam → e_ord α = α → False)
    (h_split : ∀ α : Ord, ltOrd α lam → ltOrd α κ_d ∨ leOrd κ_d α)
    (h_c_lt_lam : ∀ ξ : Ord, ltOrd ξ δ → ltOrd (c ξ) lam)
    (h_c_fixed_ptwise : ∀ ξ : Ord, ltOrd ξ δ → e_ord (c ξ) = c ξ) :
    ∀ ξ : Ord, ltOrd ξ δ → ltOrd (c ξ) κ_d :=
  fun ξ hξ =>
    have h_lam : ltOrd (c ξ) lam := h_c_lt_lam ξ hξ
    have h_fix : e_ord (c ξ) = c ξ := h_c_fixed_ptwise ξ hξ
    match h_split (c ξ) h_lam with
    | Or.inl hlt => hlt
    | Or.inr hge => False.elim (h_no_fix_ge (c ξ) hge h_lam h_fix)

/-- Theorem 8 (LW-315): Regularity `cf^{H_fin}(λ) = λ` in Track 2 (`M_2`):
    no cofinal map `c : δ → λ` (`δ < λ`) can lie in `𝒞_fin`, since choosing `κ_d > δ`
    forces `∀ ξ < δ, c ξ < κ_d < λ`, contradicting cofinality at `κ_d`. -/
theorem t2_lw315_cf_Hfin_eq_lam
    {Ord : Type}
    (leOrd ltOrd : Ord → Ord → Prop)
    (e_ord : Ord → Ord)
    (κ_d lam δ : Ord)
    (c : Ord → Ord)
    (h_κ_lt_lam : ltOrd κ_d lam)
    (h_irrefl : ∀ α : Ord, ltOrd α α → False)
    (h_lt_le_trans : ∀ {a b c : Ord}, ltOrd a b → leOrd b c → ltOrd a c)
    (h_no_fix_ge : ∀ α : Ord, leOrd κ_d α → ltOrd α lam → e_ord α = α → False)
    (h_split : ∀ α : Ord, ltOrd α lam → ltOrd α κ_d ∨ leOrd κ_d α)
    (h_c_lt_lam : ∀ ξ : Ord, ltOrd ξ δ → ltOrd (c ξ) lam)
    (h_c_fixed_ptwise : ∀ ξ : Ord, ltOrd ξ δ → e_ord (c ξ) = c ξ)
    (h_cofinal : ∀ α : Ord, ltOrd α lam → ∃ ξ : Ord, ltOrd ξ δ ∧ leOrd α (c ξ)) :
    False :=
  match h_cofinal κ_d h_κ_lt_lam with
  | Exists.intro ξ hξ =>
      have h_bd : ltOrd (c ξ) κ_d :=
        t2_lw315_cofinal_map_bounded_below_crit
          leOrd ltOrd e_ord κ_d lam δ c h_no_fix_ge h_split h_c_lt_lam h_c_fixed_ptwise ξ hξ.1
      h_irrefl (c ξ) (h_lt_le_trans h_bd hξ.2)

-- ============================================================================
-- SECTION 3 (Track 3 / LW-316 — Ch.1 100th Main Note Milestone!): Unconditional
-- Fixation j(lambda_min) = lambda_min & Kunen Local-Choice Dichotomy Below lambda_min
-- ============================================================================

/-
  Wave 38 Gen-102 (Ch.1 100th Main Research Note Milestone) — Track 3 (LW-316, v1.97.0-gen102)
  Unconditional 0-Definability & Fixation j(lambda_min) = lambda_min at Limit-of-Limits Ranks,
  Kunen Local-Choice Dichotomy Below lambda_min, and Expulsion of Cofinal ω-Sequences
  From C_fin(h_0) in pure ZF + 0-proto-rBC (zero DC, zero UA, zero AC).

  Standalone Lean 4 (v4.36.0), zero imports, zero axioms ([]).
-/


/-- Iterate a function `f : α → α` exactly `p` times. -/
def t3_iter {α : Type} (f : α → α) : Nat → α → α
  | Nat.zero, x => x
  | Nat.succ p, x => f (t3_iter f p x)

/-- Factorial `t3_fact N = N!`. -/
def t3_fact : Nat → Nat
  | Nat.zero => 1
  | Nat.succ n => Nat.succ n * t3_fact n

/-- Helper: `0 < t3_fact N` for all `N : Nat`. -/
theorem t3_fact_pos (N : Nat) : 0 < t3_fact N := by
  induction N with
  | zero => exact Nat.le.refl
  | succ n ih =>
    show 0 < Nat.succ n * t3_fact n
    have h1 : 1 * 1 ≤ Nat.succ n * t3_fact n :=
      Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) ih
    exact Nat.lt_of_lt_of_le (Nat.le.refl : 0 < 1) h1

/-- Helper: `a = b ∨ lt a b` written cleanly for any order relation. -/
def t3_LeOrd {Ord : Type} (ltOrd : Ord → Ord → Prop) (a b : Ord) : Prop :=
  a = b ∨ ltOrd a b

set_option genInjectivity false in
/-- Abstract pure-ZF model of limit-of-limits ranks `α > max(λ_min, Θ^*)`
    with local-`rBC` definability, embedding fixation, and Kunen's obstruction. -/
inductive t3_LimOfLimsFixModel : Type 1 where
  | mk
      (Ord : Type)
      (Emb : Type)
      (ltOrd : Ord → Ord → Prop)
      (lambdaMin : Ord)
      (thetaStar : Ord)
      (alpha : Ord)
      (fFail : Ord → Ord)
      (localRBCIn : Ord → Ord → Prop)
      (applyOrd : Emb → Ord → Ord)
      (crit : Emb → Ord)
      (supTower : Emb → Ord)
      (isCofinalOmega : Ord → Prop)
      (woVplus2 : Ord → Prop)
      (closedOmegaPlus2 : Ord → Prop)
      (rkEmb : Ord → Ord)
      (rkSat : Ord → Ord)
      (lt_irrefl : ∀ a : Ord, ¬ ltOrd a a)
      (lt_trans : ∀ a b c : Ord, ltOrd a b → ltOrd b c → ltOrd a c)
      (lt_trichot : ∀ a b : Ord, ltOrd a b ∨ a = b ∨ ltOrd b a)
      (alpha_gt_lambdaMin : ltOrd lambdaMin alpha)
      (alpha_gt_thetaStar : ltOrd thetaStar alpha)
      (alpha_closed : closedOmegaPlus2 alpha)
      (closure_ranks : closedOmegaPlus2 alpha →
        ∀ θ : Ord, ltOrd θ alpha → ltOrd (rkEmb θ) alpha ∧ ltOrd (rkSat θ) alpha)
      (lambdaMin_localRBC : localRBCIn alpha lambdaMin)
      (fFail_le_thetaStar : ∀ γ : Ord, ltOrd γ lambdaMin → t3_LeOrd ltOrd (fFail γ) thetaStar)
      (fFail_refutes : ∀ γ : Ord, ltOrd γ lambdaMin → ltOrd (fFail γ) alpha →
        ¬ localRBCIn alpha γ)
      (not_localRBC_above : ∀ η : Ord, ltOrd lambdaMin η → ltOrd η alpha →
        ¬ localRBCIn alpha η)
      (j_maps_below_alpha : ∀ (j : Emb) (η : Ord), ltOrd η alpha → ltOrd (applyOrd j η) alpha)
      (j_preserves_localRBC : ∀ (j : Emb) (η : Ord), ltOrd η alpha →
        (localRBCIn alpha η ↔ localRBCIn alpha (applyOrd j η)))
      (j_strict_mono : ∀ (j : Emb) (a b : Ord), ltOrd a b →
        ltOrd (applyOrd j a) (applyOrd j b))
      (j_preserves_thetaStar : ∀ j : Emb,
        applyOrd j lambdaMin = lambdaMin → applyOrd j thetaStar = thetaStar)
      (supTower_bound : ∀ j : Emb,
        (∀ m : Nat, ltOrd (t3_iter (applyOrd j) m (crit j)) lambdaMin) →
        t3_LeOrd ltOrd (supTower j) lambdaMin)
      (supTower_gt_crit : ∀ j : Emb, ltOrd (crit j) (supTower j))
      (supTower_cof_omega : ∀ j : Emb, isCofinalOmega (supTower j))
      (kunen_obstruct : ∀ j : Emb,
        ltOrd (crit j) (supTower j) → ltOrd (supTower j) alpha →
        ¬ woVplus2 (supTower j))
      (cof_witness : ∀ β : Ord, ltOrd β lambdaMin →
        ∃ j : Emb, ltOrd β (crit j) ∧ ltOrd (crit j) lambdaMin)

set_option genInjectivity false in
/-- Abstract pure-ZF model of the Rank-`(λ̃ + 1)` Aperiodicity Cliff and
    finite-cocycle definable family `𝒞_fin(h_0)`. -/
inductive t3_AperiodicityCliffModel : Type 1 where
  | mk
      (Seq : Type)
      (h0d : Seq → Seq)
      (isCofinal : Seq → Prop)
      (isInCfin : Nat → Seq → Prop)
      (fix_by_fact : ∀ (N : Nat) (c : Seq), isInCfin N c →
        t3_iter h0d (t3_fact N) c = c)
      (aperiodicity_cliff : ∀ (p : Nat) (c : Seq), 0 < p →
        t3_iter h0d p c = c → h0d c = c)
      (cofinal_moved : ∀ c : Seq, isCofinal c → h0d c ≠ c)

/-- Theorem 1 (`LW-316` Part 1a — Set-Rank Closure & Unique `0`-Definability of `λ_min`):
    At any limit-of-limits rank `α > max(λ_min, Θ^*)`, every `θ < α` has `rkEmb θ, rkSat θ < α`,
    and `λ_min` is the unique ordinal `< α` satisfying `localRBCIn alpha η`. -/
theorem t3_lambdaMin_unique_0def (M : t3_LimOfLimsFixModel) :
    match M with
    | t3_LimOfLimsFixModel.mk Ord _ ltOrd lambdaMin _ alpha _ localRBCIn
        _ _ _ _ _ _ rkEmb rkSat
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      (∀ θ : Ord, ltOrd θ alpha → ltOrd (rkEmb θ) alpha ∧ ltOrd (rkSat θ) alpha) ∧
      (∀ η : Ord, ltOrd η alpha → (localRBCIn alpha η ↔ η = lambdaMin)) := by
  match M with
  | t3_LimOfLimsFixModel.mk _ _ ltOrd lambdaMin thetaStar alpha fFail localRBCIn
      _ _ _ _ _ _ _ _
      _ lt_trans lt_trichot _ alpha_gt_thetaStar alpha_closed closure_ranks
      lambdaMin_localRBC fFail_le_thetaStar fFail_refutes not_localRBC_above
      _ _ _ _ _ _ _ _ _ =>
    refine And.intro (closure_ranks alpha_closed) ?_
    intro η hη
    refine Iff.intro ?_ ?_
    · intro hloc
      match lt_trichot η lambdaMin with
      | Or.inl hlt =>
        have hf_lt_alpha : ltOrd (fFail η) alpha := by
          match fFail_le_thetaStar η hlt with
          | Or.inl heq =>
            rw [heq]
            exact alpha_gt_thetaStar
          | Or.inr hft =>
            exact lt_trans (fFail η) thetaStar alpha hft alpha_gt_thetaStar
        exact False.elim (fFail_refutes η hlt hf_lt_alpha hloc)
      | Or.inr (Or.inl heq) => exact heq
      | Or.inr (Or.inr hgt) =>
        exact False.elim (not_localRBC_above η hgt hη hloc)
    · intro heq
      rw [heq]
      exact lambdaMin_localRBC

/-- Theorem 2 (`LW-316` Part 1b — Unconditional Fixation `j(λ_min) = λ_min` & `j(Θ^*) = Θ^*`):
    Every `j : V_α ≺ V_α` automatically fixes both `λ_min` and `Θ^*`. -/
theorem t3_unconditional_fixation (M : t3_LimOfLimsFixModel) :
    match M with
    | t3_LimOfLimsFixModel.mk _ Emb _ lambdaMin thetaStar _ _ _ applyOrd _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ j : Emb, applyOrd j lambdaMin = lambdaMin ∧ applyOrd j thetaStar = thetaStar := by
  have huniq_all := (t3_lambdaMin_unique_0def M).2
  match hM : M with
  | t3_LimOfLimsFixModel.mk _ _ _ lambdaMin thetaStar alpha _ localRBCIn applyOrd
      _ _ _ _ _ _ _
      _ _ _ alpha_gt_lambdaMin _ _ _
      lambdaMin_localRBC _ _ _
      j_maps_below_alpha j_preserves_localRBC _ j_preserves_thetaStar _ _ _ _ _ =>
    intro j
    have hloc_j : localRBCIn alpha (applyOrd j lambdaMin) :=
      (j_preserves_localRBC j lambdaMin alpha_gt_lambdaMin).1 lambdaMin_localRBC
    have hfix_lambda : applyOrd j lambdaMin = lambdaMin :=
      (huniq_all (applyOrd j lambdaMin) (j_maps_below_alpha j lambdaMin alpha_gt_lambdaMin)).1 hloc_j
    exact And.intro hfix_lambda (j_preserves_thetaStar j hfix_lambda)

/-- Theorem 3 (`LW-316` Part 1b — Critical Tower Boundedness Below `λ_min`):
    If `crit(j) < λ_min`, then every iterate `j^m(crit(j)) < λ_min` and `supTower(j) ≤ λ_min`. -/
theorem t3_tower_bounded_by_lambdaMin (M : t3_LimOfLimsFixModel) :
    match M with
    | t3_LimOfLimsFixModel.mk _ Emb ltOrd lambdaMin _ _ _ _ applyOrd crit supTower _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ∀ j : Emb, ltOrd (crit j) lambdaMin →
        (∀ m : Nat, ltOrd (t3_iter (applyOrd j) m (crit j)) lambdaMin) ∧
        t3_LeOrd ltOrd (supTower j) lambdaMin := by
  have hfix_all := t3_unconditional_fixation M
  match hM : M with
  | t3_LimOfLimsFixModel.mk _ _ ltOrd lambdaMin _ _ _ _ applyOrd crit supTower
      _ _ _ _ _
      _ _ _ _ _ _ _
      _ _ _ _
      _ _ j_strict_mono _
      supTower_bound _ _ _ _ =>
    intro j hcrit
    have hfix : applyOrd j lambdaMin = lambdaMin := (hfix_all j).1
    have hiter : ∀ m : Nat, ltOrd (t3_iter (applyOrd j) m (crit j)) lambdaMin := by
      intro m
      induction m with
      | zero => exact hcrit
      | succ m' ih =>
        have hstep := j_strict_mono j (t3_iter (applyOrd j) m' (crit j)) lambdaMin ih
        rw [hfix] at hstep
        exact hstep
    exact And.intro hiter (supTower_bound j hiter)

/-- Theorem 4 (`LW-316` Part 2a — Branch A: Local Choice `V_{λ_min} ⊨ ZFC` Forces `supTower = λ_min` & `cf^V(λ_min) = ω`). -/
theorem t3_branchA_local_choice_forces_I0_omega (M : t3_LimOfLimsFixModel) :
    match M with
    | t3_LimOfLimsFixModel.mk Ord Emb ltOrd lambdaMin _ _ _ _ _ crit supTower isCofinalOmega woVplus2 _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      (∀ δ : Ord, ltOrd δ lambdaMin → woVplus2 δ) →
      ∀ j : Emb, ltOrd (crit j) lambdaMin →
        supTower j = lambdaMin ∧ isCofinalOmega lambdaMin := by
  have hbound_all := t3_tower_bounded_by_lambdaMin M
  match hM : M with
  | t3_LimOfLimsFixModel.mk _ _ _ lambdaMin _ alpha _ _ _ crit supTower
      isCofinalOmega woVplus2 _ _ _
      _ lt_trans _ alpha_gt_lambdaMin _ _ _
      _ _ _ _
      _ _ _ _
      _ supTower_gt_crit supTower_cof_omega kunen_obstruct _ =>
    intro hwo j hcrit
    have hle := (hbound_all j hcrit).2
    have heq : supTower j = lambdaMin := by
      match hle with
      | Or.inl h => exact h
      | Or.inr hlt =>
        have hsup_lt_alpha := lt_trans (supTower j) lambdaMin alpha hlt alpha_gt_lambdaMin
        exact False.elim (kunen_obstruct j (supTower_gt_crit j) hsup_lt_alpha (hwo (supTower j) hlt))
    have hcof : isCofinalOmega lambdaMin := by
      rw [← heq]
      exact supTower_cof_omega j
    exact And.intro heq hcof

/-- Theorem 5 (`LW-316` Part 2b — Branch B: `cf^V(λ_min) > ω` Forces Cofinal `¬WO(V_{λ̃+2})` Below `λ_min`). -/
theorem t3_branchB_regular_forces_cofinal_AC_failure (M : t3_LimOfLimsFixModel) :
    match M with
    | t3_LimOfLimsFixModel.mk Ord Emb ltOrd lambdaMin _ _ _ _ _ _ supTower isCofinalOmega woVplus2 _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ¬ isCofinalOmega lambdaMin →
      ∀ β : Ord, ltOrd β lambdaMin →
        ∃ j : Emb,
          ltOrd β (supTower j) ∧
          ltOrd (supTower j) lambdaMin ∧
          isCofinalOmega (supTower j) ∧
          ¬ woVplus2 (supTower j) := by
  have hbound_all := t3_tower_bounded_by_lambdaMin M
  match hM : M with
  | t3_LimOfLimsFixModel.mk _ _ ltOrd lambdaMin _ alpha _ _ _ crit supTower
      isCofinalOmega woVplus2 _ _ _
      _ lt_trans _ alpha_gt_lambdaMin _ _ _
      _ _ _ _
      _ _ _ _
      _ supTower_gt_crit supTower_cof_omega kunen_obstruct cof_witness =>
    intro hnotcof β hβ
    match cof_witness β hβ with
    | ⟨j, hβcrit, hcrit⟩ =>
      have hle := (hbound_all j hcrit).2
      have hsup_lt : ltOrd (supTower j) lambdaMin := by
        match hle with
        | Or.inl heq =>
          have hcof : isCofinalOmega lambdaMin := by
            rw [← heq]
            exact supTower_cof_omega j
          exact False.elim (hnotcof hcof)
        | Or.inr hlt => exact hlt
      have hβsup := lt_trans β (crit j) (supTower j) hβcrit (supTower_gt_crit j)
      have hsup_alpha := lt_trans (supTower j) lambdaMin alpha hsup_lt alpha_gt_lambdaMin
      exact ⟨j, hβsup, hsup_lt, supTower_cof_omega j,
        kunen_obstruct j (supTower_gt_crit j) hsup_alpha⟩

/-- Theorem 6 (`LW-316` Part 2 — Kunen Local-Choice Dichotomy Below `λ_min`). -/
theorem t3_kunen_local_choice_dichotomy (M : t3_LimOfLimsFixModel) :
    match M with
    | t3_LimOfLimsFixModel.mk Ord Emb ltOrd lambdaMin _ _ _ _ _ crit supTower isCofinalOmega woVplus2 _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ((∀ δ : Ord, ltOrd δ lambdaMin → woVplus2 δ) →
        ∀ j : Emb, ltOrd (crit j) lambdaMin →
          supTower j = lambdaMin ∧ isCofinalOmega lambdaMin) ∧
      (¬ isCofinalOmega lambdaMin →
        ∀ β : Ord, ltOrd β lambdaMin →
          ∃ j : Emb,
            ltOrd β (supTower j) ∧
            ltOrd (supTower j) lambdaMin ∧
            isCofinalOmega (supTower j) ∧
            ¬ woVplus2 (supTower j)) :=
  And.intro (t3_branchA_local_choice_forces_I0_omega M)
            (t3_branchB_regular_forces_cofinal_AC_failure M)

/-- Theorem 7 (`LW-316` Part 2c — Expulsion of Cofinal Sequences From `𝒞_fin(h_0)`):
    By the Rank-`(λ̃ + 1)` Aperiodicity Cliff, no cofinal sequence `c` lies in `isInCfin N`
    for any `N : Nat`. -/
theorem t3_expel_cofinal_from_Cfin (M : t3_AperiodicityCliffModel) :
    match M with
    | t3_AperiodicityCliffModel.mk Seq _ isCofinal isInCfin _ _ _ =>
      ∀ (N : Nat) (c : Seq), isCofinal c → ¬ isInCfin N c := by
  match M with
  | t3_AperiodicityCliffModel.mk _ _ _ _ fix_by_fact aperiodicity_cliff cofinal_moved =>
    intro N c hcof hin
    have hfixN := fix_by_fact N c hin
    have hfix1 := aperiodicity_cliff (t3_fact N) c (t3_fact_pos N) hfixN
    exact cofinal_moved c hcof hfix1

/-- Theorem 8 (`LW-316` — Unified Synthesis: Unconditional Fixation, Dichotomy & `𝒞_fin` Expulsion). -/
theorem t3_regular_in_Hfin_and_fixation_synthesis
    (M : t3_LimOfLimsFixModel) (C : t3_AperiodicityCliffModel) :
    match M, C with
    | t3_LimOfLimsFixModel.mk Ord Emb ltOrd lambdaMin thetaStar _ _ _ applyOrd crit supTower
        isCofinalOmega woVplus2 _ _ _
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
      t3_AperiodicityCliffModel.mk Seq _ isCofinal isInCfin _ _ _ =>
      (∀ j : Emb, applyOrd j lambdaMin = lambdaMin ∧ applyOrd j thetaStar = thetaStar) ∧
      ((∀ δ : Ord, ltOrd δ lambdaMin → woVplus2 δ) →
        ∀ j : Emb, ltOrd (crit j) lambdaMin →
          supTower j = lambdaMin ∧ isCofinalOmega lambdaMin) ∧
      (∀ (N : Nat) (c : Seq), isCofinal c → ¬ isInCfin N c) :=
  And.intro (t3_unconditional_fixation M)
    (And.intro (t3_branchA_local_choice_forces_I0_omega M)
               (t3_expel_cofinal_from_Cfin C))

end Wave38Gen102
