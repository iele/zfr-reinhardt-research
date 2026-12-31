/-!
# Wave 37 Gen-18 Standalone Pure-ZF & Zero-Axiom Verification Cores
# (`Wave37Gen18Cores.lean`)

100% strictly zero-axiom (`[]` — zero `propext`, zero `Classical.choice`, zero `Quot.sound`,
zero `structure` definitions, zero `sorry`), kernel-verified via `lean -DwarningAsError=true`,
`Lean.collectAxioms`, and `leanchecker --fresh`:

- **Section 1 (`Track1BackwardWindowAndCalibration`, 7 theorems `[]`)**:
  Calibration boundary between one-way / shifted window preservation and `ZFR`:
  `forward_only_forces_le_index`, `forward_only_shift_countermodel` (strict shift `n ↦ n + 1`
  satisfies global forward preservation with zero fixed points), `backward_only_rules_out_interior`,
  `backward_only_same_index`, `muBlock_strict_mono_left`, `beta_fixed_downward`, and
  `backward_only_cofinal_window_detonation` (backward-only preservation `q(y) ∈ A → y ∈ A`
  on cofinally many double-block windows `W_k` + run-head hits detonates `⊥`).
- **Section 2 (`Track2MdaggerPi3AndOddRankH3`, 7 theorems `[]`)**:
  Pure-`ZF` cores from `extender_hull_Mdagger_and_ultrapower_factorization.md` and
  `odd_rank_L_vlambda3_woodin_structure.md`: `sigma1_descent_from_suzuki`,
  `pi3_reflection_kills_L_E_P`, `universal_non_constructibility_L_E_P`,
  `odd_rank_cof_theta_refutes_ac_gamma`, `period2_swap_kills_od_linear_order` &
  `od_injection_into_lo_kills_swap` (period-2 parity swap refuting `OD^{ℒ₃}` linear orders
  on `V_{λ+2}`), and `silver_shift_nonproper_crit` (`crit(j₁^{(3)}) = ι_{κ₀}`).
- **Section 3 (`Track3FixedFiberDynamicsAndSubcaseB`, 9 theorems `[]`)**:
  Audit & weaponization of `ℱ_{γ_∞}` in plain `ZF + rBC(λ_min)`:
  `rank_surjective_below`, `rank_fiber_setwise_invariant`,
  `rank_fiber_pointwise_fixed_without_card_bound` (`LW-17` Lem 0(c)(i) forces pointwise
  non-movement on `ℱ_γ` with ZERO cardinality bound `|ℱ_γ| < crit(r)`),
  `pushforward_fiber_inclusion`, `d1_le_dtilde_at_r_fixed`,
  `d1_fiber_pushforward_dichotomy`, `subcaseA_d1_orbit_band_shift`,
  `subcaseA_d1_r_bracket`, and `subcaseB1_triple_fixed_fiber` (simultaneous non-movement
  under `d₁`, `r`, and `d̃₁` on `ℱ_{α₁^(∞)}` whenever `∃ W₀, α₁^(∞) < ρ(W₀)`).
-/

set_option autoImplicit false

namespace Wave37Gen18Cores

/-! ## Section 1: Track 1 — Backward-Only Window Cliff & Forward-Shift Calibration (`LW-62`) -/

namespace Track1BackwardWindowAndCalibration

def betaRec {α : Type} (P : α → α → α) (mu : α) (seq : Nat → α) : Nat → α
  | 0 => P mu (seq 0)
  | n + 1 => P (betaRec P mu seq n) (seq (n + 1))

def muBlock {α : Type} (add : α → α → α) (M : α) : Nat → α
  | 0 => M
  | k + 1 => add (muBlock add M k) M

theorem forward_only_forces_le_index
    (memRun : Nat → Nat → Prop)
    (hIn : ∀ r k, k ≤ r → memRun r k)
    (hEnd : ∀ r, ¬ memRun r (r + 1))
    {n m : Nat}
    (hFwd : ∀ k : Nat, memRun n k → memRun m k) :
    n ≤ m := by
  rcases Nat.lt_or_ge m n with hlt | hge
  · exact False.elim (hEnd m (hFwd (m + 1) (hIn n (m + 1) hlt)))
  · exact hge

theorem forward_only_shift_countermodel :
    ∃ (f : Nat → Nat),
      (∀ n k : Nat, k ≤ n → k ≤ f n) ∧
      (∀ n : Nat, f n ≠ n) := by
  refine ⟨fun n => n + 1, fun n k hk => Nat.le_trans hk (Nat.le_succ n), ?_⟩
  intro n h
  exact Nat.succ_ne_self n h

theorem backward_only_rules_out_interior {α : Type}
    (inWin : α → Prop)
    (A : α → Prop)
    (q : α → α)
    (u z : α)
    (hBwd : ∀ y, inWin y → A (q y) → A y)
    (huWin : inWin u)
    (hNotPred : ¬ A u)
    (hQz : q u = z)
    (hZinA : A z) :
    False := by
  have hQuInA : A (q u) := Eq.ndrec hZinA (Eq.symm hQz)
  exact hNotPred (hBwd u huWin hQuInA)

theorem backward_only_same_index
    (memRun : Nat → Nat → Prop)
    (hIn : ∀ r k, k ≤ r → memRun r k)
    (hEnd : ∀ r, ¬ memRun r (r + 1))
    {n m : Nat}
    (hNonDec : n ≤ m)
    (hBwd : ∀ k : Nat, memRun m k → memRun n k) :
    m = n := by
  rcases Nat.eq_or_lt_of_le hNonDec with heq | hlt
  · exact Eq.symm heq
  · exact False.elim (hEnd n (hBwd (n + 1) (hIn m (n + 1) hlt)))

theorem muBlock_strict_mono_left {α : Type}
    (lt : α → α → Prop)
    (le : α → α → Prop)
    (lt_of_lt_of_le : ∀ {x y z}, lt x y → le y z → lt x z)
    (le_of_lt : ∀ {x y}, lt x y → le x y)
    (add : α → α → α)
    (hAddRight : ∀ a {b c}, lt b c → lt (add a b) (add a c))
    (hAddLeft : ∀ {a b} c, le a b → le (add a c) (add b c))
    {M₁ M₂ : α} (hM : lt M₁ M₂) :
    ∀ k : Nat, lt (muBlock add M₁ k) (muBlock add M₂ k)
  | 0 => hM
  | k + 1 => by
    have ih := muBlock_strict_mono_left lt le lt_of_lt_of_le le_of_lt add hAddRight hAddLeft hM k
    have h1 : lt (add (muBlock add M₁ k) M₁) (add (muBlock add M₁ k) M₂) :=
      hAddRight (muBlock add M₁ k) hM
    have h2 : le (add (muBlock add M₁ k) M₂) (add (muBlock add M₂ k) M₂) :=
      hAddLeft M₂ (le_of_lt ih)
    exact lt_of_lt_of_le h1 h2

theorem beta_fixed_downward {α : Type}
    (P : α → α → α)
    (hInj : ∀ {x₁ y₁ x₂ y₂}, P x₁ y₁ = P x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂)
    (q : α → α)
    (hPres : ∀ x y, q (P x y) = P (q x) (q y))
    (mu : α) (seq : Nat → α) :
    ∀ n : Nat, q (betaRec P mu seq n) = betaRec P mu seq n →
      q mu = mu ∧
      (∀ m : Nat, m ≤ n → q (seq m) = seq m)
  | 0, h0 => by
    have hpair : P (q mu) (q (seq 0)) = P mu (seq 0) :=
      Eq.trans (Eq.symm (hPres mu (seq 0))) h0
    obtain ⟨hmu, hs0⟩ := hInj hpair
    exact ⟨hmu, fun m hm => (Nat.eq_zero_of_le_zero hm) ▸ hs0⟩
  | n + 1, hs => by
    have hpair : P (q (betaRec P mu seq n)) (q (seq (n + 1))) =
        P (betaRec P mu seq n) (seq (n + 1)) :=
      Eq.trans (Eq.symm (hPres (betaRec P mu seq n) (seq (n + 1)))) hs
    obtain ⟨hprev, hsn⟩ := hInj hpair
    obtain ⟨hmu, hsm⟩ := beta_fixed_downward P hInj q hPres mu seq n hprev
    refine ⟨hmu, fun m hm => ?_⟩
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact hsn
    · exact hsm m (Nat.le_of_lt_succ hlt)

theorem backward_only_cofinal_window_detonation {α : Type}
    (lt : α → α → Prop)
    (le : α → α → Prop)
    (lt_irrefl : ∀ x, ¬ lt x x)
    (lt_trichotomy : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (lt_of_lt_of_le : ∀ {x y z}, lt x y → le y z → lt x z)
    (le_of_lt : ∀ {x y}, lt x y → le x y)
    (add : α → α → α)
    (hAddRight : ∀ a {b c}, lt b c → lt (add a b) (add a c))
    (hAddLeft : ∀ {a b} c, le a b → le (add a c) (add b c))
    (hAddCancel : ∀ a {b c}, add a b = add a c → b = c)
    (P : α → α → α)
    (hPInj : ∀ {x₁ y₁ x₂ y₂}, P x₁ y₁ = P x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂)
    (memRun : Nat → Nat → Prop)
    (hIn : ∀ r k, k ≤ r → memRun r k)
    (hEnd : ∀ r, ¬ memRun r (r + 1))
    (M mu : α) (seq : Nat → α)
    (hNoFullFix : ¬ ∃ q : α → α,
      (∀ x y, q (add x y) = add (q x) (q y)) ∧
      (∀ x y, q (P x y) = P (q x) (q y)) ∧
      q mu = mu ∧ ∀ m : Nat, q (seq m) = seq m) :
    ¬ ∃ q : α → α,
      (∀ x y, q (add x y) = add (q x) (q y)) ∧
      (∀ x y, q (P x y) = P (q x) (q y)) ∧
      (∀ K : Nat, ∃ k : Nat, K ≤ k ∧
        (∃ mE : Nat, 2 * k ≤ mE ∧
          (∀ r : Nat, memRun mE r → memRun (2 * k) r) ∧
          q (muBlock add M (2 * k)) = muBlock add M mE) ∧
        (∃ mO : Nat, 2 * k + 1 ≤ mO ∧
          (∀ r : Nat, memRun mO r → memRun (2 * k + 1) r) ∧
          q (add (muBlock add M (2 * k + 1)) (betaRec P mu seq k)) =
            add (muBlock add M mO) (betaRec P mu seq k))) := by
  rintro ⟨q, hQAdd, hQP, hCof⟩
  have hQBlock : ∀ X n, q (muBlock add X n) = muBlock add (q X) n := by
    intro X n
    induction n with
    | zero => rfl
    | succ n ih =>
      change q (add (muBlock add X n) X) = add (muBlock add (q X) n) (q X)
      exact Eq.trans (hQAdd (muBlock add X n) X) (congrArg (fun z => add z (q X)) ih)
  have hFixOfK : ∀ k : Nat,
      (∃ mE : Nat, 2 * k ≤ mE ∧
        (∀ r : Nat, memRun mE r → memRun (2 * k) r) ∧
        q (muBlock add M (2 * k)) = muBlock add M mE) →
      (∃ mO : Nat, 2 * k + 1 ≤ mO ∧
        (∀ r : Nat, memRun mO r → memRun (2 * k + 1) r) ∧
        q (add (muBlock add M (2 * k + 1)) (betaRec P mu seq k)) =
          add (muBlock add M mO) (betaRec P mu seq k)) →
      q M = M ∧ q (betaRec P mu seq k) = betaRec P mu seq k := by
    intro k ⟨mE, hleE, hBwdE, hqE⟩ ⟨mO, hleO, hBwdO, hqO⟩
    have hmE : mE = 2 * k := backward_only_same_index memRun hIn hEnd hleE hBwdE
    have hmO : mO = 2 * k + 1 := backward_only_same_index memRun hIn hEnd hleO hBwdO
    have hqE' : muBlock add (q M) (2 * k) = muBlock add M (2 * k) := by
      rw [← hQBlock M (2 * k), hqE, hmE]
    have hFixM : q M = M := by
      rcases lt_trichotomy (q M) M with hlt | heq | hgt
      · have hs := muBlock_strict_mono_left lt le lt_of_lt_of_le le_of_lt add hAddRight hAddLeft hlt (2 * k)
        rw [hqE'] at hs; exact False.elim (lt_irrefl _ hs)
      · exact heq
      · have hs := muBlock_strict_mono_left lt le lt_of_lt_of_le le_of_lt add hAddRight hAddLeft hgt (2 * k)
        rw [hqE'] at hs; exact False.elim (lt_irrefl _ hs)
    have hOdd : q (add (muBlock add M (2 * k + 1)) (betaRec P mu seq k)) =
        add (muBlock add M (2 * k + 1)) (betaRec P mu seq k) := by
      rw [hqO, hmO]
    have hL : q (add (muBlock add M (2 * k + 1)) (betaRec P mu seq k)) =
        add (muBlock add M (2 * k + 1)) (q (betaRec P mu seq k)) := by
      rw [hQAdd, hQBlock M (2 * k + 1), hFixM]
    exact ⟨hFixM, hAddCancel (muBlock add M (2 * k + 1)) (Eq.trans (Eq.symm hL) hOdd)⟩
  obtain ⟨k0, _, hE0, hO0⟩ := hCof 0
  have hmu : q mu = mu :=
    (beta_fixed_downward P hPInj q hQP mu seq k0 (hFixOfK k0 hE0 hO0).2).1
  have hseq : ∀ m : Nat, q (seq m) = seq m := by
    intro m
    obtain ⟨k, hmk, hEk, hOk⟩ := hCof m
    exact (beta_fixed_downward P hPInj q hQP mu seq k (hFixOfK k hEk hOk).2).2 m hmk
  exact hNoFullFix ⟨q, hQAdd, hQP, hmu, hseq⟩

end Track1BackwardWindowAndCalibration

/-! ## Section 2: Track 2 — `M†` `Π₃`-Reflection & Odd-Rank `H₃ = HOD^{ℒ₃}` Cores (`LW-63`) -/

namespace Track2MdaggerPi3AndOddRankH3

theorem sigma1_descent_from_suzuki
    {Model Param : Type}
    (Sub : Model → Model → Prop)
    (InModel : Param → Model → Prop)
    (W Mstar : Model) (Q₀ : Param)
    (hSub : Sub Mstar W)
    (hLift : InModel Q₀ Mstar → Sub W Mstar)
    (hSuzuki : Sub Mstar W → Sub W Mstar → False) :
    ¬ InModel Q₀ Mstar := by
  intro hIn
  exact hSuzuki hSub (hLift hIn)

theorem pi3_reflection_kills_L_E_P
    {V3 : Type}
    (InL : V3 → V3 → V3 → Prop)
    (kPlus : V3 → V3)
    (E Q₀ : V3)
    (hFixesE : kPlus E = E)
    (hPi3Pres : (∀ X : V3, InL X E Q₀) → ∀ X : V3, InL X (kPlus E) (kPlus Q₀))
    (hAllInW : ∀ X : V3, InL X E Q₀)
    (hDescent : ¬ InL Q₀ E (kPlus Q₀)) :
    False := by
  have hRefl : ∀ X : V3, InL X (kPlus E) (kPlus Q₀) := hPi3Pres hAllInW
  have hQIn : InL Q₀ E (kPlus Q₀) := hFixesE ▸ hRefl Q₀
  exact hDescent hQIn

theorem universal_non_constructibility_L_E_P
    {V3 : Type}
    (InL : V3 → V3 → V3 → Prop)
    (E Q₀ : V3)
    (hOddRankGivesKPlus :
      (∀ X : V3, InL X E Q₀) →
      ∃ kPlus : V3 → V3,
        kPlus E = E ∧
        ((∀ X : V3, InL X E Q₀) → ∀ X : V3, InL X (kPlus E) (kPlus Q₀)) ∧
        ¬ InL Q₀ E (kPlus Q₀)) :
    ¬ (∀ X : V3, InL X E Q₀) := by
  intro hAll
  obtain ⟨kPlus, hFixE, hPi3, hDesc⟩ := hOddRankGivesKPlus hAll
  exact pi3_reflection_kills_L_E_P InL kPlus E Q₀ hFixE hPi3 hAll hDesc

theorem odd_rank_cof_theta_refutes_ac_gamma
    {V Γ Ord : Type}
    (Le : Ord → Ord → Prop)
    (α : Γ → Ord)
    (hCof : ∀ β : Ord, ∃ i : Γ, Le β (α i))
    (q : V → Γ)
    (fst snd : V → V)
    (hPairSurj : ∀ (i : Γ) (w : V), ∃ v : V, q (fst v) = i ∧ snd v = w)
    (hNoThetaSurj : ¬ ∃ g : V → Ord, ∀ β : Ord, ∃ v : V, g v = β) :
    ¬ ∃ f : Γ → V → Ord, ∀ (i : Γ) (β : Ord), Le β (α i) → ∃ w : V, f i w = β := by
  intro ⟨f, hf⟩
  apply hNoThetaSurj
  refine ⟨fun v => f (q (fst v)) (snd v), ?_⟩
  intro β
  obtain ⟨i, hi⟩ := hCof β
  obtain ⟨w, hw⟩ := hf i β hi
  obtain ⟨v, hv1, hv2⟩ := hPairSurj i w
  refine ⟨v, ?_⟩
  have h1 : f (q (fst v)) (snd v) = f i (snd v) := congrArg (fun x => f x (snd v)) hv1
  have h2 : f i (snd v) = f i w := congrArg (f i) hv2
  exact (h1.trans h2).trans hw

theorem period2_swap_kills_od_linear_order
    {V2 : Type}
    (Lt : V2 → V2 → Prop)
    (hAsym : ∀ a b : V2, Lt a b → ¬ Lt b a)
    (hTri : ∀ a b : V2, Lt a b ∨ a = b ∨ Lt b a)
    (j : V2 → V2)
    (hPres : ∀ a b : V2, Lt a b → Lt (j a) (j b))
    (S₀ S₁ : V2)
    (hNe : S₀ ≠ S₁)
    (h01 : j S₀ = S₁)
    (h10 : j S₁ = S₀) :
    False := by
  cases hTri S₀ S₁ with
  | inl hlt =>
    have hSwap : Lt (j S₀) (j S₁) := hPres S₀ S₁ hlt
    rw [h01, h10] at hSwap
    exact hAsym S₀ S₁ hlt hSwap
  | inr hrest =>
    cases hrest with
    | inl hEq => exact hNe hEq
    | inr hgt =>
      have hSwap : Lt (j S₁) (j S₀) := hPres S₁ S₀ hgt
      rw [h10, h01] at hSwap
      exact hAsym S₁ S₀ hgt hSwap

theorem od_injection_into_lo_kills_swap
    {V2 X2 : Type}
    (LtX : X2 → X2 → Prop)
    (hAsym : ∀ a b : X2, LtX a b → ¬ LtX b a)
    (hTri : ∀ a b : X2, LtX a b ∨ a = b ∨ LtX b a)
    (jV : V2 → V2) (jX : X2 → X2)
    (f : V2 → X2)
    (hInj : ∀ a b : V2, f a = f b → a = b)
    (hFixF : ∀ a : V2, jX (f a) = f (jV a))
    (hPresX : ∀ a b : X2, LtX a b → LtX (jX a) (jX b))
    (S₀ S₁ : V2)
    (hNe : S₀ ≠ S₁)
    (h01 : jV S₀ = S₁)
    (h10 : jV S₁ = S₀) :
    False := by
  let LtV : V2 → V2 → Prop := fun a b => LtX (f a) (f b)
  apply period2_swap_kills_od_linear_order LtV
    (fun a b h => hAsym (f a) (f b) h)
    (fun a b =>
      match hTri (f a) (f b) with
      | Or.inl h => Or.inl h
      | Or.inr (Or.inl heq) => Or.inr (Or.inl (hInj a b heq))
      | Or.inr (Or.inr h) => Or.inr (Or.inr h))
    jV
    (fun a b h => by
      have := hPresX (f a) (f b) h
      rw [hFixF a, hFixF b] at this
      exact this)
    S₀ S₁ hNe h01 h10

theorem silver_shift_nonproper_crit
    {Ord : Type}
    (Lt : Ord → Ord → Prop)
    (ι : Ord → Ord)
    (j j₁ : Ord → Ord)
    (hInjIota : ∀ a b : Ord, ι a = ι b → a = b)
    (hComm : ∀ α : Ord, j₁ (ι α) = ι (j α))
    (κ₀ : Ord)
    (hFixBelow : ∀ α : Ord, Lt α κ₀ → j α = α)
    (hMove : j κ₀ ≠ κ₀) :
    (∀ α : Ord, Lt α κ₀ → j₁ (ι α) = ι α) ∧
    j₁ (ι κ₀) ≠ ι κ₀ := by
  refine ⟨?_, ?_⟩
  · intro α hα
    rw [hComm α, hFixBelow α hα]
  · intro hEq
    rw [hComm κ₀] at hEq
    exact hMove (hInjIota (j κ₀) κ₀ hEq)

end Track2MdaggerPi3AndOddRankH3

/-! ## Section 3: Track 3 — Zero-Card-Bound Fixed Fiber Dynamics & Subcase B1 (`LW-64`) -/

namespace Track3FixedFiberDynamicsAndSubcaseB

def iter {α : Type _} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem rank_surjective_below {A Ord : Type _}
    (rel : A → A → Prop) (lt le : Ord → Ord → Prop) (rho : A → Ord)
    (h_le_iff : ∀ a b, le a b → lt a b ∨ a = b)
    (h_rank_pred : ∀ x β, lt β (rho x) → ∃ y, rel y x ∧ le β (rho y)) :
    ∀ x, Acc rel x → ∀ β, lt β (rho x) → ∃ y, rho y = β := by
  intro x hacc
  induction hacc with
  | intro x _ ih =>
    intro β hβ
    obtain ⟨y, hyx, hle⟩ := h_rank_pred x β hβ
    cases h_le_iff β (rho y) hle with
    | inl hlt => exact ih y hyx β hlt
    | inr heq => exact ⟨y, Eq.symm heq⟩

theorem rank_fiber_setwise_invariant {UF Ord : Type _}
    (rho : UF → Ord) (rU : UF → UF) (rO : Ord → Ord) (γ : Ord)
    (h_comm : ∀ u, rho (rU u) = rO (rho u))
    (h_fix_γ : rO γ = γ)
    (h_inj : ∀ a b, rO a = rO b → a = b) :
    ∀ W, rho W = γ ↔ rho (rU W) = γ := by
  intro W
  constructor
  · intro hW
    exact Eq.trans (h_comm W) (Eq.trans (congrArg rO hW) h_fix_γ)
  · intro hrW
    have h1 : rO (rho W) = rO γ :=
      Eq.trans (Eq.symm (h_comm W)) (Eq.trans hrW (Eq.symm h_fix_γ))
    exact h_inj (rho W) γ h1

theorem rank_fiber_pointwise_fixed_without_card_bound {UF Ord : Type _}
    (ketonenLt : UF → UF → Prop) (lt : Ord → Ord → Prop)
    (rho : UF → Ord) (rU : UF → UF) (rO : Ord → Ord) (γ : Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lem3 : ∀ u, rU u ≠ u → ketonenLt u (rU u) ∧ lt (rho u) (rO (rho u)))
    (h_fix_γ : rO γ = γ) :
    ∀ W, rho W = γ → ¬ (rU W ≠ W) := by
  intro W hW hne
  have hfix_rho : rO (rho W) = rho W :=
    Eq.trans (congrArg rO hW) (Eq.trans h_fix_γ (Eq.symm hW))
  exact h_irrefl (rho W) (Eq.subst (motive := fun y => lt (rho W) y) hfix_rho (h_lem3 W hne).2)

theorem pushforward_fiber_inclusion {UF Ord : Type _}
    (rho : UF → Ord) (rU d1U dtU : UF → UF) (rO d1O dtO : Ord → Ord)
    (W : UF) (γ : Ord)
    (h_rho_d1 : ∀ u, rho (d1U u) = d1O (rho u))
    (h_rho_dt : ∀ u, rho (dtU u) = dtO (rho u))
    (h_conj_U : ∀ u, rU (d1U u) = dtU (rU u))
    (h_conj_O : ∀ x, rO (d1O x) = dtO (rO x))
    (h_W : rho W = γ)
    (h_fix_W : rU W = W)
    (h_fix_γ : rO γ = γ) :
    rho (d1U W) = d1O γ ∧
    rho (dtU W) = dtO γ ∧
    dtO γ = rO (d1O γ) ∧
    rU (d1U W) = dtU W := by
  have h1 : rho (d1U W) = d1O γ := Eq.trans (h_rho_d1 W) (congrArg d1O h_W)
  have h2 : rho (dtU W) = dtO γ := Eq.trans (h_rho_dt W) (congrArg dtO h_W)
  have h3 : dtO γ = rO (d1O γ) :=
    Eq.symm (Eq.trans (h_conj_O γ) (congrArg dtO h_fix_γ))
  have h4 : rU (d1U W) = dtU W :=
    Eq.trans (h_conj_U W) (congrArg dtU h_fix_W)
  exact ⟨h1, h2, h3, h4⟩

theorem d1_le_dtilde_at_r_fixed {Ord : Type _}
    (lt le : Ord → Ord → Prop) (rO d1O dtO : Ord → Ord) (γ : Ord)
    (h_nondec : ∀ x, le x (rO x))
    (h_conj_O : ∀ x, rO (d1O x) = dtO (rO x))
    (h_fix_γ : rO γ = γ) :
    le (d1O γ) (dtO γ) ∧
    (d1O γ = dtO γ ↔ rO (d1O γ) = d1O γ) ∧
    (lt (d1O γ) (dtO γ) ↔ lt (d1O γ) (rO (d1O γ))) := by
  have heq : rO (d1O γ) = dtO γ :=
    Eq.trans (h_conj_O γ) (congrArg dtO h_fix_γ)
  refine ⟨?_, ?_, ?_⟩
  · exact Eq.subst (motive := fun y => le (d1O γ) y) heq (h_nondec (d1O γ))
  · constructor
    · intro h; exact Eq.trans heq (Eq.symm h)
    · intro h; exact Eq.symm (Eq.trans (Eq.symm heq) h)
  · constructor
    · intro h; exact Eq.subst (motive := fun y => lt (d1O γ) y) (Eq.symm heq) h
    · intro h; exact Eq.subst (motive := fun y => lt (d1O γ) y) heq h

theorem d1_fiber_pushforward_dichotomy {UF Ord : Type _}
    (ketonenLt : UF → UF → Prop) (lt : Ord → Ord → Prop)
    (rho : UF → Ord) (rU d1U dtU : UF → UF) (rO d1O dtO : Ord → Ord)
    (W : UF) (γ : Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lt_or_eq : ∀ a b, a = b ∨ lt a b)
    (h_lem3 : ∀ u, rU u ≠ u → ketonenLt u (rU u) ∧ lt (rho u) (rO (rho u)))
    (h_rho_d1 : ∀ u, rho (d1U u) = d1O (rho u))
    (h_rho_dt : ∀ u, rho (dtU u) = dtO (rho u))
    (h_conj_U : ∀ u, rU (d1U u) = dtU (rU u))
    (h_conj_O : ∀ x, rO (d1O x) = dtO (rO x))
    (h_W : rho W = γ)
    (h_fix_W : rU W = W)
    (h_fix_γ : rO γ = γ) :
    (rO (d1O γ) = d1O γ ∧ ¬ (rU (d1U W) ≠ d1U W)) ∨
    (lt (d1O γ) (dtO γ) ∧ ketonenLt (d1U W) (dtU W)) := by
  have h1 : rho (d1U W) = d1O γ := Eq.trans (h_rho_d1 W) (congrArg d1O h_W)
  have h2 : rho (dtU W) = dtO γ := Eq.trans (h_rho_dt W) (congrArg dtO h_W)
  have h3 : rO (d1O γ) = dtO γ := Eq.trans (h_conj_O γ) (congrArg dtO h_fix_γ)
  have h4 : rU (d1U W) = dtU W := Eq.trans (h_conj_U W) (congrArg dtU h_fix_W)
  cases h_lt_or_eq (d1O γ) (rO (d1O γ)) with
  | inl heq =>
    left
    refine ⟨Eq.symm heq, ?_⟩
    exact rank_fiber_pointwise_fixed_without_card_bound ketonenLt lt rho rU rO (d1O γ)
      h_irrefl h_lem3 (Eq.symm heq) (d1U W) h1
  | inr hlt =>
    right
    have hlt_dt : lt (d1O γ) (dtO γ) :=
      Eq.subst (motive := fun y => lt (d1O γ) y) h3 hlt
    have hne : rU (d1U W) ≠ d1U W := by
      intro heqU
      have hrho_eq : dtO γ = d1O γ :=
        Eq.trans (Eq.symm h2) (Eq.trans (congrArg rho (Eq.symm h4)) (Eq.trans (congrArg rho heqU) h1))
      exact h_irrefl (d1O γ) (Eq.subst (motive := fun y => lt (d1O γ) y) hrho_eq hlt_dt)
    have hket : ketonenLt (d1U W) (dtU W) :=
      Eq.subst (motive := fun y => ketonenLt (d1U W) y) h4 (h_lem3 (d1U W) hne).1
    exact ⟨hlt_dt, hket⟩

theorem subcaseA_d1_orbit_band_shift {UF Ord : Type _}
    (lt : Ord → Ord → Prop) (rho : UF → Ord) (d1U : UF → UF) (d1O : Ord → Ord)
    (α1Star γInf : Ord) (k0 : Nat)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (h_lt_mono : ∀ x y, lt x y → lt (d1O x) (d1O y))
    (h_rho_d1 : ∀ u, rho (d1U u) = d1O (rho u))
    (h_lo : lt (iter d1O k0 α1Star) γInf)
    (h_hi : lt γInf (iter d1O (k0 + 1) α1Star)) :
    (∀ j, lt (iter d1O (k0 + j) α1Star) (iter d1O j γInf) ∧
          lt (iter d1O j γInf) (iter d1O (k0 + j + 1) α1Star)) ∧
    (∀ W, rho W = γInf → d1U W ≠ W) := by
  have h_shift : ∀ j, lt (iter d1O (k0 + j) α1Star) (iter d1O j γInf) ∧
                      lt (iter d1O j γInf) (iter d1O (k0 + j + 1) α1Star) := by
    intro j
    induction j with
    | zero => exact ⟨h_lo, h_hi⟩
    | succ j ih =>
      constructor
      · have : k0 + (j + 1) = (k0 + j) + 1 := Nat.add_assoc k0 j 1
        rw [this]
        exact h_lt_mono _ _ ih.1
      · have : k0 + (j + 1) + 1 = (k0 + j + 1) + 1 :=
          congrArg (fun n => n + 1) (Nat.add_assoc k0 j 1)
        rw [this]
        exact h_lt_mono _ _ ih.2
  have h_γ_lt_d1 : lt γInf (d1O γInf) :=
    h_lt_trans γInf (iter d1O (k0 + 1) α1Star) (d1O γInf) h_hi (h_shift 1).1
  refine ⟨h_shift, ?_⟩
  intro W hW heq
  have hrho_eq : d1O γInf = γInf :=
    Eq.trans (congrArg d1O (Eq.symm hW)) (Eq.trans (Eq.symm (h_rho_d1 W)) (Eq.trans (congrArg rho heq) hW))
  exact h_irrefl γInf (Eq.subst (motive := fun y => lt γInf y) hrho_eq h_γ_lt_d1)

theorem subcaseA_d1_r_bracket {Ord : Type _}
    (lt : Ord → Ord → Prop) (rO d1O dtO : Ord → Ord)
    (d1k0p1 d1k0p2 γInf αInf : Ord)
    (h_lt_mono_r : ∀ x y, lt x y → lt (rO x) (rO y))
    (h_conj_O : ∀ x, rO (d1O x) = dtO (rO x))
    (h_fix_γ : rO γInf = γInf)
    (h_fix_αInf : rO αInf = αInf)
    (h_k0p1_move : lt d1k0p1 (rO d1k0p1))
    (h_d1_lo : lt d1k0p1 (d1O γInf))
    (h_d1_hi : lt (d1O γInf) d1k0p2)
    (h_k0p2_lt_inf : lt d1k0p2 αInf) :
    lt d1k0p1 (rO d1k0p1) ∧
    lt (rO d1k0p1) (dtO γInf) ∧
    lt (dtO γInf) (rO d1k0p2) ∧
    lt (rO d1k0p2) αInf := by
  have heq : rO (d1O γInf) = dtO γInf :=
    Eq.trans (h_conj_O γInf) (congrArg dtO h_fix_γ)
  have h1 : lt (rO d1k0p1) (dtO γInf) :=
    Eq.subst (motive := fun y => lt (rO d1k0p1) y) heq (h_lt_mono_r _ _ h_d1_lo)
  have h2 : lt (dtO γInf) (rO d1k0p2) :=
    Eq.subst (motive := fun y => lt y (rO d1k0p2)) heq (h_lt_mono_r _ _ h_d1_hi)
  have h3 : lt (rO d1k0p2) αInf :=
    Eq.subst (motive := fun y => lt (rO d1k0p2) y) h_fix_αInf (h_lt_mono_r _ _ h_k0p2_lt_inf)
  exact ⟨h_k0p1_move, h1, h2, h3⟩

theorem subcaseB1_triple_fixed_fiber {UF Ord : Type _}
    (rel ketonenLt : UF → UF → Prop) (lt le : Ord → Ord → Prop)
    (rho : UF → Ord) (d1U rU dtU : UF → UF) (d1O rO dtO : Ord → Ord)
    (W0 : UF) (αInf : Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_le_iff : ∀ a b, le a b → lt a b ∨ a = b)
    (h_rank_pred : ∀ x β, lt β (rho x) → ∃ y, rel y x ∧ le β (rho y))
    (h_acc : Acc rel W0)
    (h_lem3_d1 : ∀ u, d1U u ≠ u → ketonenLt u (d1U u) ∧ lt (rho u) (d1O (rho u)))
    (h_lem3_r  : ∀ u, rU u ≠ u  → ketonenLt u (rU u)  ∧ lt (rho u) (rO (rho u)))
    (h_lem3_dt : ∀ u, dtU u ≠ u → ketonenLt u (dtU u) ∧ lt (rho u) (dtO (rho u)))
    (h_fix_d1 : d1O αInf = αInf)
    (h_fix_r  : rO αInf = αInf)
    (h_fix_dt : dtO αInf = αInf)
    (h_lt : lt αInf (rho W0)) :
    ∃ W, rho W = αInf ∧ ¬ (d1U W ≠ W) ∧ ¬ (rU W ≠ W) ∧ ¬ (dtU W ≠ W) := by
  obtain ⟨W, hW⟩ := rank_surjective_below rel lt le rho h_le_iff h_rank_pred W0 h_acc αInf h_lt
  refine ⟨W, hW, ?_, ?_, ?_⟩
  · exact rank_fiber_pointwise_fixed_without_card_bound ketonenLt lt rho d1U d1O αInf h_irrefl h_lem3_d1 h_fix_d1 W hW
  · exact rank_fiber_pointwise_fixed_without_card_bound ketonenLt lt rho rU rO αInf h_irrefl h_lem3_r h_fix_r W hW
  · exact rank_fiber_pointwise_fixed_without_card_bound ketonenLt lt rho dtU dtO αInf h_irrefl h_lem3_dt h_fix_dt W hW

end Track3FixedFiberDynamicsAndSubcaseB

end Wave37Gen18Cores
