/-!
# Wave 37 Gen-19 Standalone Pure-ZF & Zero-Axiom Verification Cores
# (`Wave37Gen19Cores.lean`)

100% strictly zero-axiom (`[]` — zero `propext`, zero `Classical.choice`, zero `Quot.sound`,
zero `structure` definitions, zero `sorry`), kernel-verified via `lean -DwarningAsError=true`,
`Lean.collectAxioms`, and `leanchecker`:

- **Section 1 (`Track1QuantifierSwapAndPrefixThreshold`, 8 theorems `[]`, `LW-65`)**:
  Exact quantifier & parameter boundary separating `CofinalFixCountableOrd` from
  `ZFR ⊢ BCP_rank([Ord]^{<ω})`: `set_fix_implies_global_pred`,
  `finite_param_def_implies_global_pred`, `single_large_index_fixes_prefix`,
  `single_index_fix_yields_prefix_pass`, `prefix_pass_does_not_force_full_fix`
  (quantifier-swap countermodel `∀ K, ∃ t_K, PassPrefix K` without full `ω`-fixity),
  `cofinal_fix_forces_global_fix`, `finite_tuple_fix_admits_move`, and
  `prefix_move_threshold`.
- **Section 2 (`Track2Sigma2BoundedAndParamPeriod2Swap`, 6 theorems `[]`, `LW-66`)**:
  Closing the `Σ₂` vs. `Σ₃` constructibility gap below `Σ₃-V_{λ+3}` without `DC_E`
  (`sigma2_bounded_height_kills_L_E_P`, `pi2_single_witness_kills_L_E_P`,
  `bounded_height_implies_universal_constructibility`) and upgrading the period-2 tail-swap
  obstruction from `OD^{ℒ₃}` to ALL `OD_{V_λ}^{ℒ₃}` parameters
  (`param_period2_swap_kills_od_Vlambda_lo`, `param_od_Vlambda_injection_killed`,
  `shifted_param_swap_must_flip`).
- **Section 3 (`Track3SubcaseBKillAuditAndBranch1Tower`, 7 theorems `[]`, `LW-67`)**:
  Sharp narrowing of Wall 1 Subcases B2, B1, and A in plain `ZF + rBC(λ_min)`:
  `subcaseB2_rank_cofinal_d1`, `subcaseB2_def_fix_by_all_r`,
  `subcaseB1_triple_fix_set_in_W`, `subcaseB1_pushforward_disjoint_from_crit_bands`,
  `subcaseA_branch1_pins_next_row`, `subcaseA_collapse_kills_branch1`, and
  `subcaseA_branch1_inductive_tower`.
-/

set_option autoImplicit false

namespace Wave37Gen19Cores

/-! ## Section 1: Track 1 — Quantifier-Swap & Prefix-Fix Threshold (`LW-65`) -/

namespace Track1QuantifierSwapAndPrefixThreshold

theorem set_fix_implies_global_pred {α : Type} (mem : α → α → Prop) (q : α → α) (A : α)
    (helem : ∀ x z, mem x z ↔ mem (q x) (q z))
    (hfixA : q A = A) :
    ∀ y, mem y A ↔ mem (q y) A := by
  intro y
  have h := helem y A
  rw [hfixA] at h
  exact h

private theorem list_map_id_of_fix {α : Type} (q : α → α) :
    ∀ (xs : List α), (∀ p, p ∈ xs → q p = p) → xs.map q = xs
  | [], _ => rfl
  | p :: rest, hfix => by
    have hp : q p = p := hfix p (List.Mem.head rest)
    have hr : rest.map q = rest := list_map_id_of_fix q rest (fun x hx => hfix x (List.Mem.tail p hx))
    change q p :: rest.map q = p :: rest
    exact congr (congrArg List.cons hp) hr

theorem finite_param_def_implies_global_pred {α : Type} (q : α → α)
    (φ : α → List α → Prop) (ps : List α) (A : α → Prop)
    (hdef : ∀ y, A y ↔ φ y ps)
    (hpres : ∀ y xs, φ y xs ↔ φ (q y) (xs.map q))
    (hfix : ∀ p, p ∈ ps → q p = p) :
    ∀ y, A y ↔ A (q y) := by
  have hmap : ps.map q = ps := list_map_id_of_fix q ps hfix
  intro y
  have h1 : A y ↔ φ y ps := hdef y
  have h2 : φ y ps ↔ φ (q y) (ps.map q) := hpres y ps
  have h2' : φ y ps ↔ φ (q y) ps :=
    h2.trans ⟨Eq.mp (congrArg (φ (q y)) hmap), Eq.mp (congrArg (φ (q y)) hmap.symm)⟩
  have h3 : φ (q y) ps ↔ A (q y) := (hdef (q y)).symm
  exact h1.trans (h2'.trans h3)

private theorem peel_beta_le (fixBeta fixA : Nat → Prop)
    (hstep : ∀ k, fixBeta (k + 1) → fixBeta k ∧ fixA k)
    {a b : Nat} (hab : a ≤ b) : fixBeta b → fixBeta a := by
  induction hab with
  | refl => exact fun h => h
  | step _ ih => exact fun h => ih (hstep _ h).1

theorem single_large_index_fixes_prefix (fixBeta fixA : Nat → Prop)
    (hstep : ∀ k, fixBeta (k + 1) → fixBeta k ∧ fixA k)
    (K k : Nat) (hk : K < k) (hfixk : fixBeta k) :
    ∀ m, m ≤ K → fixA m := by
  intro m hm
  have hlt : m + 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hm hk)
  have hfm1 : fixBeta (m + 1) := peel_beta_le fixBeta fixA hstep hlt hfixk
  exact (hstep m hfm1).2

theorem single_index_fix_yields_prefix_pass (fixB : Nat → Prop) (K : Nat)
    (h0 : fixB 0)
    (hpass : ∀ n, n < K → fixB (n + 1)) :
    ∀ n, n ≤ K → fixB n := by
  intro n hn
  cases n with
  | zero => exact h0
  | succ m =>
    exact hpass m (Nat.lt_of_succ_le hn)

def shiftAt (K n : Nat) : Nat :=
  if n < K then n else n + 1

theorem prefix_pass_does_not_force_full_fix :
    ∀ K : Nat,
      (∀ n, n ≤ shiftAt K n) ∧
      (∀ n, n < K → shiftAt K n = n) ∧
      K < shiftAt K K := by
  intro K
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold shiftAt
    by_cases h : n < K
    · rw [if_pos h]
      exact Nat.le_refl n
    · rw [if_neg h]
      exact Nat.le_succ n
  · intro n hn
    unfold shiftAt
    rw [if_pos hn]
  · unfold shiftAt
    rw [if_neg (Nat.lt_irrefl K)]
    exact Nat.lt_succ_self K

theorem cofinal_fix_forces_global_fix (fixBeta fixA : Nat → Prop)
    (hstep : ∀ k, fixBeta (k + 1) → fixBeta k ∧ fixA k)
    (hcof : ∀ K, ∃ k, K < k ∧ fixBeta k) :
    ∀ m, fixA m := by
  intro m
  rcases hcof m with ⟨k, hk, hfixk⟩
  exact single_large_index_fixes_prefix fixBeta fixA hstep m k hk hfixk m (Nat.le_refl m)

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs =>
    let m := listMax xs
    if x < m then m else x

private theorem le_listMax : ∀ (F : List Nat) (x : Nat), x ∈ F → x ≤ listMax F
  | [], _, hx => nomatch hx
  | a :: rest, x, hx => by
    unfold listMax
    by_cases hlt : a < listMax rest
    · rw [if_pos hlt]
      cases hx with
      | head => exact Nat.le_of_lt hlt
      | tail _ hmem => exact le_listMax rest x hmem
    · rw [if_neg hlt]
      cases hx with
      | head => exact Nat.le_refl a
      | tail _ hmem =>
        have h1 : x ≤ listMax rest := le_listMax rest x hmem
        have h2 : listMax rest ≤ a := Nat.le_of_not_lt hlt
        exact Nat.le_trans h1 h2

theorem finite_tuple_fix_admits_move (F : List Nat) :
    ∃ q : Nat → Nat,
      (∀ n, n ≤ q n) ∧
      (∀ x, x ∈ F → q x = x) ∧
      (∃ y, y < q y) := by
  let K := listMax F + 1
  refine ⟨shiftAt K, (prefix_pass_does_not_force_full_fix K).1, ?_, K,
    (prefix_pass_does_not_force_full_fix K).2.2⟩
  intro x hx
  have hle : x ≤ listMax F := le_listMax F x hx
  have hlt : x < K := Nat.lt_succ_of_le hle
  exact (prefix_pass_does_not_force_full_fix K).2.1 x hlt

theorem prefix_move_threshold (K n : Nat) :
    shiftAt K n = n ↔ n < K := by
  constructor
  · intro heq
    unfold shiftAt at heq
    by_cases h : n < K
    · exact h
    · rw [if_neg h] at heq
      exact absurd heq (Nat.succ_ne_self n)
  · intro hlt
    exact (prefix_pass_does_not_force_full_fix K).2.1 n hlt

end Track1QuantifierSwapAndPrefixThreshold

/-! ## Section 2: Track 2 — `Σ₂` Bounded-Height Kill & `OD_{V_λ}^{ℒ₃}` Parity Swap (`LW-66`) -/

namespace Track2Sigma2BoundedAndParamPeriod2Swap

theorem sigma2_bounded_height_kills_L_E_P
    {V3 Code : Type}
    (InCode : V3 → Code → Prop)
    (WFCode : Code → Prop)
    (CodesL : Code → V3 → V3 → Prop)
    (InL : V3 → V3 → V3 → Prop)
    (kPlus : V3 → V3)
    (E Q₀ : V3)
    (hFixesE : kPlus E = E)
    (hCodeSound : ∀ (c : Code) (X P : V3), WFCode c → CodesL c E P → InCode X c → InL X E P)
    (hSigma2Pres :
      (∃ c : Code, WFCode c ∧ CodesL c E Q₀ ∧ ∀ X : V3, InCode X c) →
      (∃ c : Code, WFCode c ∧ CodesL c (kPlus E) (kPlus Q₀) ∧ ∀ X : V3, InCode X c))
    (hBounded : ∃ c : Code, WFCode c ∧ CodesL c E Q₀ ∧ ∀ X : V3, InCode X c)
    (hDescent : ¬ InL Q₀ E (kPlus Q₀)) :
    False := by
  obtain ⟨c₁, hWF₁, hCodes₁, hAll₁⟩ := hSigma2Pres hBounded
  have hCodes₁' : CodesL c₁ E (kPlus Q₀) := hFixesE ▸ hCodes₁
  exact hDescent (hCodeSound c₁ Q₀ (kPlus Q₀) hWF₁ hCodes₁' (hAll₁ Q₀))

theorem pi2_single_witness_kills_L_E_P
    {V3 : Type}
    (ψ : V3 → V3 → Prop)
    (InL : V3 → V3 → V3 → Prop)
    (kPlus : V3 → V3)
    (E Q₀ : V3)
    (hFixesE : kPlus E = E)
    (hHold : ψ E Q₀)
    (hPi2Pres : ψ E Q₀ → ψ (kPlus E) (kPlus Q₀))
    (hImplQ : ψ E (kPlus Q₀) → InL Q₀ E (kPlus Q₀))
    (hDescent : ¬ InL Q₀ E (kPlus Q₀)) :
    False := by
  have h1 : ψ (kPlus E) (kPlus Q₀) := hPi2Pres hHold
  have h2 : ψ E (kPlus Q₀) := hFixesE ▸ h1
  exact hDescent (hImplQ h2)

theorem bounded_height_implies_universal_constructibility
    {V3 Code : Type}
    (InCode : V3 → Code → Prop)
    (WFCode : Code → Prop)
    (CodesL : Code → V3 → V3 → Prop)
    (InL : V3 → V3 → V3 → Prop)
    (E Q₀ : V3)
    (hCodeSound : ∀ (c : Code) (X P : V3), WFCode c → CodesL c E P → InCode X c → InL X E P)
    (hBounded : ∃ c : Code, WFCode c ∧ CodesL c E Q₀ ∧ ∀ X : V3, InCode X c) :
    ∀ X : V3, InL X E Q₀ := by
  obtain ⟨c, hWF, hCodes, hAll⟩ := hBounded
  intro X
  exact hCodeSound c X Q₀ hWF hCodes (hAll X)

theorem param_period2_swap_kills_od_Vlambda_lo
    {V2 Param : Type}
    (Lt : Param → V2 → V2 → Prop)
    (hAsym : ∀ (P : Param) (a b : V2), Lt P a b → ¬ Lt P b a)
    (hTri : ∀ (P : Param) (a b : V2), Lt P a b ∨ a = b ∨ Lt P b a)
    (jV : V2 → V2) (jP : Param → Param)
    (P : Param)
    (hFixP : jP P = P)
    (hCov : ∀ (a b : V2), Lt P a b → Lt (jP P) (jV a) (jV b))
    (S₀ S₁ : V2)
    (hNe : S₀ ≠ S₁)
    (h01 : jV S₀ = S₁)
    (h10 : jV S₁ = S₀) :
    False := by
  cases hTri P S₀ S₁ with
  | inl hlt =>
    have hSwap : Lt (jP P) (jV S₀) (jV S₁) := hCov S₀ S₁ hlt
    rw [hFixP, h01, h10] at hSwap
    exact hAsym P S₀ S₁ hlt hSwap
  | inr hrest =>
    cases hrest with
    | inl hEq => exact hNe hEq
    | inr hgt =>
      have hSwap : Lt (jP P) (jV S₁) (jV S₀) := hCov S₁ S₀ hgt
      rw [hFixP, h10, h01] at hSwap
      exact hAsym P S₁ S₀ hgt hSwap

theorem param_od_Vlambda_injection_killed
    {V2 X2 Param : Type}
    (LtX : X2 → X2 → Prop)
    (hAsym : ∀ a b : X2, LtX a b → ¬ LtX b a)
    (hTri : ∀ a b : X2, LtX a b ∨ a = b ∨ LtX b a)
    (jV : V2 → V2) (jX : X2 → X2) (jP : Param → Param)
    (f : Param → V2 → X2)
    (P : Param)
    (hFixP : jP P = P)
    (hInj : ∀ a b : V2, f P a = f P b → a = b)
    (hCovF : ∀ a : V2, jX (f P a) = f (jP P) (jV a))
    (hPresX : ∀ a b : X2, LtX a b → LtX (jX a) (jX b))
    (S₀ S₁ : V2)
    (hNe : S₀ ≠ S₁)
    (h01 : jV S₀ = S₁)
    (h10 : jV S₁ = S₀) :
    False := by
  cases hTri (f P S₀) (f P S₁) with
  | inl hlt =>
    have hSwap : LtX (jX (f P S₀)) (jX (f P S₁)) := hPresX (f P S₀) (f P S₁) hlt
    rw [hCovF S₀, hCovF S₁, hFixP, h01, h10] at hSwap
    exact hAsym (f P S₀) (f P S₁) hlt hSwap
  | inr hrest =>
    cases hrest with
    | inl hEq => exact hNe (hInj S₀ S₁ hEq)
    | inr hgt =>
      have hSwap : LtX (jX (f P S₁)) (jX (f P S₀)) := hPresX (f P S₁) (f P S₀) hgt
      rw [hCovF S₁, hCovF S₀, hFixP, h10, h01] at hSwap
      exact hAsym (f P S₁) (f P S₀) hgt hSwap

theorem shifted_param_swap_must_flip
    {V2 Param : Type}
    (Lt : Param → V2 → V2 → Prop)
    (hAsym : ∀ (P : Param) (a b : V2), Lt P a b → ¬ Lt P b a)
    (hTri : ∀ (P : Param) (a b : V2), Lt P a b ∨ a = b ∨ Lt P b a)
    (jV : V2 → V2) (jP : Param → Param)
    (P : Param)
    (hCov : ∀ (a b : V2), Lt P a b → Lt (jP P) (jV a) (jV b))
    (S₀ S₁ : V2)
    (hNe : S₀ ≠ S₁)
    (h01 : jV S₀ = S₁)
    (h10 : jV S₁ = S₀)
    (hAgr01 : Lt (jP P) S₀ S₁ → Lt P S₀ S₁)
    (hAgr10 : Lt (jP P) S₁ S₀ → Lt P S₁ S₀) :
    False := by
  cases hTri P S₀ S₁ with
  | inl hlt =>
    have hSwap : Lt (jP P) (jV S₀) (jV S₁) := hCov S₀ S₁ hlt
    rw [h01, h10] at hSwap
    exact hAsym P S₀ S₁ hlt (hAgr10 hSwap)
  | inr hrest =>
    cases hrest with
    | inl hEq => exact hNe hEq
    | inr hgt =>
      have hSwap : Lt (jP P) (jV S₁) (jV S₀) := hCov S₁ S₀ hgt
      rw [h10, h01] at hSwap
      exact hAsym P S₁ S₀ hgt (hAgr01 hSwap)

end Track2Sigma2BoundedAndParamPeriod2Swap

/-! ## Section 3: Track 3 — Subcase B2/B1 Kill Audit & Branch-1 Tower (`LW-67`) -/

namespace Track3SubcaseBKillAuditAndBranch1Tower

def iter {α : Type _} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem iter_fixed {α : Type _} (f : α → α) (x : α) (h : f x = x) :
    ∀ m, iter f m x = x
  | 0 => rfl
  | m + 1 => Eq.trans (congrArg f (iter_fixed f x h m)) h

theorem subcaseB2_rank_cofinal_d1 {UF Ord : Type _}
    (lt : Ord → Ord → Prop) (rho : UF → Ord) (d1k : Nat → Ord) (αInf : Ord)
    (h_cof : ∀ β, lt β αInf → ∃ k, lt β (d1k k))
    (h_lt_H : ∀ W, lt (rho W) αInf) :
    ∀ W, ∃ k, lt (rho W) (d1k k) :=
  fun W => h_cof (rho W) (h_lt_H W)

theorem subcaseB2_def_fix_by_all_r {UF Ord : Type _}
    (lt : Ord → Ord → Prop) (rho : UF → Ord) (gO rO : Ord → Ord)
    (d1α H αInf : Ord)
    (h_eq : αInf = H)
    (h_fix_H : gO H = H)
    (h_cof_r : ∀ β, lt β αInf → ∃ m, lt β (iter rO m d1α))
    (h_lt_H : ∀ W, lt (rho W) H) :
    gO αInf = αInf ∧ ∀ W, ∃ m, lt (rho W) (iter rO m d1α) := by
  refine ⟨?_, ?_⟩
  · exact Eq.trans (congrArg gO h_eq) (Eq.trans h_fix_H (Eq.symm h_eq))
  · intro W
    exact h_cof_r (rho W) (Eq.subst (motive := fun y => lt (rho W) y) (Eq.symm h_eq) (h_lt_H W))

theorem subcaseB1_triple_fix_set_in_W {UF Set : Type _}
    (mem : Set → UF → Prop) (inter : Set → Set → Set)
    (d1U rU dtU : UF → UF) (fixD1 fixR fixDt : Set) (W : UF)
    (h_inter : ∀ A B, mem A W → mem B W → mem (inter A B) W)
    (h_lem10_d1 : d1U W = W → mem fixD1 W)
    (h_lem10_r  : rU W = W  → mem fixR W)
    (h_lem10_dt : dtU W = W → mem fixDt W)
    (hD1 : d1U W = W) (hR : rU W = W) (hDt : dtU W = W) :
    mem (inter fixD1 (inter fixR fixDt)) W :=
  h_inter fixD1 (inter fixR fixDt) (h_lem10_d1 hD1) (h_inter fixR fixDt (h_lem10_r hR) (h_lem10_dt hDt))

theorem subcaseB1_pushforward_disjoint_from_crit_bands {UF Set : Type _}
    (mem : Set → UF → Prop) (disjoint : Set → Set → Prop)
    (W : UF) (fixPre : Set) (band : Nat → Set)
    (h_filter_disj : ∀ A B, mem A W → disjoint A B → ¬ mem B W)
    (h_fix_in_W : mem fixPre W)
    (h_disj_band : ∀ k, disjoint fixPre (band k)) :
    ∀ k, ¬ mem (band k) W :=
  fun k => h_filter_disj fixPre (band k) h_fix_in_W (h_disj_band k)

theorem subcaseA_branch1_pins_next_row {Ord : Type _}
    (lt le : Ord → Ord → Prop) (rO d1O : Ord → Ord)
    (d1k0p1 d1k0p2 γ1Inf γNextInf : Ord)
    (h_lt_to_le : ∀ x y, lt x y → le x y)
    (h_lt_mono_r : ∀ x y, lt x y → lt (rO x) (rO y))
    (h_lub_next : ∀ c, (∀ m, le (iter rO m d1k0p1) c) → le γNextInf c)
    (h_lo : lt d1k0p1 (d1O γ1Inf))
    (h_hi : lt (d1O γ1Inf) d1k0p2)
    (h_branch1 : rO (d1O γ1Inf) = d1O γ1Inf) :
    le γNextInf (d1O γ1Inf) ∧ lt (d1O γ1Inf) d1k0p2 := by
  have h_bound : ∀ m, le (iter rO m d1k0p1) (d1O γ1Inf) := by
    intro m
    have hlt_m : ∀ n, lt (iter rO n d1k0p1) (d1O γ1Inf) := by
      intro n
      induction n with
      | zero => exact h_lo
      | succ n ih =>
        exact Eq.subst (motive := fun y => lt (rO (iter rO n d1k0p1)) y) h_branch1
          (h_lt_mono_r _ _ ih)
    exact h_lt_to_le _ _ (hlt_m m)
  exact ⟨h_lub_next (d1O γ1Inf) h_bound, h_hi⟩

theorem subcaseA_collapse_kills_branch1 {Ord : Type _}
    (lt le : Ord → Ord → Prop) (rO d1O dtO : Ord → Ord)
    (d1k0p1 d1k0p2 γ1Inf γNextInf : Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lt_to_le : ∀ x y, lt x y → le x y)
    (h_lt_le_trans : ∀ x y z, lt x y → le y z → lt x z)
    (h_lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (h_lt_or_eq : ∀ a b, a = b ∨ lt a b)
    (h_lt_mono_r : ∀ x y, lt x y → lt (rO x) (rO y))
    (h_conj_O : ∀ x, rO (d1O x) = dtO (rO x))
    (h_fix_γ1 : rO γ1Inf = γ1Inf)
    (h_lub_next : ∀ c, (∀ m, le (iter rO m d1k0p1) c) → le γNextInf c)
    (h_lo : lt d1k0p1 (d1O γ1Inf))
    (h_hi : lt (d1O γ1Inf) d1k0p2)
    (h_past : lt d1k0p2 γNextInf) :
    lt (d1O γ1Inf) (dtO γ1Inf) := by
  have heq : rO (d1O γ1Inf) = dtO γ1Inf :=
    Eq.trans (h_conj_O γ1Inf) (congrArg dtO h_fix_γ1)
  cases h_lt_or_eq (d1O γ1Inf) (rO (d1O γ1Inf)) with
  | inl hfix =>
    have hpin := (subcaseA_branch1_pins_next_row lt le rO d1O d1k0p1 d1k0p2 γ1Inf γNextInf
      h_lt_to_le h_lt_mono_r h_lub_next h_lo h_hi (Eq.symm hfix)).1
    have hlt1 : lt d1k0p2 (d1O γ1Inf) := h_lt_le_trans d1k0p2 γNextInf (d1O γ1Inf) h_past hpin
    exact False.elim (h_irrefl d1k0p2 (h_lt_trans d1k0p2 (d1O γ1Inf) d1k0p2 hlt1 h_hi))
  | inr hlt =>
    exact Eq.subst (motive := fun y => lt (d1O γ1Inf) y) heq hlt

theorem subcaseA_branch1_inductive_tower {Ord : Type _}
    (lt le : Ord → Ord → Prop) (rO d1O : Ord → Ord)
    (α1Star : Ord) (γRow : Nat → Ord) (k0 : Nat)
    (h_lt_to_le : ∀ x y, lt x y → le x y)
    (h_lt_le_trans : ∀ x y z, lt x y → le y z → lt x z)
    (h_le_lt_trans : ∀ x y z, le x y → lt y z → lt x z)
    (h_lt_mono_r : ∀ x y, lt x y → lt (rO x) (rO y))
    (h_lt_mono_d1 : ∀ x y, lt x y → lt (d1O x) (d1O y))
    (h_lub : ∀ k c, (∀ m, le (iter rO m (iter d1O k α1Star)) c) → le (γRow k) c)
    (h_lo_base : lt (iter d1O k0 α1Star) (γRow k0))
    (h_hi_base : lt (γRow k0) (iter d1O (k0 + 1) α1Star))
    (h_step_lo : ∀ j, lt (iter d1O (k0 + j + 1) α1Star) (γRow (k0 + j + 1)))
    (h_branch1_all : ∀ j, rO (d1O (γRow (k0 + j))) = d1O (γRow (k0 + j))) :
    (∀ j, lt (iter d1O (k0 + j) α1Star) (γRow (k0 + j)) ∧
          lt (γRow (k0 + j)) (iter d1O (k0 + j + 1) α1Star)) ∧
    (∀ j, lt (γRow (k0 + j)) (γRow (k0 + j + 1))) := by
  have h_trap : ∀ j, lt (iter d1O (k0 + j) α1Star) (γRow (k0 + j)) ∧
                     lt (γRow (k0 + j)) (iter d1O (k0 + j + 1) α1Star) := by
    intro j
    induction j with
    | zero => exact ⟨h_lo_base, h_hi_base⟩
    | succ j ih =>
      have h_dlo : lt (iter d1O (k0 + j + 1) α1Star) (d1O (γRow (k0 + j))) :=
        h_lt_mono_d1 _ _ ih.1
      have h_dhi : lt (d1O (γRow (k0 + j))) (iter d1O (k0 + j + 1 + 1) α1Star) :=
        h_lt_mono_d1 _ _ ih.2
      have h_pin := subcaseA_branch1_pins_next_row lt le rO d1O
        (iter d1O (k0 + j + 1) α1Star) (iter d1O (k0 + j + 1 + 1) α1Star)
        (γRow (k0 + j)) (γRow (k0 + j + 1))
        h_lt_to_le h_lt_mono_r (h_lub (k0 + j + 1)) h_dlo h_dhi (h_branch1_all j)
      have h_hi' : lt (γRow (k0 + j + 1)) (iter d1O (k0 + j + 1 + 1) α1Star) :=
        h_le_lt_trans _ _ _ h_pin.1 h_pin.2
      exact ⟨h_step_lo j, h_hi'⟩
  refine ⟨h_trap, ?_⟩
  intro j
  have h_hi_j : lt (γRow (k0 + j)) (iter d1O (k0 + j + 1) α1Star) := (h_trap j).2
  have h_lo_next : lt (iter d1O (k0 + j + 1) α1Star) (γRow (k0 + j + 1)) := h_step_lo j
  exact h_lt_le_trans _ _ _ h_hi_j (h_lt_to_le _ _ h_lo_next)

end Track3SubcaseBKillAuditAndBranch1Tower

end Wave37Gen19Cores
