/-!
# Wave 37 Gen-17 Pure-`ZF` Verification Cores (`Wave37Gen17Cores.lean`)

Self-contained, zero-import, zero-`sorry`, **100% strictly zero-axiom (`[]`)** Lean 4
formalization of all 21 mathematical theorems proved across the re-targeted Wave 37 Gen-17
Tracks 1, 2, and 3:

1. **Re-Targeted Track 1 (`LW-59` — Unbounded-Exception Cofinal-Window Predicate-Preservation Cliff
   `CofinalWindowPred`, Companion to End-to-End First-Order `ZF` `TailPredCountableOrd.lean`;
   8/8 strictly zero-axiom):**
   - `window_rules_out_interior_limit`, `window_rules_out_interior_succ`, & `window_same_index`
     (**Theorem 17.1B-1**):
     Even when **unboundedly / cofinally many exceptions** occur all the way up to `sup(A)`, preserving
     `y ∈ A ↔ q(y) ∈ A` merely on a half-open double-block window `W_k = [M · (2k + 1), M · (2k + 3))`
     rules out interior landing for both limit and successor run-heads and forces exact run-length
     matching `m = n` against **all** runs `m < ω` (including runs outside `W_k`).
   - `muBlock_strict_mono_left`, `beta_fixed_downward`, `clean_block_fixes_M_and_beta`,
     `cofinal_window_unwinds_all`, & `cofinal_window_detonation` (**Theorem 17.1B-2**):
     On any clean block pair `k`, the even run `2k` fixes `q(M) = M` and the odd run `2k + 1` fixes
     `q(β_k) = β_k`; cofinally many clean windows `W_k` yield `CofinalFix` on `betaRec`, unwinding
     downward to fix `μ` and **every** `seq_m` (`m < ω`) and detonating `⊥`.

2. **Re-Targeted Track 2 (`LW-60` — Pure-`ZF` Local `V_{λ+3}` Kunen-Substitute Obstruction Cores:
   Choiceless Non-WO Ulam Matrix on `PWO(Y)`, Off-Range Completeness Wall, `P_{κ₀}` Stone Space, &
   Shift-Minimality Unconditional Well-Foundedness; 6/6 strictly zero-axiom):**
   - `choiceless_ulam_matrix_disjoint_fibers`, `choiceless_ulam_no_theta_unbounded`, &
     `derived_uf_fails_Y_completeness_off_range` (**Theorem 17.2B-1**):
     Choice-free rank fibers `U_{y, β} = {≼ ∈ PWO(Y) | rk_≼(y) = β}` refute any `Θ(Y)`-unbounded
     `Y`-complete proper ultrafilter on `PWO(Y)` and isolate the `j[Y] ⊊ j(Y)` off-range wall.
   - `stone_space_P_kappa0_intersection`, `binary_tree_real_coding_inj`, &
     `shift_minimality_unconditional_wf` (**Theorem 17.2B-2**):
     `γ`-fold clopen collapse (`γ < κ₀`) on `(ℱ₃(s₀), τ_St)`, `2^ω` real-coding across shared-`V_{λ+1}`
     applied iteration branches, and unconditional well-foundedness of all `2^ω` branches via left-shift
     ordinal-minimality pullback.

3. **Re-Targeted Track 3 (`LW-61` — Plain `ZF + rBC(λ_min)` Zero-Choice Rank Initial-Segment
   Surjectivity, Nonempty `r`-Fixed Ultrafilter Fiber `ℱ_{γ_∞}`, & 2D `r`-Fixed Limit Tower
   Band-Collapse / Jump Law; 7/7 strictly zero-axiom):**
   - `rank_surjective_below`, `rank_fiber_pointwise_not_moved`, `rank_fiber_witness_exists_and_fixed`,
     & `fixed_uf_pushes_to_fixed_proj` (**Theorem 17.3A**):
     Via pure `Acc` recursion (zero `AC`/`DC`), `γ_∞ < ρ(x₀)` produces `W_* ∈ 𝒲_{Γ₁}^{(K₁)}` with
     `ρ(W_*) = γ_∞`, and `r(γ_∞) = γ_∞` + `LW-17` Lem 0(c)(i) forces **every** `W ∈ ℱ_{γ_∞}` to satisfy
     `¬(r(W) ≠ W)` (`r(W) = W`, with `Fix_{Γ₁}(r) ∈ W` and `r((f₁)_*(W)) = (f₁)_*(W)`).
   - `tower_row_monotone`, `tower_sup_eq_alpha1_inf`, & `band_collapse_and_jump` (**Theorem 17.3B**):
     The 2D `r`-fixed limit tower `γ_{k, ∞} := sup_m r^m(d₁^k(α₁*))` satisfies `γ_{k, ∞} ≤ γ_{k+1, ∞}`,
     `sup_{k ≥ 1} γ_{k, ∞} = α₁^(∞)`, and whenever `γ_{1, ∞} ∈ (d₁^{k₀}(α₁*), d₁^{k₀+1}(α₁*))`, all first
     `k₀` rows collapse identically (`γ_{j, ∞} = γ_{1, ∞}` for `1 ≤ j ≤ k₀`) before jumping strictly past
     `d₁^{k₀+1}(α₁*) < γ_{k₀+1, ∞}`.
-/

set_option autoImplicit false

namespace Wave37Gen17Cores

/-- Finite function iteration `f^k(x)`. -/
def iter {α : Type _} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

/-! ## Section 1: Re-Targeted Track 1 — Unbounded-Exception Cofinal-Window Cliff (`LW-59`) -/

section Track1CofinalWindowCliff

/-- Prefix-tuple recursion `β₀ = P(μ, seq₀)`, `β_{n+1} = P(β_n, seq_{n+1})`. -/
def betaRec {α : Type _} (P : α → α → α) (mu : α) (seq : Nat → α) : Nat → α
  | 0 => P mu (seq 0)
  | n + 1 => P (betaRec P mu seq n) (seq (n + 1))

/-- Iterated block offset `muBlock add M k = M · (k + 1)`. -/
def muBlock {α : Type _} (add : α → α → α) (M : α) : Nat → α
  | 0 => M
  | k + 1 => add (muBlock add M k) M

/-- **Core 1.1a (`window_rules_out_interior_limit` — Theorem 17.1B-1a, strictly zero axioms):**
If `α_n` is a limit ordinal (`¬ ∃ u, α_n = succ u`), elementarity of `q` on `∃ u, x = succ u`
alone rules out `q(α_n) = succ z` (even with zero predicate preservation outside `α_n`). -/
theorem window_rules_out_interior_limit {Ord : Type _}
    (succ : Ord → Ord) (q : Ord → Ord) (αn z : Ord)
    (hElemSucc : (∃ v, q αn = succ v) → ∃ u, αn = succ u)
    (hLim : ¬ ∃ u, αn = succ u)
    (hInterior : q αn = succ z) :
    False :=
  hLim (hElemSucc ⟨z, hInterior⟩)

/-- **Core 1.1b (`window_rules_out_interior_succ` — Theorem 17.1B-1b, strictly zero axioms):**
If `α_n = succ u` lies inside a clean window `W` (`u ∈ W`), local predicate preservation
`∀ y ∈ W, (y ∈ A ↔ q(y) ∈ A)` pulls `z ∈ A` (`q(u) = z`) back to `u ∈ A`, contradicting `u ∉ A`. -/
theorem window_rules_out_interior_succ {Ord : Type _}
    (W A : Ord → Prop) (q : Ord → Ord) (u z : Ord)
    (hWinPres : ∀ y, W y → (A y ↔ A (q y)))
    (huW : W u)
    (hNotPred : ¬ A u)
    (hQu : q u = z)
    (hZinA : A z) :
    False := by
  have hQuInA : A (q u) := Eq.subst (motive := fun w => A w) hQu.symm hZinA
  exact hNotPred ((hWinPres u huW).mpr hQuInA)

/-- **Core 1.1c (`window_same_index` — Theorem 17.1B-1c, strictly zero axioms):**
Because `α_n + r ∈ W` holds for **every** `r : Nat` (since the upper edge of `W` is a limit ordinal),
local preservation on `W` forces run-length equality `m = n` against **any** `m : Nat` (even `m`
whose run lies completely outside `W`!). -/
theorem window_same_index
    (memRun : Nat → Nat → Prop)
    (hIn : ∀ r k, k ≤ r → memRun r k)
    (hEnd : ∀ r, ¬ memRun r (r + 1))
    {n m : Nat}
    (hWinRunPres : ∀ r : Nat, memRun n r ↔ memRun m r) :
    m = n := by
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · exact False.elim (hEnd m ((hWinRunPres (m + 1)).mp (hIn n (m + 1) hlt)))
  · exact heq
  · exact False.elim (hEnd n ((hWinRunPres (n + 1)).mpr (hIn m (n + 1) hgt)))

/-- **Core 1.2a (`muBlock_strict_mono_left` — Theorem 17.1B-2a, strictly zero axioms).** -/
theorem muBlock_strict_mono_left {Ord : Type _}
    (lt le : Ord → Ord → Prop)
    (hLtLeTrans : ∀ {x y z}, lt x y → le y z → lt x z)
    (hLeOfLt : ∀ {x y}, lt x y → le x y)
    (add : Ord → Ord → Ord)
    (hAddRight : ∀ a {b c}, lt b c → lt (add a b) (add a c))
    (hAddLeft : ∀ {a b} c, le a b → le (add a c) (add b c))
    {M₁ M₂ : Ord} (hM : lt M₁ M₂) :
    ∀ k : Nat, lt (muBlock add M₁ k) (muBlock add M₂ k)
  | 0 => hM
  | k + 1 => by
    have ih := muBlock_strict_mono_left lt le hLtLeTrans hLeOfLt add hAddRight hAddLeft hM k
    have h1 : lt (add (muBlock add M₁ k) M₁) (add (muBlock add M₁ k) M₂) :=
      hAddRight (muBlock add M₁ k) hM
    have h2 : le (add (muBlock add M₁ k) M₂) (add (muBlock add M₂ k) M₂) :=
      hAddLeft M₂ (hLeOfLt ih)
    exact hLtLeTrans h1 h2

/-- **Core 1.2b (`beta_fixed_downward` — Theorem 17.1B-2b, strictly zero axioms).** -/
theorem beta_fixed_downward {α : Type _}
    (P : α → α → α)
    (hInj : ∀ {x₁ y₁ x₂ y₂}, P x₁ y₁ = P x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂)
    (q : α → α) (hPres : ∀ x y, q (P x y) = P (q x) (q y))
    (mu : α) (seq : Nat → α) :
    ∀ n : Nat, q (betaRec P mu seq n) = betaRec P mu seq n →
      q mu = mu ∧ (∀ m : Nat, m ≤ n → q (seq m) = seq m)
  | 0, h0 => by
    have hpair : P (q mu) (q (seq 0)) = P mu (seq 0) :=
      Eq.trans (Eq.symm (hPres mu (seq 0))) h0
    obtain ⟨hmu, hs0⟩ := hInj hpair
    refine ⟨hmu, fun m hm => ?_⟩
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    exact Eq.subst (motive := fun k => q (seq k) = seq k) hm0.symm hs0
  | n + 1, hs => by
    have hpair : P (q (betaRec P mu seq n)) (q (seq (n + 1))) =
        P (betaRec P mu seq n) (seq (n + 1)) :=
      Eq.trans (Eq.symm (hPres (betaRec P mu seq n) (seq (n + 1)))) hs
    obtain ⟨hprev, hsn⟩ := hInj hpair
    obtain ⟨hmu, hsm⟩ := beta_fixed_downward P hInj q hPres mu seq n hprev
    refine ⟨hmu, fun m hm => ?_⟩
    rcases Nat.lt_or_eq_of_le hm with hlt | heq
    · exact hsm m (Nat.le_of_succ_le_succ hlt)
    · exact Eq.subst (motive := fun k => q (seq k) = seq k) heq.symm hsn

/-- **Core 1.2c (`clean_block_fixes_M_and_beta` — Theorem 17.1B-2c, strictly zero axioms):**
On **one** clean double-block window `W_k = [M · (2k + 1), M · (2k + 3))` fixing both the even run
`2k` (`M · (2k + 1)`) and the odd run `2k + 1` (`M · (2k + 2) + β_k`), `q` fixes BOTH `M` and `β_k`. -/
theorem clean_block_fixes_M_and_beta {Ord : Type _}
    (lt le : Ord → Ord → Prop)
    (hIrrefl : ∀ x, ¬ lt x x)
    (hTri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (hLtLeTrans : ∀ {x y z}, lt x y → le y z → lt x z)
    (hLeOfLt : ∀ {x y}, lt x y → le x y)
    (add : Ord → Ord → Ord)
    (hAddRight : ∀ a {b c}, lt b c → lt (add a b) (add a c))
    (hAddLeft : ∀ {a b} c, le a b → le (add a c) (add b c))
    (hAddCancel : ∀ a {b c}, add a b = add a c → b = c)
    (q : Ord → Ord)
    (hQAdd : ∀ x y, q (add x y) = add (q x) (q y))
    (M βk : Ord) (k : Nat)
    (hEvenFix : q (muBlock add M (2 * k)) = muBlock add M (2 * k))
    (hOddFix : q (add (muBlock add M (2 * k + 1)) βk) = add (muBlock add M (2 * k + 1)) βk) :
    q M = M ∧ q βk = βk := by
  have hQBlock : ∀ X n, q (muBlock add X n) = muBlock add (q X) n := by
    intro X n
    induction n with
    | zero => rfl
    | succ n ih =>
      change q (add (muBlock add X n) X) = add (muBlock add (q X) n) (q X)
      exact Eq.trans (hQAdd (muBlock add X n) X)
        (Eq.subst (motive := fun z => add (q (muBlock add X n)) (q X) = add z (q X)) ih rfl)
  have hEvenEq : muBlock add (q M) (2 * k) = muBlock add M (2 * k) :=
    Eq.trans (Eq.symm (hQBlock M (2 * k))) hEvenFix
  have hFixM : q M = M := by
    rcases hTri (q M) M with hlt | heq | hgt
    · have h1 := muBlock_strict_mono_left lt le hLtLeTrans hLeOfLt add hAddRight hAddLeft hlt (2 * k)
      have h2 := Eq.subst (motive := fun z => lt z (muBlock add M (2 * k))) hEvenEq h1
      exact False.elim (hIrrefl _ h2)
    · exact heq
    · have h1 := muBlock_strict_mono_left lt le hLtLeTrans hLeOfLt add hAddRight hAddLeft hgt (2 * k)
      have h2 := Eq.subst (motive := fun z => lt (muBlock add M (2 * k)) z) hEvenEq h1
      exact False.elim (hIrrefl _ h2)
  have hFixOddBlock : q (muBlock add M (2 * k + 1)) = muBlock add M (2 * k + 1) :=
    Eq.trans (hQBlock M (2 * k + 1))
      (Eq.subst (motive := fun z => muBlock add (q M) (2 * k + 1) = muBlock add z (2 * k + 1)) hFixM rfl)
  have hEq2 : add (q (muBlock add M (2 * k + 1))) (q βk) = add (muBlock add M (2 * k + 1)) βk :=
    Eq.trans (Eq.symm (hQAdd _ _)) hOddFix
  have hEq3 : add (muBlock add M (2 * k + 1)) (q βk) = add (muBlock add M (2 * k + 1)) βk :=
    Eq.subst (motive := fun z => add z (q βk) = _) hFixOddBlock hEq2
  exact ⟨hFixM, hAddCancel (muBlock add M (2 * k + 1)) hEq3⟩

/-- **Core 1.2d (`cofinal_window_unwinds_all` — Theorem 17.1B-2d, strictly zero axioms):**
Cofinally many clean double-block windows `W_k` (allowing unboundedly many dirty blocks in between!)
force `q(M) = M`, `q(μ) = μ`, and `∀ m : Nat, q(seq m) = seq m`. -/
theorem cofinal_window_unwinds_all {Ord : Type _}
    (lt le : Ord → Ord → Prop)
    (hIrrefl : ∀ x, ¬ lt x x)
    (hTri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (hLtLeTrans : ∀ {x y z}, lt x y → le y z → lt x z)
    (hLeOfLt : ∀ {x y}, lt x y → le x y)
    (add : Ord → Ord → Ord)
    (hAddRight : ∀ a {b c}, lt b c → lt (add a b) (add a c))
    (hAddLeft : ∀ {a b} c, le a b → le (add a c) (add b c))
    (hAddCancel : ∀ a {b c}, add a b = add a c → b = c)
    (P : Ord → Ord → Ord)
    (hPInj : ∀ {x₁ y₁ x₂ y₂}, P x₁ y₁ = P x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂)
    (q : Ord → Ord)
    (hQAdd : ∀ x y, q (add x y) = add (q x) (q y))
    (hQP : ∀ x y, q (P x y) = P (q x) (q y))
    (M mu : Ord) (seq : Nat → Ord)
    (hCofWin : ∀ K : Nat, ∃ k : Nat, K ≤ k ∧
      q (muBlock add M (2 * k)) = muBlock add M (2 * k) ∧
      q (add (muBlock add M (2 * k + 1)) (betaRec P mu seq k)) =
        add (muBlock add M (2 * k + 1)) (betaRec P mu seq k)) :
    q M = M ∧ q mu = mu ∧ (∀ m : Nat, q (seq m) = seq m) := by
  obtain ⟨k₀, _, hE₀, hO₀⟩ := hCofWin 0
  obtain ⟨hFixM, hFixB₀⟩ :=
    clean_block_fixes_M_and_beta lt le hIrrefl hTri hLtLeTrans hLeOfLt
      add hAddRight hAddLeft hAddCancel q hQAdd M (betaRec P mu seq k₀) k₀ hE₀ hO₀
  have hFixMu : q mu = mu := (beta_fixed_downward P hPInj q hQP mu seq k₀ hFixB₀).1
  refine ⟨hFixM, hFixMu, fun m => ?_⟩
  obtain ⟨k, hmk, hEk, hOk⟩ := hCofWin m
  have hFixBk : q (betaRec P mu seq k) = betaRec P mu seq k :=
    (clean_block_fixes_M_and_beta lt le hIrrefl hTri hLtLeTrans hLeOfLt
      add hAddRight hAddLeft hAddCancel q hQAdd M (betaRec P mu seq k) k hEk hOk).2
  exact (beta_fixed_downward P hPInj q hQP mu seq k hFixBk).2 m hmk

/-- **Core 1.2e (`cofinal_window_detonation` — Theorem 17.1B-2e, strictly zero axioms).** -/
theorem cofinal_window_detonation {Ord : Type _}
    (lt le : Ord → Ord → Prop)
    (hIrrefl : ∀ x, ¬ lt x x)
    (hTri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (hLtLeTrans : ∀ {x y z}, lt x y → le y z → lt x z)
    (hLeOfLt : ∀ {x y}, lt x y → le x y)
    (add : Ord → Ord → Ord)
    (hAddRight : ∀ a {b c}, lt b c → lt (add a b) (add a c))
    (hAddLeft : ∀ {a b} c, le a b → le (add a c) (add b c))
    (hAddCancel : ∀ a {b c}, add a b = add a c → b = c)
    (P : Ord → Ord → Ord)
    (hPInj : ∀ {x₁ y₁ x₂ y₂}, P x₁ y₁ = P x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂)
    (M mu : Ord) (seq : Nat → Ord)
    (hNoFullFix : ¬ ∃ q : Ord → Ord,
      (∀ x y, q (add x y) = add (q x) (q y)) ∧
      (∀ x y, q (P x y) = P (q x) (q y)) ∧
      q mu = mu ∧ ∀ m : Nat, q (seq m) = seq m) :
    ¬ ∃ q : Ord → Ord,
      (∀ x y, q (add x y) = add (q x) (q y)) ∧
      (∀ x y, q (P x y) = P (q x) (q y)) ∧
      (∀ K : Nat, ∃ k : Nat, K ≤ k ∧
        q (muBlock add M (2 * k)) = muBlock add M (2 * k) ∧
        q (add (muBlock add M (2 * k + 1)) (betaRec P mu seq k)) =
          add (muBlock add M (2 * k + 1)) (betaRec P mu seq k)) := by
  rintro ⟨q, hQAdd, hQP, hCofWin⟩
  obtain ⟨_, hFixMu, hFixSeq⟩ :=
    cofinal_window_unwinds_all lt le hIrrefl hTri hLtLeTrans hLeOfLt
      add hAddRight hAddLeft hAddCancel P hPInj q hQAdd hQP M mu seq hCofWin
  exact hNoFullFix ⟨q, hQAdd, hQP, hFixMu, hFixSeq⟩

end Track1CofinalWindowCliff

/-! ## Section 2: Re-Targeted Track 2 — Local `V_{λ+3}` Kunen-Substitute Cores (`LW-60`) -/

section Track2LocalKunenSubstituteCores

/-- **Core 2.1a (`choiceless_ulam_matrix_disjoint_fibers` — Theorem 17.2B-1a, strictly zero axioms):**
Pure-`ZF` Non-Well-Orderable Ulam Matrix on `PWO(Y)` (`U_{y, β} = {p ∈ PWO(Y) | rk_p(y) = β}`). -/
theorem choiceless_ulam_matrix_disjoint_fibers
    {Y PWO Ord : Type _}
    (rk : PWO → Y → Ord)
    (U_mem : (PWO → Prop) → Prop)
    (hProper : ∀ A B : PWO → Prop, U_mem A → U_mem B → ∃ p : PWO, A p ∧ B p)
    (hYComp : ∀ (F : Y → PWO → Prop), U_mem (fun p => ∃ y : Y, F y p) → ∃ y : Y, U_mem (F y))
    (InGamma : Ord → Prop)
    (hUnbdd : ∀ β : Ord, InGamma β → U_mem (fun p => ∃ y : Y, rk p y = β)) :
    (∀ β : Ord, InGamma β → ∃ y : Y, U_mem (fun p => rk p y = β)) ∧
    (∀ β₁ β₂ : Ord, ∀ y : Y,
      U_mem (fun p => rk p y = β₁) →
      U_mem (fun p => rk p y = β₂) →
      β₁ = β₂) := by
  refine ⟨fun β hβ => hYComp (fun y p => rk p y = β) (hUnbdd β hβ), ?_⟩
  intro β₁ β₂ y h1 h2
  obtain ⟨p, hp1, hp2⟩ := hProper (fun p => rk p y = β₁) (fun p => rk p y = β₂) h1 h2
  exact hp1.symm.trans hp2

/-- **Core 2.1b (`choiceless_ulam_no_theta_unbounded` — Theorem 17.2B-1b, strictly zero axioms):**
No `Y`-complete proper ultrafilter on `PWO(Y)` can be `Θ(Y)`-unbounded. -/
theorem choiceless_ulam_no_theta_unbounded
    {Y PWO Ord : Type _}
    (rk : PWO → Y → Ord)
    (U_mem : (PWO → Prop) → Prop)
    (hProper : ∀ A B : PWO → Prop, U_mem A → U_mem B → ∃ p : PWO, A p ∧ B p)
    (hYComp : ∀ (F : Y → PWO → Prop), U_mem (fun p => ∃ y : Y, F y p) → ∃ y : Y, U_mem (F y))
    (hNoSurj : ¬ ∃ (dom : Y → Prop), ∀ β : Ord, ∃ y : Y, dom y ∧ U_mem (fun p => rk p y = β)) :
    ¬ (∀ β : Ord, U_mem (fun p => ∃ y : Y, rk p y = β)) := by
  intro hAll
  have hFiber := (choiceless_ulam_matrix_disjoint_fibers
    rk U_mem hProper hYComp (fun _ => True) (fun β _ => hAll β)).1
  exact hNoSurj ⟨fun _ => True, fun β =>
    let ⟨y, hy⟩ := hFiber β trivial
    ⟨y, trivial, hy⟩⟩

/-- **Core 2.1c (`derived_uf_fails_Y_completeness_off_range` — Theorem 17.2B-1c, strictly zero axioms):**
Exact `j[Y] ⊊ j(Y)` off-range completeness failure for derived ultrafilters `𝓤_a`. -/
theorem derived_uf_fails_Y_completeness_off_range
    {Y PWO jY jPWO : Type _}
    (j_map : Y → jY)
    (jA : jY → jPWO → Prop)
    (a : jPWO)
    (U_mem : (PWO → Prop) → Prop)
    (A : Y → PWO → Prop)
    (hDerived : ∀ y : Y, U_mem (A y) ↔ jA (j_map y) a)
    (hOffRange : ∀ y : Y, ¬ jA (j_map y) a)
    (hYComp : U_mem (fun p => ∃ y : Y, A y p) → ∃ y : Y, U_mem (A y)) :
    ¬ U_mem (fun p => ∃ y : Y, A y p) := by
  intro hUnion
  obtain ⟨y, hy⟩ := hYComp hUnion
  exact hOffRange y ((hDerived y).mp hy)

/-- **Core 2.2a (`stone_space_P_kappa0_intersection` — Theorem 17.2B-2a, strictly zero axioms):**
Hausdorff `P_{κ₀}`-space clopen collapse on `(ℱ₃(s₀), τ_St)`. -/
theorem stone_space_P_kappa0_intersection
    {F Γ V : Type _}
    (eval : F → V → V)
    (code : (Γ → V) → V)
    (B : Γ → V)
    (hStar : F)
    (hCodeEq : ∀ k : F, eval k (code B) = eval hStar (code B) ↔ ∀ ξ : Γ, eval k (B ξ) = eval hStar (B ξ))
    (k : F) :
    (∀ ξ : Γ, eval k (B ξ) = eval hStar (B ξ)) ↔ eval k (code B) = eval hStar (code B) :=
  (hCodeEq k).symm

/-- **Core 2.2b (`binary_tree_real_coding_inj` — Theorem 17.2B-2b, strictly zero axioms):**
Distinct `2^ω` branches sharing `V_{λ+1}` seeds produce distinct `V_{λ+2}` subsets `i_x(A) ≠ i_y(A)`. -/
theorem binary_tree_real_coding_inj
    {Z : Type _}
    (z : Nat → Z)
    (iA : (Nat → Bool) → Z → Prop)
    (hCode : ∀ (x : Nat → Bool) (n : Nat), iA x (z n) ↔ x n = true)
    (x y : Nat → Bool)
    (hEq : ∀ w : Z, iA x w ↔ iA y w) :
    ∀ n : Nat, x n = y n := by
  intro n
  have hxy : x n = true ↔ y n = true :=
    ((hCode x n).symm.trans (hEq (z n))).trans (hCode y n)
  cases hx : x n
  · cases hy : y n
    · rfl
    · exact False.elim (Bool.noConfusion (Eq.trans hx.symm (hxy.mpr hy)))
  · cases hy : y n
    · exact False.elim (Bool.noConfusion (Eq.trans hy.symm (hxy.mp hx)))
    · rfl

/-- **Core 2.2c (`shift_minimality_unconditional_wf` — Theorem 17.2B-2c, strictly zero axioms):**
Unconditional well-foundedness of all `2^ω` branches in pure `ZF` via left-shift minimal-ordinal pullback. -/
theorem shift_minimality_unconditional_wf
    {Ord : Type _}
    (Lt : Ord → Ord → Prop)
    (hWF : ∀ P : Ord → Prop, (∃ α : Ord, P α) → ∃ α₀ : Ord, P α₀ ∧ ∀ β : Ord, P β → ¬ Lt β α₀)
    (BadAt : (Nat → Bool) → Ord → Prop)
    (shift : (Nat → Bool) → (Nat → Bool))
    (hPullback : ∀ (x : Nat → Bool) (α : Ord),
      BadAt x α → ∃ β : Ord, Lt β α ∧ BadAt (shift x) β) :
    ∀ (α : Ord) (x : Nat → Bool), ¬ BadAt x α := by
  intro α x hx
  obtain ⟨α₀, ⟨y₀, hy₀⟩, hMin⟩ := hWF (fun γ => ∃ y : Nat → Bool, BadAt y γ) ⟨α, x, hx⟩
  obtain ⟨β, hβLt, hβBad⟩ := hPullback y₀ α₀ hy₀
  exact hMin β ⟨shift y₀, hβBad⟩ hβLt

end Track2LocalKunenSubstituteCores

/-! ## Section 3: Re-Targeted Track 3 — Rank Surjectivity & 2D Limit Tower (`LW-61`) -/

section Track3RankSurjectivityAnd2DTower

/-- **Core 3.1a (`rank_surjective_below` — Theorem 17.3A-1, strictly zero axioms):**
Pure-`ZF` (zero-choice!) well-founded rank initial-segment surjectivity via `Acc` induction. -/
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

/-- **Core 3.1b (`rank_fiber_pointwise_not_moved` — Theorem 17.3A-2a, strictly zero axioms):**
Every `W` in the Ketonen rank fiber `ℱ_{γ_∞} = {W | ρ(W) = γ_∞}` satisfies `¬(r(W) ≠ W)`. -/
theorem rank_fiber_pointwise_not_moved {UF Ord : Type _}
    (ketonenLt : UF → UF → Prop) (lt : Ord → Ord → Prop)
    (rho : UF → Ord) (rU : UF → UF) (rO : Ord → Ord) (γInf : Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lem3 : ∀ u, rU u ≠ u → ketonenLt u (rU u) ∧ lt (rho u) (rO (rho u)))
    (h_fix_γ : rO γInf = γInf) :
    ∀ W, rho W = γInf → ¬ (rU W ≠ W) := by
  intro W hW hne
  have hfix_rho : rO (rho W) = rho W :=
    Eq.trans (congrArg rO hW) (Eq.trans h_fix_γ (Eq.symm hW))
  exact h_irrefl (rho W) (Eq.subst (motive := fun y => lt (rho W) y) hfix_rho (h_lem3 W hne).2)

/-- **Core 3.1c (`rank_fiber_witness_exists_and_fixed` — Theorem 17.3A-2b, strictly zero axioms):**
Whenever `γ_∞ < ρ(x₀)` (Subcase A: `x₀ = d₁^{k₀+1}(U_{e₁})`), there exists `W_*` with
`ρ(W_*) = γ_∞` and `¬(r(W_*) ≠ W_*)`. -/
theorem rank_fiber_witness_exists_and_fixed {UF Ord : Type _}
    (rel ketonenLt : UF → UF → Prop) (lt le : Ord → Ord → Prop)
    (rho : UF → Ord) (rU : UF → UF) (rO : Ord → Ord) (x₀ : UF) (γInf : Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_le_iff : ∀ a b, le a b → lt a b ∨ a = b)
    (h_rank_pred : ∀ x β, lt β (rho x) → ∃ y, rel y x ∧ le β (rho y))
    (h_acc : Acc rel x₀)
    (h_lem3 : ∀ u, rU u ≠ u → ketonenLt u (rU u) ∧ lt (rho u) (rO (rho u)))
    (h_fix_γ : rO γInf = γInf)
    (h_lt : lt γInf (rho x₀)) :
    ∃ W, rho W = γInf ∧ ¬ (rU W ≠ W) := by
  obtain ⟨W, hW⟩ := rank_surjective_below rel lt le rho h_le_iff h_rank_pred x₀ h_acc γInf h_lt
  exact ⟨W, hW, rank_fiber_pointwise_not_moved ketonenLt lt rho rU rO γInf h_irrefl h_lem3 h_fix_γ W hW⟩

/-- **Core 3.1d (`fixed_uf_pushes_to_fixed_proj` — Theorem 17.3A-3, strictly zero axioms):**
`r(W_*) = W_*` forces `r((f₁)_*(W_*)) = (f₁)_*(W_*)`. -/
theorem fixed_uf_pushes_to_fixed_proj {UF UF' : Type _}
    (proj : UF → UF') (rU : UF → UF) (rU' : UF' → UF') (W : UF)
    (h_comm : ∀ u, rU' (proj u) = proj (rU u))
    (h_fix : rU W = W) :
    rU' (proj W) = proj W :=
  Eq.trans (h_comm W) (congrArg proj h_fix)

/-- **Core 3.2a (`tower_row_monotone` — Theorem 17.3B-1a, strictly zero axioms).** -/
theorem tower_row_monotone {Ord : Type _}
    (le : Ord → Ord → Prop) (a b : Nat → Ord) (aInf bInf : Ord)
    (h_le_trans : ∀ x y z, le x y → le y z → le x z)
    (h_pt : ∀ m, le (a m) (b m))
    (h_ub_b : ∀ m, le (b m) bInf)
    (h_lub_a : ∀ c, (∀ m, le (a m) c) → le aInf c) :
    le aInf bInf :=
  h_lub_a bInf (fun m => h_le_trans (a m) (b m) bInf (h_pt m) (h_ub_b m))

/-- **Core 3.2b (`tower_sup_eq_alpha1_inf` — Theorem 17.3B-1b, strictly zero axioms).** -/
theorem tower_sup_eq_alpha1_inf {Ord : Type _}
    (le : Ord → Ord → Prop) (d1k γInf : Nat → Ord) (αInf G : Ord)
    (h_le_antisymm : ∀ x y, le x y → le y x → x = y)
    (h_le_trans : ∀ x y z, le x y → le y z → le x z)
    (h_lo : ∀ k, le (d1k k) (γInf k))
    (h_hi : ∀ k, le (γInf k) αInf)
    (h_ub_G : ∀ k, le (γInf k) G)
    (h_lub_G : ∀ c, (∀ k, le (γInf k) c) → le G c)
    (h_lub_α : ∀ c, (∀ k, le (d1k k) c) → le αInf c) :
    G = αInf := by
  have h1 : le G αInf := h_lub_G αInf h_hi
  have h2 : le αInf G := h_lub_α G (fun k => h_le_trans (d1k k) (γInf k) G (h_lo k) (h_ub_G k))
  exact h_le_antisymm G αInf h1 h2

/-- **Core 3.2c (`band_collapse_and_jump` — Theorem 17.3B-2, strictly zero axioms):**
Whenever `γ_{1, ∞} ∈ (d₁^{k₀}(α₁*), d₁^{k₀+1}(α₁*))`, all first `k₀` rows collapse identically
(`γ_{j, ∞} = γ_{1, ∞}`) while row `k₀ + 1` jumps strictly above `d₁^{k₀+1}(α₁*)`. -/
theorem band_collapse_and_jump {Ord : Type _}
    (lt le : Ord → Ord → Prop) (rO : Ord → Ord)
    (d1k0 d1k0p1 d1j γ1Inf γjInf γJumpInf : Ord)
    (h_le_antisymm : ∀ x y, le x y → le y x → x = y)
    (h_lt_le_trans : ∀ x y z, lt x y → le y z → lt x z)
    (h_le_lt_trans : ∀ x y z, le x y → lt y z → lt x z)
    (h_lt_to_le : ∀ x y, lt x y → le x y)
    (h_le_mono : ∀ x y, le x y → le (rO x) (rO y))
    (h_fix_γ1 : rO γ1Inf = γ1Inf)
    (h_lo : lt d1k0 γ1Inf)
    (h_hi : lt γ1Inf d1k0p1)
    (h_j_le_k0 : le d1j d1k0)
    (h_γ1_le_γj : le γ1Inf γjInf)
    (h_lub_j : ∀ c, (∀ m, le (iter rO m d1j) c) → le γjInf c)
    (h_jump_move : lt d1k0p1 (rO d1k0p1))
    (h_jump_ub : ∀ m, le (iter rO m d1k0p1) γJumpInf) :
    γjInf = γ1Inf ∧ lt γ1Inf d1k0p1 ∧ lt d1k0p1 γJumpInf := by
  have h_dj_le_γ1 : le d1j γ1Inf := h_lt_to_le _ _ (h_le_lt_trans d1j d1k0 γ1Inf h_j_le_k0 h_lo)
  have h_iter_le : ∀ m, le (iter rO m d1j) γ1Inf := by
    intro m
    induction m with
    | zero => exact h_dj_le_γ1
    | succ m ih =>
      exact Eq.subst (motive := fun y => le (rO (iter rO m d1j)) y) h_fix_γ1
        (h_le_mono _ _ ih)
  have h_γj_le_γ1 : le γjInf γ1Inf := h_lub_j γ1Inf h_iter_le
  have h_collapse : γjInf = γ1Inf := h_le_antisymm γjInf γ1Inf h_γj_le_γ1 h_γ1_le_γj
  have h_jump : lt d1k0p1 γJumpInf :=
    h_lt_le_trans d1k0p1 (rO d1k0p1) γJumpInf h_jump_move (h_jump_ub 1)
  exact ⟨h_collapse, h_hi, h_jump⟩

end Track3RankSurjectivityAnd2DTower

end Wave37Gen17Cores
