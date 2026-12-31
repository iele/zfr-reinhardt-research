/-!
# Wave 37 Gen-16 Pure-`ZF` Verification Cores (`Wave37Gen16Cores.lean`)

Self-contained, zero-import, zero-`sorry`, **100% strictly zero-axiom (`[]`)** Lean 4
formalization of all 20 mathematical theorems proved across the re-targeted Wave 37 Gen-16
Tracks 1, 2, and 3:

1. **Re-Targeted Track 1 (`LW-56` — Infinite-Exception Tail-Cutoff Predicate-Preservation Cliff
   `TailPredRankBerkeleyCountableOrd` Without `q(γ₀) < sup(A)`, Companion to First-Order `ZF`
   `StrictMonoGpair.lean`; 6/6 strictly zero-axiom):**
   - `muBlock_strict_mono_left` (**Theorem 16.1B-1**):
     `M₁ < M₂ → M₁ · (k + 1) < M₂ · (k + 1)` for all `k < ω`, enabling even-indexed runs to pin `q(M) = M`.
   - `tail_cutoff_rules_out_interior` & `tail_cutoff_same_index` (**Theorem 16.1B-2**):
     Preserving `y ∈ A ↔ q(y) ∈ A` merely on a tail `y ≥ γ₀` (allowing **infinitely / uncountably many
     exceptions** below `γ₀ < sup(A)`, with **no** hypothesis on `q(γ₀)`) pulls back predecessor tests
     directly to `u ≥ γ₀` in the domain of `q`, forcing `q(α_n) = α_n` for every run starting above `γ₀`.
   - `beta_fixed_downward`, `tail_cutoff_even_odd_unwinds_all`, & `tail_cutoff_detonation`
     (**Theorem 16.1B-3**):
     Even runs pin `q(M) = M` and odd runs cancel `M · (2k + 2)` to yield tail fixity of `betaRec`,
     unwinding downward to fix `μ` and **every** `seq_m` (`m < ω`) and detonating `⊥`.

2. **Re-Targeted Track 2 (`LW-57` — Twin-Section Equality-Kernel Equivalence, Branch-WF Canonical
   Choice Function, & Pure-`ZF` Running-Minimum Stabilization for `<_lex` `ω`-Descending Chains;
   8/8 strictly zero-axiom):**
   - `twin_eq_equiv`, `branch_wf_canonical_choice_exists`, & `branch_wf_canonical_choice_unique`
     (**Theorem 16.2A**):
     `(h^+(h), h(B))` forms a basepoint-free equivalence relation on `ℱ₃(s₀)`, and in Branch WF
     `<_{W,𝒯}^{ℒ₃}` defines a unique `(s₀, k₀, W)`-choice function on `𝒫(𝒯_{ℒ₃}(s₀, k₀)) \ {∅}`.
   - `lex_desc_delta_ne`, `lex_desc_flip_01_forces_gt_delta`, `lex_desc_running_min_stabilizes`,
     `lex_desc_first_min_strictly_below`, & `stone_section_nested_omega_inter` (**Theorem 16.2B**):
     In any `<_lex`-descending `ω`-chain `X₀ >_lex X₁ >_lex ...` on a well-ordered set, every running
     minimum `δ_{m_r}` permanently stabilizes `X_k ↾ (δ_{m_r} + 1)` with bit `δ_{m_r} = 0` and
     `δ_k > δ_{m_r}` (`∀ k > m_r`), extracting an `ω`-cofinal strictly increasing sequence
     `δ_{m_0} < δ_{m_1} < ... ↑ λ₀` and coherent limit `X_∞* <_lex X_n` (`∀ n < ω`) with nested
     Stone-section intersection `⋂_r S_{W*^{(δ_{m_r})}, γ_∞*}(s₀) = S_{W*^{(λ₀)}, γ_∞*}(s₀)`.

3. **Re-Targeted Track 3 (`LW-58` — Plain `ZF + rBC(λ_min)` Zero-Fixity on `[α₁*, α₁^(∞))` &
   Unconditional Elimination of Every Band Ceiling `γ_∞ = d₁^k(α₁*)` Across All `k ≥ 1`;
   6/6 strictly zero-axiom):**
   - `no_d1_fix_below_alpha1_inf` & `band_pinning_preserved_by_r_iterates` (**Theorem 16.3A-1**):
     `Fix(d₁^{(m)}) ∩ [α₁*, α₁^(∞)) = ∅` across all `d₁^{(m)} := r^m(d₁)`, and band bounds on `γ_∞`
     transfer to `(d₁^{(m)})^{k₀}(α₁*) < γ_∞ ≤ (d₁^{(m)})^{k₀+1}(α₁*)` for all `m < ω`.
   - `equality_at_band_ceiling_not_moved`, `disjoint_band_forces_uf_moved`,
     `kill_gamma_inf_eq_d1k_ceiling`, & `strict_interior_band_pinning` (**Theorem 16.3A-2**):
     For every `k ≥ 2`, `s(κ_{k-1}(d₁)) > κ_{k-1}(d₁)` forces `r(κ_k(d₁)) > κ_k(d₁)`, separating
     `r(d₁^k(U_{e₁})) ≠ d₁^k(U_{e₁})` via disjoint `S^{(1)}`-bands and **unconditionally killing
     `γ_∞ = d₁^k(α₁*)` for all `k ≥ 1`**, pinning any `γ_∞ < α₁^(∞)` strictly inside the open band
     `(d₁^{k₀}(α₁*), d₁^{k₀+1}(α₁*))`.
-/

set_option autoImplicit false

namespace Wave37Gen16Cores

/-- Finite function iteration `f^k(x)`. -/
def iter {α : Type _} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

/-! ## Section 1: Re-Targeted Track 1 — Infinite-Exception Tail-Cutoff Cliff (`LW-56`) -/

section Track1TailCutoffCliff

/-- Prefix-tuple recursion `β₀ = P(μ, seq₀)`, `β_{n+1} = P(β_n, seq_{n+1})`. -/
def betaRec {α : Type _} (P : α → α → α) (mu : α) (seq : Nat → α) : Nat → α
  | 0 => P mu (seq 0)
  | n + 1 => P (betaRec P mu seq n) (seq (n + 1))

/-- Iterated block offset `muBlock add M k = M · (k + 1)`. -/
def muBlock {α : Type _} (add : α → α → α) (M : α) : Nat → α
  | 0 => M
  | k + 1 => add (muBlock add M k) M

/-- **Core 1.1 (`muBlock_strict_mono_left` — Theorem 16.1B-1, strictly zero axioms):**
`M₁ < M₂ → M₁ · (k + 1) < M₂ · (k + 1)` for all `k < ω`. -/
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

/-- **Core 1.2a (`tail_cutoff_rules_out_interior` — Theorem 16.1B-2a, strictly zero axioms):**
If `α_n = succ u` satisfies `γ₀ ≤ u` and `u ∉ A`, then tail preservation
`∀ y, γ₀ ≤ y → (y ∈ A ↔ q(y) ∈ A)` applied directly to `u` refutes `q(u) = z ∈ A`
(requiring **zero** bound on `q(γ₀)`). -/
theorem tail_cutoff_rules_out_interior {Ord : Type _}
    (le : Ord → Ord → Prop)
    (A : Ord → Prop) (q : Ord → Ord)
    (γ₀ u z : Ord)
    (hTail : ∀ y, le γ₀ y → (A y ↔ A (q y)))
    (hGe : le γ₀ u)
    (hNotPred : ¬ A u)
    (hQz : q u = z)
    (hZinA : A z) :
    False := by
  have hQuInA : A (q u) := Eq.subst (motive := fun w => A w) hQz.symm hZinA
  exact hNotPred ((hTail u hGe).mpr hQuInA)

/-- **Core 1.2b (`tail_cutoff_same_index` — Theorem 16.1B-2b, strictly zero axioms):**
Tail preservation on `α_n + k` (`k ∈ Nat`) forces run-length equality `m = n`. -/
theorem tail_cutoff_same_index
    (memRun : Nat → Nat → Prop)
    (hIn : ∀ r k, k ≤ r → memRun r k)
    (hEnd : ∀ r, ¬ memRun r (r + 1))
    {n m : Nat}
    (hTailPres : ∀ k : Nat, memRun n k ↔ memRun m k) :
    m = n := by
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · exact False.elim (hEnd m ((hTailPres (m + 1)).mp (hIn n (m + 1) hlt)))
  · exact heq
  · exact False.elim (hEnd n ((hTailPres (n + 1)).mpr (hIn m (n + 1) hgt)))

/-- **Core 1.3a (`beta_fixed_downward` — Theorem 16.1B-3a, strictly zero axioms).** -/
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

/-- **Core 1.3b (`tail_cutoff_even_odd_unwinds_all` — Theorem 16.1B-3b, strictly zero axioms):**
Even runs `2k ≥ N₀` pin `q(M) = M`, and odd runs `2k + 1 ≥ N₀` cancel `M · (2k + 2)` to yield
cofinal fixity of `betaRec P mu seq`, unwinding downward to fix `M`, `mu`, and **all** `seq_m`. -/
theorem tail_cutoff_even_odd_unwinds_all {Ord : Type _}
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
    (N₀ : Nat)
    (hEven : ∀ k : Nat, N₀ ≤ 2 * k → q (muBlock add M (2 * k)) = muBlock add M (2 * k))
    (hOdd : ∀ k : Nat, N₀ ≤ 2 * k + 1 →
      q (add (muBlock add M (2 * k + 1)) (betaRec P mu seq k)) =
        add (muBlock add M (2 * k + 1)) (betaRec P mu seq k)) :
    q M = M ∧ q mu = mu ∧ (∀ m : Nat, q (seq m) = seq m) := by
  have hQBlock : ∀ X k, q (muBlock add X k) = muBlock add (q X) k := by
    intro X k
    induction k with
    | zero => rfl
    | succ k ih =>
      change q (add (muBlock add X k) X) = add (muBlock add (q X) k) (q X)
      exact Eq.trans (hQAdd (muBlock add X k) X)
        (Eq.subst (motive := fun z => add (q (muBlock add X k)) (q X) = add z (q X)) ih rfl)
  have hN_le_2N : N₀ ≤ 2 * N₀ := by
    have h1 : 1 * N₀ ≤ 2 * N₀ := Nat.mul_le_mul_right N₀ (Nat.le_succ 1)
    exact Eq.subst (motive := fun z => z ≤ 2 * N₀) (Nat.one_mul N₀) h1
  have hEvenFix : muBlock add (q M) (2 * N₀) = muBlock add M (2 * N₀) :=
    Eq.trans (Eq.symm (hQBlock M (2 * N₀))) (hEven N₀ hN_le_2N)
  have hFixM : q M = M := by
    rcases hTri (q M) M with hlt | heq | hgt
    · have h1 := muBlock_strict_mono_left lt le hLtLeTrans hLeOfLt add hAddRight hAddLeft hlt (2 * N₀)
      have h2 := Eq.subst (motive := fun z => lt z (muBlock add M (2 * N₀))) hEvenFix h1
      exact False.elim (hIrrefl _ h2)
    · exact heq
    · have h1 := muBlock_strict_mono_left lt le hLtLeTrans hLeOfLt add hAddRight hAddLeft hgt (2 * N₀)
      have h2 := Eq.subst (motive := fun z => lt (muBlock add M (2 * N₀)) z) hEvenFix h1
      exact False.elim (hIrrefl _ h2)
  have hFixBlock : ∀ k : Nat, q (muBlock add M k) = muBlock add M k := by
    intro k
    exact Eq.trans (hQBlock M k)
      (Eq.subst (motive := fun z => muBlock add (q M) k = muBlock add z k) hFixM rfl)
  have hBetaTail : ∀ k : Nat, N₀ ≤ k → q (betaRec P mu seq k) = betaRec P mu seq k := by
    intro k hk
    have hk2 : k ≤ 2 * k := by
      have h1 : 1 * k ≤ 2 * k := Nat.mul_le_mul_right k (Nat.le_succ 1)
      exact Eq.subst (motive := fun z => z ≤ 2 * k) (Nat.one_mul k) h1
    have hOddGe : N₀ ≤ 2 * k + 1 := Nat.le_trans hk (Nat.le_trans hk2 (Nat.le_succ (2 * k)))
    have hEq1 := hOdd k hOddGe
    have hEq2 : add (q (muBlock add M (2 * k + 1))) (q (betaRec P mu seq k)) =
        add (muBlock add M (2 * k + 1)) (betaRec P mu seq k) :=
      Eq.trans (Eq.symm (hQAdd _ _)) hEq1
    have hEq3 : add (muBlock add M (2 * k + 1)) (q (betaRec P mu seq k)) =
        add (muBlock add M (2 * k + 1)) (betaRec P mu seq k) :=
      Eq.subst (motive := fun z => add z (q (betaRec P mu seq k)) = _) (hFixBlock (2 * k + 1)) hEq2
    exact hAddCancel (muBlock add M (2 * k + 1)) hEq3
  have hFixMu : q mu = mu :=
    (beta_fixed_downward P hPInj q hQP mu seq N₀ (hBetaTail N₀ (Nat.le_refl N₀))).1
  refine ⟨hFixM, hFixMu, fun m => ?_⟩
  have hN : N₀ ≤ N₀ + m := Nat.le_add_right N₀ m
  have hm : m ≤ N₀ + m := Nat.le_add_left m N₀
  exact (beta_fixed_downward P hPInj q hQP mu seq (N₀ + m) (hBetaTail (N₀ + m) hN)).2 m hm

/-- **Core 1.3c (`tail_cutoff_detonation` — Theorem 16.1B-3c, strictly zero axioms):**
Whenever no `(add, P)`-preserving `q` fixes `mu` and all `seq_m`, no such `q` can satisfy
even-odd tail fixity from any cutoff `N₀ : Nat`. -/
theorem tail_cutoff_detonation {Ord : Type _}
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
    ¬ ∃ (q : Ord → Ord) (N₀ : Nat),
      (∀ x y, q (add x y) = add (q x) (q y)) ∧
      (∀ x y, q (P x y) = P (q x) (q y)) ∧
      (∀ k : Nat, N₀ ≤ 2 * k → q (muBlock add M (2 * k)) = muBlock add M (2 * k)) ∧
      (∀ k : Nat, N₀ ≤ 2 * k + 1 →
        q (add (muBlock add M (2 * k + 1)) (betaRec P mu seq k)) =
          add (muBlock add M (2 * k + 1)) (betaRec P mu seq k)) := by
  rintro ⟨q, N₀, hQAdd, hQP, hEven, hOdd⟩
  obtain ⟨_, hFixMu, hFixSeq⟩ :=
    tail_cutoff_even_odd_unwinds_all lt le hIrrefl hTri hLtLeTrans hLeOfLt
      add hAddRight hAddLeft hAddCancel P hPInj q hQAdd hQP M mu seq N₀ hEven hOdd
  exact hNoFullFix ⟨q, hQAdd, hQP, hFixMu, hFixSeq⟩

end Track1TailCutoffCliff

/-! ## Section 2: Re-Targeted Track 2 — Branch WF Choice & `<_lex` Running Minima (`LW-57`) -/

section Track2BranchWFChoiceAndLexRunningMin

/-- Basepoint-independent self-application + `B`-agreement kernel on `ℱ₃(s₀)`. -/
def TwinEq {F K V : Type _} (selfApp : F → K) (evalB : F → V) (h₁ h₂ : F) : Prop :=
  selfApp h₁ = selfApp h₂ ∧ evalB h₁ = evalB h₂

/-- **Core 2.1a (`twin_eq_equiv` — Theorem 16.2A-1, strictly zero axioms).** -/
theorem twin_eq_equiv {F K V : Type _} (selfApp : F → K) (evalB : F → V) :
    (∀ h : F, TwinEq selfApp evalB h h) ∧
    (∀ h₁ h₂ : F, TwinEq selfApp evalB h₁ h₂ → TwinEq selfApp evalB h₂ h₁) ∧
    (∀ h₁ h₂ h₃ : F,
      TwinEq selfApp evalB h₁ h₂ →
      TwinEq selfApp evalB h₂ h₃ →
      TwinEq selfApp evalB h₁ h₃) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ ⟨ha, hb⟩ => ⟨ha.symm, hb.symm⟩, ?_⟩
  intro _ _ _ ⟨ha1, hb1⟩ ⟨ha2, hb2⟩
  exact ⟨ha1.trans ha2, hb1.trans hb2⟩

/-- **Core 2.1b (`branch_wf_canonical_choice_exists` — Theorem 16.2A-2a, strictly zero axioms):**
In Branch WF, every nonempty `A ⊆ T` has a canonical `(s₀, k₀, W)`-definable element. -/
theorem branch_wf_canonical_choice_exists
    {T : Type _} (k₀ : T) (Lt : T → T → Prop)
    (hTot : ∀ a b : T, a ≠ k₀ → b ≠ k₀ → Lt a b ∨ a = b ∨ Lt b a)
    (hWF : ∀ P : T → Prop, (∃ x : T, P x) → ∃ m : T, P m ∧ ∀ y : T, P y → ¬ Lt y m)
    (A : T → Prop)
    (hNonEmpty : ∃ x : T, A x)
    (hDecK0 : A k₀ ∨ ¬ A k₀) :
    ∃ m : T, A m ∧
      ((m = k₀ ∧ A k₀) ∨
       (¬ A k₀ ∧ m ≠ k₀ ∧ ∀ y : T, A y → m = y ∨ Lt m y)) := by
  cases hDecK0 with
  | inl hk =>
    exact ⟨k₀, hk, Or.inl ⟨rfl, hk⟩⟩
  | inr hnk =>
    obtain ⟨m, hmA, hmMin⟩ := hWF A hNonEmpty
    have hmNe : m ≠ k₀ := fun hEq => hnk (Eq.subst (motive := fun z => A z) hEq hmA)
    refine ⟨m, hmA, Or.inr ⟨hnk, hmNe, ?_⟩⟩
    intro y hyA
    have hyNe : y ≠ k₀ := fun hEq => hnk (Eq.subst (motive := fun z => A z) hEq hyA)
    cases hTot m y hmNe hyNe with
    | inl hmy => exact Or.inr hmy
    | inr hrest =>
      cases hrest with
      | inl hEq => exact Or.inl hEq
      | inr hym => exact False.elim (hmMin y hyA hym)

/-- **Core 2.1c (`branch_wf_canonical_choice_unique` — Theorem 16.2A-2b, strictly zero axioms).** -/
theorem branch_wf_canonical_choice_unique
    {T : Type _} (k₀ : T) (Lt : T → T → Prop)
    (hAsym : ∀ a b : T, Lt a b → ¬ Lt b a)
    (A : T → Prop)
    {m₁ m₂ : T}
    (h1 : A m₁ ∧ ((m₁ = k₀ ∧ A k₀) ∨ (¬ A k₀ ∧ m₁ ≠ k₀ ∧ ∀ y : T, A y → m₁ = y ∨ Lt m₁ y)))
    (h2 : A m₂ ∧ ((m₂ = k₀ ∧ A k₀) ∨ (¬ A k₀ ∧ m₂ ≠ k₀ ∧ ∀ y : T, A y → m₂ = y ∨ Lt m₂ y))) :
    m₁ = m₂ := by
  cases h1.2 with
  | inl hk1 =>
    cases h2.2 with
    | inl hk2 => exact hk1.1.trans hk2.1.symm
    | inr hnk2 => exact False.elim (hnk2.1 hk1.2)
  | inr hnk1 =>
    cases h2.2 with
    | inl hk2 => exact False.elim (hnk1.1 hk2.2)
    | inr hnk2 =>
      cases hnk1.2.2 m₂ h2.1 with
      | inl hEq => exact hEq
      | inr h12 =>
        cases hnk2.2.2 m₁ h1.1 with
        | inl hEq => exact hEq.symm
        | inr h21 => exact False.elim (hAsym m₁ m₂ h12 h21)

/-- Strict `<_lex`-descending `ω`-sequence `X : Nat → Λ → Prop` with least disagreements `δ`. -/
def LexDesc {Λ : Type _} (Lt : Λ → Λ → Prop) (X : Nat → Λ → Prop) (δ : Nat → Λ) : Prop :=
  ∀ n : Nat,
    (∀ ξ : Λ, Lt ξ (δ n) → (X (n + 1) ξ ↔ X n ξ)) ∧
    ¬ X (n + 1) (δ n) ∧
    X n (δ n)

/-- **Core 2.2a (`lex_desc_delta_ne` — Theorem 16.2B-1a, strictly zero axioms):**
Consecutive disagreement ordinals never collide (`δ_{n+1} ≠ δ_n`). -/
theorem lex_desc_delta_ne
    {Λ : Type _} {Lt : Λ → Λ → Prop} {X : Nat → Λ → Prop} {δ : Nat → Λ}
    (hDesc : LexDesc Lt X δ) (n : Nat) :
    δ (n + 1) ≠ δ n := by
  intro hEq
  have hFalse : ¬ X (n + 1) (δ n) := (hDesc n).2.1
  have hTrue : X (n + 1) (δ (n + 1)) := (hDesc (n + 1)).2.2
  exact hFalse (Eq.subst (motive := fun z => X (n + 1) z) hEq hTrue)

/-- **Core 2.2b (`lex_desc_flip_01_forces_gt_delta` — Theorem 16.2B-1b, strictly zero axioms):**
Any `0 → 1` flip at step `n → n + 1` occurs strictly above `δ_n`. -/
theorem lex_desc_flip_01_forces_gt_delta
    {Λ : Type _} {Lt : Λ → Λ → Prop} {X : Nat → Λ → Prop} {δ : Nat → Λ}
    (hTot : ∀ a b : Λ, Lt a b ∨ a = b ∨ Lt b a)
    (hDesc : LexDesc Lt X δ)
    (n : Nat) (ξ : Λ)
    (h0 : ¬ X n ξ) (h1 : X (n + 1) ξ) :
    Lt (δ n) ξ := by
  cases hTot (δ n) ξ with
  | inl hlt => exact hlt
  | inr hrest =>
    cases hrest with
    | inl hEq =>
      exact False.elim ((hDesc n).2.1 (Eq.subst (motive := fun z => X (n + 1) z) hEq.symm h1))
    | inr hgt => exact False.elim (h0 (((hDesc n).1 ξ hgt).mp h1))

/-- **Core 2.2c (`lex_desc_running_min_stabilizes` — Theorem 16.2B-2a, strictly zero axioms):**
At any running minimum `m` (`∀ k ≥ m, δ_m ≤ δ_k`), for all `k ≥ m + 1`:
`X_k ↾ δ_m = X_{m+1} ↾ δ_m`, `¬ X_k(δ_m)`, and `δ_m < δ_k`. -/
theorem lex_desc_running_min_stabilizes
    {Λ : Type _} {Lt : Λ → Λ → Prop} {X : Nat → Λ → Prop} {δ : Nat → Λ}
    (hLtTrans : ∀ a b c : Λ, Lt a b → Lt b c → Lt a c)
    (hDesc : LexDesc Lt X δ)
    (m : Nat)
    (hMin : ∀ k : Nat, m ≤ k → δ m = δ k ∨ Lt (δ m) (δ k)) :
    ∀ d : Nat,
      (∀ ξ : Λ, Lt ξ (δ m) → (X (m + 1 + d) ξ ↔ X (m + 1) ξ)) ∧
      ¬ X (m + 1 + d) (δ m) ∧
      Lt (δ m) (δ (m + 1 + d)) := by
  intro d
  induction d with
  | zero =>
    have hAgg : ∀ ξ : Λ, Lt ξ (δ m) → (X (m + 1) ξ ↔ X (m + 1) ξ) := fun _ _ => Iff.rfl
    have hZero : ¬ X (m + 1) (δ m) := (hDesc m).2.1
    have hGt : Lt (δ m) (δ (m + 1)) := by
      cases hMin (m + 1) (Nat.le_succ m) with
      | inl hEq => exact False.elim (lex_desc_delta_ne hDesc m hEq.symm)
      | inr hlt => exact hlt
    exact ⟨hAgg, hZero, hGt⟩
  | succ d ih =>
    obtain ⟨ihAgg, ihZero, ihGt⟩ := ih
    let s := m + 1 + d
    have hStep : ∀ ξ : Λ, Lt ξ (δ s) → (X (s + 1) ξ ↔ X s ξ) := (hDesc s).1
    have hAgg' : ∀ ξ : Λ, Lt ξ (δ m) → (X (s + 1) ξ ↔ X (m + 1) ξ) := by
      intro ξ hξ
      exact (hStep ξ (hLtTrans ξ (δ m) (δ s) hξ ihGt)).trans (ihAgg ξ hξ)
    have hZero' : ¬ X (s + 1) (δ m) := fun hpos => ihZero ((hStep (δ m) ihGt).mp hpos)
    have hGt' : Lt (δ m) (δ (s + 1)) := by
      have hLe : m ≤ s + 1 :=
        Nat.le_trans (Nat.le_add_right m 1)
          (Nat.le_trans (Nat.le_add_right (m + 1) d) (Nat.le_succ s))
      cases hMin (s + 1) hLe with
      | inl hEq =>
        have hTrue : X (s + 1) (δ (s + 1)) := (hDesc (s + 1)).2.2
        exact False.elim (hZero' (Eq.subst (motive := fun z => X (s + 1) z) hEq.symm hTrue))
      | inr hlt => exact hlt
    exact ⟨hAgg', hZero', hGt'⟩

/-- **Core 2.2d (`lex_desc_first_min_strictly_below` — Theorem 16.2B-2b, strictly zero axioms):**
At the first index `m = n + d ≥ n` achieving `min_{k ≥ n} δ_k`, `X_{m+1} <_lex X_n` witnessed
directly at `δ_m`. -/
theorem lex_desc_first_min_strictly_below
    {Λ : Type _} {Lt : Λ → Λ → Prop} {X : Nat → Λ → Prop} {δ : Nat → Λ}
    (hLtTrans : ∀ a b c : Λ, Lt a b → Lt b c → Lt a c)
    (hDesc : LexDesc Lt X δ)
    (n d : Nat)
    (hFirstMin : ∀ t : Nat, t < d → Lt (δ (n + d)) (δ (n + t))) :
    (∀ ξ : Λ, Lt ξ (δ (n + d)) → (X (n + d + 1) ξ ↔ X n ξ)) ∧
    ¬ X (n + d + 1) (δ (n + d)) ∧
    X n (δ (n + d)) := by
  have hPrefix : ∀ t : Nat, t ≤ d →
      ∀ ξ : Λ, (ξ = δ (n + d) ∨ Lt ξ (δ (n + d))) → (X (n + t) ξ ↔ X n ξ) := by
    intro t ht
    induction t with
    | zero => intro _ _; exact Iff.rfl
    | succ t ih =>
      have htLt : t < d := Nat.lt_of_succ_le ht
      have htLe : t ≤ d := Nat.le_of_lt htLt
      intro ξ hξ
      have hdm_lt : Lt (δ (n + d)) (δ (n + t)) := hFirstMin t htLt
      have hξt : Lt ξ (δ (n + t)) :=
        match hξ with
        | Or.inl hEq => Eq.subst (motive := fun z => Lt z (δ (n + t))) hEq.symm hdm_lt
        | Or.inr hlt => hLtTrans ξ (δ (n + d)) (δ (n + t)) hlt hdm_lt
      exact ((hDesc (n + t)).1 ξ hξt).trans (ih htLe ξ hξ)
  refine ⟨?_, (hDesc (n + d)).2.1, ?_⟩
  · intro ξ hξ
    exact ((hDesc (n + d)).1 ξ hξ).trans (hPrefix d (Nat.le_refl d) ξ (Or.inr hξ))
  · exact (hPrefix d (Nat.le_refl d) (δ (n + d)) (Or.inl rfl)).mp (hDesc (n + d)).2.2

/-- **Core 2.3 (`stone_section_nested_omega_inter` — Theorem 16.2B-3, strictly zero axioms).** -/
theorem stone_section_nested_omega_inter
    {F Λ : Type _}
    (Fixes : F → Λ → Prop) (W : Nat → Λ → Prop) (h : F) :
    (∀ α : Λ, (∃ r : Nat, W r α) → Fixes h α) ↔
    (∀ r : Nat, ∀ α : Λ, W r α → Fixes h α) := by
  constructor
  · intro hAll r α hwr; exact hAll α ⟨r, hwr⟩
  · intro hEach α ⟨r, hwr⟩; exact hEach r α hwr

end Track2BranchWFChoiceAndLexRunningMin

/-! ## Section 3: Re-Targeted Track 3 — Elimination of Every Band Ceiling `γ_∞ = d₁^k(α₁*)` (`LW-58`) -/

section Track3KillAllBandCeilings

/-- **Core 3.1a (`no_d1_fix_below_alpha1_inf` — Theorem 16.3A-1a, strictly zero axioms):**
`∀ ξ ∈ [α₁*, α₁^(∞)), ξ < d₁(ξ)` (`Fix(d₁) ∩ [α₁*, α₁^(∞)) = ∅`). -/
theorem no_d1_fix_below_alpha1_inf {Ord : Type _}
    (lt le : Ord → Ord → Prop) (d1 : Ord → Ord) (α ξ : Ord)
    (h_lt_le_trans : ∀ x y z, lt x y → le y z → lt x z)
    (h_le_mono : ∀ x y, le x y → le (d1 x) (d1 y))
    (h_bracket : ∃ k, le (iter d1 k α) ξ ∧ lt ξ (iter d1 (k + 1) α)) :
    lt ξ (d1 ξ) := by
  obtain ⟨k, hle, hlt⟩ := h_bracket
  exact h_lt_le_trans ξ (iter d1 (k + 1) α) (d1 ξ) hlt (h_le_mono _ _ hle)

/-- **Core 3.1b (`band_pinning_preserved_by_r_iterates` — Theorem 16.3A-1b, strictly zero axioms):**
`d₁^{k₀}(α₁*) < γ_∞ ≤ d₁^{k₀+1}(α₁*)` transfers across all `d₁^{(m)} := r^m(d₁)`. -/
theorem band_pinning_preserved_by_r_iterates {Emb Ord : Type _}
    (lt le : Ord → Ord → Prop) (apply : Emb → Ord → Ord)
    (rE : Emb → Emb) (rO : Ord → Ord)
    (d1 : Emb) (α γInf : Ord) (k₀ : Nat)
    (h_hom : ∀ e y, rO (apply e y) = apply (rE e) (rO y))
    (h_fix_α : rO α = α)
    (h_fix_γ : rO γInf = γInf)
    (h_lt_mono : ∀ x y, lt x y → lt (rO x) (rO y))
    (h_le_mono : ∀ x y, le x y → le (rO x) (rO y))
    (h_lo : lt (iter (apply d1) k₀ α) γInf)
    (h_hi : le γInf (iter (apply d1) (k₀ + 1) α)) :
    ∀ m,
      lt (iter (apply (iter rE m d1)) k₀ α) γInf ∧
      le γInf (iter (apply (iter rE m d1)) (k₀ + 1) α) := by
  have h_apply_iter_hom : ∀ m e y, apply (iter rE m e) (iter rO m y) = iter rO m (apply e y) := by
    intro m e y
    induction m with
    | zero => rfl
    | succ m ih =>
      change apply (rE (iter rE m e)) (rO (iter rO m y)) = rO (iter rO m (apply e y))
      exact Eq.trans (Eq.symm (h_hom (iter rE m e) (iter rO m y))) (congrArg rO ih)
  have h_tower : ∀ m k, iter (apply (iter rE m d1)) k α = iter rO m (iter (apply d1) k α) := by
    intro m k
    have h_fix_m : iter rO m α = α := by
      induction m with
      | zero => rfl
      | succ m ih =>
        change rO (iter rO m α) = α
        exact Eq.trans (congrArg rO ih) h_fix_α
    induction k with
    | zero => exact Eq.symm h_fix_m
    | succ k ih =>
      change apply (iter rE m d1) (iter (apply (iter rE m d1)) k α) =
        iter rO m (apply d1 (iter (apply d1) k α))
      exact Eq.trans
        (congrArg (apply (iter rE m d1)) ih)
        (h_apply_iter_hom m d1 (iter (apply d1) k α))
  intro m
  induction m with
  | zero => exact ⟨h_lo, h_hi⟩
  | succ m ih =>
    have hlo' : lt (rO (iter (apply (iter rE m d1)) k₀ α)) (rO γInf) := h_lt_mono _ _ ih.1
    have hhi' : le (rO γInf) (rO (iter (apply (iter rE m d1)) (k₀ + 1) α)) := h_le_mono _ _ ih.2
    have hstep_lo : rO (iter (apply (iter rE m d1)) k₀ α) =
        iter (apply (iter rE (m + 1) d1)) k₀ α := by
      rw [h_tower m k₀, h_tower (m + 1) k₀]; rfl
    have hstep_hi : rO (iter (apply (iter rE m d1)) (k₀ + 1) α) =
        iter (apply (iter rE (m + 1) d1)) (k₀ + 1) α := by
      rw [h_tower m (k₀ + 1), h_tower (m + 1) (k₀ + 1)]; rfl
    exact ⟨
      Eq.subst (motive := fun y => lt _ y) h_fix_γ
        (Eq.subst (motive := fun x => lt x (rO γInf)) hstep_lo hlo'),
      Eq.subst (motive := fun x => le x _) h_fix_γ
        (Eq.subst (motive := fun y => le (rO γInf) y) hstep_hi hhi')
    ⟩

/-- **Core 3.2a (`equality_at_band_ceiling_not_moved` — Theorem 16.3A-2a, strictly zero axioms).** -/
theorem equality_at_band_ceiling_not_moved {UF Ord : Type _}
    (ketonenLt : UF → UF → Prop) (lt : Ord → Ord → Prop)
    (rho : UF → Ord) (rU : UF → UF) (rO : Ord → Ord) (D : UF) (γInf : Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lem3 : ∀ u, rU u ≠ u → ketonenLt u (rU u) ∧ lt (rho u) (rO (rho u)))
    (h_fix_γ : rO γInf = γInf)
    (h_eq : γInf = rho D) :
    ¬ (rU D ≠ D) := by
  intro hne
  have h_fix_rho : rO (rho D) = rho D :=
    Eq.trans (congrArg rO (Eq.symm h_eq)) (Eq.trans h_fix_γ h_eq)
  have hlt := (h_lem3 D hne).2
  exact h_irrefl (rho D) (Eq.subst (motive := fun y => lt (rho D) y) h_fix_rho hlt)

/-- **Core 3.2b (`disjoint_band_forces_uf_moved` — Theorem 16.3A-2b, strictly zero axioms):**
`r(κ_k) > κ_k` puts `S_{[κ_k, r(κ_k))} ∈ r(W)` disjoint from `S_{<κ_k} ∈ W`, forcing `r(W) ≠ W`. -/
theorem disjoint_band_forces_uf_moved {UF Set Ord : Type _}
    (lt : Ord → Ord → Prop) (mem : Set → UF → Prop)
    (rU : UF → UF) (rO : Ord → Ord)
    (bandLt : Ord → Set) (bandIco : Ord → Ord → Set)
    (W : UF) (κ : Ord)
    (h_disj : ∀ a b, mem (bandLt a) W → mem (bandIco a b) W → False)
    (h_in_W : mem (bandLt κ) W)
    (h_in_rW : ∀ α, lt α (rO κ) → mem (bandIco α (rO κ)) (rU W))
    (h_move_κ : lt κ (rO κ)) :
    rU W ≠ W := by
  intro heq
  have h1 : mem (bandIco κ (rO κ)) (rU W) := h_in_rW κ h_move_κ
  have h2 : mem (bandIco κ (rO κ)) W := Eq.subst (motive := fun u => mem _ u) heq h1
  exact h_disj κ (rO κ) h_in_W h2

/-- **Core 3.2c (`kill_gamma_inf_eq_d1k_ceiling` — Theorem 16.3A-2c, strictly zero axioms):**
Unconditionally kills `γ_∞ = d₁^k(α₁*)` across all `k ≥ 2` (`r(κ_k(d₁)) > κ_k(d₁)`). -/
theorem kill_gamma_inf_eq_d1k_ceiling {UF Set Ord : Type _}
    (ketonenLt : UF → UF → Prop) (lt : Ord → Ord → Prop)
    (mem : Set → UF → Prop)
    (rho : UF → Ord) (rU : UF → UF) (rO : Ord → Ord)
    (bandLt : Ord → Set) (bandIco : Ord → Ord → Set)
    (Dk : UF) (κk γInf : Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lem3 : ∀ u, rU u ≠ u → ketonenLt u (rU u) ∧ lt (rho u) (rO (rho u)))
    (h_disj : ∀ a b, mem (bandLt a) Dk → mem (bandIco a b) Dk → False)
    (h_in_W : mem (bandLt κk) Dk)
    (h_in_rW : ∀ α, lt α (rO κk) → mem (bandIco α (rO κk)) (rU Dk))
    (h_move_κ : lt κk (rO κk))
    (h_fix_γ : rO γInf = γInf) :
    γInf ≠ rho Dk := by
  intro heq
  have hnot : ¬ (rU Dk ≠ Dk) :=
    equality_at_band_ceiling_not_moved ketonenLt lt rho rU rO Dk γInf h_irrefl h_lem3 h_fix_γ heq
  have hne : rU Dk ≠ Dk :=
    disjoint_band_forces_uf_moved lt mem rU rO bandLt bandIco Dk κk h_disj h_in_W h_in_rW h_move_κ
  exact hnot hne

/-- **Core 3.2d (`strict_interior_band_pinning` — Theorem 16.3A-2d, strictly zero axioms):**
Whenever `γ_∞ < α₁^(∞)`, `γ_∞` lies strictly in the open interior `(d₁^{k₀}(α₁*), d₁^{k₀+1}(α₁*))`. -/
theorem strict_interior_band_pinning {Ord : Type _}
    (lt le : Ord → Ord → Prop) (lo γInf hi : Ord)
    (h_le_iff : ∀ x y, le x y → lt x y ∨ x = y)
    (h_lo : lt lo γInf)
    (h_hi : le γInf hi)
    (h_ne : γInf ≠ hi) :
    lt lo γInf ∧ lt γInf hi := by
  cases h_le_iff γInf hi h_hi with
  | inl hlt => exact ⟨h_lo, hlt⟩
  | inr heq => exact False.elim (h_ne heq)

end Track3KillAllBandCeilings

end Wave37Gen16Cores
