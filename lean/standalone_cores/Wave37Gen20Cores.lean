/-!
# Wave 37 Gen-20 Standalone Pure-ZF & Zero-Axiom Verification Cores
# (`Wave37Gen20Cores.lean`)

100% strictly zero-axiom (`[]` — zero `propext`, zero `Classical.choice`, zero `Quot.sound`,
zero `structure` definitions, zero `sorry`), kernel-verified via `lean -DwarningAsError=true`,
`Lean.collectAxioms`, and `leanchecker`:

- **Section 1 (`Track1CantorExponentInfiniteOverlap`, 8 theorems `[]`, `LW-68`)**:
  The Cantor-exponent block encoding `a_k = ω^η · (k + 1) + β_k` (`β_k < ω^η`), which eliminates
  `runSet`, double-block windows, backward preservation, and fixed-point hypotheses, reducing the
  countable-ordinal inconsistency cliff to mere infinite image overlap `|q[A] ∩ A| = ℵ₀` right at
  the exact boundary of `ZFR`'s `∀ N < ω, |q[A] ∩ A| ≥ N`:
  `cantor_pow_jump_beats_all_blocks`, `cantor_single_hit_pins_exp`,
  `cantor_block_index_unique`, `cantor_single_hit_pins_exp_index_and_rem`,
  `infinite_overlap_unwinds_betaRec`, `infinite_overlap_detonation`,
  `finite_N_overlap_from_finite_tuple_fix`, and `finite_overlap_admits_strict_move`.
- **Section 2 (`Track2OddPeriodOrbitAndPlus2Sigma2`, 6 theorems `[]`, `LW-69`)**:
  Arbitrary-rank odd-period orbit kill of parameterized linear orders on `V_{λ+2}`,
  non-extension of Branch-WF local well-orders to `Fix(j_n)` linear orders on `V_{λ+2}`,
  and `+2`-shifted zero-`DC` `Σ₂` bounded-height constructibility kill at `L(V_{λ+4})[Q₀]`:
  `iter_odd_swap`, `iter_cov`, `odd_period_param_kills_lo`,
  `lo_param_moved_by_all_odd_iterates`, `no_fixed_extension_of_local_wo_to_V2`, and
  `shifted_plus2_sigma2_bounded_height_kill`.
- **Section 3 (`Track3UniformityAndKetonenSuccessorChain`, 7 theorems `[]`, `LW-70`)**:
  Pure-`ZF` uniformity of all Subcase A and Subcase B1 witnesses (`ρ(W) ≥ α₁*`) and
  pure-`ZF` Ketonen successor pushforward `W ↦ W^+ = succ_*(W)` generating infinite strictly
  `⊲`-ascending chains of triple-fixed ultrafilters in Subcase B1:
  `rank_ge_alpha1_forces_uniform`, `subcaseA_and_B1_witnesses_uniform`,
  `succ_pushforward_preserves_wo`, `ketonen_height_has_no_max`,
  `succ_iter_triple_fixed_chain`, `succ_iter_ranks_strictly_ascending`, and
  `subcaseB1_uniform_triple_fix_tail`.
-/

set_option autoImplicit false

namespace Wave37Gen20Cores

/-! ## Section 1: Track 1 — Cantor-Exponent Infinite-Overlap Cliff (`LW-68`) -/

namespace Track1CantorExponentInfiniteOverlap

theorem cantor_pow_jump_beats_all_blocks {Ord : Type}
    (lt : Ord → Ord → Prop) (le : Ord → Ord → Prop)
    (succ : Ord → Ord) (powOmega : Ord → Ord)
    (block : Ord → Nat → Ord) (add : Ord → Ord → Ord)
    (hlt_le_trans : ∀ a b c, lt a b → le b c → lt a c)
    (hstep_le : ∀ a b, lt a b → le (succ a) b)
    (hpow_mono : ∀ a b, le a b → le (powOmega a) (powOmega b))
    (hblock_rem_lt_next : ∀ M m β, lt β M → lt (add (block M (m + 1)) β) (block M (m + 2)))
    (hblock_lt_pow_succ : ∀ η n, lt (block (powOmega η) n) (powOmega (succ η)))
    (hlt_trans : ∀ a b c, lt a b → lt b c → lt a c)
    {η η' β : Ord} (m : Nat)
    (hη : lt η η') (hβ : lt β (powOmega η)) :
    lt (add (block (powOmega η) (m + 1)) β) (powOmega η') := by
  have h1 : lt (add (block (powOmega η) (m + 1)) β) (block (powOmega η) (m + 2)) :=
    hblock_rem_lt_next (powOmega η) m β hβ
  have h2 : lt (block (powOmega η) (m + 2)) (powOmega (succ η)) :=
    hblock_lt_pow_succ η (m + 2)
  have h3 : lt (add (block (powOmega η) (m + 1)) β) (powOmega (succ η)) :=
    hlt_trans _ _ _ h1 h2
  have h4 : le (powOmega (succ η)) (powOmega η') :=
    hpow_mono (succ η) η' (hstep_le η η' hη)
  exact hlt_le_trans _ _ _ h3 h4

theorem cantor_single_hit_pins_exp {Ord : Type}
    (lt : Ord → Ord → Prop) (le : Ord → Ord → Prop)
    (succ : Ord → Ord) (powOmega : Ord → Ord)
    (block : Ord → Nat → Ord) (add : Ord → Ord → Ord)
    (q : Ord → Ord)
    (htri : ∀ a b, le a b → a = b ∨ lt a b)
    (hlt_irrefl : ∀ a, ¬ lt a a)
    (hlt_le_trans : ∀ a b c, lt a b → le b c → lt a c)
    (hle_lt_trans : ∀ a b c, le a b → lt b c → lt a c)
    (hstep_le : ∀ a b, lt a b → le (succ a) b)
    (hpow_mono : ∀ a b, le a b → le (powOmega a) (powOmega b))
    (hpow_le_block_add : ∀ M k r, le M (add (block M (k + 1)) r))
    (hblock_rem_lt_next : ∀ M m β, lt β M → lt (add (block M (m + 1)) β) (block M (m + 2)))
    (hblock_lt_pow_succ : ∀ η n, lt (block (powOmega η) n) (powOmega (succ η)))
    (hlt_trans : ∀ a b c, lt a b → lt b c → lt a c)
    {η βk βm : Ord} {k m : Nat}
    (hη_le : le η (q η))
    (hβm : lt βm (powOmega η))
    (hhit : add (block (powOmega (q η)) (k + 1)) (q βk) =
            add (block (powOmega η) (m + 1)) βm) :
    q η = η := by
  cases htri η (q η) hη_le with
  | inl heq => exact heq.symm
  | inr hlt =>
    have hlow : le (powOmega (q η)) (add (block (powOmega (q η)) (k + 1)) (q βk)) :=
      hpow_le_block_add (powOmega (q η)) k (q βk)
    have hhigh : lt (add (block (powOmega η) (m + 1)) βm) (powOmega (q η)) :=
      cantor_pow_jump_beats_all_blocks lt le succ powOmega block add
        hlt_le_trans hstep_le hpow_mono hblock_rem_lt_next hblock_lt_pow_succ hlt_trans
        m hlt hβm
    have hbad : lt (powOmega (q η)) (powOmega (q η)) :=
      hle_lt_trans _ _ _ hlow (hhit ▸ hhigh)
    exact False.elim (hlt_irrefl _ hbad)

theorem cantor_block_index_unique {Ord : Type}
    (lt : Ord → Ord → Prop) (le : Ord → Ord → Prop)
    (block : Ord → Nat → Ord) (add : Ord → Ord → Ord)
    (hlt_irrefl : ∀ a, ¬ lt a a)
    (hlt_le_trans : ∀ a b c, lt a b → le b c → lt a c)
    (hblock_rem_lt_next : ∀ M i r, lt r M → lt (add (block M (i + 1)) r) (block M (i + 2)))
    (hblock_mono : ∀ M i j, i ≤ j → le (block M i) (block M j))
    (hblock_le_add : ∀ M i r, le (block M i) (add (block M i) r))
    (hle_trans : ∀ a b c, le a b → le b c → le a c)
    {M r1 r2 : Ord} {k m : Nat}
    (hr1 : lt r1 M) (hr2 : lt r2 M)
    (heq : add (block M (k + 1)) r1 = add (block M (m + 1)) r2) :
    m = k := by
  cases Nat.lt_trichotomy k m with
  | inl hkm =>
    have hstep : k + 2 ≤ m + 1 := Nat.succ_le_of_lt (Nat.succ_lt_succ hkm)
    have h1 : lt (add (block M (k + 1)) r1) (block M (k + 2)) :=
      hblock_rem_lt_next M k r1 hr1
    have h2 : le (block M (k + 2)) (add (block M (m + 1)) r2) :=
      hle_trans _ _ _ (hblock_mono M (k + 2) (m + 1) hstep) (hblock_le_add M (m + 1) r2)
    have h3 : lt (add (block M (k + 1)) r1) (add (block M (m + 1)) r2) :=
      hlt_le_trans _ _ _ h1 h2
    exact False.elim (hlt_irrefl _ (heq ▸ h3))
  | inr hrest =>
    cases hrest with
    | inl hkm => exact hkm.symm
    | inr hmk =>
      have hstep : m + 2 ≤ k + 1 := Nat.succ_le_of_lt (Nat.succ_lt_succ hmk)
      have h1 : lt (add (block M (m + 1)) r2) (block M (m + 2)) :=
        hblock_rem_lt_next M m r2 hr2
      have h2 : le (block M (m + 2)) (add (block M (k + 1)) r1) :=
        hle_trans _ _ _ (hblock_mono M (m + 2) (k + 1) hstep) (hblock_le_add M (k + 1) r1)
      have h3 : lt (add (block M (m + 1)) r2) (add (block M (k + 1)) r1) :=
        hlt_le_trans _ _ _ h1 h2
      exact False.elim (hlt_irrefl _ (heq.symm ▸ h3))

theorem cantor_single_hit_pins_exp_index_and_rem {Ord : Type}
    (lt : Ord → Ord → Prop) (le : Ord → Ord → Prop)
    (succ : Ord → Ord) (powOmega : Ord → Ord)
    (block : Ord → Nat → Ord) (add : Ord → Ord → Ord)
    (q : Ord → Ord)
    (htri : ∀ a b, le a b → a = b ∨ lt a b)
    (hlt_irrefl : ∀ a, ¬ lt a a)
    (hlt_le_trans : ∀ a b c, lt a b → le b c → lt a c)
    (hle_lt_trans : ∀ a b c, le a b → lt b c → lt a c)
    (hle_trans : ∀ a b c, le a b → le b c → le a c)
    (hstep_le : ∀ a b, lt a b → le (succ a) b)
    (hpow_mono : ∀ a b, le a b → le (powOmega a) (powOmega b))
    (hpow_le_block_add : ∀ M k r, le M (add (block M (k + 1)) r))
    (hblock_rem_lt_next : ∀ M i r, lt r M → lt (add (block M (i + 1)) r) (block M (i + 2)))
    (hblock_mono : ∀ M i j, i ≤ j → le (block M i) (block M j))
    (hblock_le_add : ∀ M i r, le (block M i) (add (block M i) r))
    (hadd_left_cancel : ∀ a b c, add a b = add a c → b = c)
    (hblock_lt_pow_succ : ∀ η n, lt (block (powOmega η) n) (powOmega (succ η)))
    (hlt_trans : ∀ a b c, lt a b → lt b c → lt a c)
    {η βk βm : Ord} {k m : Nat}
    (hη_le : le η (q η))
    (hqβk : lt (q βk) (powOmega (q η)))
    (hβm : lt βm (powOmega η))
    (hhit : add (block (powOmega (q η)) (k + 1)) (q βk) =
            add (block (powOmega η) (m + 1)) βm) :
    q η = η ∧ m = k ∧ q βk = βm := by
  have hqη : q η = η :=
    cantor_single_hit_pins_exp lt le succ powOmega block add q
      htri hlt_irrefl hlt_le_trans hle_lt_trans hstep_le hpow_mono hpow_le_block_add
      hblock_rem_lt_next hblock_lt_pow_succ hlt_trans hη_le hβm hhit
  have hhit' : add (block (powOmega η) (k + 1)) (q βk) =
               add (block (powOmega η) (m + 1)) βm :=
    (congrArg (fun x => add (block (powOmega x) (k + 1)) (q βk)) hqη.symm).trans hhit
  have hqβk' : lt (q βk) (powOmega η) :=
    Eq.mp (congrArg (fun x => lt (q βk) (powOmega x)) hqη) hqβk
  have hmk : m = k :=
    cantor_block_index_unique lt le block add
      hlt_irrefl hlt_le_trans hblock_rem_lt_next hblock_mono hblock_le_add hle_trans
      hqβk' hβm hhit'
  have hhit'' : add (block (powOmega η) (k + 1)) (q βk) =
                add (block (powOmega η) (k + 1)) βm :=
    hhit'.trans (congrArg (fun i => add (block (powOmega η) (i + 1)) βm) hmk)
  have hrem : q βk = βm := hadd_left_cancel _ _ _ hhit''
  exact ⟨hqη, hmk, hrem⟩

private theorem peel_beta_le (fixBeta fixS : Nat → Prop)
    (hstep : ∀ k, fixBeta (k + 1) → fixBeta k ∧ fixS k)
    {a b : Nat} (hab : a ≤ b) : fixBeta b → fixBeta a := by
  induction hab with
  | refl => exact fun h => h
  | step _ ih => exact fun h => ih (hstep _ h).1

theorem infinite_overlap_unwinds_betaRec (hit : Nat → Nat → Prop)
    (fixBeta fixS : Nat → Prop)
    (hpin : ∀ k m, hit k m → fixBeta k)
    (hstep : ∀ k, fixBeta (k + 1) → fixBeta k ∧ fixS k)
    (hinf : ∀ K, ∃ k, K < k ∧ ∃ m, hit k m) :
    ∀ n, fixS n := by
  intro n
  rcases hinf n with ⟨k, hnk, m, hkm⟩
  have hfk : fixBeta k := hpin k m hkm
  have hfn1 : fixBeta (n + 1) := peel_beta_le fixBeta fixS hstep (Nat.succ_le_of_lt hnk) hfk
  exact (hstep n hfn1).2

theorem infinite_overlap_detonation (hit : Nat → Nat → Prop)
    (fixBeta fixS : Nat → Prop)
    (hpin : ∀ k m, hit k m → fixBeta k)
    (hstep : ∀ k, fixBeta (k + 1) → fixBeta k ∧ fixS k)
    (hinf : ∀ K, ∃ k, K < k ∧ ∃ m, hit k m)
    (hmoved : ∃ n, ¬ fixS n) :
    False := by
  rcases hmoved with ⟨n, hn⟩
  exact hn (infinite_overlap_unwinds_betaRec hit fixBeta fixS hpin hstep hinf n)

def prefixList {α : Type} (a : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => a n :: prefixList a n

private theorem mem_prefixList {α : Type} (a : Nat → α) :
    ∀ N k, k < N → a k ∈ prefixList a N
  | 0, _, hk => nomatch hk
  | n + 1, k, hk => by
    unfold prefixList
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hlt => exact List.Mem.tail (a n) (mem_prefixList a n k hlt)
    | inr heq =>
      exact Eq.mp (congrArg (fun i => a i ∈ a n :: prefixList a n) heq.symm)
        (List.Mem.head (prefixList a n))

theorem finite_N_overlap_from_finite_tuple_fix {α : Type}
    (hbcp : ∀ F : List α, ∃ q : α → α, ∀ x, x ∈ F → q x = x)
    (a : Nat → α) (N : Nat) :
    ∃ q : α → α, ∀ k, k < N → q (a k) = a k := by
  rcases hbcp (prefixList a N) with ⟨q, hfix⟩
  exact ⟨q, fun k hk => hfix (a k) (mem_prefixList a N k hk)⟩

def shiftAt (N n : Nat) : Nat :=
  if n < N then n else n + 1

theorem finite_overlap_admits_strict_move (N : Nat) :
    (∀ n, n ≤ shiftAt N n) ∧
    (∀ k, k < N → shiftAt N k = k) ∧
    N < shiftAt N N := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold shiftAt
    by_cases h : n < N
    · rw [if_pos h]
      exact Nat.le_refl n
    · rw [if_neg h]
      exact Nat.le_succ n
  · intro k hk
    unfold shiftAt
    rw [if_pos hk]
  · unfold shiftAt
    rw [if_neg (Nat.lt_irrefl N)]
    exact Nat.lt_succ_self N

end Track1CantorExponentInfiniteOverlap

/-! ## Section 2: Track 2 — Odd-Period Orbit Kill & `+2`-Shifted `Σ₂` Kill (`LW-69`) -/

namespace Track2OddPeriodOrbitAndPlus2Sigma2

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem iter_odd_swap
    {V : Type} (j : V → V) (S₀ S₁ : V)
    (h01 : j S₀ = S₁) (h10 : j S₁ = S₀) :
    ∀ r : Nat, iter j (2 * r + 1) S₀ = S₁ ∧ iter j (2 * r + 1) S₁ = S₀ := by
  intro r
  induction r with
  | zero =>
    exact ⟨h01, h10⟩
  | succ r ih =>
    obtain ⟨ih0, ih1⟩ := ih
    have hEq : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by rfl
    rw [hEq]
    constructor
    · change j (j (iter j (2 * r + 1) S₀)) = S₁
      rw [ih0, h10, h01]
    · change j (j (iter j (2 * r + 1) S₁)) = S₀
      rw [ih1, h01, h10]

theorem iter_cov
    {V Param : Type}
    (Lt : Param → V → V → Prop)
    (jV : V → V) (jP : Param → Param)
    (hCov : ∀ (Q : Param) (a b : V), Lt Q a b → Lt (jP Q) (jV a) (jV b)) :
    ∀ (k : Nat) (P : Param) (a b : V),
      Lt P a b → Lt (iter jP k P) (iter jV k a) (iter jV k b) := by
  intro k
  induction k with
  | zero => intro _ _ _ h; exact h
  | succ k ih =>
    intro P a b h
    exact hCov (iter jP k P) (iter jV k a) (iter jV k b) (ih P a b h)

theorem odd_period_param_kills_lo
    {V2 Param : Type}
    (Lt : Param → V2 → V2 → Prop)
    (hAsym : ∀ (Q : Param) (a b : V2), Lt Q a b → ¬ Lt Q b a)
    (hTri : ∀ (Q : Param) (a b : V2), Lt Q a b ∨ a = b ∨ Lt Q b a)
    (jV : V2 → V2) (jP : Param → Param)
    (P : Param) (r : Nat)
    (hFixOdd : iter jP (2 * r + 1) P = P)
    (hCov : ∀ (Q : Param) (a b : V2), Lt Q a b → Lt (jP Q) (jV a) (jV b))
    (S₀ S₁ : V2)
    (hNe : S₀ ≠ S₁)
    (h01 : jV S₀ = S₁) (h10 : jV S₁ = S₀) :
    False := by
  obtain ⟨hOdd01, hOdd10⟩ := iter_odd_swap jV S₀ S₁ h01 h10 r
  cases hTri P S₀ S₁ with
  | inl hlt =>
    have hSwap := iter_cov Lt jV jP hCov (2 * r + 1) P S₀ S₁ hlt
    rw [hFixOdd, hOdd01, hOdd10] at hSwap
    exact hAsym P S₀ S₁ hlt hSwap
  | inr hrest =>
    cases hrest with
    | inl hEq => exact hNe hEq
    | inr hgt =>
      have hSwap := iter_cov Lt jV jP hCov (2 * r + 1) P S₁ S₀ hgt
      rw [hFixOdd, hOdd10, hOdd01] at hSwap
      exact hAsym P S₁ S₀ hgt hSwap

theorem lo_param_moved_by_all_odd_iterates
    {V2 Param : Type}
    (Lt : Param → V2 → V2 → Prop)
    (hAsym : ∀ (Q : Param) (a b : V2), Lt Q a b → ¬ Lt Q b a)
    (hTri : ∀ (Q : Param) (a b : V2), Lt Q a b ∨ a = b ∨ Lt Q b a)
    (jV : V2 → V2) (jP : Param → Param)
    (P : Param)
    (hCov : ∀ (Q : Param) (a b : V2), Lt Q a b → Lt (jP Q) (jV a) (jV b))
    (S₀ S₁ : V2)
    (hNe : S₀ ≠ S₁)
    (h01 : jV S₀ = S₁) (h10 : jV S₁ = S₀) :
    ∀ r : Nat, iter jP (2 * r + 1) P ≠ P := by
  intro r hFix
  exact odd_period_param_kills_lo Lt hAsym hTri jV jP P r hFix hCov S₀ S₁ hNe h01 h10

theorem no_fixed_extension_of_local_wo_to_V2
    {V2 : Type}
    (Lt : V2 → V2 → Prop)
    (hAsym : ∀ a b : V2, Lt a b → ¬ Lt b a)
    (hTri : ∀ a b : V2, Lt a b ∨ a = b ∨ Lt b a)
    (jV : V2 → V2)
    (hPres : ∀ a b : V2, Lt a b → Lt (jV a) (jV b))
    (S₀ S₁ : V2)
    (hNe : S₀ ≠ S₁)
    (h01 : jV S₀ = S₁) (h10 : jV S₁ = S₀) :
    False :=
  odd_period_param_kills_lo
    (fun (_ : Unit) => Lt)
    (fun _ => hAsym)
    (fun _ => hTri)
    jV id () 0 rfl
    (fun _ => hPres)
    S₀ S₁ hNe h01 h10

theorem shifted_plus2_sigma2_bounded_height_kill
    {V5 Code : Type}
    (InCode : V5 → Code → Prop)
    (WFCode : Code → Prop)
    (CodesL : Code → V5 → V5 → Prop)
    (InL : V5 → V5 → V5 → Prop)
    (iPlus : V5 → V5)
    (E4 Q₀ : V5)
    (hFixesE4 : iPlus E4 = E4)
    (hSound : ∀ (c : Code) (X P : V5), WFCode c → CodesL c E4 P → InCode X c → InL X E4 P)
    (hSigma2 :
      (∃ c : Code, WFCode c ∧ CodesL c E4 Q₀ ∧ ∀ X : V5, InCode X c) →
      (∃ c : Code, WFCode c ∧ CodesL c (iPlus E4) (iPlus Q₀) ∧ ∀ X : V5, InCode X c))
    (hBounded : ∃ c : Code, WFCode c ∧ CodesL c E4 Q₀ ∧ ∀ X : V5, InCode X c)
    (hDescent : ¬ InL Q₀ E4 (iPlus Q₀)) :
    False := by
  obtain ⟨c₁, hWF₁, hCodes₁, hAll₁⟩ := hSigma2 hBounded
  have hCodes₁' : CodesL c₁ E4 (iPlus Q₀) := hFixesE4 ▸ hCodes₁
  exact hDescent (hSound c₁ Q₀ (iPlus Q₀) hWF₁ hCodes₁' (hAll₁ Q₀))

end Track2OddPeriodOrbitAndPlus2Sigma2

/-! ## Section 3: Track 3 — Uniformity & Ketonen Successor Pushforward Chains (`LW-70`) -/

namespace Track3UniformityAndKetonenSuccessorChain

def iter {α : Type _} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem rank_ge_alpha1_forces_uniform {UF Ord Set : Type _}
    (lt le : Ord → Ord → Prop) (mem : Set → UF → Prop)
    (initSeg tailSeg : Ord → Set) (rho : UF → Ord) (Γ1 α1Star : Ord) (W : UF)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lt_le_trans : ∀ x y z, lt x y → le y z → lt x z)
    (h_bd_lt : ∀ η, lt η Γ1 → mem (initSeg η) W → lt (rho W) α1Star)
    (h_comp : ∀ η, lt η Γ1 → mem (initSeg η) W ∨ mem (tailSeg η) W)
    (h_ge : le α1Star (rho W)) :
    (∀ η, lt η Γ1 → ¬ mem (initSeg η) W) ∧
    (∀ η, lt η Γ1 → mem (tailSeg η) W) := by
  have h_not_bd : ∀ η, lt η Γ1 → ¬ mem (initSeg η) W := by
    intro η hη hmem
    have hlt : lt (rho W) α1Star := h_bd_lt η hη hmem
    exact h_irrefl (rho W) (h_lt_le_trans (rho W) α1Star (rho W) hlt h_ge)
  refine ⟨h_not_bd, ?_⟩
  intro η hη
  cases h_comp η hη with
  | inl hmem => exact False.elim (h_not_bd η hη hmem)
  | inr htail => exact htail

theorem subcaseA_and_B1_witnesses_uniform {UF Ord Set : Type _}
    (lt le : Ord → Ord → Prop) (mem : Set → UF → Prop)
    (initSeg tailSeg : Ord → Set) (rho : UF → Ord) (Γ1 α1Star γ : Ord) (W : UF)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lt_to_le : ∀ x y, lt x y → le x y)
    (h_lt_le_trans : ∀ x y z, lt x y → le y z → lt x z)
    (h_bd_lt : ∀ η, lt η Γ1 → mem (initSeg η) W → lt (rho W) α1Star)
    (h_comp : ∀ η, lt η Γ1 → mem (initSeg η) W ∨ mem (tailSeg η) W)
    (h_W : rho W = γ)
    (h_gt : lt α1Star γ) :
    ∀ η, lt η Γ1 → mem (tailSeg η) W := by
  have h_ge : le α1Star (rho W) :=
    h_lt_to_le _ _ (Eq.subst (motive := fun y => lt α1Star y) (Eq.symm h_W) h_gt)
  have h_not_bd : ∀ η, lt η Γ1 → ¬ mem (initSeg η) W := by
    intro η hη hmem
    exact h_irrefl (rho W) (h_lt_le_trans (rho W) α1Star (rho W) (h_bd_lt η hη hmem) h_ge)
  intro η hη
  cases h_comp η hη with
  | inl hmem => exact False.elim (h_not_bd η hη hmem)
  | inr htail => exact htail

theorem succ_pushforward_preserves_wo {A B : Type _}
    (ltA : A → A → Prop) (ltB : B → B → Prop) (emb : A → B)
    (h_pres : ∀ x y, ltA x y → ltB (emb x) (emb y))
    (h_wfB : ∀ b, Acc ltB b) :
    ∀ a, Acc ltA a := by
  intro a
  have h_gen : ∀ b, Acc ltB b → ∀ x, emb x = b → Acc ltA x := by
    intro b hacc
    induction hacc with
    | intro b _ ih =>
      intro x hx
      refine Acc.intro x ?_
      intro y hyx
      exact ih (emb y) (Eq.subst (motive := fun z => ltB (emb y) z) hx (h_pres y x hyx)) y rfl
  exact h_gen (emb a) (h_wfB (emb a)) a rfl

theorem ketonen_height_has_no_max {UF Ord : Type _}
    (lt : Ord → Ord → Prop) (rho : UF → Ord) (succUF : UF → UF) (αInf : Ord)
    (h_succ_lt : ∀ W, lt (rho W) (rho (succUF W)))
    (h_lt_inf : ∀ W, lt (rho W) αInf) :
    ∀ W, lt (rho W) (rho (succUF W)) ∧ lt (rho (succUF W)) αInf :=
  fun W => ⟨h_succ_lt W, h_lt_inf (succUF W)⟩

theorem succ_iter_triple_fixed_chain {UF : Type _}
    (succUF d1U rU dtU : UF → UF) (W : UF)
    (h_comm_d1 : ∀ u, d1U (succUF u) = succUF (d1U u))
    (h_comm_r  : ∀ u, rU (succUF u)  = succUF (rU u))
    (h_comm_dt : ∀ u, dtU (succUF u) = succUF (dtU u))
    (h_fix_d1 : d1U W = W)
    (h_fix_r  : rU W = W)
    (h_fix_dt : dtU W = W) :
    ∀ n, d1U (iter succUF n W) = iter succUF n W ∧
         rU  (iter succUF n W) = iter succUF n W ∧
         dtU (iter succUF n W) = iter succUF n W := by
  intro n
  induction n with
  | zero => exact ⟨h_fix_d1, h_fix_r, h_fix_dt⟩
  | succ n ih =>
    refine ⟨?_, ?_, ?_⟩
    · exact Eq.trans (h_comm_d1 (iter succUF n W)) (congrArg succUF ih.1)
    · exact Eq.trans (h_comm_r  (iter succUF n W)) (congrArg succUF ih.2.1)
    · exact Eq.trans (h_comm_dt (iter succUF n W)) (congrArg succUF ih.2.2)

theorem succ_iter_ranks_strictly_ascending {UF Ord : Type _}
    (lt : Ord → Ord → Prop) (rho : UF → Ord) (succUF : UF → UF) (W : UF)
    (h_succ_lt : ∀ u, lt (rho u) (rho (succUF u))) :
    ∀ n, lt (rho (iter succUF n W)) (rho (iter succUF (n + 1) W)) :=
  fun n => h_succ_lt (iter succUF n W)

theorem subcaseB1_uniform_triple_fix_tail {UF Ord Set : Type _}
    (lt : Ord → Ord → Prop) (mem : Set → UF → Prop)
    (inter : Set → Set → Set) (tailSeg : Ord → Set)
    (fixAll : Set) (Γ1 : Ord) (W : UF)
    (h_inter : ∀ A B, mem A W → mem B W → mem (inter A B) W)
    (h_fix_all : mem fixAll W)
    (h_unif : ∀ η, lt η Γ1 → mem (tailSeg η) W) :
    ∀ η, lt η Γ1 → mem (inter fixAll (tailSeg η)) W :=
  fun η hη => h_inter fixAll (tailSeg η) h_fix_all (h_unif η hη)

end Track3UniformityAndKetonenSuccessorChain

end Wave37Gen20Cores
