/-
  Wave 53 Gen-163 (`v2.58.0-gen163`, `LW-497`..`LW-499`, 96th Structural Audit — Campaign 2 Phase 4 Unsealed Frontier)
  173rd Standalone Zero-Import, Zero-Wrapper-Inductive, Strictly Zero-Axiom (`[]`) Kernel Module
  for `OneExtendibleLexSeedEmptyIntersection.lean` (21st `extendible_cliff/` First-Order `ZF` Module):

  - `Wave53Gen163T1` (`LW-497`, Role A): Lexicographic-minimum seed tree nesting & prefix seed
    agreement (`t1_lex_tree_nested_and_agree`), level nonemptiness (`t1_lex_tree_nonempty`),
    pointwise `KW` fixity & move-avoidance from rank fixity (`t1_kw_fix_and_pass_from_fixed_rank`),
    unconditional empty-intersection & non-stabilization (`t1_empty_inter_and_strict_descent`),
    and `DC_ω` spliced `s`-fixed passing `KW`-sequence (`t1_dc_spliced_list_fixed_and_passing`).
  - `Wave53Gen163T2` (`LW-498`, Role B — 96th Adversarial Structural Audit): Tarski diagonal
    undefinability vs. finite-law `InternalOneExtWitness` pool (`tarski_undefinable_diagonal`,
    `internal_pool_empty_intersection`), the **4th Wall** Cross-Witness Trace Splicing countermodel
    (`spliced_matches_lex_min`, `branch_agrees_prefix`, `spliced_trace_escapes_single_push`),
    Laver self-lifting critical-point overshoot destroying iterated ordinal descent
    (`iter_move_ge_add`, `selfLift_overshoots_descent`), and explicit empty-intersection antitone
    tree model (`tree_antitone`, `tree_level_nonempty`, `tree_empty_intersection`,
    `gen163_roleB_master_synthesis`).
  - `Wave53Gen163T3` (`LW-499`, Role C): Constructive lexicographic prefix-chain invariant
    (`t3_lex_prefix_chain_invariant`), rank-pinning `KW` fixity & move-avoidance
    (`t3_rank_pinning_forces_kw_fix_and_avoid`), constructive finite-list pigeonhole exclusion
    (`t3_no_finite_list_cover`, `t3_every_witness_diverges_finitely`), cross-witness `KW` splicer
    (`t3_spliced_kw_seq_fixed_and_passes`), and master synthesis
    (`t3_lw499_lex_tree_and_splicing_master_kernel`).
-/

set_option autoImplicit false
set_option genInjectivity false

/-! ## Track 1 (`Wave53Gen163T1` — `LW-497`, Role A): Lexicographic Seed Tree & Empty-Intersection Core -/

namespace Wave53Gen163T1

theorem t1_lex_tree_nested_and_agree {P O : Type}
    (W : Nat → P → Prop)
    (seed : P → Nat → O)
    (βStar : Nat → O)
    (h0 : ∀ p, W 0 p → seed p 0 = βStar 0)
    (hstep_sub : ∀ n p, W (n + 1) p → W n p)
    (hstep_eq : ∀ n p, W (n + 1) p → seed p (n + 1) = βStar (n + 1)) :
    ∀ n p, W n p → W 0 p ∧ ∀ i, i ≤ n → seed p i = βStar i := by
  intro n
  induction n with
  | zero =>
    intro p hp
    exact ⟨hp, fun i hi => by
      cases Nat.eq_zero_of_le_zero hi
      exact h0 p hp⟩
  | succ k ih =>
    intro p hp
    have hpk : W k p := hstep_sub k p hp
    obtain ⟨hp0, hagr⟩ := ih p hpk
    refine ⟨hp0, fun i hi => ?_⟩
    cases Nat.eq_or_lt_of_le hi with
    | inl heq => rw [heq]; exact hstep_eq k p hp
    | inr hlt => exact hagr i (Nat.le_of_lt_succ hlt)

theorem t1_lex_tree_nonempty {P : Type}
    (W : Nat → P → Prop)
    (h0 : ∃ p, W 0 p)
    (hstep : ∀ n, (∃ p, W n p) → ∃ p, W (n + 1) p) :
    ∀ n, ∃ p, W n p := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih => exact hstep k ih

theorem t1_kw_fix_and_pass_from_fixed_rank {U O : Type}
    (isKW : U → Prop)
    (s : U → U)
    (kRank : U → O)
    (sOrd : O → O)
    (passAt : U → Prop)
    (u : U)
    (hu : isKW u)
    (h_push_kw : isKW u → isKW (s u))
    (h_kRank_hom : isKW u → kRank (s u) = sOrd (kRank u))
    (h_rank_fix : sOrd (kRank u) = kRank u)
    (h_fixed_of_rank_eq : ∀ x y, isKW x → isKW y → kRank x = kRank y → x = y)
    (h_pass_of_fix : isKW u → s u = u → passAt u) :
    s u = u ∧ passAt u := by
  have hsu : isKW (s u) := h_push_kw hu
  have hr : kRank (s u) = kRank u := (h_kRank_hom hu).trans h_rank_fix
  have hfix : s u = u := h_fixed_of_rank_eq (s u) u hsu hu hr
  exact ⟨hfix, h_pass_of_fix hu hfix⟩

theorem t1_empty_inter_and_strict_descent {P : Type}
    (W : Nat → P → Prop)
    (passAt : P → Nat → Prop)
    (h_nonempty : ∀ n, ∃ p, W n p)
    (h_sub : ∀ n p, W (n + 1) p → W n p)
    (h_pass_step : ∀ n p, W (n + 1) p → passAt p n)
    (h_no_global_pass : ∀ p, W 0 p → ¬ ∀ n, passAt p n) :
    (¬ ∃ p, ∀ n, W n p) ∧
    (∀ n, ¬ ∀ m, n < m → ∀ p, W n p → W m p) := by
  have h_mono : ∀ {a b : Nat} {p : P}, a ≤ b → W b p → W a p := by
    intro a b p hab hbp
    induction hab with
    | refl => exact hbp
    | step hle ih => exact ih (h_sub _ p hbp)
  constructor
  · rintro ⟨p, hp⟩
    exact h_no_global_pass p (hp 0) (fun n => h_pass_step n p (hp (n + 1)))
  · intro n hstab
    obtain ⟨p, hpn⟩ := h_nonempty n
    have hp0 : W 0 p := h_mono (Nat.zero_le n) hpn
    have hall : ∀ k, W k p := fun k =>
      match Nat.lt_or_ge n k with
      | .inl hlt => hstab k hlt p hpn
      | .inr hle => h_mono hle hpn
    exact h_no_global_pass p hp0 (fun k => h_pass_step k p (hall (k + 1)))

theorem t1_dc_spliced_list_fixed_and_passing {P U : Type}
    (W : Nat → P → Prop)
    (series : P → Nat → U)
    (pick : Nat → P)
    (s : U → U)
    (passAt : U → Prop)
    (h_pick : ∀ n, W (n + 1) (pick n))
    (h_fix : ∀ n p, W (n + 1) p → s (series p n) = series p n)
    (h_pass : ∀ n p, W (n + 1) p → passAt (series p n)) :
    let u := fun n => series (pick n) n
    (∀ n, s (u n) = u n) ∧ (∀ n, passAt (u n)) :=
  ⟨fun n => h_fix n (pick n) (h_pick n), fun n => h_pass n (pick n) (h_pick n)⟩

end Wave53Gen163T1

/-! ## Track 2 (`Wave53Gen163T2` — `LW-498`, Role B / 96th Structural Audit): 4th Wall Splicing & Overshoot Countermodels -/

namespace Wave53Gen163T2

def notBool : Bool → Bool
  | true => false
  | false => true

theorem notBool_ne_self : ∀ b : Bool, notBool b ≠ b
  | true, h => Bool.noConfusion h
  | false, h => Bool.noConfusion h

def leBool : Nat → Nat → Bool
  | 0, _ => true
  | Nat.succ _, 0 => false
  | Nat.succ a, Nat.succ b => leBool a b

theorem leBool_true_of_le : ∀ {a b : Nat}, Nat.le a b → leBool a b = true
  | 0, _, _ => rfl
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ a, Nat.succ b, h => @leBool_true_of_le a b (Nat.le_of_succ_le_succ h)

theorem leBool_false_of_gt : ∀ {a b : Nat}, Nat.lt b a → leBool a b = false
  | 0, _, h => nomatch h
  | Nat.succ _, 0, _ => rfl
  | Nat.succ a, Nat.succ b, h => @leBool_false_of_gt a b (Nat.le_of_succ_le_succ h)

def iterApp {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ n, x => f (iterApp f n x)

theorem tarski_undefinable_diagonal {α : Type} (eval : α → α → Bool) :
    ∀ c : α, eval c c ≠ notBool (eval c c) :=
  fun c h => notBool_ne_self (eval c c) (Eq.symm h)

theorem internal_pool_empty_intersection {P : Type}
    (W : Nat → P → Prop)
    (hNoGlobalFix : ∀ p : P, (∀ n : Nat, W n p) → False) :
    ¬ ∃ p : P, ∀ n : Nat, W n p :=
  fun ⟨p, hp⟩ => hNoGlobalFix p hp

def branchVal (k i : Nat) : Nat :=
  if leBool i (Nat.succ k) then 0 else 1

def splicedVal (i : Nat) : Nat :=
  branchVal i i

theorem spliced_matches_lex_min (i : Nat) :
    splicedVal i = 0 :=
  have hle : leBool i (Nat.succ i) = true :=
    leBool_true_of_le (Nat.le_succ i)
  show (if leBool i (Nat.succ i) then 0 else 1) = 0 from
    Eq.subst (motive := fun b => (if b then 0 else 1) = 0) (Eq.symm hle) rfl

theorem branch_agrees_prefix (k i : Nat) (hi : Nat.le i (Nat.succ k)) :
    branchVal k i = splicedVal i :=
  have hle : leBool i (Nat.succ k) = true := leBool_true_of_le hi
  have hl : branchVal k i = 0 :=
    Eq.subst (motive := fun b => (if b then 0 else 1) = 0) (Eq.symm hle) rfl
  Eq.trans hl (Eq.symm (spliced_matches_lex_min i))

theorem spliced_trace_escapes_single_push (k : Nat) :
    ∃ n0 : Nat,
      Nat.lt (Nat.succ k) n0 ∧
      Nat.lt (splicedVal n0) (branchVal k n0) :=
  let n0 := Nat.succ (Nat.succ k)
  have hgt : leBool n0 (Nat.succ k) = false :=
    leBool_false_of_gt (Nat.lt_succ_self (Nat.succ k))
  have hb : branchVal k n0 = 1 :=
    Eq.subst (motive := fun b => (if b then 0 else 1) = 1) (Eq.symm hgt) rfl
  have hs : splicedVal n0 = 0 := spliced_matches_lex_min n0
  have hlt : Nat.lt (splicedVal n0) (branchVal k n0) :=
    Eq.subst (motive := fun a => Nat.lt a (branchVal k n0)) (Eq.symm hs)
      (Eq.subst (motive := fun b => Nat.lt 0 b) (Eq.symm hb) (Nat.lt_succ_self 0))
  ⟨n0, Nat.lt_succ_self (Nat.succ k), hlt⟩

theorem iter_move_ge_add (t : Nat → Nat)
    (hmove : ∀ y : Nat, Nat.lt y (t y)) (x : Nat) :
    ∀ N : Nat, Nat.le (Nat.add x N) (iterApp t N x)
  | 0 => Nat.le_refl x
  | Nat.succ N =>
    have ih : Nat.le (Nat.add x N) (iterApp t N x) :=
      iter_move_ge_add t hmove x N
    have hstep : Nat.le (Nat.succ (iterApp t N x)) (t (iterApp t N x)) :=
      hmove (iterApp t N x)
    have hshift : Nat.le (Nat.succ (Nat.add x N)) (Nat.succ (iterApp t N x)) :=
      Nat.succ_le_succ ih
    Eq.subst (motive := fun s => Nat.le s (t (iterApp t N x)))
      (Eq.symm (Nat.add_succ x N))
      (Nat.le_trans hshift hstep)

theorem selfLift_overshoots_descent (t : Nat → Nat)
    (hmove : ∀ y : Nat, Nat.lt y (t y)) (xU qN : Nat) :
    ∃ N' : Nat, Nat.le 1 N' ∧ Nat.le qN (iterApp t N' xU) :=
  let N' := Nat.succ qN
  have h1 : Nat.le 1 N' := Nat.succ_le_succ (Nat.zero_le qN)
  have hadd : Nat.le (Nat.add xU N') (iterApp t N' xU) :=
    iter_move_ge_add t hmove xU N'
  have hq : Nat.le qN (Nat.add xU N') :=
    Nat.le_trans (Nat.le_succ qN) (Nat.le_add_left N' xU)
  ⟨N', h1, Nat.le_trans hq hadd⟩

def treeLevel (n k : Nat) : Prop := Nat.le n k

theorem tree_antitone (n k : Nat) (h : treeLevel (Nat.succ n) k) : treeLevel n k :=
  Nat.le_trans (Nat.le_succ n) h

theorem tree_level_nonempty (n : Nat) : ∃ k : Nat, treeLevel n k :=
  ⟨n, Nat.le_refl n⟩

theorem tree_empty_intersection : ¬ ∃ k : Nat, ∀ n : Nat, treeLevel n k :=
  fun ⟨k, hk⟩ => Nat.not_succ_le_self k (hk (Nat.succ k))

theorem gen163_roleB_master_synthesis :
    (∀ k : Nat, ∃ n0 : Nat, Nat.lt (Nat.succ k) n0 ∧ Nat.lt (splicedVal n0) (branchVal k n0)) ∧
    (∀ (t : Nat → Nat), (∀ y : Nat, Nat.lt y (t y)) → ∀ xU qN : Nat,
      ∃ N' : Nat, Nat.le 1 N' ∧ Nat.le qN (iterApp t N' xU)) ∧
    (∀ n : Nat, ∃ k : Nat, treeLevel n k) ∧
    (¬ ∃ k : Nat, ∀ n : Nat, treeLevel n k) :=
  ⟨spliced_trace_escapes_single_push,
   selfLift_overshoots_descent,
   tree_level_nonempty,
   tree_empty_intersection⟩

end Wave53Gen163T2

/-! ## Track 3 (`Wave53Gen163T3` — `LW-499`, Role C): Constructive Pigeonhole & Splicing Master Kernel -/

namespace Wave53Gen163T3

theorem t3_lex_prefix_chain_invariant
    {W : Type}
    (W0 : W → Prop)
    (seed : W → Nat → Nat)
    (βstar : Nat → Nat)
    (Wchain : Nat → W → Prop)
    (h0_ne : ∃ p, W0 p)
    (h0_eq : ∀ p, Wchain 0 p ↔ W0 p)
    (h0_seed : ∀ p, W0 p → seed p 0 = βstar 0)
    (hstep_def : ∀ n p, Wchain (n + 1) p ↔ Wchain n p ∧ seed p (n + 1) = βstar (n + 1))
    (hstep_min : ∀ n, (∃ p, Wchain n p) → ∃ p, Wchain n p ∧ seed p (n + 1) = βstar (n + 1)) :
    ∀ n : Nat, (∃ p, Wchain n p) ∧ (∀ p, Wchain n p → ∀ i, i ≤ n → seed p i = βstar i)
  | 0 => by
      constructor
      · obtain ⟨p, hp⟩ := h0_ne
        exact ⟨p, (h0_eq p).mpr hp⟩
      · intro p hp i hi
        have hi0 : i = 0 := Nat.le_zero.mp hi
        rw [hi0]
        exact h0_seed p ((h0_eq p).mp hp)
  | n + 1 => by
      have ih := t3_lex_prefix_chain_invariant W0 seed βstar Wchain
        h0_ne h0_eq h0_seed hstep_def hstep_min n
      have hne1 : ∃ p, Wchain (n + 1) p := by
        obtain ⟨p, hp, hs⟩ := hstep_min n ih.1
        exact ⟨p, (hstep_def n p).mpr ⟨hp, hs⟩⟩
      refine ⟨hne1, ?_⟩
      intro p hp i hi
      obtain ⟨hpn, hs1⟩ := (hstep_def n p).mp hp
      cases Nat.lt_or_eq_of_le hi with
      | inl hlt => exact ih.2 p hpn i (Nat.le_of_lt_succ hlt)
      | inr heq => rw [heq]; exact hs1

theorem t3_rank_pinning_forces_kw_fix_and_avoid
    {W U : Type}
    (Wchain : Nat → W → Prop)
    (seed : W → Nat → Nat)
    (βstar : Nat → Nat)
    (series : W → Nat → U)
    (s : U → U)
    (sOrd : Nat → Nat)
    (kRank : U → Nat)
    (inUltra : U → (Nat → Prop) → Prop)
    (movedQ : Nat → Prop)
    (hpin : ∀ n p, Wchain n p → ∀ i, i ≤ n → seed p i = βstar i)
    (hseed_succ : ∀ p i, seed p (i + 1) = kRank (series p i))
    (hs_rank : ∀ D, kRank (s D) = sOrd (kRank D))
    (hfix_of_rank_eq : ∀ D, kRank (s D) = kRank D → s D = D)
    (hfix_β : ∀ i, sOrd (βstar (i + 1)) = βstar (i + 1))
    (havoid : ∀ D, s D = D → ¬ inUltra D movedQ) :
    ∀ n p, Wchain (n + 1) p → ∀ i, i ≤ n →
      s (series p i) = series p i ∧ ¬ inUltra (series p i) movedQ := by
  intro n p hp i hi
  have heq_seed : kRank (series p i) = βstar (i + 1) := by
    rw [← hseed_succ p i]
    exact hpin (n + 1) p hp (i + 1) (Nat.succ_le_succ hi)
  have hreq : kRank (s (series p i)) = kRank (series p i) := by
    rw [hs_rank, heq_seed, hfix_β i]
  have hsfix : s (series p i) = series p i := hfix_of_rank_eq (series p i) hreq
  exact ⟨hsfix, havoid (series p i) hsfix⟩

theorem t3_lex_witness_inter_empty
    {W U : Type}
    (W0 : W → Prop)
    (Wchain : Nat → W → Prop)
    (seed : W → Nat → Nat)
    (βstar : Nat → Nat)
    (series : W → Nat → U)
    (inUltra : U → (Nat → Prop) → Prop)
    (movedQ : Nat → Prop)
    (hsub0 : ∀ n p, Wchain n p → W0 p)
    (havoid_chain : ∀ n p, Wchain (n + 1) p → ∀ i, i ≤ n → ¬ inUltra (series p i) movedQ)
    (hno_global_pass : ∀ p, W0 p → ¬ ∀ i : Nat, ¬ inUltra (series p i) movedQ)
    (hseed_attains : ∀ p, W0 p → (∀ n, seed p n = βstar n) → ∀ n, Wchain n p) :
    (¬ ∃ p, ∀ n : Nat, Wchain n p) ∧
    (¬ ∃ p, W0 p ∧ ∀ n : Nat, seed p n = βstar n) := by
  have hinter : ¬ ∃ p, ∀ n : Nat, Wchain n p := by
    rintro ⟨p, hall⟩
    have hp0 : W0 p := hsub0 0 p (hall 0)
    exact hno_global_pass p hp0 (fun i => havoid_chain i p (hall (i + 1)) i (Nat.le_refl i))
  have hno_att : ¬ ∃ p, W0 p ∧ ∀ n : Nat, seed p n = βstar n := by
    rintro ⟨p, hp0, hsd⟩
    exact hinter ⟨p, hseed_attains p hp0 hsd⟩
  exact ⟨hinter, hno_att⟩

def t3_maxDiv {W : Type} (div : W → Nat) : List W → Nat
  | [] => 0
  | p :: ps =>
      let m := t3_maxDiv div ps
      if div p ≤ m then m else div p

theorem t3_no_finite_list_cover
    {W : Type}
    (Wchain : Nat → W → Prop)
    (hanti : ∀ n m p, n ≤ m → Wchain m p → Wchain n p)
    (div : W → Nat)
    (hdiv : ∀ p, ¬ Wchain (div p) p) :
    ∀ L : List W, (∀ n : Nat, ∃ p, List.Mem p L ∧ Wchain n p) → False := by
  have hbound : ∀ (L : List W) (p : W), List.Mem p L → div p ≤ t3_maxDiv div L := by
    intro L p hp
    induction L with
    | nil => cases hp
    | cons q qs ih =>
        unfold t3_maxDiv
        cases hp with
        | head =>
            cases hle : decide (div p ≤ t3_maxDiv div qs) with
            | true =>
                have h1 : div p ≤ t3_maxDiv div qs := of_decide_eq_true hle
                rw [if_pos h1]; exact h1
            | false =>
                have h1 : ¬ (div p ≤ t3_maxDiv div qs) := of_decide_eq_false hle
                rw [if_neg h1]; exact Nat.le_refl (div p)
        | tail _ hqs =>
            have hih := ih hqs
            cases hle : decide (div q ≤ t3_maxDiv div qs) with
            | true =>
                have h1 : div q ≤ t3_maxDiv div qs := of_decide_eq_true hle
                rw [if_pos h1]; exact hih
            | false =>
                have h1 : ¬ (div q ≤ t3_maxDiv div qs) := of_decide_eq_false hle
                have hgt : t3_maxDiv div qs < div q := Nat.lt_of_not_ge h1
                rw [if_neg h1]; exact Nat.le_trans hih (Nat.le_of_lt hgt)
  intro L hcov
  obtain ⟨p, hpL, hpm⟩ := hcov (t3_maxDiv div L)
  have hdp : Wchain (div p) p := hanti (div p) (t3_maxDiv div L) p (hbound L p hpL) hpm
  exact hdiv p hdp

theorem t3_every_witness_diverges_finitely
    {W : Type}
    (Wchain : Nat → W → Prop)
    (hanti : ∀ n m p, n ≤ m → Wchain m p → Wchain n p)
    (hne : ∀ n : Nat, ∃ p, Wchain n p)
    (hinter_empty : ¬ ∃ p, ∀ n : Nat, Wchain n p)
    (div : W → Nat)
    (hdiv : ∀ p, ¬ Wchain (div p) p) :
    (∀ n : Nat, ¬ (∀ m : Nat, n ≤ m → ∀ p, Wchain n p → Wchain m p)) ∧
    (∀ L : List W, (∀ n : Nat, ∃ p, List.Mem p L ∧ Wchain n p) → False) := by
  have hno_stab : ∀ n : Nat, ¬ (∀ m : Nat, n ≤ m → ∀ p, Wchain n p → Wchain m p) := by
    intro n hstab
    obtain ⟨p, hp⟩ := hne n
    apply hinter_empty
    refine ⟨p, fun m => ?_⟩
    cases Nat.lt_or_ge m n with
    | inl hmn => exact hanti m n p (Nat.le_of_lt hmn) hp
    | inr hnm => exact hstab m hnm p hp
  exact ⟨hno_stab, t3_no_finite_list_cover Wchain hanti div hdiv⟩

theorem t3_spliced_kw_seq_fixed_and_passes
    {W U : Type}
    (Wchain : Nat → W → Prop)
    (series : W → Nat → U)
    (s : U → U)
    (inUltra : U → (Nat → Prop) → Prop)
    (movedQ : Nat → Prop)
    (hstep_fix : ∀ n p, Wchain (n + 1) p → ∀ i, i ≤ n →
      s (series p i) = series p i ∧ ¬ inUltra (series p i) movedQ)
    (pick : Nat → W)
    (hpick : ∀ n : Nat, Wchain (n + 1) (pick n)) :
    let u := fun n => series (pick n) n
    ∀ n : Nat, s (u n) = u n ∧ ¬ inUltra (u n) movedQ :=
  fun n => hstep_fix n (pick n) (hpick n) n (Nat.le_refl n)

theorem t3_lw499_lex_tree_and_splicing_master_kernel
    {W U : Type}
    (W0 : W → Prop)
    (Wchain : Nat → W → Prop)
    (seed : W → Nat → Nat)
    (βstar : Nat → Nat)
    (series : W → Nat → U)
    (s : U → U)
    (sOrd : Nat → Nat)
    (kRank : U → Nat)
    (inUltra : U → (Nat → Prop) → Prop)
    (movedQ : Nat → Prop)
    (h0_ne : ∃ p, W0 p)
    (h0_eq : ∀ p, Wchain 0 p ↔ W0 p)
    (h0_seed : ∀ p, W0 p → seed p 0 = βstar 0)
    (hstep_def : ∀ n p, Wchain (n + 1) p ↔ Wchain n p ∧ seed p (n + 1) = βstar (n + 1))
    (hstep_min : ∀ n, (∃ p, Wchain n p) → ∃ p, Wchain n p ∧ seed p (n + 1) = βstar (n + 1))
    (hseed_succ : ∀ p i, seed p (i + 1) = kRank (series p i))
    (hs_rank : ∀ D, kRank (s D) = sOrd (kRank D))
    (hfix_of_rank_eq : ∀ D, kRank (s D) = kRank D → s D = D)
    (hfix_β : ∀ i, sOrd (βstar (i + 1)) = βstar (i + 1))
    (havoid : ∀ D, s D = D → ¬ inUltra D movedQ)
    (hno_global_pass : ∀ p, W0 p → ¬ ∀ i : Nat, ¬ inUltra (series p i) movedQ)
    (div : W → Nat)
    (hdiv : ∀ p, ¬ Wchain (div p) p)
    (pick : Nat → W)
    (hpick : ∀ n : Nat, Wchain (n + 1) (pick n)) :
    (∀ n : Nat, ∃ p, Wchain n p) ∧
    (¬ ∃ p, ∀ n : Nat, Wchain n p) ∧
    (∀ n : Nat, ¬ (∀ m : Nat, n ≤ m → ∀ p, Wchain n p → Wchain m p)) ∧
    (∀ L : List W, (∀ n : Nat, ∃ p, List.Mem p L ∧ Wchain n p) → False) ∧
    (∀ n : Nat, s (series (pick n) n) = series (pick n) n ∧
      ¬ inUltra (series (pick n) n) movedQ) := by
  have hinv := t3_lex_prefix_chain_invariant W0 seed βstar Wchain
    h0_ne h0_eq h0_seed hstep_def hstep_min
  have hne : ∀ n, ∃ p, Wchain n p := fun n => (hinv n).1
  have hpin : ∀ n p, Wchain n p → ∀ i, i ≤ n → seed p i = βstar i := fun n => (hinv n).2
  have hfix : ∀ n p, Wchain (n + 1) p → ∀ i, i ≤ n →
      s (series p i) = series p i ∧ ¬ inUltra (series p i) movedQ :=
    t3_rank_pinning_forces_kw_fix_and_avoid Wchain seed βstar series s sOrd kRank
      inUltra movedQ hpin hseed_succ hs_rank hfix_of_rank_eq hfix_β havoid
  have hanti : ∀ n m p, n ≤ m → Wchain m p → Wchain n p := by
    intro n m p hnm
    induction m with
    | zero =>
        intro hm
        have hn0 : n = 0 := Nat.le_zero.mp hnm
        rw [hn0]; exact hm
    | succ m ih =>
        intro hm
        cases Nat.lt_or_eq_of_le hnm with
        | inl hlt => exact ih (Nat.le_of_lt_succ hlt) ((hstep_def m p).mp hm).1
        | inr heq => rw [heq]; exact hm
  have hsub0 : ∀ n p, Wchain n p → W0 p := fun n p hp =>
    (h0_eq p).mp (hanti 0 n p (Nat.zero_le n) hp)
  have hinter : ¬ ∃ p, ∀ n : Nat, Wchain n p := by
    rintro ⟨p, hall⟩
    exact hno_global_pass p (hsub0 0 p (hall 0))
      (fun i => (hfix i p (hall (i + 1)) i (Nat.le_refl i)).2)
  have hno_stab : ∀ n : Nat, ¬ (∀ m : Nat, n ≤ m → ∀ p, Wchain n p → Wchain m p) := by
    intro n hstab
    obtain ⟨p, hp⟩ := hne n
    apply hinter
    refine ⟨p, fun m => ?_⟩
    cases Nat.lt_or_ge m n with
    | inl hmn => exact hanti m n p (Nat.le_of_lt hmn) hp
    | inr hnm => exact hstab m hnm p hp
  have hno_list := t3_no_finite_list_cover Wchain hanti div hdiv
  have hsplice := t3_spliced_kw_seq_fixed_and_passes Wchain series s inUltra movedQ
    hfix pick hpick
  exact ⟨hne, hinter, hno_stab, hno_list, hsplice⟩

end Wave53Gen163T3
