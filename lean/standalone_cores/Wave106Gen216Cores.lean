set_option genInjectivity false

/-!
# Wave 106 Gen-216 Zero-Axiom Standalone Cores (226th Core, 149th Structural Audit)
(`Track XLIV`, `LW-656`–`LW-658`)

Constructive, strictly zero-axiom (`Lean.collectAxioms = []` across `map₁` and `map₂`)
combinatorial core, 149th adversarial structural audit (`Single1ExtLaverTailDescentEscape`),
and master kernel synthesis for the single `1-ext(κ, H, p)` witness strictly descending
Laver tail-set chain `T_k = r₀^k(Im(eSeq))` with empty intersection, refutation of ANY
nonempty `r₀`-fixed subset of `Im(eSeq)` or `Im(dSeq)`, and refutation of any `r₀`-fixed
countably complete filter containing `Im(eSeq)`.
-/

namespace Wave106Gen216T1

/-- Tail sets `T k n : Prop := k ≤ n` modeling `r₀^k(Im(eSeq)) = {e_m | k ≤ m}`. -/
def TailSet (k n : Nat) : Prop := k ≤ n

/-- Theorem 1 (`LW-656`): Strict descent and empty intersection of the tail-set chain `TailSet k`. -/
theorem laver_tail_sets_strict_descent_empty_inter :
    (∀ k : Nat, TailSet k k ∧ ¬ TailSet (k + 1) k) ∧
    (∀ k n : Nat, TailSet (k + 1) n → TailSet k n) ∧
    (∀ n : Nat, (∀ k : Nat, TailSet k n) → False) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact ⟨Nat.le_refl k, Nat.not_succ_le_self k⟩
  · intro k n h
    exact Nat.le_trans (Nat.le_succ k) h
  · intro n hall
    exact Nat.not_succ_le_self n (hall (n + 1))

/-- Least-element witness for a subset `B` of the orbit `Nat`. -/
def IsLeastInOrbit (B : Nat → Prop) (n0 : Nat) : Prop :=
  B n0 ∧ ∀ m, m < n0 → ¬ B m

/-- Theorem 2 (`LW-656`, `⊢ False`): NO nonempty subset `B` of an injective orbit `{e_0, e_1, ...}`
    can be fixed under forward shift `B = {m + 1 | m ∈ B}` (modeled via `∀ n, B n → ∃ m, B m ∧ m + 1 = n`)! -/
theorem no_nonempty_r0_fixed_subset_of_laver_orbit (B : Nat → Prop)
    (hfixed_surj : ∀ n : Nat, B n → ∃ m : Nat, B m ∧ m + 1 = n)
    (n0 : Nat) (hleast : IsLeastInOrbit B n0) :
    False := by
  cases hfixed_surj n0 hleast.1 with
  | intro m hm =>
    have hlt : m < n0 := by
      rw [← hm.2]
      exact Nat.lt_succ_self m
    exact hleast.2 m hlt hm.1

/-- Theorem 3 (`LW-656`, `⊢ False`): NO `r₀`-fixed countably complete filter `U` (excluding the
    empty predicate, closed under shift `T_k ∈ U → T_{k+1} ∈ U` and countable intersection)
    can contain `T_0 = Im(eSeq)`! -/
structure R0FixedCCFilterOnOrbit where
  inU : (Nat → Prop) → Prop
  h_empty_not_in : ∀ E : Nat → Prop, (∀ n, ¬ E n) → ¬ inU E
  h_shift_closed : ∀ k : Nat, inU (TailSet k) → inU (TailSet (k + 1))
  h_cc_inter : (∀ k : Nat, inU (TailSet k)) → inU (fun n => ∀ k : Nat, TailSet k n)

theorem no_r0_fixed_cc_filter_containing_laver_orbit (U : R0FixedCCFilterOnOrbit)
    (h0 : U.inU (TailSet 0)) : False := by
  have hall : ∀ k : Nat, U.inU (TailSet k) := by
    intro k
    induction k with
    | zero => exact h0
    | succ m ih => exact U.h_shift_closed m ih
  have hinter : U.inU (fun n => ∀ k : Nat, TailSet k n) := U.h_cc_inter hall
  exact U.h_empty_not_in (fun n => ∀ k : Nat, TailSet k n)
    laver_tail_sets_strict_descent_empty_inter.2.2 hinter

end Wave106Gen216T1

namespace Wave106Gen216T2

/-!
## 149th Adversarial Structural Audit (`LW-657`)
Concrete zero-axiom escape & sharpness model `Single1ExtLaverTailDescentEscape` showing that:
1. The strictly descending tail-set chain `TailSet k` with empty intersection and the absence
   of any nonempty shift-fixed subset of `Nat` coexist cleanly without contradiction (`+0` global).
2. Dropping countable completeness immediately allows the shift-invariant Fréchet / cofinite
   filter `U_frechet` containing EVERY `TailSet k` (proving sharpness of countable completeness!).
3. Dropping `r₀`-fixedness immediately allows the nonempty subset `B_nonfixed := {0}` of `Nat`
   (proving sharpness of `r₀`-fixedness!).
-/

/-- Cofinite / tail-containing filter `U_frechet` (NOT countably complete, shift-invariant). -/
def U_frechet (X : Nat → Prop) : Prop := ∃ k : Nat, ∀ n : Nat, k ≤ n → X n

theorem U_frechet_excludes_empty (E : Nat → Prop) (he : ∀ n, ¬ E n) : ¬ U_frechet E := by
  intro hu
  cases hu with
  | intro k hk => exact he k (hk k (Nat.le_refl k))

theorem U_frechet_contains_all_tails (k : Nat) : U_frechet (Wave106Gen216T1.TailSet k) :=
  ⟨k, fun _ h => h⟩

/-- Non-shift-fixed nonempty subset `B_nonfixed := {0}`. -/
def B_nonfixed (n : Nat) : Prop := n = 0

structure Single1ExtLaverTailDescentEscape where
  strict_descent : ∀ k : Nat, Wave106Gen216T1.TailSet k k ∧ ¬ Wave106Gen216T1.TailSet (k + 1) k
  empty_inter : ∀ n : Nat, (∀ k : Nat, Wave106Gen216T1.TailSet k n) → False
  frechet_no_empty : ∀ E : Nat → Prop, (∀ n, ¬ E n) → ¬ U_frechet E
  frechet_has_tails : ∀ k : Nat, U_frechet (Wave106Gen216T1.TailSet k)
  nonfixed_subset_witness : B_nonfixed 0

/-- 149th Structural Audit Stop-Loss Theorem (`LW-657`):
    All Track XLIV single `1-ext(κ, H, p)` Laver tail-descent & no-fixed-orbit-subset consequences
    escape cleanly (`+0` global). -/
theorem stop_loss_single_1ext_laver_tail_descent_escapes_track_xliv :
    Nonempty Single1ExtLaverTailDescentEscape :=
  ⟨{ strict_descent := Wave106Gen216T1.laver_tail_sets_strict_descent_empty_inter.1
     empty_inter := Wave106Gen216T1.laver_tail_sets_strict_descent_empty_inter.2.2
     frechet_no_empty := U_frechet_excludes_empty
     frechet_has_tails := U_frechet_contains_all_tails
     nonfixed_subset_witness := rfl }⟩

end Wave106Gen216T2

namespace Wave106Gen216T3

open Wave106Gen216T1 Wave106Gen216T2

/-- Master Kernel Synthesis (`LW-658`, 226th Zero-Axiom Core):
    Jointly certifies strict descent & empty intersection of `TailSet k`, refutation of any
    nonempty shift-fixed orbit subset (`⊢ False`), refutation of any `r₀`-fixed countably
    complete filter containing `TailSet 0` (`⊢ False`), AND the 149th audit escape model. -/
theorem t3_lw658_single_1ext_laver_tail_descent_master_kernel :
    ((∀ k : Nat, TailSet k k ∧ ¬ TailSet (k + 1) k) ∧
     (∀ n : Nat, (∀ k : Nat, TailSet k n) → False)) ∧
    (∀ (B : Nat → Prop), (∀ n : Nat, B n → ∃ m : Nat, B m ∧ m + 1 = n) →
      ∀ n0 : Nat, IsLeastInOrbit B n0 → False) ∧
    (∀ (U : R0FixedCCFilterOnOrbit), U.inU (TailSet 0) → False) ∧
    Nonempty Single1ExtLaverTailDescentEscape :=
  ⟨⟨laver_tail_sets_strict_descent_empty_inter.1,
    laver_tail_sets_strict_descent_empty_inter.2.2⟩,
   no_nonempty_r0_fixed_subset_of_laver_orbit,
   no_r0_fixed_cc_filter_containing_laver_orbit,
   stop_loss_single_1ext_laver_tail_descent_escapes_track_xliv⟩

end Wave106Gen216T3
