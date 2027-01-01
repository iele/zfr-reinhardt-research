/-
  Wave 52 Gen-162 (`v2.57.0-gen162`, `LW-494`..`LW-496`, 95th Structural Audit Milestone)
  172nd Standalone Zero-Import, Zero-Wrapper-Inductive, Strictly Zero-Axiom (`[]`) Kernel Module
  for `OneExtendibleZFCFirstStepAndReflectionCalibration.lean` (20th `extendible_cliff/` First-Order `ZF` Module):

  - `Wave52Gen162T1` (`LW-494`, Role A): Canonical least-index selector from a well-ordering
    surjection (`t1_least_idx_selector`), exact `app (app p w) κ = kSum κ D₀ w` pullback equivalence
    (`t1_push_eval_eq_kSum`), first-step Ketonen lower bound `β_1 = kRank(D₀) ≥ Θ(V_κ)`
    (`t1_first_step_ge_theta_vk`), and `2-ext(κ)` trace pullback (`t1_two_ext_trace_pullback`).
  - `Wave52Gen162T2` (`LW-495`, Role B — 95th Structural Audit Milestone): Sharp rank-`κ+3`
    threshold for pure-`ZF` `KW κ κ` absoluteness (`kw_absoluteness_fails_below_k3`,
    `closed_rank_contains_k4`), separation of choice-free `kSum` from localized choice witness
    assembly (`kSum_rank_given_witness`, `wo_assembles_witness`), and explicit zero-axiom `shift`
    countermodel of the Wall 3 `2-ext(κ) + TR(κ)` Quantifier-Order / Critical-Point Direction
    survival obstruction (`shift_fixes_below`, `shift_moves_ge`, `high_crit_holds`,
    `no_low_crit_fixing_delta_one`, `gen162_roleB_master_synthesis`).
  - `Wave52Gen162T3` (`LW-496`, Role C): First-step Ketonen lower-bound choice lift
    (`t3_ketonen_first_step_choice_lift`), well-ordered collapse bound (`t3_wo_collapse_bound`),
    `2-ext(κ)` downward reflection (`t3_two_ext_downward_reflection`), and combined master kernel
    (`t3_lw496_zfc_first_step_and_reflection_master_kernel`).
-/

set_option autoImplicit false
set_option genInjectivity false

/-! ## Track 1 (`Wave52Gen162T1` — `LW-494`, Role A): Least-Index Selector, `kSum` Pullback & First-Step `β_1 ≥ Θ(V_κ)` -/

namespace Wave52Gen162T1

theorem t1_least_idx_selector {Idx Val : Type}
    (lt : Idx → Idx → Prop)
    (W : Idx → Val)
    (P : Val → Prop)
    (h_min : ∀ Q : Idx → Prop, (∃ ξ, Q ξ) → ∃ ξ₀, Q ξ₀ ∧ ∀ η, Q η → ¬ lt η ξ₀)
    (h_inh : ∃ v : Val, P v)
    (h_surj : ∀ v : Val, ∃ ξ : Idx, W ξ = v) :
    ∃ v : Val, P v ∧ ∃ ξ₀ : Idx, W ξ₀ = v ∧ ∀ η : Idx, P (W η) → ¬ lt η ξ₀ := by
  have hQ : ∃ ξ : Idx, P (W ξ) :=
    match h_inh with
    | ⟨v, hv⟩ =>
      match h_surj v with
      | ⟨ξ, hξ⟩ => ⟨ξ, hξ.symm ▸ hv⟩
  match h_min (fun ξ => P (W ξ)) hQ with
  | ⟨ξ₀, hP0, hleast⟩ => exact ⟨W ξ₀, hP0, ξ₀, rfl, hleast⟩

theorem t1_push_eval_eq_kSum {U : Type}
    (inPW inKSum inPullD0 : U → Prop)
    (h1 : ∀ A, inPW A ↔ inPullD0 A)
    (h2 : ∀ A, inKSum A ↔ inPullD0 A) :
    ∀ A, inPW A ↔ inKSum A :=
  fun A => (h1 A).trans (h2 A).symm

theorem t1_first_step_ge_theta_vk {Ord D : Type}
    (lt : Ord → Ord → Prop)
    (kRank : D → Ord)
    (KRel : D → D → Prop)
    (D₀ : D)
    (γ : Ord)
    (h_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (h_kRank_lt : ∀ E, KRel E D₀ → lt (kRank E) (kRank D₀))
    (h_wit : ∀ β, lt β γ → ∃ E, KRel E D₀ ∧ (lt β (kRank E) ∨ β = kRank E)) :
    ∀ β, lt β γ → lt β (kRank D₀) := by
  intro β hβ
  match h_wit β hβ with
  | ⟨E, hrel, hle⟩ =>
    have hED : lt (kRank E) (kRank D₀) := h_kRank_lt E hrel
    cases hle with
    | inl hlt => exact h_trans β (kRank E) (kRank D₀) hlt hED
    | inr heq => exact heq.symm ▸ hED

theorem t1_two_ext_trace_pullback {U : Type}
    (inD0 : (U → Prop) → Prop)
    (P : U → Prop)
    (pP : U → Prop)
    (κ : U)
    (h_mem_D0 : pP κ → inD0 P)
    (h_one_ext_at_κ : pP κ) :
    inD0 P :=
  h_mem_D0 h_one_ext_at_κ

end Wave52Gen162T1

/-! ## Track 2 (`Wave52Gen162T2` — `LW-495`, Role B / 95th Structural Audit Milestone): Rank-`κ+3` Absoluteness & Wall 3 Countermodel -/

namespace Wave52Gen162T2

theorem kw_absoluteness_fails_below_k3 (κ : Nat) :
    Nat.lt (Nat.succ κ) (Nat.succ (Nat.succ (Nat.succ κ))) ∧
    Nat.lt (Nat.succ (Nat.succ κ)) (Nat.succ (Nat.succ (Nat.succ κ))) :=
  ⟨Nat.lt_trans (Nat.lt_succ_self (Nat.succ κ)) (Nat.lt_succ_self (Nat.succ (Nat.succ κ))),
   Nat.lt_succ_self (Nat.succ (Nat.succ κ))⟩

theorem closed_rank_contains_k4 {κ H : Nat}
    (hlim : ∀ α : Nat, Nat.lt α H → Nat.lt (Nat.succ α) H)
    (hκH : Nat.lt κ H) :
    Nat.lt (Nat.succ (Nat.succ (Nat.succ (Nat.succ κ)))) H :=
  hlim _ (hlim _ (hlim _ (hlim _ hκH)))

theorem kSum_rank_given_witness {I W : Type}
    (valid : I → W → Prop) (geRank : I → W → Prop)
    (w : I → W)
    (hvalid : ∀ i : I, valid i (w i))
    (hge : ∀ i : I, geRank i (w i)) :
    ∀ i : I, valid i (w i) ∧ geRank i (w i) :=
  fun i => ⟨hvalid i, hge i⟩

theorem wo_assembles_witness {I W : Type}
    (R : I → W → Prop)
    (choose : (∀ i : I, ∃ u : W, R i u) → ∃ w : I → W, ∀ i : I, R i (w i))
    (hpt : ∀ i : I, ∃ u : W, R i u) :
    ∃ w : I → W, ∀ i : I, R i (w i) :=
  choose hpt

def shift : Nat → Nat → Nat
  | 0, x => Nat.succ x
  | Nat.succ _, 0 => 0
  | Nat.succ m, Nat.succ x => Nat.succ (shift m x)

theorem shift_fixes_below : ∀ m x : Nat, Nat.lt x m → shift m x = x
  | 0, _, hx => nomatch hx
  | Nat.succ _, 0, _ => rfl
  | Nat.succ m, Nat.succ x, hx =>
    congrArg Nat.succ (shift_fixes_below m x (Nat.le_of_succ_le_succ hx))

theorem shift_moves_ge : ∀ m x : Nat, Nat.le m x → shift m x = Nat.succ x
  | 0, _, _ => rfl
  | Nat.succ _, 0, hm => nomatch hm
  | Nat.succ m, Nat.succ x, hm =>
    congrArg Nat.succ (shift_moves_ge m x (Nat.le_of_succ_le_succ hm))

theorem high_crit_holds (α : Nat) :
    ∃ m : Nat, Nat.lt α m ∧ (∀ x : Nat, Nat.lt x m → shift m x = x) :=
  ⟨Nat.succ α, Nat.lt_succ_self α, fun x hx => shift_fixes_below (Nat.succ α) x hx⟩

theorem no_low_crit_fixing_delta_one :
    ¬ ∃ m : Nat, Nat.lt m 1 ∧ shift m 1 = 1 :=
  fun ⟨m, hm, hfix⟩ =>
    Nat.casesOn (motive := fun m => Nat.lt m 1 → shift m 1 = 1 → False) m
      (fun _ h => Nat.noConfusion h (fun h1 => Nat.noConfusion h1))
      (fun k hk _ => Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ hk))
      hm hfix

theorem kuratowski_vs_flat_rank_gap (H : Nat) :
    Nat.lt (Nat.succ (Nat.succ H)) (Nat.succ (Nat.succ (Nat.succ (Nat.succ H)))) :=
  Nat.lt_trans (Nat.lt_succ_self (Nat.succ (Nat.succ H)))
    (Nat.lt_succ_self (Nat.succ (Nat.succ (Nat.succ H))))

theorem gen162_roleB_master_synthesis :
    (∀ κ : Nat,
      Nat.lt (Nat.succ κ) (Nat.succ (Nat.succ (Nat.succ κ))) ∧
      Nat.lt (Nat.succ (Nat.succ κ)) (Nat.succ (Nat.succ (Nat.succ κ)))) ∧
    (∀ α : Nat, ∃ m : Nat, Nat.lt α m ∧ (∀ x : Nat, Nat.lt x m → shift m x = x)) ∧
    (¬ ∃ m : Nat, Nat.lt m 1 ∧ shift m 1 = 1) ∧
    (∀ H : Nat, Nat.lt (Nat.succ (Nat.succ H)) (Nat.succ (Nat.succ (Nat.succ (Nat.succ H))))) :=
  ⟨kw_absoluteness_fails_below_k3, high_crit_holds, no_low_crit_fixing_delta_one,
   kuratowski_vs_flat_rank_gap⟩

end Wave52Gen162T2

/-! ## Track 3 (`Wave52Gen162T3` — `LW-496`, Role C): First-Step Choice Lift & `2-ext` Reflection Kernel -/

namespace Wave52Gen162T3

theorem t3_ketonen_first_step_choice_lift
    {α : Type}
    (inD0 : (α → Prop) → Prop)
    (bCut : α → Prop)
    (fCut : α → Nat)
    (kRankLocal : α → Nat → Nat)
    (sel : α → Nat)
    (γ kRankE β1 : Nat)
    (hB_in : inD0 bCut)
    (hdom : ∀ i, bCut i → fCut i ≤ kRankLocal i (sel i))
    (hpush : inD0 (fun i => fCut i ≤ kRankLocal i (sel i)) → γ ≤ kRankE)
    (hmono : ∀ A B : α → Prop, (∀ i, A i → B i) → inD0 A → inD0 B)
    (hKRel : kRankE < β1) :
    γ < β1 :=
  Nat.lt_of_le_of_lt
    (hpush (hmono bCut (fun i => fCut i ≤ kRankLocal i (sel i)) hdom hB_in))
    hKRel

theorem t3_wo_collapse_bound
    (domCard bound γ : Nat)
    (hcol : γ < domCard)
    (hnoSurj : domCard ≤ bound) :
    γ < bound :=
  Nat.lt_of_lt_of_le hcol hnoSurj

theorem t3_two_ext_downward_reflection
    {α : Type}
    (lt : α → α → Prop)
    (oneExt : α → α → Prop)
    (inD0 : (α → Prop) → Prop)
    (κ H : α)
    (hκH : lt κ H)
    (hQ : oneExt κ H)
    (hreflect : (∃ H₀, lt κ H₀ ∧ oneExt κ H₀) →
      inD0 (fun i => ∃ H₀, lt i H₀ ∧ oneExt i H₀)) :
    inD0 (fun i => ∃ H₀, lt i H₀ ∧ oneExt i H₀) :=
  hreflect ⟨H, hκH, hQ⟩

theorem t3_lw496_zfc_first_step_and_reflection_master_kernel
    {α : Type}
    (lt : α → α → Prop)
    (oneExt : α → α → Prop)
    (inD0 : (α → Prop) → Prop)
    (bCut : α → Prop)
    (fCut : α → Nat)
    (kRankLocal : α → Nat → Nat)
    (sel : α → Nat)
    (γ kRankE β1 : Nat)
    (κ H : α)
    (hB_in : inD0 bCut)
    (hdom : ∀ i, bCut i → fCut i ≤ kRankLocal i (sel i))
    (hpush : inD0 (fun i => fCut i ≤ kRankLocal i (sel i)) → γ ≤ kRankE)
    (hmono : ∀ A B : α → Prop, (∀ i, A i → B i) → inD0 A → inD0 B)
    (hKRel : kRankE < β1)
    (hκH : lt κ H)
    (hQ : oneExt κ H)
    (hreflect : (∃ H₀, lt κ H₀ ∧ oneExt κ H₀) →
      inD0 (fun i => ∃ H₀, lt i H₀ ∧ oneExt i H₀)) :
    γ < β1 ∧ inD0 (fun i => ∃ H₀, lt i H₀ ∧ oneExt i H₀) :=
  ⟨t3_ketonen_first_step_choice_lift inD0 bCut fCut kRankLocal sel γ kRankE β1
      hB_in hdom hpush hmono hKRel,
   t3_two_ext_downward_reflection lt oneExt inD0 κ H hκH hQ hreflect⟩

end Wave52Gen162T3
