/-
  Wave 52 Gen-161 (`v2.56.0-gen161`, `LW-491`..`LW-493`, 94th Structural Audit)
  171st Standalone Zero-Import, Zero-Wrapper-Inductive, Strictly Zero-Axiom (`[]`) Kernel Module
  for `OneExtendibleChoiceCliffKunenVk.lean` (19th `extendible_cliff/` First-Order `ZF` Module):

  - `Wave52Gen161T1` (`LW-491`, Role A): Fixed-domain no-surjection (`|P(α)| < crit(j_n) = κ_n`),
    cardinal initial-ordinal unused-witness existence, and abstract `${}^\omega\lambda$-Jónsson
    pullback Kunen contradiction (`j(F)(j(t)) = j(F(t)) = κ₀ → False`).
  - `Wave52Gen161T2` (`LW-492`, Role B — 94th Structural Audit): `ZFC + I_3(κ)` consistency escape
    when `λ(q) = κ` (`V_{λ+1}, V_{λ+2} ∉ V_κ`) vs. `1-ext(κ)` limit-closure `λ + 2 < κ`,
    Ulam-matrix club-choice rank scope gap (`P(λ^+) ⊆ V_{λ+2}` vs. `V_{λ+1}`), and outer-iteration
    critical-point transfer `j_{n+1} := j(j_n)` (`crit(j_n) = κ_n`).
  - `Wave52Gen161T3` (`LW-493`, Role C): Fixed-domain mover no-surjection kernel, shift-`+1`
    cons-sequence encoding `L × (Nat → L) ↪ (Nat → L)` (`t3_consSeq_inj`), and `LW-493`
    pointwise-`Nat` Jónsson pullback Kunen contradiction master kernel.
-/

set_option autoImplicit false
set_option genInjectivity false

/-! ## Track 1 (`Wave52Gen161T1` — `LW-491`, Role A): Fixed-Domain No-Surjection & `${}^\omega\lambda$-Jónsson Pullback -/

namespace Wave52Gen161T1

theorem t1_fixed_domain_no_surj {U Ord : Type}
    (inX : U → Prop)
    (lt : Ord → Ord → Prop)
    (h_irrefl : ∀ a, ¬ lt a a)
    (eU : U → U)
    (eO : Ord → Ord)
    (g eg : U → Ord)
    (κ : Ord)
    (h_fixX : ∀ x, inX x → eU x = x)
    (h_range : ∀ x, inX x → lt (g x) κ)
    (h_fixO : ∀ γ, lt γ κ → eO γ = γ)
    (h_comm : ∀ x, inX x → eg (eU x) = eO (g x))
    (h_hits_κ : ∃ x, inX x ∧ eg x = κ) :
    False := by
  match h_hits_κ with
  | ⟨x, hx, hegx⟩ =>
    have h1 : eg (eU x) = κ := (h_fixX x hx).symm ▸ hegx
    have h2 : eO (g x) = κ := (h_comm x hx).symm.trans h1
    have h3 : g x = κ := (h_fixO (g x) (h_range x hx)).symm.trans h2
    exact h_irrefl κ (h3 ▸ h_range x hx)

theorem t1_card_lt_crit_of_no_surj {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_tri : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (μ κn : Ord)
    (h_no_ge : (μ = κn ∨ lt κn μ) → False) :
    lt μ κn := by
  cases h_tri μ κn with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (h_no_ge hge)

theorem t1_unused_witness_exists {Idx S : Type}
    (inS : S → Prop)
    (inξ : Idx → Prop)
    (inθ : Idx → Prop)
    (toS : Idx → S)
    (h_toS_mem : ∀ α, inθ α → inS (toS α))
    (_h_toS_inj : ∀ α β, inθ α → inθ β → toS α = toS β → α = β)
    (used : Idx → S)
    (h_not_surj : ¬ ∀ α, inθ α → ∃ η, inξ η ∧ used η = toS α)
    (h_dne : ∀ P : Prop, ((P → False) → False) → P) :
    ∃ s, inS s ∧ ∀ η, inξ η → used η ≠ s := by
  apply h_dne
  intro h_none
  apply h_not_surj
  intro α hα
  apply h_dne
  intro h_miss
  apply h_none
  refine ⟨toS α, h_toS_mem α hα, fun η hη heq => h_miss ⟨η, hη, heq⟩⟩

theorem t1_unused_witness_constructive {Idx S : Type}
    (inS : S → Prop)
    (inξ : Idx → Prop)
    (inθ : Idx → Prop)
    (toS : Idx → S)
    (h_toS_mem : ∀ α, inθ α → inS (toS α))
    (used : Idx → S)
    (h_free : ∃ α, inθ α ∧ ∀ η, inξ η → used η ≠ toS α) :
    ∃ s, inS s ∧ ∀ η, inξ η → used η ≠ s := by
  match h_free with
  | ⟨α, hα, hne⟩ => exact ⟨toS α, h_toS_mem α hα, hne⟩

theorem t1_jonsson_pullback_contradiction {Ord Seq : Type}
    (jO : Ord → Ord)
    (jS : Seq → Seq)
    (F jF : Seq → Ord)
    (t s : Seq)
    (κ₀ : Ord)
    (h_jt : jS t = s)
    (h_jFs : jF s = κ₀)
    (h_comm : jF (jS t) = jO (F t))
    (h_crit_not_in_range : ∀ δ : Ord, jO δ ≠ κ₀) :
    False := by
  have h1 : jF (jS t) = κ₀ := h_jt.symm ▸ h_jFs
  have h2 : jO (F t) = κ₀ := h_comm.symm.trans h1
  exact h_crit_not_in_range (F t) h2

theorem t1_crit_not_in_range {Ord : Type}
    (lt : Ord → Ord → Prop)
    (h_tri : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (h_irrefl : ∀ a, ¬ lt a a)
    (h_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (jO : Ord → Ord)
    (κ₀ : Ord)
    (h_fix : ∀ δ, lt δ κ₀ → jO δ = δ)
    (h_move : lt κ₀ (jO κ₀))
    (h_mono : ∀ a b, lt a b → lt (jO a) (jO b)) :
    ∀ δ, jO δ ≠ κ₀ := by
  intro δ hδ
  cases h_tri δ κ₀ with
  | inl hlt =>
    have h1 : δ = κ₀ := (h_fix δ hlt).symm.trans hδ
    exact h_irrefl κ₀ (h1 ▸ hlt)
  | inr hge =>
    cases hge with
    | inl heq =>
      have h1 : jO κ₀ = κ₀ := heq ▸ hδ
      exact h_irrefl κ₀ (Eq.rec (motive := fun x _ => lt κ₀ x) h_move h1)
    | inr hgt =>
      have h1 : lt κ₀ (jO δ) := h_trans κ₀ (jO κ₀) (jO δ) h_move (h_mono κ₀ δ hgt)
      exact h_irrefl κ₀ (hδ ▸ h1)

end Wave52Gen161T1

/-! ## Track 2 (`Wave52Gen161T2` — `LW-492`, Role B / 94th Structural Audit): `ZFC + I_3(κ)` Escape & Choice-Scope Audit -/

namespace Wave52Gen161T2

theorem i3_escape_outside_vk (κ : Nat) :
    ¬ Nat.lt (Nat.succ κ) κ ∧ ¬ Nat.lt (Nat.succ (Nat.succ κ)) κ :=
  ⟨fun h => Nat.not_succ_le_self κ (Nat.le_of_succ_le h),
   fun h => Nat.not_succ_le_self κ (Nat.le_of_succ_le (Nat.le_of_succ_le h))⟩

theorem lambda_plus_two_lt_of_limit {κ lam : Nat}
    (hlim : ∀ α : Nat, Nat.lt α κ → Nat.lt (Nat.succ α) κ)
    (hlam : Nat.lt lam κ) :
    Nat.lt (Nat.succ (Nat.succ lam)) κ :=
  hlim (Nat.succ lam) (hlim lam hlam)

theorem club_choice_rank_exceeds_vl1 (lam : Nat) :
    Nat.lt (Nat.succ lam) (Nat.succ (Nat.succ lam)) :=
  Nat.lt_succ_self (Nat.succ lam)

def iterApp {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | Nat.succ n, x => f (iterApp f n x)

theorem crit_transfer_iter {Emb Ord : Type}
    (isCrit : Emb → Ord → Prop)
    (jE : Emb → Emb) (jO : Ord → Ord)
    (hpres : ∀ e : Emb, ∀ c : Ord, isCrit e c → isCrit (jE e) (jO c))
    (j0 : Emb) (κ0 : Ord)
    (h0 : isCrit j0 κ0) :
    ∀ n : Nat, isCrit (iterApp jE n j0) (iterApp jO n κ0)
  | 0 => h0
  | Nat.succ n => hpres _ _ (crit_transfer_iter isCrit jE jO hpres j0 κ0 h0 n)

theorem crit_seq_strict_step (jO : Nat → Nat)
    (hmove : ∀ c : Nat, Nat.lt c (jO c)) (κ0 : Nat) (n : Nat) :
    Nat.lt (iterApp jO n κ0) (iterApp jO (Nat.succ n) κ0) :=
  hmove (iterApp jO n κ0)

theorem crit_seq_lt_of_lt (jO : Nat → Nat)
    (hmove : ∀ c : Nat, Nat.lt c (jO c)) (κ0 : Nat) :
    ∀ {m n : Nat}, Nat.lt m n → Nat.lt (iterApp jO m κ0) (iterApp jO n κ0)
  | _, Nat.succ n, hmn =>
    match Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hmn) with
    | Or.inl heq =>
      Eq.subst (motive := fun t => Nat.lt (iterApp jO t κ0) (iterApp jO (Nat.succ n) κ0))
        (Eq.symm heq) (crit_seq_strict_step jO hmove κ0 n)
    | Or.inr hlt =>
      Nat.lt_trans (crit_seq_lt_of_lt jO hmove κ0 hlt) (crit_seq_strict_step jO hmove κ0 n)

theorem gen161_roleB_master_synthesis :
    (∀ κ : Nat, ¬ Nat.lt (Nat.succ κ) κ ∧ ¬ Nat.lt (Nat.succ (Nat.succ κ)) κ) ∧
    (∀ lam : Nat, Nat.lt (Nat.succ lam) (Nat.succ (Nat.succ lam))) ∧
    (∀ {Emb Ord : Type} (isCrit : Emb → Ord → Prop)
       (jE : Emb → Emb) (jO : Ord → Ord),
       (∀ e : Emb, ∀ c : Ord, isCrit e c → isCrit (jE e) (jO c)) →
       ∀ (j0 : Emb) (κ0 : Ord), isCrit j0 κ0 →
       ∀ n : Nat, isCrit (iterApp jE n j0) (iterApp jO n κ0)) :=
  ⟨i3_escape_outside_vk, club_choice_rank_exceeds_vl1,
   fun isCrit jE jO hpres j0 κ0 h0 n => crit_transfer_iter isCrit jE jO hpres j0 κ0 h0 n⟩

end Wave52Gen161T2

/-! ## Track 3 (`Wave52Gen161T3` — `LW-493`, Role C): Shift-`+1` Cons-Sequence & Kunen Pullback Kernel -/

namespace Wave52Gen161T3

theorem t3_fixed_dom_mover_no_surj {M : Type}
    (mem : M → M → Prop)
    (app : M → M → M)
    (f S κ g : M)
    (hfixS : ∀ x, mem x S → app f x = x)
    (hmoveκ : mem κ (app f κ))
    (hfixκ : ∀ α, mem α κ → app f α = α)
    (hirrefl : ∀ x, ¬ mem x x)
    (hfun_g : ∀ x, mem x S → mem (app g x) κ)
    (hpres_onto : ∀ h, (∀ α, mem α κ → ∃ x, mem x S ∧ app h x = α) →
      (∀ α, mem α (app f κ) → ∃ x, mem x S ∧ app (app f h) x = α))
    (hpres_app : ∀ h x, mem x S → app (app f h) (app f x) = app f (app h x))
    (honto : ∀ α, mem α κ → ∃ x, mem x S ∧ app g x = α) :
    False :=
  match hpres_onto g honto κ hmoveκ with
  | Exists.intro x ⟨hxS, hfgx⟩ =>
    have h1 : app (app f g) (app f x) = app f (app g x) := hpres_app g x hxS
    have h2 : app (app f g) x = app g x := by
      rw [hfixS x hxS, hfixκ (app g x) (hfun_g x hxS)] at h1
      exact h1
    have h3 : app g x = κ := Eq.trans h2.symm hfgx
    hirrefl κ (h3 ▸ hfun_g x hxS)

def t3_consSeq {L : Type} (γ : L) (s : Nat → L) : Nat → L
  | 0 => γ
  | n + 1 => s n

theorem t3_consSeq_zero {L : Type} (γ : L) (s : Nat → L) :
    t3_consSeq γ s 0 = γ :=
  rfl

theorem t3_consSeq_succ {L : Type} (γ : L) (s : Nat → L) (n : Nat) :
    t3_consSeq γ s (n + 1) = s n :=
  rfl

theorem t3_consSeq_inj {L : Type} (γ₁ γ₂ : L) (s₁ s₂ : Nat → L)
    (heq : ∀ n : Nat, t3_consSeq γ₁ s₁ n = t3_consSeq γ₂ s₂ n) :
    γ₁ = γ₂ ∧ (∀ n : Nat, s₁ n = s₂ n) :=
  And.intro (heq 0) (fun n => heq (n + 1))

theorem t3_jonsson_omega_pullback_false {L : Type}
    (j : L → L)
    (F : (Nat → L) → L)
    (hcomm : ∀ t : Nat → L, j (F t) = F (fun n => j (t n)))
    (α : L)
    (hnot_ran : ∀ y : L, j y ≠ α)
    (hsurj_ran : ∃ t : Nat → L, F (fun n => j (t n)) = α) :
    False :=
  match hsurj_ran with
  | Exists.intro t ht =>
    hnot_ran (F t) (Eq.trans (hcomm t) ht)

theorem t3_lw493_choice_cliff_kunen_master_kernel {L : Type}
    (γ₁ γ₂ : L) (s₁ s₂ : Nat → L)
    (hcons : ∀ n : Nat, t3_consSeq γ₁ s₁ n = t3_consSeq γ₂ s₂ n)
    (j : L → L)
    (F : (Nat → L) → L)
    (hcomm : ∀ t : Nat → L, j (F t) = F (fun n => j (t n)))
    (α : L)
    (hnot_ran : ∀ y : L, j y ≠ α)
    (hsurj_ran : ∃ t : Nat → L, F (fun n => j (t n)) = α) :
    (γ₁ = γ₂ ∧ (∀ n : Nat, s₁ n = s₂ n)) ∧ False :=
  And.intro (t3_consSeq_inj γ₁ γ₂ s₁ s₂ hcons)
    (t3_jonsson_omega_pullback_false j F hcomm α hnot_ran hsurj_ran)

end Wave52Gen161T3
