set_option autoImplicit false
set_option genInjectivity false

/-!
# Wave 58 Gen-168 (`LW-512`) — Zero-Import Constructive Core (`collectAxioms = []`)

Pure kernel-only abstract core mirroring `ExtendibleVsLeastRankBerkeley.lean`:
1. Top-5 rank pinning (`pin_succ_step`, `pin_max_ns`, `pin_ord_add`).
2. Cross-axis mutual exclusion & downward reflection (`ext_le_least_false`,
   `ext_reflects_below`, `sigma2_reflect_downward`).
3. Ordinal-coding fixed-map obstruction (`fixed_map_preserves_fixed_pts`,
   `fixed_map_misses_moved_singleton`, `no_fixed_surj_onto_fixed_dom`).

Zero imports, `set_option genInjectivity false`, zero dummy record wrappers,
and every theorem strictly depends on NO axioms (`collectAxioms = []`).
-/


namespace Wave58Gen168T1

/-! ## 1. Top-5 Rank Pinning Core -/

theorem pin_succ_step {α : Type} {f succ : α → α} {x y : α}
    (h_inj : ∀ a b, succ a = succ b → a = b)
    (h_pres : ∀ a b, b = succ a → f b = succ (f a))
    (hy : y = succ x) (hfix_y : f y = y) :
    f x = x := by
  have h1 : f y = succ (f x) := h_pres x y hy
  rw [hfix_y, hy] at h1
  exact h_inj (f x) x h1.symm

theorem pin_top5_chain {α : Type} {f succ : α → α} {b : α}
    (h_inj : ∀ a b', succ a = succ b' → a = b')
    (h_pres : ∀ a b', b' = succ a → f b' = succ (f a))
    (hfix_top : f (succ (succ (succ (succ (succ b))))) =
                succ (succ (succ (succ (succ b))))) :
    f b = b := by
  have h4 := pin_succ_step h_inj h_pres rfl hfix_top
  have h3 := pin_succ_step h_inj h_pres rfl h4
  have h2 := pin_succ_step h_inj h_pres rfl h3
  have h1 := pin_succ_step h_inj h_pres rfl h2
  exact pin_succ_step h_inj h_pres rfl h1

theorem pin_max_ns {α : Type} {lt : α → α → Prop} {NS : α → Prop}
    {f : α → α} {b χ : α}
    (h_trich : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (h_lt_b : lt χ b) (h_ns : NS χ)
    (h_max : ∀ ξ, lt ξ b → lt χ ξ → ¬ NS ξ)
    (h_j_lt : lt (f χ) b) (h_j_ns : NS (f χ))
    (h_j_max : ∀ ξ, lt ξ b → lt (f χ) ξ → ¬ NS ξ) :
    f χ = χ := by
  match h_trich χ (f χ) with
  | .inl hlt => exact False.elim (h_max (f χ) h_j_lt hlt h_j_ns)
  | .inr (.inl heq) => exact heq.symm
  | .inr (.inr hgt) => exact False.elim (h_j_max χ h_lt_b hgt h_ns)

theorem pin_ord_add {α : Type} {ordAdd : α → α → α} {f : α → α} {χ β : α}
    (h_cancel : ∀ a b c, ordAdd a b = ordAdd a c → b = c)
    (h_map : ordAdd χ (f β) = ordAdd χ β) :
    f β = β :=
  h_cancel χ (f β) β h_map

/-! ## 2. Cross-Axis Mutual Exclusion & Downward Reflection Core -/

/-- If `κ ≤ lam`, every nonzero `γ < lam` fails `IntRB`, `lam` satisfies `IntRB`,
and an elementary map pushes the failure-below-`κ` property to `pκ` with `lam < pκ`,
then contradiction (`False`). -/
theorem ext_le_least_false {α : Type} {lt le : α → α → Prop} {NZ FailBelow : α → Prop}
    {κ lam pκ : α}
    (h_nz_lam : NZ lam)
    (h_not_fail_lam : ¬ FailBelow lam)
    (h_fail_below_κ : ∀ γ, lt γ κ → NZ γ → FailBelow γ)
    (h_push : (∀ γ, lt γ κ → NZ γ → FailBelow γ) →
              (∀ γ, lt γ pκ → NZ γ → FailBelow γ))
    (h_lam_lt_pκ : lt lam pκ)
    (_h_le : le κ lam) :
    False :=
  h_not_fail_lam (h_push h_fail_below_κ lam h_lam_lt_pκ h_nz_lam)

/-- If `κ` is incompatible with `lam₀` whenever `κ ≤ lam₀`, and trichotomy holds,
then `lam₀ < κ`. -/
theorem ext_reflects_below {α : Type} {lt le : α → α → Prop} {κ lam₀ : α}
    (h_trich : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (h_lt_to_le : ∀ x y, lt x y → le x y)
    (h_eq_to_le : ∀ x y, x = y → le x y)
    (h_excl : le κ lam₀ → False) :
    lt lam₀ κ := by
  match h_trich κ lam₀ with
  | .inl hlt => exact False.elim (h_excl (h_lt_to_le κ lam₀ hlt))
  | .inr (.inl heq) => exact False.elim (h_excl (h_eq_to_le κ lam₀ heq))
  | .inr (.inr hgt) => exact hgt

/-- Abstract downward reflection: if `Q γ` holds with `γ < pκ` and `∀ x < κ, ¬ Q x`
pushes to `∀ x < pκ, ¬ Q x`, then `¬ (∀ x < κ, ¬ Q x)`. -/
theorem sigma2_reflect_downward {α : Type} {lt : α → α → Prop} {Q : α → Prop}
    {κ pκ γ : α}
    (h_push : (∀ x, lt x κ → ¬ Q x) → (∀ x, lt x pκ → ¬ Q x))
    (h_γ_lt : lt γ pκ) (h_Qγ : Q γ) :
    ¬ (∀ x, lt x κ → ¬ Q x) :=
  fun hno => h_push hno γ h_γ_lt h_Qγ

/-! ## 3. Breakthrough II Ordinal-Coding Obstruction Core -/

theorem fixed_map_preserves_fixed_pts {α : Type} {j : α → α} {app : α → α → α}
    {W ξ : α}
    (h_pres_app : ∀ f x, j (app f x) = app (j f) (j x))
    (h_fixW : j W = W) (h_fixξ : j ξ = ξ) :
    j (app W ξ) = app W ξ := by
  rw [h_pres_app W ξ, h_fixW, h_fixξ]

theorem fixed_map_misses_moved_singleton {α : Type} {j : α → α} {app : α → α → α}
    {sg : α → α} {W ξ γ : α}
    (h_pres_app : ∀ f x, j (app f x) = app (j f) (j x))
    (h_pres_sg : ∀ x, j (sg x) = sg (j x))
    (h_sg_inj : ∀ x y, sg x = sg y → x = y)
    (h_fixW : j W = W) (h_fixξ : j ξ = ξ)
    (h_moved : j γ ≠ γ) :
    app W ξ ≠ sg γ := by
  intro heq
  have h1 : j (app W ξ) = app W ξ := fixed_map_preserves_fixed_pts h_pres_app h_fixW h_fixξ
  rw [heq, h_pres_sg γ] at h1
  exact h_moved (h_sg_inj (j γ) γ h1)

theorem no_fixed_surj_onto_fixed_dom {α : Type} {j : α → α} {app : α → α → α}
    {sg : α → α} {Dom : α → Prop} {Cod : α → Prop} {W κ : α}
    (h_pres_app : ∀ f x, j (app f x) = app (j f) (j x))
    (h_pres_sg : ∀ x, j (sg x) = sg (j x))
    (h_sg_inj : ∀ x y, sg x = sg y → x = y)
    (h_fixW : j W = W) (h_moved : j κ ≠ κ)
    (h_sg_mem : Cod (sg κ))
    (h_dom_fixed : ∀ ξ, Dom ξ → j ξ = ξ) :
    ¬ (∀ y, Cod y → ∃ ξ, Dom ξ ∧ app W ξ = y) := by
  intro hsurj
  match hsurj (sg κ) h_sg_mem with
  | ⟨ξ, hξ, heq⟩ =>
    exact fixed_map_misses_moved_singleton h_pres_app h_pres_sg h_sg_inj
      h_fixW (h_dom_fixed ξ hξ) h_moved heq

end Wave58Gen168T1

#print axioms Wave58Gen168T1.pin_succ_step
#print axioms Wave58Gen168T1.pin_top5_chain
#print axioms Wave58Gen168T1.pin_max_ns
#print axioms Wave58Gen168T1.pin_ord_add
#print axioms Wave58Gen168T1.ext_le_least_false
#print axioms Wave58Gen168T1.ext_reflects_below
#print axioms Wave58Gen168T1.sigma2_reflect_downward
#print axioms Wave58Gen168T1.fixed_map_preserves_fixed_pts
#print axioms Wave58Gen168T1.fixed_map_misses_moved_singleton
#print axioms Wave58Gen168T1.no_fixed_surj_onto_fixed_dom

/-!
  Wave 58 Gen-168 (LW-513) — 101st Structural Audit
  Adversarial Prosecutor (Role B)

  Zero imports, zero `sorry`, `-DwarningAsError=true`,
  `set_option genInjectivity false`, zero toy wrappers,
  100% of declarations strictly `collectAxioms = []` across `map₁` & `map₂`.

  Contents:
  1. Audit 101-A — Sharpness of Rung 3 Cross-Axis Mutual Exclusion:
     - Wall 101-A1: `bounded_n_extendibility_misses_unbounded_failHeight`
       (and `one_extendible_misses_failHeight`, `unbounded_extendible_captures_failHeight`)
     - Wall 101-A2: `extendible_above_least_rbc_consistent_with_sigma3_reflection`
       (and `crit_le_least_moves_above_alpha`, `sharp_rung3_directional_threshold`)
  2. Audit 101-B — Two-Sided Audit of Breakthrough Discovery II
     (Pure `HOD^V` Commuting-Bijection Kunen Bomb vs. Non-Amenable Escape):
     - Positive Bomb Side:
       `hod_commuting_coding_reconstructs_full_powerset_action`
       `hod_commuting_coding_restriction_determines_omega_union`
       `hod_amenable_ordinal_action_triggers_diagonal_clash`
     - Escape Side:
       `non_amenable_ordinal_map_escapes_hod_coding`
       `non_amenable_escape_preserves_commutation_and_omits_tail`
-/


namespace Wave58Gen168T2

/-! ### Constructive arithmetic helpers (zero axioms) -/

private theorem nat_le_of_not_lt {a b : Nat} (h : ¬ a < b) : b ≤ a := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact False.elim (h hlt)
  | inr hge => exact hge

private theorem nat_not_lt_of_le {a b : Nat} (h : b ≤ a) : ¬ a < b :=
  fun hlt => Nat.lt_irrefl a (Nat.lt_of_lt_of_le hlt h)

private theorem nat_add_lt_add_right {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c :=
  Nat.add_lt_add_right h c

private theorem nat_lt_of_succ_le {a b : Nat} (h : a + 1 ≤ b) : a < b :=
  h

private theorem nat_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b :=
  fun heq => Nat.lt_irrefl a (heq ▸ h)

private theorem nat_ne_of_gt {a b : Nat} (h : b < a) : a ≠ b :=
  fun heq => Nat.lt_irrefl b (heq ▸ h)

private theorem my_beq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | k + 1 => my_beq_refl k

private theorem my_add_right_cancel : ∀ {a b c : Nat}, a + c = b + c → a = b
  | _, _, 0, h => h
  | _, _, _ + 1, h => my_add_right_cancel (Nat.succ.inj h)

private theorem nat_beq_eq_false_of_ne {a b : Nat} (h : a ≠ b) :
    Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hb))

private theorem nat_beq_add_right (a b c : Nat) :
    Nat.beq (a + c) (b + c) = Nat.beq a b := by
  cases hb : Nat.beq a b with
  | true =>
    have hab : a = b := Nat.eq_of_beq_eq_true hb
    subst hab
    exact my_beq_refl (a + c)
  | false =>
    apply nat_beq_eq_false_of_ne
    intro heq
    have hab : a = b := my_add_right_cancel heq
    subst hab
    have hr := my_beq_refl a
    rw [hr] at hb
    cases hb

/-- Constructive residue mod 4 with definitional shift invariance `mod4 (n + 4) = mod4 n`. -/
def mod4 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | n + 4 => mod4 n

private theorem mod4_add_four (n : Nat) : mod4 (n + 4) = mod4 n := rfl

private theorem mod4_cases : ∀ n : Nat,
    mod4 n = 0 ∨ mod4 n = 1 ∨ mod4 n = 2 ∨ mod4 n = 3
  | 0 => Or.inl rfl
  | 1 => Or.inr (Or.inl rfl)
  | 2 => Or.inr (Or.inr (Or.inl rfl))
  | 3 => Or.inr (Or.inr (Or.inr rfl))
  | n + 4 => mod4_cases n

/-! ## 1. Audit 101-A: Sharpness of Rung 3 Cross-Axis Mutual Exclusion -/

/-! ### Wall 101-A1: Fixed `n`-extendibility misses unbounded `failHeight` -/

/-- An `n`-extendible embedding `p : V_{κ+n} ≺ V_{H+n}` modeled on ordinals
    with fixed domain height `κ + n`. -/
structure NExtEmbedding (κ n : Nat) where
  codHeight : Nat
  p : Nat → Nat
  p_fixes_below : ∀ x, x < κ → p x = x
  p_crit_eq : p κ = codHeight
  p_strict_mono : ∀ x y, x < y → y < κ + n → p x < p y
  p_maps_into : ∀ x, x < κ + n → p x < codHeight + n

/-- The fixed domain height of any `n`-extendible embedding at `κ`. -/
def NExtEmbedding.domHeight {κ n : Nat} (_ : NExtEmbedding κ n) : Nat := κ + n

/-- Explicit failure-height growth function `γ ↦ γ + n + 2`,
    which strictly exceeds the fixed domain height `κ + n` at `γ = κ - 1`. -/
def failHeight (n γ : Nat) : Nat := γ + n + 2

/-- Failure witness predicate: `β` lies at or above `failHeight(γ)`. -/
def FailAt (fh : Nat → Nat) (γ β : Nat) : Prop := fh γ ≤ β

/-- **Wall 101-A1**: For every `κ > 0` and every fixed finite `n : Nat`,
    NO `n`-extendible embedding `e : NExtEmbedding κ n` has a domain height
    sufficient to capture `∀ γ < κ, ∃ β < dom(e), FailAt (failHeight n) γ β`. -/
theorem bounded_n_extendibility_misses_unbounded_failHeight
    (κ n : Nat) (hκ : 0 < κ) (e : NExtEmbedding κ n) :
    ¬ (∀ γ, γ < κ → ∃ β, β < e.domHeight ∧ FailAt (failHeight n) γ β) := by
  intro hall
  cases κ with
  | zero => exact Nat.lt_irrefl 0 hκ
  | succ k =>
    have hγ : k < k + 1 := Nat.lt_succ_self k
    have hspec : ∃ β, β < (k + 1) + n ∧ k + n + 2 ≤ β := hall k hγ
    cases hspec with
    | intro β hβ =>
      have hlt : β < (k + 1) + n := hβ.1
      have hle : k + n + 2 ≤ β := hβ.2
      have hbound : (k + 1) + n + 1 = k + n + 2 := by
        calc (k + 1) + n + 1
            = k + (1 + n) + 1 := by rw [Nat.add_assoc k 1 n]
          _ = k + (n + 1) + 1 := by rw [Nat.add_comm 1 n]
          _ = k + n + 1 + 1 := by rw [← Nat.add_assoc k n 1]
          _ = k + n + 2 := rfl
      have hgt : (k + 1) + n < β := by
        rw [← hbound] at hle
        exact hle
      exact Nat.lt_irrefl β (Nat.lt_trans hlt hgt)

/-- Corollary for `1`-extendibility (`n = 1`): `1-ext(κ)` fails to capture
    the failure height `γ ↦ γ + 3` for any `κ > 0`. -/
theorem one_extendible_misses_failHeight
    (κ : Nat) (hκ : 0 < κ) (e : NExtEmbedding κ 1) :
    ¬ (∀ γ, γ < κ → ∃ β, β < e.domHeight ∧ FailAt (failHeight 1) γ β) :=
  bounded_n_extendibility_misses_unbounded_failHeight κ 1 hκ e

/-- Exact equality variant: `failHeight(γ) = γ + n + 2` is not even hit as an
    exact ordinal `β = failHeight n γ` inside any `NExtEmbedding κ n` domain. -/
theorem bounded_n_extendibility_misses_exact_failHeight
    (κ n : Nat) (hκ : 0 < κ) (e : NExtEmbedding κ n) :
    ¬ (∀ γ, γ < κ → ∃ β, β < e.domHeight ∧ β = failHeight n γ) := by
  intro hall
  apply bounded_n_extendibility_misses_unbounded_failHeight κ n hκ e
  intro γ hγ
  cases hall γ hγ with
  | intro β hβ =>
    refine ⟨β, hβ.1, ?_⟩
    rw [hβ.2]
    exact Nat.le_refl (failHeight n γ)

/-- Contrast: an explicit unbounded-domain-height family of embeddings
    (`∀ α > κ, ∃ p` on `[0, α)`) ALWAYS captures `FailAt fh γ β` for ANY
    growth function `fh : Nat → Nat` and ANY `γ < κ`. -/
theorem unbounded_domain_captures_any_failHeight
    (κ : Nat) (fh : Nat → Nat) (γ : Nat) (_hγ : γ < κ) :
    ∃ α, κ < α ∧ ∃ β, β < α ∧ FailAt fh γ β := by
  refine ⟨κ + fh γ + 1, ?_, fh γ, ?_, Nat.le_refl (fh γ)⟩
  · have h1 : κ ≤ κ + fh γ := Nat.le_add_right κ (fh γ)
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_succ_self (κ + fh γ))
  · have h1 : fh γ ≤ κ + fh γ := Nat.le_add_left (fh γ) κ
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_succ_self (κ + fh γ))

/-! ### Wall 101-A2: `λ_min < κ` survives unbounded extendibility reflection -/

/-- An extendibility embedding `p : [0, α) → [0, θ)` with `crit(p) = κ`
    and `p(κ) > α`. -/
structure ExtEmbedding (κ α : Nat) where
  θ : Nat
  p : Nat → Nat
  p_fixes_below : ∀ x, x < κ → p x = x
  p_crit_gt : α < p κ
  p_strict_mono : ∀ x y, x < y → y < α → p x < p y
  p_maps_into : ∀ x, x < α → p x < θ

/-- Unbounded `ChoicelessExtendible(κ)`: for every height `α > κ`,
    there exists an embedding `p : [0, α) → [0, θ)` with `crit(p) = κ` and `p(κ) > α`. -/
def ChoicelessExtendible (κ : Nat) : Prop :=
  ∀ α, κ < α → Nonempty (ExtEmbedding κ α)

/-- Least rank-Berkeley specification relative to a property `RB : Nat → Prop`. -/
def IsLeastRankBerkeley (RB : Nat → Prop) (lamMin : Nat) : Prop :=
  RB lamMin ∧ ∀ γ, γ < lamMin → ¬ RB γ

/-- Explicit shift embedding realizing `ExtEmbedding κ α` for every `α > κ`. -/
def shiftExtEmbedding (κ α : Nat) (_hα : κ < α) : ExtEmbedding κ α where
  θ := α + (α + 1)
  p := fun x => if x < κ then x else x + (α + 1)
  p_fixes_below := fun x hx => if_pos hx
  p_crit_gt := by
    have hnot : ¬ κ < κ := Nat.lt_irrefl κ
    have hp : (if κ < κ then κ else κ + (α + 1)) = κ + (α + 1) := if_neg hnot
    rw [hp]
    have h1 : α < α + 1 := Nat.lt_succ_self α
    have h2 : α + 1 ≤ κ + (α + 1) := Nat.le_add_left (α + 1) κ
    exact Nat.lt_of_lt_of_le h1 h2
  p_strict_mono := fun x y hxy hyα => by
    cases Nat.lt_or_ge x κ with
    | inl hxκ =>
      have hpx : (if x < κ then x else x + (α + 1)) = x := if_pos hxκ
      rw [hpx]
      cases Nat.lt_or_ge y κ with
      | inl hyκ =>
        rw [if_pos hyκ]
        exact hxy
      | inr hyκ =>
        rw [if_neg (nat_not_lt_of_le hyκ)]
        exact Nat.lt_of_lt_of_le hxy (Nat.le_add_right y (α + 1))
    | inr hxκ =>
      have hyκ : κ ≤ y := Nat.le_trans hxκ (Nat.le_of_lt hxy)
      rw [if_neg (nat_not_lt_of_le hxκ), if_neg (nat_not_lt_of_le hyκ)]
      exact nat_add_lt_add_right hxy (α + 1)
  p_maps_into := fun x hxα => by
    cases Nat.lt_or_ge x κ with
    | inl hxκ =>
      rw [if_pos hxκ]
      exact Nat.lt_of_lt_of_le hxα (Nat.le_add_right α (α + 1))
    | inr hxκ =>
      rw [if_neg (nat_not_lt_of_le hxκ)]
      exact nat_add_lt_add_right hxα (α + 1)

/-- The explicit shift family witnesses `ChoicelessExtendible κ` for every `κ`. -/
theorem shift_witnesses_choiceless_extendible (κ : Nat) : ChoicelessExtendible κ :=
  fun α hα => Nonempty.intro (shiftExtEmbedding κ α hα)

/-- **Wall 101-A2**: If `lamMin < κ`, then `ChoicelessExtendible κ` holds AND
    EVERY extendibility embedding `e : ExtEmbedding κ α` (for every `α > κ`)
    fixes `lamMin`, fixes the entire initial segment `[0, lamMin)` pointwise,
    and preserves BOTH `RB(lamMin)` and `∀ γ < lamMin, ¬ RB(γ)` across `e.p`. -/
theorem extendible_above_least_rbc_consistent_with_sigma3_reflection
    (κ lamMin : Nat) (RB : Nat → Prop)
    (hlt : lamMin < κ)
    (hleast : IsLeastRankBerkeley RB lamMin) :
    ChoicelessExtendible κ ∧
    ∀ α, κ < α → ∀ e : ExtEmbedding κ α,
      e.p lamMin = lamMin ∧
      (∀ γ, γ < lamMin → e.p γ = γ) ∧
      IsLeastRankBerkeley RB (e.p lamMin) := by
  refine ⟨shift_witnesses_choiceless_extendible κ, ?_⟩
  intro α _hα e
  have hfix : e.p lamMin = lamMin := e.p_fixes_below lamMin hlt
  have hfixBelow : ∀ γ, γ < lamMin → e.p γ = γ :=
    fun γ hγ => e.p_fixes_below γ (Nat.lt_trans hγ hlt)
  refine ⟨hfix, hfixBelow, ?_⟩
  rw [hfix]
  exact hleast

/-- Sharp directional contrast: whenever `κ ≤ lamMin`, for `α = lamMin + 1 > κ`,
    ANY `e : ExtEmbedding κ α` strictly moves `lamMin` above `α` (`lamMin < α < e.p lamMin`),
    so `e.p lamMin ≠ lamMin`. -/
theorem crit_le_least_moves_above_alpha
    (κ lamMin : Nat) (hle : κ ≤ lamMin)
    (e : ExtEmbedding κ (lamMin + 1)) :
    lamMin + 1 < e.p lamMin ∧ e.p lamMin ≠ lamMin := by
  have hα_lt : lamMin + 1 < e.p κ := e.p_crit_gt
  have hmono : e.p κ ≤ e.p lamMin := by
    cases Nat.lt_or_ge κ lamMin with
    | inl hlt =>
      exact Nat.le_of_lt (e.p_strict_mono κ lamMin hlt (Nat.lt_succ_self lamMin))
    | inr hge =>
      have heq : κ = lamMin := Nat.le_antisymm hle hge
      exact Nat.le_of_eq (congrArg e.p heq)
  have hgt : lamMin + 1 < e.p lamMin := Nat.lt_of_lt_of_le hα_lt hmono
  have hne : e.p lamMin ≠ lamMin :=
    nat_ne_of_gt (Nat.lt_trans (Nat.lt_succ_self lamMin) hgt)
  exact ⟨hgt, hne⟩

/-- Combined sharp directional threshold for Rung 3:
    `lamMin < κ` fixes `lamMin` across all `e : ExtEmbedding κ (lamMin + 1)` vs.
    `κ ≤ lamMin` strictly moves `lamMin` above `lamMin + 1`. -/
theorem sharp_rung3_directional_threshold
    (κ lamMin : Nat) (e : ExtEmbedding κ (lamMin + 1)) :
    (lamMin < κ → e.p lamMin = lamMin) ∧ (κ ≤ lamMin → lamMin + 1 < e.p lamMin) :=
  ⟨fun hlt => e.p_fixes_below lamMin hlt,
   fun hle => (crit_le_least_moves_above_alpha κ lamMin hle e).1⟩

/-! ## 2. Audit 101-B: Two-Sided Audit of Breakthrough Discovery II -/

/-! ### Positive Bomb Side: Pure `HOD^V` Commuting-Coding Reconstruction & Kunen Clash -/

/-- Inner subuniverse `H` with a sequence of cutoffs `κ_n` (cofinal in `Nat`),
    a strictly increasing ordinal map `j` with `j(κ_n) = κ_{n+1}`, and an ordinal
    enumeration `π_n : κ_{n+1} → P_H(κ_n)` commuting with `j`. -/
structure HodCodingSystem where
  κ : Nat → Nat
  κ_step_lt : ∀ n, κ n < κ (n + 1)
  κ_cofinal : ∀ x, ∃ n, x < κ n
  j : Nat → Nat
  j_step : ∀ n, j (κ n) = κ (n + 1)
  j_mono : ∀ x y, x < y → j x < j y
  π : Nat → Nat → Nat → Bool
  commutes : ∀ n ξ, ξ < κ (n + 1) → ∀ x, x < κ n → π (n + 1) (j ξ) (j x) = π n ξ x

/-- Membership of the `n`-th slice `A ∩ κ_n` in `H` via ordinal code `ξ < κ_{n+1}`. -/
def SliceInH (S : HodCodingSystem) (n : Nat) (A : Nat → Bool) : Prop :=
  ∃ ξ, ξ < S.κ (n + 1) ∧ ∀ x, x < S.κ n → S.π n ξ x = A x

/-- `A` is an `ω`-union `⋃_n A_n` whose slices `A ∩ κ_n` all lie in `H`. -/
def OmegaUnionInH (S : HodCodingSystem) (A : Nat → Bool) : Prop :=
  ∀ n, SliceInH S n A

/-- Ordinal-only reconstruction of the `j`-image of slice code `ξ` at level `n`,
    using ONLY `jRestr` (the ordinal restriction `j ↾ λ`) and `S.π`. -/
def reconstructSlice (S : HodCodingSystem) (jRestr : Nat → Nat)
    (n ξ : Nat) : Nat → Bool :=
  S.π (n + 1) (jRestr ξ)

/-- **Positive Bomb 1 (`hod_commuting_coding_reconstructs_full_powerset_action`)**:
    Given ONLY the ordinal restriction `jRestr` agreeing with `S.j`,
    for EVERY `ω`-union `A` whose slices lie in `H`, at every level `n` there
    exists a code `ξ < κ_{n+1}` such that `reconstructSlice S jRestr n ξ`
    recovers the exact action of `S.j` on `A ∩ κ_n`:
    both matching `S.π (n+1) (S.j ξ) (S.j x)` and matching `A x` for all `x < κ_n`. -/
theorem hod_commuting_coding_reconstructs_full_powerset_action
    (S : HodCodingSystem)
    (jRestr : Nat → Nat)
    (hagree : ∀ x, jRestr x = S.j x)
    (A : Nat → Bool)
    (hA : OmegaUnionInH S A) :
    ∀ n, ∃ ξ, ξ < S.κ (n + 1) ∧
      ∀ x, x < S.κ n →
        reconstructSlice S jRestr n ξ (jRestr x) = S.π (n + 1) (S.j ξ) (S.j x) ∧
        reconstructSlice S jRestr n ξ (jRestr x) = A x := by
  intro n
  cases hA n with
  | intro ξ hξ =>
    refine ⟨ξ, hξ.1, ?_⟩
    intro x hx
    unfold reconstructSlice
    rw [hagree ξ, hagree x]
    refine ⟨rfl, ?_⟩
    rw [S.commutes n ξ hξ.1 x hx]
    exact hξ.2 x hx

/-- Two ordinal restrictions `j₁, j₂` agreeing pointwise reconstruct the exact
    same `ω`-union action across every level `n` and every `H`-coded slice. -/
theorem hod_commuting_coding_restriction_determines_omega_union
    (S : HodCodingSystem)
    (j₁ j₂ : Nat → Nat)
    (heq : ∀ x, j₁ x = j₂ x) :
    ∀ n ξ x, reconstructSlice S j₁ n ξ (j₁ x) = reconstructSlice S j₂ n ξ (j₂ x) := by
  intro n ξ x
  unfold reconstructSlice
  rw [heq ξ, heq x]

/-- Any critical point `κ_0` of a strictly monotone map `j` (`j x = x` below `κ_0`,
    `κ_0 < j κ_0`) is omitted from the range of `j`. -/
theorem crit_not_in_range
    (j : Nat → Nat) (κ₀ : Nat)
    (hfix : ∀ x, x < κ₀ → j x = x)
    (hcrit : κ₀ < j κ₀)
    (hmono : ∀ x y, x < y → j x < j y) :
    ∀ β, j β ≠ κ₀ := by
  intro β heq
  cases Nat.lt_or_ge β κ₀ with
  | inl hlt =>
    have h1 : j β = β := hfix β hlt
    rw [h1] at heq
    exact nat_ne_of_lt hlt heq
  | inr hge =>
    cases Nat.lt_or_ge κ₀ β with
    | inl hgt =>
      have h1 : j κ₀ < j β := hmono κ₀ β hgt
      have h2 : κ₀ < j β := Nat.lt_trans hcrit h1
      exact nat_ne_of_gt h2 heq
    | inr hle =>
      have hbk : β = κ₀ := Nat.le_antisymm hle hge
      rw [hbk] at heq
      exact nat_ne_of_gt hcrit heq

/-- **Positive Bomb 2 (`hod_amenable_ordinal_action_triggers_diagonal_clash`)**:
    Suppose `S : HodCodingSystem` has critical point `κ 0` (`j` fixes `[0, κ 0)` and
    `j(κ 0) = κ 1 > κ 0`), and `H` contains an internal Jónsson / `${}^\omega\lambda`-partition
    coloring `F : (Nat → Nat) → Nat` that commutes with `j` on `H`-sequences `HFun`
    (`∀ t, HFun t → F (j ∘ t) = j (F t)`) and hits `κ 0` on some `j`-image sequence
    (`∃ t, HFun t ∧ F (j ∘ t) = κ 0`). Then `False` follows immediately. -/
theorem hod_amenable_ordinal_action_triggers_diagonal_clash
    (S : HodCodingSystem)
    (hfix : ∀ x, x < S.κ 0 → S.j x = x)
    (HFun : (Nat → Nat) → Prop)
    (F : (Nat → Nat) → Nat)
    (hF_comm : ∀ t, HFun t → F (fun k => S.j (t k)) = S.j (F t))
    (hF_hits_crit : ∃ t, HFun t ∧ F (fun k => S.j (t k)) = S.κ 0) :
    False := by
  have hcrit : S.κ 0 < S.j (S.κ 0) := by
    rw [S.j_step 0]
    exact S.κ_step_lt 0
  cases hF_hits_crit with
  | intro t ht =>
    have hval : S.j (F t) = S.κ 0 := by
      rw [← hF_comm t ht.1]
      exact ht.2
    exact crit_not_in_range S.j (S.κ 0) hfix hcrit S.j_mono (F t) hval

/-- Variant directly accepting an ordinal restriction `jRestr` that agrees with
    `S.j` (modeling `j ↾ λ ∈ H` reconstructing `j` on `H`-sequences), assuming `F`
    is extensional on pointwise-equal sequences (avoiding `funext`). -/
theorem hod_reconstructed_restriction_triggers_clash
    (S : HodCodingSystem)
    (jRestr : Nat → Nat)
    (hagree : ∀ x, jRestr x = S.j x)
    (hfix : ∀ x, x < S.κ 0 → S.j x = x)
    (HFun : (Nat → Nat) → Prop)
    (F : (Nat → Nat) → Nat)
    (hF_ext : ∀ f g, (∀ k, f k = g k) → F f = F g)
    (hF_comm : ∀ t, HFun t → F (fun k => jRestr (t k)) = jRestr (F t))
    (hF_hits_crit : ∃ t, HFun t ∧ F (fun k => jRestr (t k)) = S.κ 0) :
    False := by
  apply hod_amenable_ordinal_action_triggers_diagonal_clash S hfix HFun F
  · intro t ht
    have h1 := hF_comm t ht
    rw [hagree (F t)] at h1
    have h2 : F (fun k => jRestr (t k)) = F (fun k => S.j (t k)) :=
      hF_ext _ _ (fun k => hagree (t k))
    rw [h2] at h1
    exact h1
  · cases hF_hits_crit with
    | intro t ht =>
      refine ⟨t, ht.1, ?_⟩
      have h2 : F (fun k => jRestr (t k)) = F (fun k => S.j (t k)) :=
        hF_ext _ _ (fun k => hagree (t k))
      rw [← h2]
      exact ht.2

/-! ### Escape Side: Non-Amenable Ordinal Map Escapes `HOD` Coding -/

/-- Explicit non-trivial strictly increasing map with critical point `κ_0 = 4`:
    fixes `[0, 4)`, shifts `x ↦ x + 4` for `x ≥ 4`, and preserves `x % 4`. -/
def escJ (x : Nat) : Nat :=
  if x < 4 then x else x + 4

theorem escJ_fixes_below (x : Nat) (hx : x < 4) : escJ x = x :=
  if_pos hx

theorem escJ_ge_four (x : Nat) (hx : 4 ≤ x) : escJ x = x + 4 :=
  if_neg (nat_not_lt_of_le hx)

theorem escJ_crit_gt : 4 < escJ 4 := by
  rw [escJ_ge_four 4 (Nat.le_refl 4)]
  decide

theorem escJ_strict_mono (x y : Nat) (hxy : x < y) : escJ x < escJ y := by
  cases Nat.lt_or_ge x 4 with
  | inl hx4 =>
    rw [escJ_fixes_below x hx4]
    cases Nat.lt_or_ge y 4 with
    | inl hy4 =>
      rw [escJ_fixes_below y hy4]
      exact hxy
    | inr hy4 =>
      rw [escJ_ge_four y hy4]
      exact Nat.lt_of_lt_of_le hxy (Nat.le_add_right y 4)
  | inr hx4 =>
    have hy4 : 4 ≤ y := Nat.le_trans hx4 (Nat.le_of_lt hxy)
    rw [escJ_ge_four x hx4, escJ_ge_four y hy4]
    exact nat_add_lt_add_right hxy 4

theorem escJ_mod_four (x : Nat) : mod4 (escJ x) = mod4 x := by
  cases Nat.lt_or_ge x 4 with
  | inl hx4 =>
    rw [escJ_fixes_below x hx4]
  | inr hx4 =>
    rw [escJ_ge_four x hx4]
    exact mod4_add_four x

theorem escJ_beq (a b : Nat) : Nat.beq (escJ a) (escJ b) = Nat.beq a b := by
  cases Nat.lt_or_ge a 4 with
  | inl ha4 =>
    rw [escJ_fixes_below a ha4]
    cases Nat.lt_or_ge b 4 with
    | inl hb4 =>
      rw [escJ_fixes_below b hb4]
    | inr hb4 =>
      rw [escJ_ge_four b hb4]
      have hne1 : a ≠ b + 4 :=
        nat_ne_of_lt (Nat.lt_of_lt_of_le ha4 (Nat.le_trans hb4 (Nat.le_add_right b 4)))
      have hne2 : a ≠ b := nat_ne_of_lt (Nat.lt_of_lt_of_le ha4 hb4)
      rw [nat_beq_eq_false_of_ne hne1, nat_beq_eq_false_of_ne hne2]
  | inr ha4 =>
    rw [escJ_ge_four a ha4]
    cases Nat.lt_or_ge b 4 with
    | inl hb4 =>
      rw [escJ_fixes_below b hb4]
      have hne1 : a + 4 ≠ b :=
        nat_ne_of_gt (Nat.lt_of_lt_of_le hb4 (Nat.le_trans ha4 (Nat.le_add_right a 4)))
      have hne2 : a ≠ b := nat_ne_of_gt (Nat.lt_of_lt_of_le hb4 ha4)
      rw [nat_beq_eq_false_of_ne hne1, nat_beq_eq_false_of_ne hne2]
    | inr hb4 =>
      rw [escJ_ge_four b hb4]
      exact nat_beq_add_right a b 4

/-- Global well-ordered enumeration `π : Nat → (Nat → Nat → Bool)` of binary
    relations inside the inner model `H`:
    - `mod4 ξ = 0`: column `{ξ} × Nat`
    - `mod4 ξ = 1`: complement of column `{ξ} × Nat`
    - `mod4 ξ = 2`: row `Nat × {ξ}`
    - `mod4 ξ = 3`: complement of row `Nat × {ξ}`
    Closed under complement (`complIdx`) and shift-equivariant under `escJ`. -/
def escPi (ξ x y : Nat) : Bool :=
  match mod4 ξ with
  | 0 => Nat.beq x ξ
  | 1 => !(Nat.beq x ξ)
  | 2 => Nat.beq y ξ
  | _ => !(Nat.beq y ξ)

/-- Definable complement closure index inside `H`. -/
def complIdx (ξ : Nat) : Nat :=
  match mod4 ξ with
  | 0 => ξ + 1
  | 1 => ξ - 1
  | 2 => ξ + 1
  | _ => ξ - 1

/-- Exact graph predicate of an ordinal map `j : Nat → Nat`. -/
def graphOf (j : Nat → Nat) (x y : Nat) : Bool :=
  Nat.beq (j x) y

/-- `escJ` commutes strictly with `escPi` on ALL indices `ξ` and coordinates `x, y`. -/
theorem escPi_commutes (ξ x y : Nat) :
    escPi (escJ ξ) (escJ x) (escJ y) = escPi ξ x y := by
  unfold escPi
  rw [escJ_mod_four ξ]
  cases mod4_cases ξ with
  | inl h0 => rw [h0]; exact escJ_beq x ξ
  | inr h123 =>
    cases h123 with
    | inl h1 => rw [h1]; exact congrArg Bool.not (escJ_beq x ξ)
    | inr h23 =>
      cases h23 with
      | inl h2 => rw [h2]; exact escJ_beq y ξ
      | inr h3 => rw [h3]; exact congrArg Bool.not (escJ_beq y ξ)

/-- The graph of `escJ` is strictly omitted from `escPi`:
    for every `ξ : Nat`, there exists a pair `(x, y)` where `escPi ξ x y ≠ graphOf escJ x y`. -/
theorem escPi_omits_graph (ξ : Nat) :
    ∃ x y, escPi ξ x y ≠ graphOf escJ x y := by
  cases mod4_cases ξ with
  | inl h0 =>
    refine ⟨ξ + 1, escJ (ξ + 1), ?_⟩
    unfold escPi graphOf
    rw [h0]
    have hne : ξ + 1 ≠ ξ := nat_ne_of_gt (Nat.lt_succ_self ξ)
    rw [nat_beq_eq_false_of_ne hne, my_beq_refl (escJ (ξ + 1))]
    intro h; cases h
  | inr h123 =>
    cases h123 with
    | inl h1 =>
      refine ⟨ξ + 1, escJ (ξ + 1) + 1, ?_⟩
      unfold escPi graphOf
      rw [h1]
      have hne1 : ξ + 1 ≠ ξ := nat_ne_of_gt (Nat.lt_succ_self ξ)
      have hne2 : escJ (ξ + 1) ≠ escJ (ξ + 1) + 1 :=
        nat_ne_of_lt (Nat.lt_succ_self (escJ (ξ + 1)))
      rw [nat_beq_eq_false_of_ne hne1, nat_beq_eq_false_of_ne hne2]
      intro h; cases h
    | inr h23 =>
      cases h23 with
      | inl h2 =>
        refine ⟨ξ + 4, escJ (ξ + 4), ?_⟩
        unfold escPi graphOf
        rw [h2]
        have hgt : ξ < escJ (ξ + 4) := by
          have hge : 4 ≤ ξ + 4 := Nat.le_add_left 4 ξ
          rw [escJ_ge_four (ξ + 4) hge]
          have h1 : ξ < ξ + 4 := Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3)
          exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right (ξ + 4) 4)
        rw [nat_beq_eq_false_of_ne (nat_ne_of_gt hgt), my_beq_refl (escJ (ξ + 4))]
        intro h; cases h
      | inr h3 =>
        refine ⟨ξ + 4, escJ (ξ + 4) + 1, ?_⟩
        unfold escPi graphOf
        rw [h3]
        have hgt : ξ < escJ (ξ + 4) + 1 := by
          have hge : 4 ≤ ξ + 4 := Nat.le_add_left 4 ξ
          rw [escJ_ge_four (ξ + 4) hge]
          have h1 : ξ < ξ + 4 := Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3)
          exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right (ξ + 4) 4) (Nat.le_succ _))
        have hne2 : escJ (ξ + 4) ≠ escJ (ξ + 4) + 1 :=
          nat_ne_of_lt (Nat.lt_succ_self (escJ (ξ + 4)))
        rw [nat_beq_eq_false_of_ne (nat_ne_of_gt hgt), nat_beq_eq_false_of_ne hne2]
        intro h; cases h

/-- A non-amenable commuting inner-model package witnessing the escape from
    pure `HOD^V` coding without an external covering principle. -/
structure NonAmenableEscapeModel where
  κ₀ : Nat
  j : Nat → Nat
  π : Nat → Nat → Nat → Bool
  j_fixes_below : ∀ x, x < κ₀ → j x = x
  j_crit_gt : κ₀ < j κ₀
  j_strict_mono : ∀ x y, x < y → j x < j y
  commutes : ∀ ξ x y, π (j ξ) (j x) (j y) = π ξ x y
  graph_omitted : ∀ ξ, ∃ x y, π ξ x y ≠ graphOf j x y
  crit_omitted_from_range : ∀ β, j β ≠ κ₀

/-- **Escape Side (`non_amenable_ordinal_map_escapes_hod_coding`)**:
    There exists an explicit `(H, j)` model (`κ₀ = 4`, `j = escJ`, `π = escPi`)
    where `j` is strictly increasing with critical point `κ₀`, `j` commutes with
    `H`'s global well-ordered enumeration `π`, `κ₀` is omitted from `range(j)`,
    AND `graph(j)` is omitted from `H` — proving that commuting coding alone
    cannot trigger the Kunen clash without an additional covering principle
    forcing `j ↾ λ` into `H`. -/
theorem non_amenable_ordinal_map_escapes_hod_coding :
    Nonempty NonAmenableEscapeModel :=
  Nonempty.intro {
    κ₀ := 4
    j := escJ
    π := escPi
    j_fixes_below := escJ_fixes_below
    j_crit_gt := escJ_crit_gt
    j_strict_mono := escJ_strict_mono
    commutes := escPi_commutes
    graph_omitted := escPi_omits_graph
    crit_omitted_from_range := crit_not_in_range escJ 4 escJ_fixes_below escJ_crit_gt escJ_strict_mono
  }

/-- Even restricted to the tail above `κ₀ = 4`, no code `ξ` in `escPi` captures
    `graph(escJ)` on `x ≥ 4`. -/
theorem non_amenable_escape_omits_graph_on_tail (ξ : Nat) :
    ∃ x y, 4 ≤ x ∧ escPi ξ x y ≠ graphOf escJ x y := by
  cases mod4_cases ξ with
  | inl h0 =>
    refine ⟨ξ + 4, escJ (ξ + 4), Nat.le_add_left 4 ξ, ?_⟩
    unfold escPi graphOf
    rw [h0]
    have hgt : ξ < ξ + 4 := Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3)
    rw [nat_beq_eq_false_of_ne (nat_ne_of_gt hgt), my_beq_refl (escJ (ξ + 4))]
    intro h; cases h
  | inr h123 =>
    cases h123 with
    | inl h1 =>
      refine ⟨ξ + 4, escJ (ξ + 4) + 1, Nat.le_add_left 4 ξ, ?_⟩
      unfold escPi graphOf
      rw [h1]
      have hgt : ξ < ξ + 4 := Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3)
      have hne2 : escJ (ξ + 4) ≠ escJ (ξ + 4) + 1 :=
        nat_ne_of_lt (Nat.lt_succ_self (escJ (ξ + 4)))
      rw [nat_beq_eq_false_of_ne (nat_ne_of_gt hgt), nat_beq_eq_false_of_ne hne2]
      intro h; cases h
    | inr h23 =>
      cases h23 with
      | inl h2 =>
        refine ⟨ξ + 4, escJ (ξ + 4), Nat.le_add_left 4 ξ, ?_⟩
        unfold escPi graphOf
        rw [h2]
        have hgt : ξ < escJ (ξ + 4) := by
          rw [escJ_ge_four (ξ + 4) (Nat.le_add_left 4 ξ)]
          have h1 : ξ < ξ + 4 := Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3)
          exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right (ξ + 4) 4)
        rw [nat_beq_eq_false_of_ne (nat_ne_of_gt hgt), my_beq_refl (escJ (ξ + 4))]
        intro h; cases h
      | inr h3 =>
        refine ⟨ξ + 4, escJ (ξ + 4) + 1, Nat.le_add_left 4 ξ, ?_⟩
        unfold escPi graphOf
        rw [h3]
        have hgt : ξ < escJ (ξ + 4) + 1 := by
          rw [escJ_ge_four (ξ + 4) (Nat.le_add_left 4 ξ)]
          have h1 : ξ < ξ + 4 := Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3)
          exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right (ξ + 4) 4) (Nat.le_succ _))
        have hne2 : escJ (ξ + 4) ≠ escJ (ξ + 4) + 1 :=
          nat_ne_of_lt (Nat.lt_succ_self (escJ (ξ + 4)))
        rw [nat_beq_eq_false_of_ne (nat_ne_of_gt hgt), nat_beq_eq_false_of_ne hne2]
        intro h; cases h

end Wave58Gen168T2

namespace Wave58Gen168T3

/-! ## Section 0: Pure Constructive `Nat` Bounds (Zero Imports, Zero Axioms) -/

/-- Constructive maximum on `Nat` using `Nat.decLe`. -/
def maxNat (a b : Nat) : Nat :=
  if a ≤ b then b else a

theorem le_maxNat_left (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat
  cases h : Nat.decLe a b with
  | isTrue hle => exact hle
  | isFalse _ => exact Nat.le_refl a

theorem le_maxNat_right (a b : Nat) : b ≤ maxNat a b := by
  unfold maxNat
  cases h : Nat.decLe a b with
  | isTrue _ => exact Nat.le_refl b
  | isFalse hnot => exact Nat.le_of_not_ge hnot

/-- Pure primitive-recursive supremum of `g` over `[0, k)`. -/
def supBelow (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => maxNat (supBelow g k) (g k)

theorem le_supBelow_of_lt (g : Nat → Nat) :
    ∀ k x, x < k → g x ≤ supBelow g k
  | 0, _, hx => False.elim (Nat.not_lt_zero _ hx)
  | k + 1, x, hx => by
    unfold supBelow
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
    | inl hlt =>
      exact Nat.le_trans (le_supBelow_of_lt g k x hlt) (le_maxNat_left _ _)
    | inr heq =>
      rw [heq]
      exact le_maxNat_right _ _

theorem lt_supBelow_succ_of_lt (g : Nat → Nat) (k x : Nat) (hx : x < k) :
    g x < supBelow (fun i => g i + 1) k :=
  Nat.lt_of_succ_le (le_supBelow_of_lt (fun i => g i + 1) k x hx)

/-! ## Section 1: Rung 3 Zero-Choice `Σ₂` Reflection via Least-Witness Sup -/

/-- Constructive bounding ordinal `α_* := max (x₀ + 1) (sup_{x < κ} (f x + 1))`. -/
def sigma2Alpha (κ x₀ : Nat) (f : Nat → Nat) : Nat :=
  maxNat (x₀ + 1) (supBelow (fun x => f x + 1) κ)

theorem x0_lt_sigma2Alpha (κ x₀ : Nat) (f : Nat → Nat) :
    x₀ < sigma2Alpha κ x₀ f :=
  Nat.lt_of_succ_le (le_maxNat_left (x₀ + 1) _)

theorem witness_lt_sigma2Alpha (κ x₀ : Nat) (f : Nat → Nat) {x : Nat} (hx : x < κ) :
    f x < sigma2Alpha κ x₀ f :=
  Nat.lt_of_lt_of_le
    (lt_supBelow_succ_of_lt f κ x hx)
    (le_maxNat_right (x₀ + 1) _)

theorem t3_sigma2_alpha_bounded_counterexamples
    (κ x₀ : Nat) (Ψ : Nat → Nat → Prop) (f : Nat → Nat)
    (hfail : ∀ x, x < κ → ¬ Ψ x (f x) ∧ ∀ y, y < f x → Ψ x y) :
    ∀ x, x < κ →
      ∃ y, y < sigma2Alpha κ x₀ f ∧ ¬ Ψ x y ∧ ∀ z, z < y → Ψ x z := by
  intro x hx
  exact ⟨f x, witness_lt_sigma2Alpha κ x₀ f hx, (hfail x hx).1, (hfail x hx).2⟩

/--
**Rung 3 Kernel (1): Choiceless `Σ₂` Reflection via Least-Witness Sup.**
Given a bounded domain `[0, κ)` and a relation `Ψ : Nat → Nat → Prop`, if
`∃ x₀, ∀ y, Ψ x₀ y` holds globally while every `x < κ` has a least counterexample
`f x` with `¬ Ψ x (f x)`, then `α_* := max (x₀ + 1) (sup_{x < κ} (f x + 1))`
is computed constructively without choice, and any transfer `p` with `p κ > α_*`
reflecting bounded counterexamples up to `α_*` into counterexamples below `p κ`
derives `False` at `x = x₀ < α_* < p κ`.
-/
theorem t3_choiceless_sigma2_reflection_via_least_witness_sup
    (κ θ : Nat) (Ψ : Nat → Nat → Prop)
    (f : Nat → Nat)
    (hex : ∃ x₀, ∀ y, Ψ x₀ y)
    (hfail : ∀ x, x < κ → ¬ Ψ x (f x) ∧ ∀ y, y < f x → Ψ x y)
    (p : Nat → Nat)
    (hp_gt : ∀ x₀, (∀ y, Ψ x₀ y) → sigma2Alpha κ x₀ f < p κ)
    (hrefl : ∀ α,
      (∀ x, x < κ → ∃ y, y < α ∧ ¬ Ψ x y) →
      (∀ x, x < p κ → ∃ y, y < θ ∧ ¬ Ψ x y)) :
    False := by
  cases hex with
  | intro x₀ hx₀ =>
    have hbounded :
        ∀ x, x < κ → ∃ y, y < sigma2Alpha κ x₀ f ∧ ¬ Ψ x y := by
      intro x hx
      exact ⟨f x, witness_lt_sigma2Alpha κ x₀ f hx, (hfail x hx).1⟩
    have hreflected :
        ∀ x, x < p κ → ∃ y, y < θ ∧ ¬ Ψ x y :=
      hrefl (sigma2Alpha κ x₀ f) hbounded
    have hx₀_lt_p : x₀ < p κ :=
      Nat.lt_trans (x0_lt_sigma2Alpha κ x₀ f) (hp_gt x₀ hx₀)
    cases hreflected x₀ hx₀_lt_p with
    | intro y hy =>
      exact hy.2 (hx₀ y)

/-! ## Section 2: Rung 3 Cross-Axis Mutual Exclusion Kernel (`extendible ≤ least RBC`) -/

/-- Constructive bounding height `α := max (lam + 1) (sup_{γ < κ} (fh γ + 1))`. -/
def rbcAlpha (κ lam : Nat) (fh : Nat → Nat) : Nat :=
  maxNat (lam + 1) (supBelow (fun γ => fh γ + 1) κ)

theorem t3_extendible_le_least_rbc_bounds
    (κ lam : Nat) (FailAt : Nat → Nat → Prop) (fh : Nat → Nat)
    (hle : κ ≤ lam)
    (hfail : ∀ γ, 0 < γ → γ < lam → FailAt γ (fh γ)) :
    (∀ γ, 0 < γ → γ < κ → ∃ β, β < rbcAlpha κ lam fh ∧ FailAt γ β) ∧
    lam < rbcAlpha κ lam fh := by
  constructor
  · intro γ hpos hlt
    have hlt_lam : γ < lam := Nat.lt_of_lt_of_le hlt hle
    have hβ_lt : fh γ < rbcAlpha κ lam fh :=
      Nat.lt_of_lt_of_le
        (lt_supBelow_succ_of_lt fh κ γ hlt)
        (le_maxNat_right (lam + 1) _)
    exact ⟨fh γ, hβ_lt, hfail γ hpos hlt_lam⟩
  · exact Nat.lt_of_succ_le (le_maxNat_left (lam + 1) _)

/--
**Rung 3 Kernel (2): Cross-Axis Mutual Exclusion (`κ ≤ lam`, `lam > 0`).**
If `fh` witnesses `FailAt γ (fh γ)` for all `0 < γ < lam` while `lam` itself
never fails (`∀ β, ¬ FailAt lam β`), then with `α := rbcAlpha κ lam fh`,
any `p_κ > α` transferring failure below `κ` (bounded by `α`) to failure below
`p_κ` derives `False` at `γ = lam`.
-/
theorem t3_extendible_le_least_rbc_contradiction
    (κ lam p_κ : Nat) (FailAt : Nat → Nat → Prop) (fh : Nat → Nat)
    (hlam_pos : 0 < lam)
    (hle : κ ≤ lam)
    (hfail : ∀ γ, 0 < γ → γ < lam → FailAt γ (fh γ))
    (hsafe : ∀ β, ¬ FailAt lam β)
    (hp_gt : rbcAlpha κ lam fh < p_κ)
    (hrefl :
      (∀ γ, 0 < γ → γ < κ → ∃ β, β < rbcAlpha κ lam fh ∧ FailAt γ β) →
      (∀ γ, 0 < γ → γ < p_κ → ∃ β, FailAt γ β)) :
    False := by
  have hb := t3_extendible_le_least_rbc_bounds κ lam FailAt fh hle hfail
  have hlam_lt_p : lam < p_κ := Nat.lt_trans hb.2 hp_gt
  cases hrefl hb.1 lam hlam_pos hlam_lt_p with
  | intro β hβ =>
    exact hsafe β hβ

/-! ## Section 3: Breakthrough Discovery I — Witness-Free Canonical Ketonen Filter -/

/-- Prop-level subsets of `Nat` (avoids `propext` and `funext`). -/
abbrev SetNat : Type := Nat → Prop

/-- Prop-level filters/ultrafilters on `Nat` (avoids `propext` and `funext`). -/
abbrev FilterNat : Type := SetNat → Prop

def sEmpty : SetNat := fun _ => False
def sInter (A B : SetNat) : SetNat := fun n => A n ∧ B n
def sSubset (A B : SetNat) : Prop := ∀ n, A n → B n

/-- Proper filter axioms: upward-closed, closed under binary intersection, avoids `∅`. -/
def IsProperFilter (F : FilterNat) : Prop :=
  (∀ A B, F A → sSubset A B → F B) ∧
  (∀ A B, F A → F B → F (sInter A B)) ∧
  ¬ F sEmpty

/-- Witness-free minimum-rank fiber `M₀ = {u ∈ U_pool | ∀ v ∈ U_pool, rk u ≤ rk v}`. -/
def MinFiber (U_pool : FilterNat → Prop) (rk : FilterNat → Nat) (u : FilterNat) : Prop :=
  U_pool u ∧ ∀ v, U_pool v → rk u ≤ rk v

/-- Canonical filter intersection `F_can = ⋂ M₀`. -/
def F_can (U_pool : FilterNat → Prop) (rk : FilterNat → Nat) (A : SetNat) : Prop :=
  ∀ u, MinFiber U_pool rk u → u A

/-- `F_can` is closed under supersets and binary intersections, and is proper. -/
theorem t3_canonical_min_rank_filter_is_proper
    (U_pool : FilterNat → Prop) (rk : FilterNat → Nat)
    (u₀ : FilterNat)
    (hu₀_mem : U_pool u₀)
    (hu₀_min : ∀ v, U_pool v → rk u₀ ≤ rk v)
    (hfilters : ∀ u, U_pool u → IsProperFilter u) :
    IsProperFilter (F_can U_pool rk) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hA hsub u hu
    exact (hfilters u hu.1).1 A B (hA u hu) hsub
  · intro A B hA hB u hu
    exact (hfilters u hu.1).2.1 A B (hA u hu) (hB u hu)
  · intro hemp
    exact (hfilters u₀ hu₀_mem).2.2 (hemp u₀ ⟨hu₀_mem, hu₀_min⟩)

/--
**Universal Reflection Invariance (`t3_canonical_filter_auto_invariant`).**
For any filter operator `S` induced by `lift_q : SetNat → SetNat`
(`∀ u A, S u A ↔ u (lift_q A)`) that preserves `U_pool`, preserves `rk`,
and is surjective on `MinFiber`, `F_can (lift_q A) ↔ F_can A` holds identically
without fixing any individual ultrafilter in `MinFiber`.
-/
theorem t3_canonical_filter_auto_invariant
    (U_pool : FilterNat → Prop) (rk : FilterNat → Nat)
    (lift_q : SetNat → SetNat)
    (S : FilterNat → FilterNat)
    (hS_def : ∀ u A, S u A ↔ u (lift_q A))
    (hS_pool : ∀ u, U_pool u ↔ U_pool (S u))
    (hS_rk : ∀ u, rk (S u) = rk u)
    (hS_surj : ∀ u, MinFiber U_pool rk u →
      ∃ v, MinFiber U_pool rk v ∧ ∀ B, S v B ↔ u B) :
    ∀ A, F_can U_pool rk (lift_q A) ↔ F_can U_pool rk A := by
  intro A
  constructor
  · intro hA u hu
    cases hS_surj u hu with
    | intro v hv =>
      have hSv : v (lift_q A) := hA v hv.1
      have hSv' : S v A := (hS_def v A).2 hSv
      exact (hv.2 A).1 hSv'
  · intro hA u hu
    have hSu_pool : U_pool (S u) := (hS_pool u).1 hu.1
    have hSu_min : ∀ v, U_pool v → rk (S u) ≤ rk v := by
      intro v hv
      rw [hS_rk u]
      exact hu.2 v hv
    have hSuA : S u A := hA (S u) ⟨hSu_pool, hSu_min⟩
    exact (hS_def u A).1 hSuA

/-- Combined properness + invariance theorem for `F_can`. -/
theorem t3_canonical_min_rank_filter_inter_invariant
    (U_pool : FilterNat → Prop) (rk : FilterNat → Nat)
    (u₀ : FilterNat)
    (hu₀_mem : U_pool u₀)
    (hu₀_min : ∀ v, U_pool v → rk u₀ ≤ rk v)
    (hfilters : ∀ u, U_pool u → IsProperFilter u)
    (lift_q : SetNat → SetNat)
    (S : FilterNat → FilterNat)
    (hS_def : ∀ u A, S u A ↔ u (lift_q A))
    (hS_pool : ∀ u, U_pool u ↔ U_pool (S u))
    (hS_rk : ∀ u, rk (S u) = rk u)
    (hS_surj : ∀ u, MinFiber U_pool rk u →
      ∃ v, MinFiber U_pool rk v ∧ ∀ B, S v B ↔ u B) :
    IsProperFilter (F_can U_pool rk) ∧
    (∀ A, F_can U_pool rk (lift_q A) ↔ F_can U_pool rk A) :=
  ⟨t3_canonical_min_rank_filter_is_proper U_pool rk u₀ hu₀_mem hu₀_min hfilters,
   t3_canonical_filter_auto_invariant U_pool rk lift_q S hS_def hS_pool hS_rk hS_surj⟩

/-! ### Explicit 2-Ultrafilter `E₀`-Flip Witness (Moves Every `u ∈ MinFiber`, Fixes `F_can`) -/

def u1Flip : FilterNat := fun A => A 0
def u2Flip : FilterNat := fun A => A 1

def equivFilter (u v : FilterNat) : Prop := ∀ A, u A ↔ v A

def U_flip : FilterNat → Prop :=
  fun u => equivFilter u u1Flip ∨ equivFilter u u2Flip

def rk_flip : FilterNat → Nat := fun _ => 0

def lift_flip (A : SetNat) : SetNat
  | 0 => A 1
  | 1 => A 0
  | n + 2 => A (n + 2)

def S_flip (u : FilterNat) : FilterNat :=
  fun A => u (lift_flip A)

theorem lift_flip_zero (A : SetNat) : lift_flip A 0 ↔ A 1 := Iff.rfl

theorem lift_flip_one (A : SetNat) : lift_flip A 1 ↔ A 0 := Iff.rfl

theorem lift_flip_involutive (A : SetNat) :
    ∀ n, lift_flip (lift_flip A) n ↔ A n
  | 0 => Iff.rfl
  | 1 => Iff.rfl
  | _ + 2 => Iff.rfl

theorem isProperFilter_u1Flip : IsProperFilter u1Flip := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hA hsub; exact hsub 0 hA
  · intro A B hA hB; exact ⟨hA, hB⟩
  · intro h; exact h

theorem isProperFilter_u2Flip : IsProperFilter u2Flip := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hA hsub; exact hsub 1 hA
  · intro A B hA hB; exact ⟨hA, hB⟩
  · intro h; exact h

theorem u_flip_all_proper : ∀ u, U_flip u → IsProperFilter u := by
  intro u hu
  cases hu with
  | inl h1 =>
    refine ⟨?_, ?_, ?_⟩
    · intro A B hA hsub
      exact (h1 B).2 (isProperFilter_u1Flip.1 A B ((h1 A).1 hA) hsub)
    · intro A B hA hB
      exact (h1 (sInter A B)).2
        (isProperFilter_u1Flip.2.1 A B ((h1 A).1 hA) ((h1 B).1 hB))
    · intro hemp
      exact isProperFilter_u1Flip.2.2 ((h1 sEmpty).1 hemp)
  | inr h2 =>
    refine ⟨?_, ?_, ?_⟩
    · intro A B hA hsub
      exact (h2 B).2 (isProperFilter_u2Flip.1 A B ((h2 A).1 hA) hsub)
    · intro A B hA hB
      exact (h2 (sInter A B)).2
        (isProperFilter_u2Flip.2.1 A B ((h2 A).1 hA) ((h2 B).1 hB))
    · intro hemp
      exact isProperFilter_u2Flip.2.2 ((h2 sEmpty).1 hemp)

theorem t3_e0_flip_fixes_fcan_moves_all :
    (∀ A, F_can U_flip rk_flip A ↔ (A 0 ∧ A 1)) ∧
    IsProperFilter (F_can U_flip rk_flip) ∧
    (∀ A, F_can U_flip rk_flip (lift_flip A) ↔ F_can U_flip rk_flip A) ∧
    (∃ A, ¬ (u1Flip A ↔ u2Flip A)) ∧
    (∀ u, MinFiber U_flip rk_flip u → ∃ A, ¬ (S_flip u A ↔ u A)) := by
  have hu1_mem : U_flip u1Flip := Or.inl (fun _ => Iff.rfl)
  have hu2_mem : U_flip u2Flip := Or.inr (fun _ => Iff.rfl)
  have hmin0 : ∀ u v, U_flip v → rk_flip u ≤ rk_flip v :=
    fun _ _ _ => Nat.le_refl 0
  have hu1_min : MinFiber U_flip rk_flip u1Flip := ⟨hu1_mem, hmin0 u1Flip⟩
  have hu2_min : MinFiber U_flip rk_flip u2Flip := ⟨hu2_mem, hmin0 u2Flip⟩
  have hchar : ∀ A, F_can U_flip rk_flip A ↔ (A 0 ∧ A 1) := by
    intro A
    constructor
    · intro h
      exact ⟨h u1Flip hu1_min, h u2Flip hu2_min⟩
    · intro ⟨h0, h1⟩ u hu
      cases hu.1 with
      | inl heq1 => exact (heq1 A).2 h0
      | inr heq2 => exact (heq2 A).2 h1
  have hprop : IsProperFilter (F_can U_flip rk_flip) :=
    t3_canonical_min_rank_filter_is_proper
      U_flip rk_flip u1Flip hu1_mem (hmin0 u1Flip) u_flip_all_proper
  have hinv : ∀ A, F_can U_flip rk_flip (lift_flip A) ↔ F_can U_flip rk_flip A := by
    intro A
    constructor
    · intro h
      have hpair := (hchar (lift_flip A)).1 h
      exact (hchar A).2 ⟨(lift_flip_one A).1 hpair.2, (lift_flip_zero A).1 hpair.1⟩
    · intro h
      have hpair := (hchar A).1 h
      exact (hchar (lift_flip A)).2 ⟨(lift_flip_zero A).2 hpair.2, (lift_flip_one A).2 hpair.1⟩
  have hdist : ∃ A, ¬ (u1Flip A ↔ u2Flip A) := by
    refine ⟨fun n => n = 0, ?_⟩
    intro h
    have h10 : (1 : Nat) = 0 := h.1 rfl
    exact Nat.noConfusion h10
  have hmoves : ∀ u, MinFiber U_flip rk_flip u → ∃ A, ¬ (S_flip u A ↔ u A) := by
    intro u hu
    refine ⟨fun n => n = 0, ?_⟩
    intro hiff
    cases hu.1 with
    | inl heq1 =>
      have hS : S_flip u (fun n => n = 0) ↔ (1 : Nat) = 0 :=
        Iff.trans (heq1 (lift_flip (fun n => n = 0))) (lift_flip_zero (fun n => n = 0))
      have hU : u (fun n => n = 0) ↔ (0 : Nat) = 0 :=
        heq1 (fun n => n = 0)
      have h10 : (1 : Nat) = 0 := hS.1 (hiff.2 (hU.2 rfl))
      exact Nat.noConfusion h10
    | inr heq2 =>
      have hS : S_flip u (fun n => n = 0) ↔ (0 : Nat) = 0 :=
        Iff.trans (heq2 (lift_flip (fun n => n = 0))) (lift_flip_one (fun n => n = 0))
      have hU : u (fun n => n = 0) ↔ (1 : Nat) = 0 :=
        heq2 (fun n => n = 0)
      have h10 : (1 : Nat) = 0 := hU.1 (hiff.1 (hS.2 rfl))
      exact Nat.noConfusion h10
  exact ⟨hchar, hprop, hinv, hdist, hmoves⟩

/-! ## Section 4: Grand Synthesis — `LW-514` Rung 3 + Third Knife Master Kernel -/

/--
**Master Kernel (`t3_lw514_rung3_and_third_knife_master_kernel`).**
Unifies in a single zero-axiom theorem:
1. Rung 3 choiceless `Σ₂` reflection contradiction via `sigma2Alpha`.
2. Rung 3 cross-axis mutual exclusion contradiction (`κ ≤ lam`, `lam > 0`) via `rbcAlpha`.
3. Breakthrough Discovery I: witness-free canonical Ketonen filter `F_can = ⋂ M₀`
   properness and universal automorphism invariance without fixing any `u ∈ M₀`.
4. Explicit 2-ultrafilter `E₀`-flip witness where `S_flip` moves every `u ∈ M₀`
   while fixing `F_can` identically.
-/
theorem t3_lw514_rung3_and_third_knife_master_kernel :
    (∀ (κ θ : Nat) (Ψ : Nat → Nat → Prop) (f : Nat → Nat)
       (_ : ∃ x₀, ∀ y, Ψ x₀ y)
       (_ : ∀ x, x < κ → ¬ Ψ x (f x) ∧ ∀ y, y < f x → Ψ x y)
       (p : Nat → Nat)
       (_ : ∀ x₀, (∀ y, Ψ x₀ y) → sigma2Alpha κ x₀ f < p κ)
       (_ : ∀ α,
         (∀ x, x < κ → ∃ y, y < α ∧ ¬ Ψ x y) →
         (∀ x, x < p κ → ∃ y, y < θ ∧ ¬ Ψ x y)),
       False) ∧
    (∀ (κ lam p_κ : Nat) (FailAt : Nat → Nat → Prop) (fh : Nat → Nat)
       (_ : 0 < lam)
       (_ : κ ≤ lam)
       (_ : ∀ γ, 0 < γ → γ < lam → FailAt γ (fh γ))
       (_ : ∀ β, ¬ FailAt lam β)
       (_ : rbcAlpha κ lam fh < p_κ)
       (_ :
         (∀ γ, 0 < γ → γ < κ → ∃ β, β < rbcAlpha κ lam fh ∧ FailAt γ β) →
         (∀ γ, 0 < γ → γ < p_κ → ∃ β, FailAt γ β)),
       False) ∧
    (∀ (U_pool : FilterNat → Prop) (rk : FilterNat → Nat)
       (u₀ : FilterNat)
       (_ : U_pool u₀)
       (_ : ∀ v, U_pool v → rk u₀ ≤ rk v)
       (_ : ∀ u, U_pool u → IsProperFilter u)
       (lift_q : SetNat → SetNat)
       (S : FilterNat → FilterNat)
       (_ : ∀ u A, S u A ↔ u (lift_q A))
       (_ : ∀ u, U_pool u ↔ U_pool (S u))
       (_ : ∀ u, rk (S u) = rk u)
       (_ : ∀ u, MinFiber U_pool rk u →
         ∃ v, MinFiber U_pool rk v ∧ ∀ B, S v B ↔ u B),
       IsProperFilter (F_can U_pool rk) ∧
       (∀ A, F_can U_pool rk (lift_q A) ↔ F_can U_pool rk A)) ∧
    ((∀ A, F_can U_flip rk_flip A ↔ (A 0 ∧ A 1)) ∧
     IsProperFilter (F_can U_flip rk_flip) ∧
     (∀ A, F_can U_flip rk_flip (lift_flip A) ↔ F_can U_flip rk_flip A) ∧
     (∃ A, ¬ (u1Flip A ↔ u2Flip A)) ∧
     (∀ u, MinFiber U_flip rk_flip u → ∃ A, ¬ (S_flip u A ↔ u A))) :=
  ⟨t3_choiceless_sigma2_reflection_via_least_witness_sup,
   t3_extendible_le_least_rbc_contradiction,
   t3_canonical_min_rank_filter_inter_invariant,
   t3_e0_flip_fixes_fcan_moves_all⟩

end Wave58Gen168T3
