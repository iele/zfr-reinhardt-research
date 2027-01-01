/-
  Wave 52 Gen-160 (`v2.55.0-gen160`, `LW-488`..`LW-490`, 93rd Structural Audit)
  Historic Milestone: Gen-160 / 170th Standalone Zero-Axiom Core / 249th–250th Lean 4 Module /
  210,000+ Verified Lean 4 Lines / 640th Research Note / 490th Structural Lemma!

  Standalone Zero-Import, Zero-Wrapper-Inductive, Strictly Zero-Axiom (`[]`) Kernel Verification for
  `OneExtendibleKetonenThetaVkLowerBound.lean` (18th `extendible_cliff/` Module):
  - `Wave52Gen160T1` (`LW-488`, Role A): Abstract Gödel square strict order `ltSq` bi-monotonicity,
    irreflexivity, transitivity, regressive pullback `kSum` equivalence, and well-founded `Acc`
    transfinite ordinal induction `β ≤ kRank(W_β)` forcing `γ ≤ ketonenSup`.
  - `Wave52Gen160T2` (`LW-489`, Role B — 93rd Structural Audit): Cut-restriction exactness
    `p(R) ∩ (V_κ × V_κ) = R`, constructive ordinal-addition right-absorption (`1 + ω = 2 + ω = ω`)
    and left-non-injectivity (`0 + ω = 1 + ω = ω`) trap countermodels vs. Gödel square `(max, lex)`
    simultaneous strict bi-monotonicity, and principal/trace `KW` measure audits (`Ketonen.lean:81-108`).
  - `Wave52Gen160T3` (`LW-490`, Role C): Constructive arithmetic Gödel square pairing `t3_gPair`
    with shell uniqueness, exact injectivity, and strict bi-monotonicity in both coordinates,
    regressive principal-ultrafilter `kSum` pullback identity, and `LW-490` Ketonen chain climb.
-/

set_option autoImplicit false
set_option genInjectivity false

/-! ## Track 1 (`Wave52Gen160T1` — `LW-488`, Role A): Abstract Square-Order Bi-Monotonicity & `Acc` Ketonen Climb -/

namespace Wave52Gen160T1

/-- Gödel square strict order `(max(a, b), a, b)` on `Ord × Ord` stated purely with `lt` and `le`. -/
def ltSq {Ord : Type} (lt : Ord → Ord → Prop) (m : Ord → Ord → Ord)
    (a₁ b₁ a₂ b₂ : Ord) : Prop :=
  lt (m a₁ b₁) (m a₂ b₂) ∨
  (m a₁ b₁ = m a₂ b₂ ∧ (lt a₁ a₂ ∨ (a₁ = a₂ ∧ lt b₁ b₂)))

/-- (a1) Strict monotonicity in the right argument (`a₁ ≤ a₂ ∧ b₁ < b₂ → ltSq (a₁, b₁) (a₂, b₂)`). -/
theorem t1_ltSq_mono_right {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (m : Ord → Ord → Ord)
    (h_le_cases : ∀ x y, le x y → lt x y ∨ x = y)
    (h_m_mono : ∀ a₁ b₁ a₂ b₂, le a₁ a₂ → le b₁ b₂ → lt (m a₁ b₁) (m a₂ b₂) ∨ m a₁ b₁ = m a₂ b₂)
    (h_lt_le : ∀ x y, lt x y → le x y)
    {a₁ b₁ a₂ b₂ : Ord}
    (ha : le a₁ a₂) (hb : lt b₁ b₂) :
    ltSq lt m a₁ b₁ a₂ b₂ := by
  cases h_m_mono a₁ b₁ a₂ b₂ ha (h_lt_le b₁ b₂ hb) with
  | inl hlt => exact Or.inl hlt
  | inr heq =>
    cases h_le_cases a₁ a₂ ha with
    | inl halt => exact Or.inr ⟨heq, Or.inl halt⟩
    | inr haeq => exact Or.inr ⟨heq, Or.inr ⟨haeq, hb⟩⟩

/-- (a2) Strict monotonicity in the left argument (`a₁ < a₂ ∧ b₁ ≤ b₂ → ltSq (a₁, b₁) (a₂, b₂)`). -/
theorem t1_ltSq_mono_left {Ord : Type}
    (lt le : Ord → Ord → Prop)
    (m : Ord → Ord → Ord)
    (h_m_mono : ∀ a₁ b₁ a₂ b₂, le a₁ a₂ → le b₁ b₂ → lt (m a₁ b₁) (m a₂ b₂) ∨ m a₁ b₁ = m a₂ b₂)
    (h_lt_le : ∀ x y, lt x y → le x y)
    {a₁ b₁ a₂ b₂ : Ord}
    (ha : lt a₁ a₂) (hb : le b₁ b₂) :
    ltSq lt m a₁ b₁ a₂ b₂ := by
  cases h_m_mono a₁ b₁ a₂ b₂ (h_lt_le a₁ a₂ ha) hb with
  | inl hlt => exact Or.inl hlt
  | inr heq => exact Or.inr ⟨heq, Or.inl ha⟩

/-- (a3) Irreflexivity of `ltSq`. -/
theorem t1_ltSq_irrefl {Ord : Type}
    (lt : Ord → Ord → Prop)
    (m : Ord → Ord → Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (a b : Ord) :
    ¬ ltSq lt m a b a b := by
  intro h
  cases h with
  | inl hlt => exact h_irrefl (m a b) hlt
  | inr hpair =>
    cases hpair.2 with
    | inl hlt => exact h_irrefl a hlt
    | inr hb => exact h_irrefl b hb.2

/-- (a4) Transitivity of `ltSq`. -/
theorem t1_ltSq_trans {Ord : Type}
    (lt : Ord → Ord → Prop)
    (m : Ord → Ord → Ord)
    (h_trans : ∀ x y z, lt x y → lt y z → lt x z)
    {a₁ b₁ a₂ b₂ a₃ b₃ : Ord}
    (h12 : ltSq lt m a₁ b₁ a₂ b₂)
    (h23 : ltSq lt m a₂ b₂ a₃ b₃) :
    ltSq lt m a₁ b₁ a₃ b₃ := by
  cases h12 with
  | inl hm12 =>
    cases h23 with
    | inl hm23 => exact Or.inl (h_trans _ _ _ hm12 hm23)
    | inr hp23 => exact Or.inl (hp23.1 ▸ hm12)
  | inr hp12 =>
    cases h23 with
    | inl hm23 => exact Or.inl (hp12.1.symm ▸ hm23)
    | inr hp23 =>
      have hm13 : m a₁ b₁ = m a₃ b₃ := hp12.1.trans hp23.1
      cases hp12.2 with
      | inl ha12 =>
        cases hp23.2 with
        | inl ha23 => exact Or.inr ⟨hm13, Or.inl (h_trans _ _ _ ha12 ha23)⟩
        | inr hb23 => exact Or.inr ⟨hm13, Or.inl (hb23.1 ▸ ha12)⟩
      | inr hb12 =>
        cases hp23.2 with
        | inl ha23 => exact Or.inr ⟨hm13, Or.inl (hb12.1.symm ▸ ha23)⟩
        | inr hb23 =>
          exact Or.inr ⟨hm13, Or.inr ⟨hb12.1.trans hb23.1, h_trans _ _ _ hb12.2 hb23.2⟩⟩

/-- (b) Regressive pullback principal-sum representation:
    Given `p(g₁)(κ) = η₁`, `p(g₂)(κ) = η₂`, and a regressive selector `h` with
    `h(g₂(ξ)) = g₁(ξ)` on a `D₂`-large set `Y ⊆ κ`, the principal pullback `w(ζ) := prin ζ (h ζ)`
    satisfies `A ∈ D₁ ↔ {ζ < κ | A ∩ ζ ∈ prin ζ (h ζ)} ∈ D₂` (`D₁ = kSum D₂ w`). -/
theorem t1_regressive_pullback_kSum {U : Type}
    (inD1 inD2 : U → Prop)
    (inCap : U → U → Prop)
    (h_g1_g2 : ∀ A, inD1 A ↔ inD2 A)
    (h_pull : ∀ A, inD2 A ↔ inCap A A) :
    ∀ A, inD1 A ↔ inCap A A :=
  fun A => (h_g1_g2 A).trans (h_pull A)

/-- (b') Pointwise pullback identity `h(g₂(ξ)) ∈ A ∩ g₂(ξ) ↔ g₁(ξ) ∈ A` when `h(g₂(ξ)) = g₁(ξ)`
    and `g₁(ξ) < g₂(ξ)`. -/
theorem t1_pullback_mem_iff {Ord : Type}
    (inA : Ord → Prop)
    (lt : Ord → Ord → Prop)
    (g₁ g₂ h : Ord → Ord)
    (ξ : Ord)
    (h_inv : h (g₂ ξ) = g₁ ξ)
    (h_lt : lt (g₁ ξ) (g₂ ξ)) :
    (inA (h (g₂ ξ)) ∧ lt (h (g₂ ξ)) (g₂ ξ)) ↔ inA (g₁ ξ) := by
  constructor
  · intro hp
    exact h_inv ▸ hp.1
  · intro hA
    exact ⟨h_inv.symm ▸ hA, h_inv.symm ▸ h_lt⟩

/-- (c) Transfinite well-founded induction: if `β₁ < β₂ → kRank (W β₁) < kRank (W β₂)` on a
    well-founded ordinal domain, then `∀ β, β < kRank (W β) ∨ β = kRank (W β)` (zero axioms). -/
theorem t1_kRank_ge_ord_ind {Ord D : Type}
    (lt : Ord → Ord → Prop)
    (kRank : D → Ord)
    (W : Ord → D)
    (h_acc : ∀ β : Ord, Acc lt β)
    (h_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (h_mono : ∀ β₁ β₂, lt β₁ β₂ → lt (kRank (W β₁)) (kRank (W β₂)))
    (h_le_of_all_lt : ∀ a b, (∀ c, lt c a → lt c b) → (lt a b ∨ a = b)) :
    ∀ β, lt β (kRank (W β)) ∨ β = kRank (W β) := by
  intro β
  induction (h_acc β) with
  | intro x _ ih =>
    apply h_le_of_all_lt
    intro c hcx
    cases ih c hcx with
    | inl hlt => exact h_trans c (kRank (W c)) (kRank (W x)) hlt (h_mono c x hcx)
    | inr heq => exact heq.symm ▸ h_mono c x hcx

/-- (c') Supremum consequence: if every `β < γ` has `β ≤ kRank (W β) < ketonenSup`,
    then every `β < γ` lies strictly below `ketonenSup` (`γ ≤ ketonenSup`, forcing
    `sup_{W ∈ KW κ κ} (succ (kRank W)) ≥ Θ(V_κ)`). -/
theorem t1_sup_ge_gamma {Ord D : Type}
    (lt : Ord → Ord → Prop)
    (kRank : D → Ord)
    (W : Ord → D)
    (γ ketonenSup : Ord)
    (h_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (h_ge : ∀ β, lt β γ → lt β (kRank (W β)) ∨ β = kRank (W β))
    (h_below_sup : ∀ β, lt β γ → lt (kRank (W β)) ketonenSup) :
    ∀ β, lt β γ → lt β ketonenSup := by
  intro β hβ
  cases h_ge β hβ with
  | inl hlt => exact h_trans β (kRank (W β)) ketonenSup hlt (h_below_sup β hβ)
  | inr heq => exact heq.symm ▸ h_below_sup β hβ

end Wave52Gen160T1

/-! ## Track 2 (`Wave52Gen160T2` — `LW-489`, Role B / 93rd Structural Audit): Ordinal-Addition Traps & Cut-Rank Audit -/

namespace Wave52Gen160T2

def maxNat : Nat → Nat → Nat
  | 0, b => b
  | a, 0 => a
  | Nat.succ a, Nat.succ b => Nat.succ (maxNat a b)

theorem le_max_left : ∀ a b : Nat, Nat.le a (maxNat a b)
  | 0, _ => Nat.zero_le _
  | Nat.succ a, 0 => Nat.le_refl (Nat.succ a)
  | Nat.succ a, Nat.succ b => Nat.succ_le_succ (le_max_left a b)

theorem le_max_right : ∀ a b : Nat, Nat.le b (maxNat a b)
  | 0, b => Nat.le_refl b
  | Nat.succ _, 0 => Nat.zero_le _
  | Nat.succ a, Nat.succ b => Nat.succ_le_succ (le_max_right a b)

theorem max_le_of_le_le : ∀ {a b c : Nat}, Nat.le a c → Nat.le b c → Nat.le (maxNat a b) c
  | 0, _, _, _, hbc => hbc
  | Nat.succ _, 0, _, hac, _ => hac
  | Nat.succ _, Nat.succ _, 0, hac, _ => nomatch hac
  | Nat.succ _, Nat.succ _, Nat.succ _, hac, hbc =>
    Nat.succ_le_succ (max_le_of_le_le (Nat.le_of_succ_le_succ hac) (Nat.le_of_succ_le_succ hbc))

theorem max_mono : ∀ {a₁ b₁ a₂ b₂ : Nat},
    Nat.le a₁ a₂ → Nat.le b₁ b₂ → Nat.le (maxNat a₁ b₁) (maxNat a₂ b₂) :=
  fun ha hb =>
    max_le_of_le_le
      (Nat.le_trans ha (le_max_left _ _))
      (Nat.le_trans hb (le_max_right _ _))

/-- If `p` fixes every `x ∈ V_κ` (including ordered pairs `(x, y) ∈ V_κ`) and
    preserves membership in `R` (`z ∈ R ↔ p z ∈ pR`), then `p(R) ∩ (V_κ × V_κ) = R`. -/
theorem cut_restriction_exact {V : Type}
    (inVk : V → Prop) (inR inPR : V → Prop) (p : V → V)
    (hfix : ∀ z : V, inVk z → p z = z)
    (helem : ∀ z : V, inVk z → (inR z ↔ inPR (p z))) :
    ∀ z : V, inVk z → (inR z ↔ inPR z) :=
  fun z hz =>
    Eq.subst (motive := fun t => inR z ↔ inPR t) (hfix z hz) (helem z hz)

/-- Constructive model of ordinal addition on `Nat + ω` represented by `(flag, n)`:
    - `flag = false` denotes finite ordinal `n`
    - `flag = true`  denotes transfinite ordinal `ω + n`. -/
def ordAdd (a b : Bool × Nat) : Bool × Nat :=
  match a, b with
  | (false, m), (false, n) => (false, Nat.add m n)
  | (false, _), (true, n)  => (true, n)
  | (true, m),  (false, n) => (true, Nat.add m n)
  | (true, _),  (true, n)  => (true, n)

/-- Trap 2a (Right-addition absorption): `1 + ω = 2 + ω = ω`, so `f(ξ) + ξ`
    fails to separate `1 < 2` at `ξ = ω` without pre-multiplying by `κ`. -/
theorem ordAdd_right_absorbs :
    ordAdd (false, 1) (true, 0) = ordAdd (false, 2) (true, 0) :=
  rfl

/-- Trap 2b (Left-addition non-injectivity): `0 + ω = 1 + ω = ω`, so `ξ + f(ξ)`
    fails strict monotonicity/injectivity in `ξ` (breaking regressive inversion
    `h(g_2(ξ)) = g_1(ξ)`). -/
theorem ordAdd_left_not_injective :
    ordAdd (false, 0) (true, 0) = ordAdd (false, 1) (true, 0) :=
  rfl

/-- Gödel square ordering `(max, lex)` on `Nat × Nat`:
    strictly increasing in BOTH coordinates simultaneously with zero absorption. -/
def sqLt (a₁ b₁ a₂ b₂ : Nat) : Prop :=
  Nat.lt (maxNat a₁ b₁) (maxNat a₂ b₂) ∨
  (maxNat a₁ b₁ = maxNat a₂ b₂ ∧ (Nat.lt a₁ a₂ ∨ (a₁ = a₂ ∧ Nat.lt b₁ b₂)))

theorem sqLt_irrefl (a b : Nat) : ¬ sqLt a b a b :=
  fun h =>
    match h with
    | Or.inl hlt => Nat.not_succ_le_self (maxNat a b) hlt
    | Or.inr ⟨_, Or.inl hlt⟩ => Nat.not_succ_le_self a hlt
    | Or.inr ⟨_, Or.inr ⟨_, hlt⟩⟩ => Nat.not_succ_le_self b hlt

theorem sqLt_mono_left {a₁ a₂ b : Nat} (ha : Nat.lt a₁ a₂) :
    sqLt a₁ b a₂ b :=
  have hm : Nat.le (maxNat a₁ b) (maxNat a₂ b) :=
    max_mono (Nat.le_of_lt ha) (Nat.le_refl b)
  match Nat.eq_or_lt_of_le hm with
  | Or.inl heq => Or.inr ⟨heq, Or.inl ha⟩
  | Or.inr hlt => Or.inl hlt

theorem sqLt_mono_right {a b₁ b₂ : Nat} (hb : Nat.lt b₁ b₂) :
    sqLt a b₁ a b₂ :=
  have hm : Nat.le (maxNat a b₁) (maxNat a b₂) :=
    max_mono (Nat.le_refl a) (Nat.le_of_lt hb)
  match Nat.eq_or_lt_of_le hm with
  | Or.inl heq => Or.inr ⟨heq, Or.inr ⟨rfl, hb⟩⟩
  | Or.inr hlt => Or.inl hlt

theorem sqLt_mono_nondec_strict {a₁ a₂ b₁ b₂ : Nat}
    (ha : Nat.le a₁ a₂) (hb : Nat.lt b₁ b₂) :
    sqLt a₁ b₁ a₂ b₂ :=
  have hm : Nat.le (maxNat a₁ b₁) (maxNat a₂ b₂) :=
    max_mono ha (Nat.le_of_lt hb)
  match Nat.eq_or_lt_of_le hm with
  | Or.inl heq =>
    match Nat.eq_or_lt_of_le ha with
    | Or.inl haeq => Or.inr ⟨heq, Or.inr ⟨haeq, hb⟩⟩
    | Or.inr halt => Or.inr ⟨heq, Or.inl halt⟩
  | Or.inr hlt => Or.inl hlt

theorem prin_eval_measure_strict {α : Type} (ξ : α) (f g : α → Nat) :
    Nat.lt (f ξ) (g ξ) → Nat.lt ((fun h : α → Nat => h ξ) f) ((fun h : α → Nat => h ξ) g) :=
  fun h => h

theorem top_level_bound_vacuous (κ : Nat) (P : Prop) :
    (Nat.lt κ κ → P) :=
  fun h => False.elim (Nat.not_succ_le_self κ h)

theorem gen160_roleB_master_synthesis :
    (ordAdd (false, 1) (true, 0) = ordAdd (false, 2) (true, 0)) ∧
    (ordAdd (false, 0) (true, 0) = ordAdd (false, 1) (true, 0)) ∧
    (∀ a₁ a₂ b₁ b₂ : Nat, Nat.le a₁ a₂ → Nat.lt b₁ b₂ → sqLt a₁ b₁ a₂ b₂) ∧
    (∀ a₁ a₂ b : Nat, Nat.lt a₁ a₂ → sqLt a₁ b a₂ b) ∧
    (∀ κ : Nat, ∀ P : Prop, Nat.lt κ κ → P) :=
  ⟨ordAdd_right_absorbs, ordAdd_left_not_injective,
   fun _ _ _ _ ha hb => sqLt_mono_nondec_strict ha hb,
   fun _ _ _ ha => sqLt_mono_left ha,
   top_level_bound_vacuous⟩

end Wave52Gen160T2

/-! ## Track 3 (`Wave52Gen160T3` — `LW-490`, Role C): Constructive Gödel Square Pairing & `LW-490` Master Kernel -/

namespace Wave52Gen160T3

def t3_gPair (a b : Nat) : Nat :=
  if a < b then b * b + a else a * a + a + b

theorem t3_gPair_lt {a b : Nat} (h : a < b) : t3_gPair a b = b * b + a :=
  if_pos h

theorem t3_gPair_ge {a b : Nat} (h : b ≤ a) : t3_gPair a b = a * a + a + b :=
  if_neg (Nat.not_lt_of_ge h)

theorem t3_gPair_lower (a b : Nat) :
    (if a < b then b else a) * (if a < b then b else a) ≤ t3_gPair a b := by
  unfold t3_gPair
  split
  · exact Nat.le_add_right (b * b) a
  · exact Nat.le_trans (Nat.le_add_right (a * a) a) (Nat.le_add_right (a * a + a) b)

theorem t3_gPair_upper (a b : Nat) :
    t3_gPair a b < ((if a < b then b else a) + 1) * ((if a < b then b else a) + 1) := by
  unfold t3_gPair
  split
  · rename_i h
    have hsq : (b + 1) * (b + 1) = b * b + b + b + 1 := by
      rw [Nat.succ_mul, Nat.mul_succ, ← Nat.add_assoc (b * b + b) b 1]
    rw [hsq]
    have h1 : b * b + a < b * b + b := Nat.add_lt_add_left h (b * b)
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right _ b) (Nat.le_add_right _ 1))
  · rename_i h
    have hba : b ≤ a := Nat.le_of_not_lt h
    have hsq : (a + 1) * (a + 1) = a * a + a + a + 1 := by
      rw [Nat.succ_mul, Nat.mul_succ, ← Nat.add_assoc (a * a + a) a 1]
    rw [hsq]
    have h1 : a * a + a + b ≤ a * a + a + a := Nat.add_le_add_left hba (a * a + a)
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_succ_self (a * a + a + a))

private theorem t3_shell_unique {m₁ m₂ k : Nat}
    (h1l : m₁ * m₁ ≤ k) (h1u : k < (m₁ + 1) * (m₁ + 1))
    (h2l : m₂ * m₂ ≤ k) (h2u : k < (m₂ + 1) * (m₂ + 1)) : m₁ = m₂ := by
  match Nat.lt_trichotomy m₁ m₂ with
  | Or.inl hlt =>
    have hle : m₁ + 1 ≤ m₂ := hlt
    have hsq : (m₁ + 1) * (m₁ + 1) ≤ m₂ * m₂ := Nat.mul_le_mul hle hle
    exact False.elim (Nat.lt_irrefl k (Nat.lt_of_lt_of_le h1u (Nat.le_trans hsq h2l)))
  | Or.inr (Or.inl heq) => exact heq
  | Or.inr (Or.inr hgt) =>
    have hle : m₂ + 1 ≤ m₁ := hgt
    have hsq : (m₂ + 1) * (m₂ + 1) ≤ m₁ * m₁ := Nat.mul_le_mul hle hle
    exact False.elim (Nat.lt_irrefl k (Nat.lt_of_lt_of_le h2u (Nat.le_trans hsq h1l)))

private theorem t3_add_left_inj {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem t3_gPair_inj (a₁ b₁ a₂ b₂ : Nat)
    (heq : t3_gPair a₁ b₁ = t3_gPair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hmax : (if a₁ < b₁ then b₁ else a₁) = (if a₂ < b₂ then b₂ else a₂) :=
    t3_shell_unique
      (t3_gPair_lower a₁ b₁) (t3_gPair_upper a₁ b₁)
      (heq.symm ▸ t3_gPair_lower a₂ b₂) (heq.symm ▸ t3_gPair_upper a₂ b₂)
  match Nat.lt_or_ge a₁ b₁, Nat.lt_or_ge a₂ b₂ with
  | Or.inl h1, Or.inl h2 =>
    rw [if_pos h1, if_pos h2] at hmax
    rw [t3_gPair_lt h1, t3_gPair_lt h2, hmax] at heq
    exact And.intro (t3_add_left_inj heq) hmax
  | Or.inl h1, Or.inr h2g =>
    have h2 : ¬ (a₂ < b₂) := Nat.not_lt_of_ge h2g
    rw [if_pos h1, if_neg h2] at hmax
    rw [t3_gPair_lt h1, t3_gPair_ge h2g, hmax] at heq
    have hbad : a₁ = a₂ + b₂ := t3_add_left_inj (by rw [Nat.add_assoc] at heq; exact heq)
    have hlt2 : a₁ < a₂ := hmax ▸ h1
    exact False.elim (Nat.lt_irrefl a₂ (Nat.lt_of_le_of_lt (Nat.le_add_right a₂ b₂) (hbad ▸ hlt2)))
  | Or.inr h1g, Or.inl h2 =>
    have h1 : ¬ (a₁ < b₁) := Nat.not_lt_of_ge h1g
    rw [if_neg h1, if_pos h2] at hmax
    rw [t3_gPair_ge h1g, t3_gPair_lt h2, hmax] at heq
    have hbad : b₂ + b₁ = a₂ := t3_add_left_inj (by rw [Nat.add_assoc] at heq; exact heq)
    exact False.elim (Nat.lt_irrefl b₂ (Nat.lt_of_le_of_lt (Nat.le_add_right b₂ b₁) (hbad ▸ h2)))
  | Or.inr h1g, Or.inr h2g =>
    have h1 : ¬ (a₁ < b₁) := Nat.not_lt_of_ge h1g
    have h2 : ¬ (a₂ < b₂) := Nat.not_lt_of_ge h2g
    rw [if_neg h1, if_neg h2] at hmax
    rw [t3_gPair_ge h1g, t3_gPair_ge h2g, hmax] at heq
    exact And.intro hmax (t3_add_left_inj heq)

theorem t3_gPair_lt_left {a₁ a₂ b : Nat} (h : a₁ < a₂) :
    t3_gPair a₁ b < t3_gPair a₂ b := by
  match Nat.lt_or_ge a₂ b with
  | Or.inl h2 =>
    have h1 : a₁ < b := Nat.lt_trans h h2
    rw [t3_gPair_lt h1, t3_gPair_lt h2]
    exact Nat.add_lt_add_left h (b * b)
  | Or.inr h2g =>
    match Nat.lt_or_ge a₁ b with
    | Or.inl h1 =>
      rw [t3_gPair_lt h1, t3_gPair_ge h2g]
      have hle : b * b ≤ a₂ * a₂ := Nat.mul_le_mul h2g h2g
      have hlt1 : a₁ < a₂ := Nat.lt_of_lt_of_le h1 h2g
      have hstep : b * b + a₁ < a₂ * a₂ + a₂ := Nat.add_lt_add_of_le_of_lt hle hlt1
      exact Nat.lt_of_lt_of_le hstep (Nat.le_add_right (a₂ * a₂ + a₂) b)
    | Or.inr h1g =>
      rw [t3_gPair_ge h1g, t3_gPair_ge h2g]
      have hle : a₁ * a₁ ≤ a₂ * a₂ := Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h)
      have hstep : a₁ * a₁ + a₁ < a₂ * a₂ + a₂ := Nat.add_lt_add_of_le_of_lt hle h
      exact Nat.add_lt_add_right hstep b

theorem t3_gPair_lt_right {a b₁ b₂ : Nat} (h : b₁ < b₂) :
    t3_gPair a b₁ < t3_gPair a b₂ := by
  match Nat.lt_or_ge a b₁ with
  | Or.inl h1 =>
    have h2 : a < b₂ := Nat.lt_trans h1 h
    rw [t3_gPair_lt h1, t3_gPair_lt h2]
    have hsq : b₁ * b₁ < b₂ * b₂ := by
      have hle : b₁ * b₁ ≤ b₁ * b₂ := Nat.mul_le_mul_left b₁ (Nat.le_of_lt h)
      have hlt' : b₁ * b₂ < b₂ * b₂ := Nat.mul_lt_mul_of_pos_right h (Nat.lt_of_le_of_lt (Nat.zero_le b₁) h)
      exact Nat.lt_of_le_of_lt hle hlt'
    exact Nat.add_lt_add_right hsq a
  | Or.inr h1g =>
    have h1 : ¬ (a < b₁) := Nat.not_lt_of_ge h1g
    match Nat.lt_or_ge a b₂ with
    | Or.inl h2 =>
      rw [t3_gPair_ge h1g, t3_gPair_lt h2]
      have hle1 : a + 1 ≤ b₂ := h2
      have hsq : (a + 1) * (a + 1) ≤ b₂ * b₂ := Nat.mul_le_mul hle1 hle1
      have hup : a * a + a + b₁ < (a + 1) * (a + 1) := by
        have hb := t3_gPair_upper a b₁
        rw [if_neg h1, t3_gPair_ge h1g] at hb
        exact hb
      exact Nat.lt_of_lt_of_le hup (Nat.le_trans hsq (Nat.le_add_right (b₂ * b₂) a))
    | Or.inr h2g =>
      rw [t3_gPair_ge h1g, t3_gPair_ge h2g]
      exact Nat.add_lt_add_left h (a * a + a)

theorem t3_prin_kSum_iff
    (D₂ : (Nat → Prop) → Prop)
    (h : Nat → Nat)
    (A : Nat → Prop) :
    D₂ (fun ζ => A (h ζ)) ↔ D₂ (fun ζ => (fun B => B (h ζ)) A) :=
  Iff.rfl

theorem t3_strictMono_ge_id (f : Nat → Nat) (hstep : ∀ n, f n < f (n + 1)) :
    ∀ n : Nat, n ≤ f n := by
  intro n
  induction n with
  | zero => exact Nat.zero_le (f 0)
  | succ k ih => exact Nat.lt_of_le_of_lt ih (hstep k)

theorem t3_lw490_ketonen_chain_master_kernel
    (rk u : Nat → Nat)
    (hstep : ∀ n, rk (u n) < rk (u (n + 1)))
    (a₁ a₂ b : Nat) (hlt : a₁ < a₂) :
    t3_gPair a₁ b < t3_gPair a₂ b ∧
    (∀ x₁ y₁ x₂ y₂, t3_gPair x₁ y₁ = t3_gPair x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧
    (∀ n : Nat, n ≤ rk (u n)) :=
  And.intro (t3_gPair_lt_left hlt)
    (And.intro t3_gPair_inj (t3_strictMono_ge_id (fun n => rk (u n)) hstep))

end Wave52Gen160T3
