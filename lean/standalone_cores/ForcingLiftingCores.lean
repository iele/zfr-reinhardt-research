/-!
Machine-verified Lean 4.33.1 cores of Wave 5B (Track X2) theorems on ZFR,
countable-model forcing lifting, Boolean-valued shift ideals, and symmetric extensions:

  1. `generic_j_forward_iff_inv` & `derangement_nondense_iff_compat`:
     Exact equivalence between forward-invariance `j[G] ⊆ G` and full `j`-invariance
     for generic filters, and exact poset density equivalence for `D_⊥ = {q | q ⊥ j q}`.
  2. `shiftSup_eq_symmShiftSup`, `shiftSup_eq_derangeSup`, `le_fixRegion_iff`,
     `le_fixRegion_iff_inf_eq`, `shiftSup_eq_top_iff_derangements_dense`,
     `fixRegion_filter_invariant` (Theorem X2-1 Core):
     In any Complete Boolean Algebra `B` with a Boolean endomorphism `j : B → B`:
       `s_j = ⨆ b, (b \ j b) = ⨆ b, (b △ j b) = ⨆ {y | y ∧ j y = 0}`,
       `x ≤ b_* ↔ (∀ b ≤ x, b ≤ j b) ↔ (∀ b, x ∧ j b = x ∧ b)`,
     and every filter containing `b_*` is `j`-forward-invariant.
  3. `complete_retraction_iff_master_iso` (Theorem X2-4 Core):
     For Complete Boolean Algebras `B, C`, a complete homomorphism `j : B → C`, and `b₀ ∈ B`:
     existence of a complete Boolean retraction `π : C → B ↾ b₀` (`∀ b ≤ b₀, π (j b) = b`)
     is equivalent to existence of a master condition `c₀ ≤ j b₀` in `C` such that
     `b ↦ c₀ ∧ j b` is a Boolean isomorphism `B ↾ b₀ ≃ C ↾ c₀`.
  4. `finite_shift_coloring_iff_top_in_ideal` (Attack X2-B Core):
     In any Boolean algebra `B` with endomorphism `j : B → B`:
     `∃ b₁,…,bₖ, ⨆ᵢ (bᵢ △ j bᵢ) = 1` iff there exists a finite partition `a₁,…,aₘ` of `1`
     with `∀ r, aᵣ ∧ j aᵣ = 0`.
  5. `sigma_oscillation_three_coloring` (Theorem X2-2 Core — Choice-Free 3-Coloring!):
     In any σ-complete Boolean algebra `B` with σ-complete endomorphism `j : B → B`,
     if `∃ c : B` with `⨅ n, j^[n] c = 0` and `⨆ n, j^[n] c = 1`, then our explicit
     choice-free 3-element partition `b₁, b₂, b₃` satisfies:
       `b₁ ∧ b₂ = 0`, `b₁ ∧ b₃ = 0`, `b₂ ∧ b₃ = 0`, `b₁ ∨ b₂ ∨ b₃ = 1`,
       `bᵢ ∧ j bᵢ = 0` (`i = 1, 2, 3`), and `(b₁ △ j b₁) ∨ (b₂ △ j b₂) ∨ (b₃ △ j b₃) = 1`.
  6. `cascade_three_coloring_dense` & `cascade_three_coloring_proper` (Col(ω, λ) / Col(ω, V_{λ+2})):
     Exact verification of the choice-free cascade 3-coloring of the counter-decrement
     shift `(T b) n = max (-1) (b n - 1)` modeling block-indices under `j(κ_k) = κ_{k+1}`.
  7. `schlutzenberg_depth_two_coloring` (Theorem X2-3 Core):
     Choice-free 2-coloring of any depth-dropping system `N' x = N x - 1` (`N x ≥ 1`).
  8. `symmetric_conjugation_well_defined` & `symmetric_conjugation_equivariant` (Theorem X2-5 Core):
     Exact algebraic verification that group-conjugated symmetric lifting
     `j̃(x) := π⁻¹ • j (π • x)` is well-defined and `G`-equivariant.

Verified under Lean 4.33.1 with `-DwarningAsError=true` and `leanchecker --fresh`,
using zero `sorry` and zero `Classical.choice`.
-/

namespace X2Cores

/-! ## Section 1: Posets and Strict `j`-Invariant Generics -/

structure Poset (P : Type u) where
  le : P → P → Prop
  le_refl : ∀ p, le p p
  le_trans : ∀ {p q r}, le p q → le q r → le p r

def Compat {P : Type u} (pos : Poset P) (p q : P) : Prop :=
  ∃ r, pos.le r p ∧ pos.le r q

def Incompat {P : Type u} (pos : Poset P) (p q : P) : Prop :=
  ¬ Compat pos p q

structure PosetFilter {P : Type u} (pos : Poset P) where
  mem : P → Prop
  upward : ∀ {p q}, mem p → pos.le p q → mem q
  directed : ∀ {p q}, mem p → mem q → ∃ r, mem r ∧ pos.le r p ∧ pos.le r q

/-- Forward-invariance `j[G] ⊆ G` ↔ full `j`-invariance `∀ p, p ∈ G ↔ j p ∈ G`
    for any filter meeting the decidability dense sets `D_p = {q | q ≤ p ∨ q ⊥ p}`. -/
theorem generic_j_forward_iff_inv
    {P : Type u} (pos : Poset P) (j : P → P)
    (j_incompat : ∀ {p q}, Incompat pos p q → Incompat pos (j p) (j q))
    (G : PosetFilter pos)
    (G_decides : ∀ p, ∃ q, G.mem q ∧ (pos.le q p ∨ Incompat pos q p)) :
    (∀ p, G.mem p → G.mem (j p)) ↔ (∀ p, G.mem p ↔ G.mem (j p)) := by
  constructor
  · intro hfwd p
    constructor
    · exact hfwd p
    · intro hjp
      rcases G_decides p with ⟨q, hq, hle | hinc⟩
      · exact G.upward hq hle
      · have hjq : G.mem (j q) := hfwd q hq
        have hjinc : Incompat pos (j q) (j p) := j_incompat hinc
        rcases G.directed hjq hjp with ⟨r, _, hr1, hr2⟩
        exact False.elim (hjinc ⟨r, hr1, hr2⟩)
  · intro hiff p hp
    exact (hiff p).mp hp

/-- Poset derangement-density equivalence:
    `D_⊥ := {q | q ⊥ j q}` misses `≤ p₀` iff every `r ≤ q ≤ p₀` is compatible with `j q`. -/
theorem derangement_nondense_iff_compat
    {P : Type u} (pos : Poset P) (j : P → P)
    (j_mono : ∀ {p q}, pos.le p q → pos.le (j p) (j q))
    (p₀ : P) :
    (∀ q, pos.le q p₀ → Compat pos q (j q)) ↔
    (∀ q, pos.le q p₀ → ∀ r, pos.le r q → Compat pos r (j q)) := by
  constructor
  · intro h q hqp r hrq
    have hrp : pos.le r p₀ := pos.le_trans hrq hqp
    rcases h r hrp with ⟨w, hwr, hwjr⟩
    exact ⟨w, hwr, pos.le_trans hwjr (j_mono hrq)⟩
  · intro h q hqp
    exact h q hqp q (pos.le_refl q)

/-! ## Section 2: Boolean Algebras, σ-Complete & Complete Boolean Algebras -/

structure BoolAlg (B : Type u) where
  le : B → B → Prop
  bot : B
  top : B
  inf : B → B → B
  sup : B → B → B
  compl : B → B
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  bot_le : ∀ a, le bot a
  le_top : ∀ a, le a top
  inf_le_left : ∀ a b, le (inf a b) a
  inf_le_right : ∀ a b, le (inf a b) b
  le_inf : ∀ {a b c}, le a b → le a c → le a (inf b c)
  le_sup_left : ∀ a b, le a (sup a b)
  le_sup_right : ∀ a b, le b (sup a b)
  sup_le : ∀ {a b c}, le a c → le b c → le (sup a b) c
  inf_sup_left : ∀ a b c, inf a (sup b c) = sup (inf a b) (inf a c)
  inf_compl_self : ∀ a, inf a (compl a) = bot
  sup_compl_self : ∀ a, sup a (compl a) = top

namespace BoolAlg

variable {B : Type u} (ba : BoolAlg B)

def sdiff (a b : B) : B := ba.inf a (ba.compl b)
def symmDiff (a b : B) : B := ba.sup (ba.sdiff a b) (ba.sdiff b a)

theorem inf_comm (a b : B) : ba.inf a b = ba.inf b a :=
  ba.le_antisymm
    (ba.le_inf (ba.inf_le_right a b) (ba.inf_le_left a b))
    (ba.le_inf (ba.inf_le_right b a) (ba.inf_le_left b a))

theorem sup_comm (a b : B) : ba.sup a b = ba.sup b a :=
  ba.le_antisymm
    (ba.sup_le (ba.le_sup_right b a) (ba.le_sup_left b a))
    (ba.sup_le (ba.le_sup_right a b) (ba.le_sup_left a b))

theorem inf_assoc (a b c : B) : ba.inf (ba.inf a b) c = ba.inf a (ba.inf b c) :=
  ba.le_antisymm
    (ba.le_inf (ba.le_trans (ba.inf_le_left _ _) (ba.inf_le_left _ _))
      (ba.le_inf (ba.le_trans (ba.inf_le_left _ _) (ba.inf_le_right _ _)) (ba.inf_le_right _ _)))
    (ba.le_inf (ba.le_inf (ba.inf_le_left _ _) (ba.le_trans (ba.inf_le_right _ _) (ba.inf_le_left _ _)))
      (ba.le_trans (ba.inf_le_right _ _) (ba.inf_le_right _ _)))

theorem sup_assoc (a b c : B) : ba.sup (ba.sup a b) c = ba.sup a (ba.sup b c) :=
  ba.le_antisymm
    (ba.sup_le (ba.sup_le (ba.le_sup_left _ _) (ba.le_trans (ba.le_sup_left _ _) (ba.le_sup_right _ _)))
      (ba.le_trans (ba.le_sup_right _ _) (ba.le_sup_right _ _)))
    (ba.sup_le (ba.le_trans (ba.le_sup_left _ _) (ba.le_sup_left _ _))
      (ba.sup_le (ba.le_trans (ba.le_sup_right _ _) (ba.le_sup_left _ _)) (ba.le_sup_right _ _)))

theorem inf_top (a : B) : ba.inf a ba.top = a :=
  ba.le_antisymm (ba.inf_le_left _ _) (ba.le_inf (ba.le_refl a) (ba.le_top a))

theorem top_inf (a : B) : ba.inf ba.top a = a := by
  rw [ba.inf_comm, ba.inf_top]

theorem inf_bot (a : B) : ba.inf a ba.bot = ba.bot :=
  ba.le_antisymm (ba.inf_le_right _ _) (ba.bot_le _)

theorem bot_inf (a : B) : ba.inf ba.bot a = ba.bot := by
  rw [ba.inf_comm, ba.inf_bot]

theorem sup_bot (a : B) : ba.sup a ba.bot = a :=
  ba.le_antisymm (ba.sup_le (ba.le_refl a) (ba.bot_le a)) (ba.le_sup_left _ _)

theorem bot_sup (a : B) : ba.sup ba.bot a = a := by
  rw [ba.sup_comm, ba.sup_bot]

theorem sup_top (a : B) : ba.sup a ba.top = ba.top :=
  ba.le_antisymm (ba.le_top _) (ba.le_sup_right _ _)

theorem inf_self (a : B) : ba.inf a a = a :=
  ba.le_antisymm (ba.inf_le_left _ _) (ba.le_inf (ba.le_refl a) (ba.le_refl a))

theorem sup_self (a : B) : ba.sup a a = a :=
  ba.le_antisymm (ba.sup_le (ba.le_refl a) (ba.le_refl a)) (ba.le_sup_left _ _)

theorem inf_mono {a b c d : B} (h1 : ba.le a b) (h2 : ba.le c d) :
    ba.le (ba.inf a c) (ba.inf b d) :=
  ba.le_inf (ba.le_trans (ba.inf_le_left _ _) h1) (ba.le_trans (ba.inf_le_right _ _) h2)

theorem sup_mono {a b c d : B} (h1 : ba.le a b) (h2 : ba.le c d) :
    ba.le (ba.sup a c) (ba.sup b d) :=
  ba.sup_le (ba.le_trans h1 (ba.le_sup_left _ _)) (ba.le_trans h2 (ba.le_sup_right _ _))

theorem le_iff_inf_eq {a b : B} : ba.le a b ↔ ba.inf a b = a :=
  ⟨fun h => ba.le_antisymm (ba.inf_le_left _ _) (ba.le_inf (ba.le_refl a) h),
   fun h => h ▸ ba.inf_le_right a b⟩

theorem inf_le_iff_le_sup_compl {a b c : B} :
    ba.le (ba.inf a b) c ↔ ba.le a (ba.sup (ba.compl b) c) := by
  constructor
  · intro h
    have h1 : a = ba.inf a (ba.sup (ba.compl b) b) := by
      rw [ba.sup_comm, ba.sup_compl_self, ba.inf_top]
    rw [h1, ba.inf_sup_left]
    exact ba.sup_le
      (ba.le_trans (ba.inf_le_right _ _) (ba.le_sup_left _ _))
      (ba.le_trans h (ba.le_sup_right _ _))
  · intro h
    have h1 : ba.le (ba.inf a b) (ba.inf (ba.sup (ba.compl b) c) b) :=
      ba.inf_mono h (ba.le_refl b)
    have h2 : ba.inf (ba.sup (ba.compl b) c) b = ba.inf c b := by
      rw [ba.inf_comm, ba.inf_sup_left, ba.inf_compl_self, ba.bot_sup, ba.inf_comm]
    rw [h2] at h1
    exact ba.le_trans h1 (ba.inf_le_left _ _)

theorem inf_eq_bot_iff_le_compl {a b : B} :
    ba.inf a b = ba.bot ↔ ba.le a (ba.compl b) := by
  constructor
  · intro h
    have h1 : ba.le (ba.inf a b) ba.bot := by rw [h]; exact ba.le_refl _
    have h2 := (ba.inf_le_iff_le_sup_compl).mp h1
    rwa [ba.sup_bot] at h2
  · intro h
    apply ba.le_antisymm _ (ba.bot_le _)
    have h1 : ba.le (ba.inf a b) (ba.inf (ba.compl b) b) := ba.inf_mono h (ba.le_refl b)
    rwa [ba.inf_comm (ba.compl b) b, ba.inf_compl_self] at h1

theorem compl_unique {a b : B} (h1 : ba.inf a b = ba.bot) (h2 : ba.sup a b = ba.top) :
    b = ba.compl a := by
  apply ba.le_antisymm
  · rw [ba.inf_comm] at h1
    exact (ba.inf_eq_bot_iff_le_compl).mp h1
  · have h3 : ba.compl a = ba.inf (ba.compl a) (ba.sup a b) := by
      rw [h2, ba.inf_top]
    rw [h3, ba.inf_sup_left, ba.inf_comm (ba.compl a) a, ba.inf_compl_self, ba.bot_sup]
    exact ba.inf_le_right _ _

theorem compl_compl (a : B) : ba.compl (ba.compl a) = a :=
  (ba.compl_unique (by rw [ba.inf_comm]; exact ba.inf_compl_self a)
                   (by rw [ba.sup_comm]; exact ba.sup_compl_self a)).symm

theorem compl_le_compl {a b : B} (h : ba.le a b) : ba.le (ba.compl b) (ba.compl a) := by
  apply (ba.inf_eq_bot_iff_le_compl).mp
  apply ba.le_antisymm _ (ba.bot_le _)
  have h1 : ba.le (ba.inf (ba.compl b) a) (ba.inf (ba.compl b) b) := ba.inf_mono (ba.le_refl _) h
  rwa [ba.inf_comm (ba.compl b) b, ba.inf_compl_self] at h1

theorem compl_le_compl_iff {a b : B} : ba.le (ba.compl b) (ba.compl a) ↔ ba.le a b :=
  ⟨fun h => by have := ba.compl_le_compl h; rwa [ba.compl_compl, ba.compl_compl] at this,
   ba.compl_le_compl⟩

theorem compl_bot : ba.compl ba.bot = ba.top :=
  (ba.compl_unique (ba.bot_inf _) (ba.bot_sup _)).symm

theorem compl_top : ba.compl ba.top = ba.bot :=
  (ba.compl_unique (ba.top_inf _) (ba.sup_bot _)).symm

theorem compl_sup (a b : B) : ba.compl (ba.sup a b) = ba.inf (ba.compl a) (ba.compl b) := by
  apply (ba.compl_unique _ _).symm
  · rw [ba.inf_comm, ba.inf_sup_left]
    have h1 : ba.inf (ba.inf (ba.compl a) (ba.compl b)) a = ba.bot := by
      apply ba.le_antisymm _ (ba.bot_le _)
      have : ba.le (ba.inf (ba.inf (ba.compl a) (ba.compl b)) a) (ba.inf (ba.compl a) a) :=
        ba.inf_mono (ba.inf_le_left _ _) (ba.le_refl _)
      rwa [ba.inf_comm (ba.compl a) a, ba.inf_compl_self] at this
    have h2 : ba.inf (ba.inf (ba.compl a) (ba.compl b)) b = ba.bot := by
      apply ba.le_antisymm _ (ba.bot_le _)
      have : ba.le (ba.inf (ba.inf (ba.compl a) (ba.compl b)) b) (ba.inf (ba.compl b) b) :=
        ba.inf_mono (ba.inf_le_right _ _) (ba.le_refl _)
      rwa [ba.inf_comm (ba.compl b) b, ba.inf_compl_self] at this
    rw [h1, h2, ba.sup_bot]
  · apply ba.le_antisymm (ba.le_top _)
    have h1 : ba.le (ba.inf (ba.sup (ba.sup a b) (ba.compl a)) (ba.sup (ba.sup a b) (ba.compl b)))
                    (ba.sup (ba.sup a b) (ba.inf (ba.compl a) (ba.compl b))) := by
      rw [ba.inf_sup_left]
      apply ba.sup_le
      · exact ba.le_trans (ba.inf_le_right _ _) (ba.le_sup_left _ _)
      · rw [ba.inf_comm, ba.inf_sup_left]
        exact ba.sup_le
          (ba.le_trans (ba.inf_le_right _ _) (ba.le_sup_left _ _))
          (by rw [ba.inf_comm]; exact ba.le_sup_right _ _)
    have htop1 : ba.sup (ba.sup a b) (ba.compl a) = ba.top := by
      apply ba.le_antisymm (ba.le_top _)
      have : ba.le (ba.sup a (ba.compl a)) (ba.sup (ba.sup a b) (ba.compl a)) :=
        ba.sup_mono (ba.le_sup_left _ _) (ba.le_refl _)
      rwa [ba.sup_compl_self] at this
    have htop2 : ba.sup (ba.sup a b) (ba.compl b) = ba.top := by
      apply ba.le_antisymm (ba.le_top _)
      have : ba.le (ba.sup b (ba.compl b)) (ba.sup (ba.sup a b) (ba.compl b)) :=
        ba.sup_mono (ba.le_sup_right _ _) (ba.le_refl _)
      rwa [ba.sup_compl_self] at this
    rw [htop1, htop2, ba.inf_top] at h1
    exact h1

theorem compl_inf (a b : B) : ba.compl (ba.inf a b) = ba.sup (ba.compl a) (ba.compl b) := by
  have h := ba.compl_sup (ba.compl a) (ba.compl b)
  rw [ba.compl_compl, ba.compl_compl] at h
  have h2 := congrArg ba.compl h
  rw [ba.compl_compl] at h2
  exact h2.symm

theorem sdiff_eq_bot_iff {a b : B} : ba.sdiff a b = ba.bot ↔ ba.le a b := by
  unfold sdiff
  rw [ba.inf_eq_bot_iff_le_compl, ba.compl_compl]

theorem sup_sdiff_self (a b : B) : ba.sup (ba.inf a b) (ba.sdiff a b) = a := by
  unfold sdiff
  rw [← ba.inf_sup_left, ba.sup_compl_self, ba.inf_top]

theorem inf_sup_right (a b c : B) : ba.inf (ba.sup a b) c = ba.sup (ba.inf a c) (ba.inf b c) := by
  rw [ba.inf_comm, ba.inf_sup_left, ba.inf_comm c a, ba.inf_comm c b]

end BoolAlg

structure BoolHom {B C : Type u} (ba : BoolAlg B) (ca : BoolAlg C) where
  fn : B → C
  map_bot : fn ba.bot = ca.bot
  map_top : fn ba.top = ca.top
  map_inf : ∀ a b, fn (ba.inf a b) = ca.inf (fn a) (fn b)
  map_sup : ∀ a b, fn (ba.sup a b) = ca.sup (fn a) (fn b)
  map_compl : ∀ a, fn (ba.compl a) = ca.compl (fn a)

namespace BoolHom

theorem map_le {B C : Type u} {ba : BoolAlg B} {ca : BoolAlg C}
    (h : BoolHom ba ca) {a b : B} (hab : ba.le a b) : ca.le (h.fn a) (h.fn b) := by
  rw [ca.le_iff_inf_eq, ← h.map_inf, (ba.le_iff_inf_eq).mp hab]

theorem map_sdiff {B C : Type u} {ba : BoolAlg B} {ca : BoolAlg C}
    (h : BoolHom ba ca) (a b : B) : h.fn (ba.sdiff a b) = ca.sdiff (h.fn a) (h.fn b) := by
  unfold BoolAlg.sdiff
  rw [h.map_inf, h.map_compl]

end BoolHom

structure CompleteBoolAlg (B : Type u) extends BoolAlg B where
  sSup : (B → Prop) → B
  le_sSup : ∀ {S : B → Prop} {a : B}, S a → le a (sSup S)
  sSup_le : ∀ {S : B → Prop} {b : B}, (∀ a, S a → le a b) → le (sSup S) b

namespace CompleteBoolAlg

variable {B : Type u} (cba : CompleteBoolAlg B)

theorem inf_sSup (a : B) (S : B → Prop) :
    cba.inf a (cba.sSup S) = cba.sSup (fun x => ∃ s, S s ∧ x = cba.inf a s) := by
  apply cba.le_antisymm
  · rw [cba.inf_comm, cba.inf_le_iff_le_sup_compl]
    apply cba.sSup_le
    intro s hs
    rw [← cba.inf_le_iff_le_sup_compl, cba.inf_comm]
    exact cba.le_sSup ⟨s, hs, rfl⟩
  · apply cba.sSup_le
    rintro x ⟨s, hs, rfl⟩
    exact cba.inf_mono (cba.le_refl a) (cba.le_sSup hs)

end CompleteBoolAlg

structure CompleteBoolHom {B C : Type u} (ba : CompleteBoolAlg B) (ca : CompleteBoolAlg C)
    extends BoolHom ba.toBoolAlg ca.toBoolAlg where
  map_sSup : ∀ S : B → Prop, fn (ba.sSup S) = ca.sSup (fun y => ∃ x, S x ∧ y = fn x)

/-! ## Section 3: Theorem X2-1 Core (Complete Shift Element `s_j` & `b_*`) -/

section TheoremX2_1

variable {B : Type u} (cba : CompleteBoolAlg B) (j : BoolHom cba.toBoolAlg cba.toBoolAlg)

def shiftSup : B :=
  cba.sSup (fun x => ∃ b : B, x = cba.sdiff b (j.fn b))

def symmShiftSup : B :=
  cba.sSup (fun x => ∃ b : B, x = cba.symmDiff b (j.fn b))

def derangeSup : B :=
  cba.sSup (fun y => cba.inf y (j.fn y) = cba.bot)

def fixRegion : B :=
  cba.compl (shiftSup cba j)

/-- Pure Boolean identity (1): `⨆ b, (b \ j b) = ⨆ b, (b △ j b)`. -/
theorem shiftSup_eq_symmShiftSup : shiftSup cba j = symmShiftSup cba j := by
  apply cba.le_antisymm
  · apply cba.sSup_le
    rintro x ⟨b, rfl⟩
    exact cba.le_trans (cba.le_sup_left _ _) (cba.le_sSup ⟨b, rfl⟩)
  · apply cba.sSup_le
    rintro x ⟨b, rfl⟩
    apply cba.sup_le
    · exact cba.le_sSup ⟨b, rfl⟩
    · have hkey : cba.sdiff (j.fn b) b = cba.sdiff (cba.compl b) (j.fn (cba.compl b)) := by
        unfold BoolAlg.sdiff
        rw [j.map_compl, cba.compl_compl, cba.inf_comm]
      rw [hkey]
      exact cba.le_sSup ⟨cba.compl b, rfl⟩

/-- Pure Boolean identity (2): `⨆ b, (b \ j b) = ⨆ {y | y ∧ j y = 0}`. -/
theorem shiftSup_eq_derangeSup : shiftSup cba j = derangeSup cba j := by
  apply cba.le_antisymm
  · apply cba.sSup_le
    rintro x ⟨b, rfl⟩
    apply cba.le_sSup
    -- Show `(b \ j b) ∧ j(b \ j b) = 0`
    apply cba.le_antisymm _ (cba.bot_le _)
    have h1 : cba.le (cba.sdiff b (j.fn b)) b := cba.inf_le_left _ _
    have h2 : cba.le (j.fn (cba.sdiff b (j.fn b))) (j.fn b) := j.map_le h1
    have h3 : cba.le (cba.inf (cba.sdiff b (j.fn b)) (j.fn (cba.sdiff b (j.fn b))))
                     (cba.inf (cba.compl (j.fn b)) (j.fn b)) :=
      cba.inf_mono (cba.inf_le_right _ _) h2
    rwa [cba.inf_comm (cba.compl (j.fn b)), cba.inf_compl_self] at h3
  · apply cba.sSup_le
    intro y hy
    have hle : cba.le y (cba.compl (j.fn y)) := (cba.inf_eq_bot_iff_le_compl).mp hy
    have heq : y = cba.sdiff y (j.fn y) := ((cba.le_iff_inf_eq).mp hle).symm
    rw [heq]
    exact cba.le_sSup ⟨y, rfl⟩

/-- Exact characterization of `b_* = ¬ s_j`: `x ≤ b_* ↔ ∀ b ≤ x, b ≤ j b`. -/
theorem le_fixRegion_iff (x : B) :
    cba.le x (fixRegion cba j) ↔ (∀ b, cba.le b x → cba.le b (j.fn b)) := by
  unfold fixRegion shiftSup
  rw [← cba.inf_eq_bot_iff_le_compl]
  constructor
  · intro h b hbx
    rw [← cba.sdiff_eq_bot_iff]
    apply cba.le_antisymm _ (cba.bot_le _)
    have h1 : cba.le (cba.sdiff b (j.fn b))
                     (cba.inf x (cba.sSup (fun y => ∃ c, y = cba.sdiff c (j.fn c)))) :=
      cba.le_inf (cba.le_trans (cba.inf_le_left _ _) hbx) (cba.le_sSup ⟨b, rfl⟩)
    rwa [h] at h1
  · intro h
    rw [cba.inf_sSup]
    apply cba.le_antisymm _ (cba.bot_le _)
    apply cba.sSup_le
    rintro y ⟨_, ⟨b, rfl⟩, rfl⟩
    have hbx : cba.le (cba.inf x b) x := cba.inf_le_left _ _
    have hle : cba.le (cba.inf x b) (j.fn (cba.inf x b)) := h (cba.inf x b) hbx
    have hle2 : cba.le (cba.inf x b) (j.fn b) :=
      cba.le_trans hle (j.map_le (cba.inf_le_right x b))
    have heq : cba.inf x (cba.sdiff b (j.fn b)) = cba.sdiff (cba.inf x b) (j.fn b) := by
      unfold BoolAlg.sdiff
      exact (cba.inf_assoc x b (cba.compl (j.fn b))).symm
    rw [heq, (cba.sdiff_eq_bot_iff).mpr hle2]
    exact cba.le_refl _

/-- Exact symmetric characterization: `x ≤ b_* ↔ ∀ b, x ∧ j b = x ∧ b`. -/
theorem le_fixRegion_iff_inf_eq (x : B) :
    cba.le x (fixRegion cba j) ↔ (∀ b, cba.inf x (j.fn b) = cba.inf x b) := by
  rw [le_fixRegion_iff]
  constructor
  · intro h b
    apply cba.le_antisymm
    · have hnb : cba.le (cba.inf x (cba.compl b)) (j.fn (cba.inf x (cba.compl b))) :=
        h _ (cba.inf_le_left _ _)
      have hnb2 : cba.le (cba.inf x (cba.compl b)) (cba.compl (j.fn b)) := by
        rw [← j.map_compl]
        exact cba.le_trans hnb (j.map_le (cba.inf_le_right _ _))
      have hdisj : cba.inf (cba.inf x (j.fn b)) (cba.compl b) = cba.bot := by
        have h3 : cba.inf (cba.inf x (cba.compl b)) (j.fn b) = cba.bot :=
          (cba.inf_eq_bot_iff_le_compl).mpr hnb2
        calc cba.inf (cba.inf x (j.fn b)) (cba.compl b)
            = cba.inf x (cba.inf (j.fn b) (cba.compl b)) := cba.inf_assoc _ _ _
          _ = cba.inf x (cba.inf (cba.compl b) (j.fn b)) := by rw [cba.inf_comm (j.fn b)]
          _ = cba.inf (cba.inf x (cba.compl b)) (j.fn b) := (cba.inf_assoc _ _ _).symm
          _ = cba.bot := h3
      have hleb : cba.le (cba.inf x (j.fn b)) b := by
        have h1 := (cba.inf_eq_bot_iff_le_compl).mp hdisj
        rwa [cba.compl_compl] at h1
      exact cba.le_inf (cba.inf_le_left _ _) hleb
    · have hb : cba.le (cba.inf x b) (j.fn (cba.inf x b)) := h _ (cba.inf_le_left _ _)
      exact cba.le_inf (cba.inf_le_left _ _)
        (cba.le_trans hb (j.map_le (cba.inf_le_right _ _)))
  · intro h b hbx
    have h1 := h b
    rw [cba.inf_comm x b, (cba.le_iff_inf_eq).mp hbx] at h1
    have h2 : cba.le (cba.inf x (j.fn b)) (j.fn b) := cba.inf_le_right _ _
    rwa [h1] at h2

/-- Constructive density-of-derangements equivalence:
    `s_j = 1 ↔ (every x having no nonzero deranged y ≤ x must be 0)`. -/
theorem shiftSup_eq_top_iff_derangements_dense :
    shiftSup cba j = cba.top ↔
    (∀ x : B, (∀ y : B, cba.le y x → cba.inf y (j.fn y) = cba.bot → y = cba.bot) → x = cba.bot) := by
  rw [shiftSup_eq_derangeSup]
  constructor
  · intro htop x hnod
    have hx : x = cba.inf x (derangeSup cba j) := by rw [htop, cba.inf_top]
    rw [hx, derangeSup, cba.inf_sSup]
    apply cba.le_antisymm _ (cba.bot_le _)
    apply cba.sSup_le
    rintro z ⟨y, hy, rfl⟩
    have hsub : cba.inf (cba.inf x y) (j.fn (cba.inf x y)) = cba.bot := by
      apply cba.le_antisymm _ (cba.bot_le _)
      have h1 : cba.le (cba.inf (cba.inf x y) (j.fn (cba.inf x y))) (cba.inf y (j.fn y)) :=
        cba.inf_mono (cba.inf_le_right _ _) (j.map_le (cba.inf_le_right _ _))
      rwa [hy] at h1
    rw [hnod (cba.inf x y) (cba.inf_le_left _ _) hsub]
    exact cba.le_refl _
  · intro hdense
    apply cba.le_antisymm (cba.le_top _)
    have hzero : cba.compl (derangeSup cba j) = cba.bot := by
      apply hdense
      intro y hy hder
      have hyle : cba.le y (derangeSup cba j) := cba.le_sSup hder
      have hy0 : cba.inf y (cba.compl (derangeSup cba j)) = cba.bot := by
        apply cba.le_antisymm _ (cba.bot_le _)
        have h1 := cba.inf_mono hyle (cba.le_refl (cba.compl (derangeSup cba j)))
        rwa [cba.inf_compl_self] at h1
      rwa [(cba.le_iff_inf_eq).mp hy] at hy0
    have h1 := congrArg cba.compl hzero
    rw [cba.compl_compl, cba.compl_bot] at h1
    rw [h1]
    exact cba.le_refl _

/-- Every filter `G` containing `b_*` is automatically `j`-forward-invariant (`j[G] ⊆ G`). -/
theorem fixRegion_filter_invariant
    (G : B → Prop)
    (G_up : ∀ {a b}, G a → cba.le a b → G b)
    (G_inf : ∀ {a b}, G a → G b → G (cba.inf a b))
    (hmem : G (fixRegion cba j)) :
    ∀ b, G b → G (j.fn b) := by
  intro b hb
  have h1 : G (cba.inf (fixRegion cba j) b) := G_inf hmem hb
  have h2 : cba.le (cba.inf (fixRegion cba j) b) (j.fn (cba.inf (fixRegion cba j) b)) :=
    (le_fixRegion_iff cba j (fixRegion cba j)).mp (cba.le_refl _) _ (cba.inf_le_left _ _)
  have h3 : cba.le (cba.inf (fixRegion cba j) b) (j.fn b) :=
    cba.le_trans h2 (j.map_le (cba.inf_le_right _ _))
  exact G_up h1 h3

end TheoremX2_1

/-! ## Section 4: Theorem X2-4 Core (Complete Retraction ↔ Master-Condition Isomorphism) -/

section TheoremX2_4

variable {B C : Type u} (ba : CompleteBoolAlg B) (ca : CompleteBoolAlg C)
variable (j : CompleteBoolHom ba ca)

/-- A complete Boolean homomorphism `π : C → B ↾ b₀` retracting `j` below `b₀`. -/
structure CompleteRetraction (b₀ : B) where
  fn : C → B
  le_b0 : ∀ c, ba.le (fn c) b₀
  map_top : fn ca.top = b₀
  map_inf : ∀ x y, fn (ca.inf x y) = ba.inf (fn x) (fn y)
  map_compl : ∀ x, fn (ca.compl x) = ba.sdiff b₀ (fn x)
  map_sSup : ∀ S : C → Prop, fn (ca.sSup S) = ba.sSup (fun y => ∃ x, S x ∧ y = fn x)
  retract : ∀ b, ba.le b b₀ → fn (j.fn b) = b

/-- A master condition `c₀ ≤ j b₀` in `C` making `b ↦ c₀ ∧ j b` a Boolean isomorphism
    `B ↾ b₀ ≃ C ↾ c₀` (with explicit inverse `inv : C → B`). -/
structure MasterIso (b₀ : B) where
  c₀ : C
  c0_le : ca.le c₀ (j.fn b₀)
  inv : C → B
  inv_le : ∀ x, ba.le (inv x) b₀
  left_inv : ∀ b, ba.le b b₀ → inv (ca.inf c₀ (j.fn b)) = b
  right_inv : ∀ x, ca.le x c₀ → ca.inf c₀ (j.fn (inv x)) = x

/-- Theorem X2-4 Boolean Core:
    Existence of a complete retraction `π : C → B ↾ b₀` of `j` is equivalent to
    existence of a master condition `c₀ ≤ j b₀` making `b ↦ c₀ ∧ j b` an isomorphism `B ↾ b₀ ≃ C ↾ c₀`. -/
theorem complete_retraction_iff_master_iso (b₀ : B) :
    Nonempty (CompleteRetraction ba ca j b₀) ↔ Nonempty (MasterIso ba ca j b₀) := by
  constructor
  · rintro ⟨π⟩
    let k : C := ca.sSup (fun x => π.fn x = ba.bot)
    have hpk : π.fn k = ba.bot := by
      change π.fn (ca.sSup (fun x => π.fn x = ba.bot)) = ba.bot
      rw [π.map_sSup]
      apply ba.le_antisymm _ (ba.bot_le _)
      apply ba.sSup_le
      rintro y ⟨x, hx, rfl⟩
      rw [hx]; exact ba.le_refl _
    let c₀ : C := ca.compl k
    have hpc0 : π.fn c₀ = b₀ := by
      change π.fn (ca.compl k) = b₀
      rw [π.map_compl, hpk]
      unfold BoolAlg.sdiff
      rw [ba.compl_bot, ba.inf_top]
    have hc0_le : ca.le c₀ (j.fn b₀) := by
      have hnb0 : π.fn (ca.compl (j.fn b₀)) = ba.bot := by
        rw [π.map_compl, π.retract b₀ (ba.le_refl b₀)]
        exact ba.inf_compl_self b₀
      have hkle : ca.le (ca.compl (j.fn b₀)) k := ca.le_sSup hnb0
      have h1 := ca.compl_le_compl hkle
      rwa [ca.compl_compl] at h1
    refine ⟨⟨c₀, hc0_le, π.fn, π.le_b0, ?_, ?_⟩⟩
    · intro b hb
      rw [π.map_inf, hpc0, π.retract b hb, ba.inf_comm, (ba.le_iff_inf_eq).mp hb]
    · intro x hxc0
      -- Show `x = c₀ ∧ j(π x)` by proving `x △ (c₀ ∧ j(π x))` maps to `0` under `π`, hence `≤ k = ¬c₀`!
      have hpi_eq : π.fn (ca.inf c₀ (j.fn (π.fn x))) = π.fn x := by
        rw [π.map_inf, hpc0, π.retract (π.fn x) (π.le_b0 x),
            ba.inf_comm, (ba.le_iff_inf_eq).mp (π.le_b0 x)]
      have hpi_sdiff1 : π.fn (ca.sdiff x (ca.inf c₀ (j.fn (π.fn x)))) = ba.bot := by
        unfold BoolAlg.sdiff
        rw [π.map_inf, π.map_compl, hpi_eq]
        unfold BoolAlg.sdiff
        rw [← ba.inf_assoc, (ba.le_iff_inf_eq).mp (π.le_b0 x), ba.inf_compl_self]
      have hpi_sdiff2 : π.fn (ca.sdiff (ca.inf c₀ (j.fn (π.fn x))) x) = ba.bot := by
        unfold BoolAlg.sdiff
        rw [π.map_inf, hpi_eq, π.map_compl]
        unfold BoolAlg.sdiff
        rw [← ba.inf_assoc, (ba.le_iff_inf_eq).mp (π.le_b0 x), ba.inf_compl_self]
      have hle1 : ca.le (ca.sdiff x (ca.inf c₀ (j.fn (π.fn x)))) k := ca.le_sSup hpi_sdiff1
      have hle2 : ca.le (ca.sdiff (ca.inf c₀ (j.fn (π.fn x))) x) k := ca.le_sSup hpi_sdiff2
      have hbot1 : ca.sdiff x (ca.inf c₀ (j.fn (π.fn x))) = ca.bot := by
        apply ca.le_antisymm _ (ca.bot_le _)
        have ha : ca.le (ca.sdiff x (ca.inf c₀ (j.fn (π.fn x)))) c₀ :=
          ca.le_trans (ca.inf_le_left _ _) hxc0
        have hb := ca.le_inf hle1 ha
        rwa [ca.inf_compl_self] at hb
      have hbot2 : ca.sdiff (ca.inf c₀ (j.fn (π.fn x))) x = ca.bot := by
        apply ca.le_antisymm _ (ca.bot_le _)
        have ha : ca.le (ca.sdiff (ca.inf c₀ (j.fn (π.fn x))) x) c₀ :=
          ca.le_trans (ca.inf_le_left _ _) (ca.inf_le_left _ _)
        have hb := ca.le_inf hle2 ha
        rwa [ca.inf_compl_self] at hb
      exact ca.le_antisymm ((ca.sdiff_eq_bot_iff).mp hbot2) ((ca.sdiff_eq_bot_iff).mp hbot1)
  · rintro ⟨m⟩
    -- Define `π x := m.inv (m.c₀ ∧ x)`
    let πfn : C → B := fun x => m.inv (ca.inf m.c₀ x)
    have hmono : ∀ {x y : C}, ca.le x y → ba.le (πfn x) (πfn y) := by
      intro x y hxy
      have h1 : ca.le (ca.inf m.c₀ (j.fn (πfn x))) (ca.inf m.c₀ (j.fn (πfn y))) := by
        rw [m.right_inv _ (ca.inf_le_left _ _), m.right_inv _ (ca.inf_le_left _ _)]
        exact ca.inf_mono (ca.le_refl _) hxy
      -- Show `πfn x ≤ πfn y` using `left_inv` on `πfn x ∧ πfn y`
      have hinf_eq : ca.inf m.c₀ (j.fn (ba.inf (πfn x) (πfn y))) = ca.inf m.c₀ (j.fn (πfn x)) := by
        rw [j.map_inf]
        have heq : ca.inf m.c₀ (ca.inf (j.fn (πfn x)) (j.fn (πfn y))) =
                   ca.inf (ca.inf m.c₀ (j.fn (πfn x))) (ca.inf m.c₀ (j.fn (πfn y))) := by
          apply ca.le_antisymm
          · exact ca.le_inf
              (ca.le_inf (ca.inf_le_left _ _) (ca.le_trans (ca.inf_le_right _ _) (ca.inf_le_left _ _)))
              (ca.le_inf (ca.inf_le_left _ _) (ca.le_trans (ca.inf_le_right _ _) (ca.inf_le_right _ _)))
          · exact ca.le_inf
              (ca.le_trans (ca.inf_le_left _ _) (ca.inf_le_left _ _))
              (ca.le_inf (ca.le_trans (ca.inf_le_left _ _) (ca.inf_le_right _ _))
                         (ca.le_trans (ca.inf_le_right _ _) (ca.inf_le_right _ _)))
        rw [heq, (ca.le_iff_inf_eq).mp h1]
      have h2 := congrArg m.inv hinf_eq
      rw [m.left_inv _ (ba.le_trans (ba.inf_le_left _ _) (m.inv_le _)),
          m.left_inv _ (m.inv_le _)] at h2
      exact (ba.le_iff_inf_eq).mpr h2
    have hmap_inf : ∀ x y, πfn (ca.inf x y) = ba.inf (πfn x) (πfn y) := by
      intro x y
      apply ba.le_antisymm
      · exact ba.le_inf (hmono (ca.inf_le_left _ _)) (hmono (ca.inf_le_right _ _))
      · have hle : ca.le (ca.inf m.c₀ (j.fn (ba.inf (πfn x) (πfn y))))
                         (ca.inf m.c₀ (ca.inf x y)) := by
          rw [j.map_inf]
          have hpx : ca.inf m.c₀ (j.fn (πfn x)) = ca.inf m.c₀ x := m.right_inv _ (ca.inf_le_left _ _)
          have hpy : ca.inf m.c₀ (j.fn (πfn y)) = ca.inf m.c₀ y := m.right_inv _ (ca.inf_le_left _ _)
          have hx : ca.le (ca.inf m.c₀ (ca.inf (j.fn (πfn x)) (j.fn (πfn y)))) x := by
            have h1 : ca.le (ca.inf m.c₀ (ca.inf (j.fn (πfn x)) (j.fn (πfn y))))
                            (ca.inf m.c₀ (j.fn (πfn x))) :=
              ca.inf_mono (ca.le_refl _) (ca.inf_le_left _ _)
            rw [hpx] at h1
            exact ca.le_trans h1 (ca.inf_le_right _ _)
          have hy : ca.le (ca.inf m.c₀ (ca.inf (j.fn (πfn x)) (j.fn (πfn y)))) y := by
            have h1 : ca.le (ca.inf m.c₀ (ca.inf (j.fn (πfn x)) (j.fn (πfn y))))
                            (ca.inf m.c₀ (j.fn (πfn y))) :=
              ca.inf_mono (ca.le_refl _) (ca.inf_le_right _ _)
            rw [hpy] at h1
            exact ca.le_trans h1 (ca.inf_le_right _ _)
          exact ca.le_inf (ca.inf_le_left _ _) (ca.le_inf hx hy)
        have hstep := hmono hle
        have hls : πfn (ca.inf m.c₀ (j.fn (ba.inf (πfn x) (πfn y)))) = ba.inf (πfn x) (πfn y) := by
          change m.inv (ca.inf m.c₀ (ca.inf m.c₀ (j.fn (ba.inf (πfn x) (πfn y))))) = _
          rw [← ca.inf_assoc, ca.inf_self]
          exact m.left_inv _ (ba.le_trans (ba.inf_le_left _ _) (m.inv_le _))
        have hrs : πfn (ca.inf m.c₀ (ca.inf x y)) = πfn (ca.inf x y) := by
          change m.inv (ca.inf m.c₀ (ca.inf m.c₀ (ca.inf x y))) = _
          rw [← ca.inf_assoc, ca.inf_self]
        rwa [hls, hrs] at hstep
    have hmap_top : πfn ca.top = b₀ := by
      change m.inv (ca.inf m.c₀ ca.top) = b₀
      rw [ca.inf_top]
      have h1 : ca.inf m.c₀ (j.fn b₀) = m.c₀ := (ca.le_iff_inf_eq).mp m.c0_le
      rw [← h1]
      exact m.left_inv b₀ (ba.le_refl b₀)
    have hmap_compl : ∀ x, πfn (ca.compl x) = ba.sdiff b₀ (πfn x) := by
      intro x
      have h1 : ca.inf m.c₀ (j.fn (ba.sdiff b₀ (πfn x))) = ca.inf m.c₀ (ca.compl x) := by
        rw [j.map_sdiff]
        unfold BoolAlg.sdiff
        have hle1 : ca.inf m.c₀ (ca.inf (j.fn b₀) (ca.compl (j.fn (πfn x)))) =
                    ca.inf m.c₀ (ca.compl (j.fn (πfn x))) := by
          rw [← ca.inf_assoc, (ca.le_iff_inf_eq).mp m.c0_le]
        rw [hle1]
        have hpx : ca.inf m.c₀ (j.fn (πfn x)) = ca.inf m.c₀ x := m.right_inv _ (ca.inf_le_left _ _)
        apply ca.le_antisymm
        · apply ca.le_inf (ca.inf_le_left _ _)
          apply (ca.inf_eq_bot_iff_le_compl).mp
          rw [ca.inf_assoc, ca.inf_comm (ca.compl (j.fn (πfn x))) x, ← ca.inf_assoc, ← hpx,
              ca.inf_assoc, ca.inf_compl_self, ca.inf_bot]
        · apply ca.le_inf (ca.inf_le_left _ _)
          apply (ca.inf_eq_bot_iff_le_compl).mp
          rw [ca.inf_assoc, ca.inf_comm (ca.compl x) (j.fn (πfn x)), ← ca.inf_assoc, hpx,
              ca.inf_assoc, ca.inf_compl_self, ca.inf_bot]
      change m.inv (ca.inf m.c₀ (ca.compl x)) = _
      rw [← h1]
      exact m.left_inv _ (ba.inf_le_left _ _)
    have hmap_sSup : ∀ S : C → Prop,
        πfn (ca.sSup S) = ba.sSup (fun y => ∃ x, S x ∧ y = πfn x) := by
      intro S
      let sB : B := ba.sSup (fun y => ∃ x, S x ∧ y = πfn x)
      have hsB_le : ba.le sB b₀ := by
        apply ba.sSup_le
        rintro y ⟨x, _, rfl⟩
        exact m.inv_le _
      apply ba.le_antisymm
      · -- Show `c₀ ∧ sSup S ≤ c₀ ∧ j(sB)`
        have hle : ca.le (ca.inf m.c₀ (ca.sSup S)) (ca.inf m.c₀ (j.fn sB)) := by
          rw [ca.inf_sSup]
          apply ca.sSup_le
          rintro z ⟨x, hx, rfl⟩
          have hxle : ba.le (πfn x) sB := ba.le_sSup ⟨x, hx, rfl⟩
          rw [← m.right_inv (ca.inf m.c₀ x) (ca.inf_le_left _ _)]
          exact ca.inf_mono (ca.le_refl _) (j.map_le hxle)
        have hstep := hmono hle
        have hls : πfn (ca.inf m.c₀ (ca.sSup S)) = πfn (ca.sSup S) := by
          change m.inv (ca.inf m.c₀ (ca.inf m.c₀ (ca.sSup S))) = _
          rw [← ca.inf_assoc, ca.inf_self]
        have hrs : πfn (ca.inf m.c₀ (j.fn sB)) = sB := by
          change m.inv (ca.inf m.c₀ (ca.inf m.c₀ (j.fn sB))) = _
          rw [← ca.inf_assoc, ca.inf_self]
          exact m.left_inv sB hsB_le
        rwa [hls, hrs] at hstep
      · apply ba.sSup_le
        rintro y ⟨x, hx, rfl⟩
        exact hmono (ca.le_sSup hx)
    refine ⟨⟨πfn, fun c => m.inv_le _, hmap_top, hmap_inf, hmap_compl, hmap_sSup, ?_⟩⟩
    intro b hb
    exact m.left_inv b hb

end TheoremX2_4

/-! ## Section 5: Attack X2-B Core (Finite Shift-Coloring Equivalence) -/

section FiniteShiftColoring

variable {B : Type u} (ba : BoolAlg B) (j : BoolHom ba ba)

def listSup : List B → B
  | [] => ba.bot
  | x :: xs => ba.sup x (listSup xs)

theorem le_listSup_of_mem {a : B} : ∀ {L : List B}, a ∈ L → ba.le a (listSup ba L)
  | [], h => nomatch h
  | x :: xs, h => by
    cases h with
    | head => exact ba.le_sup_left _ _
    | tail _ hmem => exact ba.le_trans (le_listSup_of_mem hmem) (ba.le_sup_right _ _)

theorem listSup_le_of_all {u : B} : ∀ {L : List B}, (∀ a ∈ L, ba.le a u) → ba.le (listSup ba L) u
  | [], _ => ba.bot_le u
  | x :: xs, h =>
    ba.sup_le (h x (List.Mem.head xs))
              (listSup_le_of_all (fun a ha => h a (List.Mem.tail x ha)))

theorem listSup_append (L1 L2 : List B) :
    listSup ba (L1 ++ L2) = ba.sup (listSup ba L1) (listSup ba L2) := by
  induction L1 with
  | nil => exact (ba.bot_sup _).symm
  | cons x xs ih =>
    change ba.sup x (listSup ba (xs ++ L2)) = ba.sup (ba.sup x (listSup ba xs)) (listSup ba L2)
    rw [ih, ba.sup_assoc]

theorem inf_listSup (a : B) (L : List B) :
    ba.inf a (listSup ba L) = listSup ba (L.map (ba.inf a)) := by
  induction L with
  | nil => exact ba.inf_bot a
  | cons x xs ih =>
    change ba.inf a (ba.sup x (listSup ba xs)) = ba.sup (ba.inf a x) (listSup ba (xs.map (ba.inf a)))
    rw [ba.inf_sup_left, ih]

/-- Atoms generated by a finite list `L` of elements of `B`. -/
def atomsOf : List B → List B
  | [] => [ba.top]
  | b :: bs =>
    let rest := atomsOf bs
    rest.map (ba.inf b) ++ rest.map (ba.inf (ba.compl b))

theorem listSup_atomsOf (L : List B) : listSup ba (atomsOf ba L) = ba.top := by
  induction L with
  | nil =>
    change ba.sup ba.top ba.bot = ba.top
    exact ba.sup_bot ba.top
  | cons b bs ih =>
    change listSup ba ((atomsOf ba bs).map (ba.inf b) ++ (atomsOf ba bs).map (ba.inf (ba.compl b))) = ba.top
    rw [listSup_append, ← inf_listSup, ← inf_listSup, ih, ba.inf_top, ba.inf_top, ba.sup_compl_self]

theorem atomsOf_decides (L : List B) :
    ∀ a ∈ atomsOf ba L, ∀ b ∈ L, ba.le a b ∨ ba.le a (ba.compl b) := by
  induction L with
  | nil => intro _ _ _ hb; exact nomatch hb
  | cons x xs ih =>
    intro a ha b hb
    change a ∈ (atomsOf ba xs).map (ba.inf x) ++ (atomsOf ba xs).map (ba.inf (ba.compl x)) at ha
    rcases List.mem_append.mp ha with hL | hR
    · rcases List.mem_map.mp hL with ⟨r, hr, rfl⟩
      cases hb with
      | head => exact Or.inl (ba.inf_le_left _ _)
      | tail _ hxs =>
        rcases ih r hr b hxs with h1 | h2
        · exact Or.inl (ba.le_trans (ba.inf_le_right _ _) h1)
        · exact Or.inr (ba.le_trans (ba.inf_le_right _ _) h2)
    · rcases List.mem_map.mp hR with ⟨r, hr, rfl⟩
      cases hb with
      | head => exact Or.inr (ba.inf_le_left _ _)
      | tail _ hxs =>
        rcases ih r hr b hxs with h1 | h2
        · exact Or.inl (ba.le_trans (ba.inf_le_right _ _) h1)
        · exact Or.inr (ba.le_trans (ba.inf_le_right _ _) h2)

theorem atomsOf_pairwise_disjoint (L : List B) :
    (atomsOf ba L).Pairwise (fun u v => ba.inf u v = ba.bot) := by
  induction L with
  | nil =>
    exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | cons x xs ih =>
    change ((atomsOf ba xs).map (ba.inf x) ++ (atomsOf ba xs).map (ba.inf (ba.compl x))).Pairwise _
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact ih.map (ba.inf x) (fun {u v} huv => by
        apply ba.le_antisymm _ (ba.bot_le _)
        have h1 : ba.le (ba.inf (ba.inf x u) (ba.inf x v)) (ba.inf u v) :=
          ba.inf_mono (ba.inf_le_right _ _) (ba.inf_le_right _ _)
        rwa [huv] at h1)
    · exact ih.map (ba.inf (ba.compl x)) (fun {u v} huv => by
        apply ba.le_antisymm _ (ba.bot_le _)
        have h1 : ba.le (ba.inf (ba.inf (ba.compl x) u) (ba.inf (ba.compl x) v)) (ba.inf u v) :=
          ba.inf_mono (ba.inf_le_right _ _) (ba.inf_le_right _ _)
        rwa [huv] at h1)
    · intro a ha b hb
      rcases List.mem_map.mp ha with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨v, _, rfl⟩
      apply ba.le_antisymm _ (ba.bot_le _)
      have h1 : ba.le (ba.inf (ba.inf x u) (ba.inf (ba.compl x) v)) (ba.inf x (ba.compl x)) :=
        ba.inf_mono (ba.inf_le_left _ _) (ba.inf_le_left _ _)
      rwa [ba.inf_compl_self] at h1

/-- Exact Finite Shift-Coloring Equivalence:
    `1 ∈ I_j(B)` iff there exists a finite pairwise-disjoint partition `A` of `1`
    with `a ∧ j a = 0` for every `a ∈ A`. -/
theorem finite_shift_coloring_iff_top_in_ideal :
    (∃ L : List B, listSup ba (L.map (fun b => ba.symmDiff b (j.fn b))) = ba.top) ↔
    (∃ A : List B, A.Pairwise (fun u v => ba.inf u v = ba.bot) ∧
                   listSup ba A = ba.top ∧
                   ∀ a ∈ A, ba.inf a (j.fn a) = ba.bot) := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨atomsOf ba L, atomsOf_pairwise_disjoint ba L, listSup_atomsOf ba L, ?_⟩
    intro a ha
    have hle_comp : ∀ b ∈ L, ba.le (ba.inf a (j.fn a)) (ba.compl (ba.symmDiff b (j.fn b))) := by
      intro b hb
      -- Show `a ∧ j a` is disjoint from `b △ j b = (b \ j b) ∨ (j b \ b)`
      apply (ba.inf_eq_bot_iff_le_compl).mp
      unfold BoolAlg.symmDiff BoolAlg.sdiff
      rw [ba.inf_sup_left]
      rcases atomsOf_decides ba L a ha b hb with h1 | h2
      · have hj1 : ba.le (j.fn a) (j.fn b) := j.map_le h1
        have t1 : ba.inf (ba.inf a (j.fn a)) (ba.inf b (ba.compl (j.fn b))) = ba.bot := by
          apply ba.le_antisymm _ (ba.bot_le _)
          have h : ba.le (ba.inf (ba.inf a (j.fn a)) (ba.inf b (ba.compl (j.fn b))))
                         (ba.inf (j.fn b) (ba.compl (j.fn b))) :=
            ba.inf_mono (ba.le_trans (ba.inf_le_right _ _) hj1) (ba.inf_le_right _ _)
          rwa [ba.inf_compl_self] at h
        have t2 : ba.inf (ba.inf a (j.fn a)) (ba.inf (j.fn b) (ba.compl b)) = ba.bot := by
          apply ba.le_antisymm _ (ba.bot_le _)
          have h : ba.le (ba.inf (ba.inf a (j.fn a)) (ba.inf (j.fn b) (ba.compl b)))
                         (ba.inf b (ba.compl b)) :=
            ba.inf_mono (ba.le_trans (ba.inf_le_left _ _) h1) (ba.inf_le_right _ _)
          rwa [ba.inf_compl_self] at h
        rw [t1, t2, ba.sup_bot]
      · have hj2 : ba.le (j.fn a) (ba.compl (j.fn b)) := by
          rw [← j.map_compl]; exact j.map_le h2
        have t1 : ba.inf (ba.inf a (j.fn a)) (ba.inf b (ba.compl (j.fn b))) = ba.bot := by
          apply ba.le_antisymm _ (ba.bot_le _)
          have h : ba.le (ba.inf (ba.inf a (j.fn a)) (ba.inf b (ba.compl (j.fn b))))
                         (ba.inf (ba.compl b) b) :=
            ba.inf_mono (ba.le_trans (ba.inf_le_left _ _) h2) (ba.inf_le_left _ _)
          rwa [ba.inf_comm (ba.compl b) b, ba.inf_compl_self] at h
        have t2 : ba.inf (ba.inf a (j.fn a)) (ba.inf (j.fn b) (ba.compl b)) = ba.bot := by
          apply ba.le_antisymm _ (ba.bot_le _)
          have h : ba.le (ba.inf (ba.inf a (j.fn a)) (ba.inf (j.fn b) (ba.compl b)))
                         (ba.inf (ba.compl (j.fn b)) (j.fn b)) :=
            ba.inf_mono (ba.le_trans (ba.inf_le_right _ _) hj2) (ba.inf_le_left _ _)
          rwa [ba.inf_comm (ba.compl (j.fn b)), ba.inf_compl_self] at h
        rw [t1, t2, ba.sup_bot]
    -- Now `a ∧ j a` is disjoint from `listSup (L.map (b ↦ b △ j b)) = top`!
    have hdisj_all : ba.inf (ba.inf a (j.fn a)) (listSup ba (L.map (fun b => ba.symmDiff b (j.fn b)))) = ba.bot := by
      rw [inf_listSup]
      apply ba.le_antisymm _ (ba.bot_le _)
      apply listSup_le_of_all
      intro z hz
      rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
      rcases List.mem_map.mp hw with ⟨b, hb, rfl⟩
      rw [(ba.inf_eq_bot_iff_le_compl).mpr (hle_comp b hb)]
      exact ba.le_refl _
    rwa [hL, ba.inf_top] at hdisj_all
  · rintro ⟨A, _, htop, hder⟩
    refine ⟨A, ?_⟩
    apply ba.le_antisymm (ba.le_top _)
    rw [← htop]
    apply listSup_le_of_all
    intro a ha
    have hle : ba.le a (ba.sdiff a (j.fn a)) := by
      unfold BoolAlg.sdiff
      exact ba.le_inf (ba.le_refl a) ((ba.inf_eq_bot_iff_le_compl).mp (hder a ha))
    exact ba.le_trans hle (ba.le_trans (ba.le_sup_left _ _)
      (le_listSup_of_mem ba (List.mem_map_of_mem ha)))

end FiniteShiftColoring

/-! ## Section 6: Theorem X2-2 Core (Choice-Free σ-Oscillation 3-Coloring Theorem!) -/

structure SigmaBoolAlg (B : Type u) extends BoolAlg B where
  iSup : (Nat → B) → B
  le_iSup : ∀ (f : Nat → B) (n : Nat), le (f n) (iSup f)
  iSup_le : ∀ {f : Nat → B} {u : B}, (∀ n, le (f n) u) → le (iSup f) u

namespace SigmaBoolAlg

variable {B : Type u} (sba : SigmaBoolAlg B)

def iInf (f : Nat → B) : B :=
  sba.compl (sba.iSup (fun n => sba.compl (f n)))

theorem iInf_le (f : Nat → B) (n : Nat) : sba.le (sba.iInf f) (f n) := by
  unfold iInf
  rw [← sba.compl_compl (f n)]
  exact sba.compl_le_compl (sba.le_iSup (fun m => sba.compl (f m)) n)

theorem le_iInf {f : Nat → B} {l : B} (hl : ∀ n, sba.le l (f n)) : sba.le l (sba.iInf f) := by
  unfold iInf
  rw [← sba.compl_compl l]
  apply sba.compl_le_compl
  apply sba.iSup_le
  intro n
  exact sba.compl_le_compl (hl n)

theorem inf_iSup (a : B) (f : Nat → B) :
    sba.inf a (sba.iSup f) = sba.iSup (fun n => sba.inf a (f n)) := by
  apply sba.le_antisymm
  · rw [sba.inf_comm, sba.inf_le_iff_le_sup_compl]
    apply sba.iSup_le
    intro n
    rw [← sba.inf_le_iff_le_sup_compl, sba.inf_comm]
    exact sba.le_iSup (fun m => sba.inf a (f m)) n
  · apply sba.iSup_le
    intro n
    exact sba.inf_mono (sba.le_refl a) (sba.le_iSup f n)

theorem iSup_inf (f : Nat → B) (a : B) :
    sba.inf (sba.iSup f) a = sba.iSup (fun n => sba.inf (f n) a) := by
  rw [sba.inf_comm, sba.inf_iSup]
  apply sba.le_antisymm
  · apply sba.iSup_le; intro n
    rw [sba.inf_comm a (f n)]
    exact sba.le_iSup (fun m => sba.inf (f m) a) n
  · apply sba.iSup_le; intro n
    rw [sba.inf_comm (f n) a]
    exact sba.le_iSup (fun m => sba.inf a (f m)) n

theorem iSup_inf_iSup (f g : Nat → B) :
    sba.inf (sba.iSup f) (sba.iSup g) = sba.iSup (fun n => sba.iSup (fun m => sba.inf (f n) (g m))) := by
  rw [sba.iSup_inf]
  apply sba.le_antisymm
  · apply sba.iSup_le; intro n
    rw [sba.inf_iSup]
    exact sba.le_iSup (fun k => sba.iSup (fun m => sba.inf (f k) (g m))) n
  · apply sba.iSup_le; intro n
    rw [← sba.inf_iSup]
    exact sba.le_iSup (fun k => sba.inf (f k) (sba.iSup g)) n

end SigmaBoolAlg

structure SigmaBoolHom {B C : Type u} (ba : SigmaBoolAlg B) (ca : SigmaBoolAlg C)
    extends BoolHom ba.toBoolAlg ca.toBoolAlg where
  map_iSup : ∀ f : Nat → B, fn (ba.iSup f) = ca.iSup (fun n => fn (f n))

section TheoremX2_2

def iterJ {B : Type u} {sba : SigmaBoolAlg B} (j : SigmaBoolHom sba sba) : Nat → B → B
  | 0, c => c
  | n + 1, c => j.fn (iterJ j n c)

theorem iterJ_succ {B : Type u} {sba : SigmaBoolAlg B} (j : SigmaBoolHom sba sba)
    (n : Nat) (c : B) : iterJ j (n + 1) c = j.fn (iterJ j n c) := rfl

variable {B : Type u} (sba : SigmaBoolAlg B) (j : SigmaBoolHom sba sba)

/-- Finite prefix meet `⋀_{i < k} f i` (with `k = 0` giving `top`). -/
def finInf (f : Nat → B) : Nat → B
  | 0 => sba.top
  | k + 1 => sba.inf (finInf f k) (f k)

theorem finInf_le (f : Nat → B) : ∀ {k i : Nat}, i < k → sba.le (finInf sba f k) (f i)
  | 0, _, hi => nomatch hi
  | k + 1, i, hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact sba.le_trans (sba.inf_le_left _ _) (finInf_le f hlt)
    · exact sba.inf_le_right _ _

theorem map_finInf (f : Nat → B) (k : Nat) :
    j.fn (finInf sba f k) = finInf sba (fun i => j.fn (f i)) k := by
  induction k with
  | zero => exact j.map_top
  | succ k ih =>
    change j.fn (sba.inf (finInf sba f k) (f k)) = sba.inf (finInf sba (fun i => j.fn (f i)) k) (j.fn (f k))
    rw [j.map_inf, ih]

/-- Run-length atom `e1 c k = (⋀_{i < k} c_i) ∧ ¬ c_k` (for `k ≥ 1`; `0` at `k = 0`). -/
def run1 (sba : SigmaBoolAlg B) (j : SigmaBoolHom sba sba) (c : B) : Nat → B
  | 0 => sba.bot
  | k + 1 => sba.inf (finInf sba (fun i => iterJ j i c) (k + 1)) (sba.compl (iterJ j (k + 1) c))

/-- Run-length atom `e0 c k = (⋀_{i < k} ¬ c_i) ∧ c_k` (for `k ≥ 1`; `0` at `k = 0`). -/
def run0 (sba : SigmaBoolAlg B) (j : SigmaBoolHom sba sba) (c : B) : Nat → B
  | 0 => sba.bot
  | k + 1 => sba.inf (finInf sba (fun i => sba.compl (iterJ j i c)) (k + 1)) (iterJ j (k + 1) c)

/-- Telescoping join: `⨆_{1 ≤ k ≤ N} run1 c k = c₀ \ ⋀_{i ≤ N} c_i`. -/
def finSup (g : Nat → B) : Nat → B
  | 0 => sba.bot
  | n + 1 => sba.sup (finSup g n) (g n)

theorem finSup_le_iSup (g : Nat → B) (n : Nat) : sba.le (finSup sba g n) (sba.iSup g) := by
  induction n with
  | zero => exact sba.bot_le _
  | succ n ih => exact sba.sup_le ih (sba.le_iSup g n)

theorem telescope_run1 (c : B) (N : Nat) :
    sba.sup (finSup sba (run1 sba j c) (N + 1)) (finInf sba (fun i => iterJ j i c) (N + 1)) = c := by
  induction N with
  | zero =>
    change sba.sup (sba.sup sba.bot sba.bot) (sba.inf sba.top c) = c
    rw [sba.sup_bot, sba.bot_sup, sba.top_inf]
  | succ N ih =>
    change sba.sup (sba.sup (finSup sba (run1 sba j c) (N + 1))
                            (sba.inf (finInf sba (fun i => iterJ j i c) (N + 1))
                                     (sba.compl (iterJ j (N + 1) c))))
                   (sba.inf (finInf sba (fun i => iterJ j i c) (N + 1))
                            (iterJ j (N + 1) c)) = c
    rw [sba.sup_assoc, sba.sup_comm (sba.inf _ (sba.compl _)), ← sba.inf_sup_left,
        sba.sup_compl_self, sba.inf_top, ih]

theorem telescope_run0 (c : B) (N : Nat) :
    sba.sup (finSup sba (run0 sba j c) (N + 1))
            (finInf sba (fun i => sba.compl (iterJ j i c)) (N + 1)) = sba.compl c := by
  induction N with
  | zero =>
    change sba.sup (sba.sup sba.bot sba.bot) (sba.inf sba.top (sba.compl c)) = sba.compl c
    rw [sba.sup_bot, sba.bot_sup, sba.top_inf]
  | succ N ih =>
    change sba.sup (sba.sup (finSup sba (run0 sba j c) (N + 1))
                            (sba.inf (finInf sba (fun i => sba.compl (iterJ j i c)) (N + 1))
                                     (iterJ j (N + 1) c)))
                   (sba.inf (finInf sba (fun i => sba.compl (iterJ j i c)) (N + 1))
                            (sba.compl (iterJ j (N + 1) c))) = sba.compl c
    rw [sba.sup_assoc, ← sba.inf_sup_left, sba.sup_compl_self, sba.inf_top, ih]

theorem iSup_run1_eq (c : B) (hinf : sba.iInf (fun i => iterJ j i c) = sba.bot) :
    sba.iSup (run1 sba j c) = c := by
  apply sba.le_antisymm
  · apply sba.iSup_le
    intro k
    cases k with
    | zero => exact sba.bot_le c
    | succ k =>
      exact sba.le_trans (sba.inf_le_left _ _) (finInf_le sba (fun i => iterJ j i c) (Nat.zero_lt_succ k))
  · -- Show `c ∧ ¬(iSup (run1 c)) ≤ iInf (iterJ c) = bot`
    have hdisj : sba.inf c (sba.compl (sba.iSup (run1 sba j c))) = sba.bot := by
      apply sba.le_antisymm _ (sba.bot_le _)
      rw [← hinf]
      apply sba.le_iInf
      intro N
      have htel := telescope_run1 sba j c N
      have hle_sup : sba.le c (sba.sup (sba.iSup (run1 sba j c))
                                       (finInf sba (fun i => iterJ j i c) (N + 1))) := by
        have h1 := sba.sup_mono (finSup_le_iSup sba (run1 sba j c) (N + 1))
                                (sba.le_refl (finInf sba (fun i => iterJ j i c) (N + 1)))
        rwa [htel] at h1
      have hle_fin : sba.le (sba.inf c (sba.compl (sba.iSup (run1 sba j c))))
                            (finInf sba (fun i => iterJ j i c) (N + 1)) := by
        rw [sba.inf_le_iff_le_sup_compl, sba.compl_compl]
        exact hle_sup
      exact sba.le_trans hle_fin (finInf_le sba (fun i => iterJ j i c) (Nat.lt_succ_self N))
    have h1 := (sba.inf_eq_bot_iff_le_compl).mp hdisj
    rwa [sba.compl_compl] at h1

theorem iSup_run0_eq (c : B) (hsup : sba.iSup (fun i => iterJ j i c) = sba.top) :
    sba.iSup (run0 sba j c) = sba.compl c := by
  apply sba.le_antisymm
  · apply sba.iSup_le
    intro k
    cases k with
    | zero => exact sba.bot_le _
    | succ k =>
      exact sba.le_trans (sba.inf_le_left _ _)
        (finInf_le sba (fun i => sba.compl (iterJ j i c)) (Nat.zero_lt_succ k))
  · have hinf0 : sba.iInf (fun i => sba.compl (iterJ j i c)) = sba.bot := by
      unfold SigmaBoolAlg.iInf
      have hcc : (fun n => sba.compl (sba.compl (iterJ j n c))) = (fun n => iterJ j n c) := by
        funext n; exact sba.compl_compl _
      rw [hcc, hsup, sba.compl_top]
    have hdisj : sba.inf (sba.compl c) (sba.compl (sba.iSup (run0 sba j c))) = sba.bot := by
      apply sba.le_antisymm _ (sba.bot_le _)
      rw [← hinf0]
      apply sba.le_iInf
      intro N
      have htel := telescope_run0 sba j c N
      have hle_sup : sba.le (sba.compl c)
                            (sba.sup (sba.iSup (run0 sba j c))
                                     (finInf sba (fun i => sba.compl (iterJ j i c)) (N + 1))) := by
        rw [← htel]
        exact sba.sup_mono (finSup_le_iSup sba _ (N + 1)) (sba.le_refl _)
      have hle_fin : sba.le (sba.inf (sba.compl c) (sba.compl (sba.iSup (run0 sba j c))))
                            (finInf sba (fun i => sba.compl (iterJ j i c)) (N + 1)) := by
        rw [sba.inf_le_iff_le_sup_compl, sba.compl_compl]
        exact hle_sup
      exact sba.le_trans hle_fin
        (finInf_le sba (fun i => sba.compl (iterJ j i c)) (Nat.lt_succ_self N))
    have h1 := (sba.inf_eq_bot_iff_le_compl).mp hdisj
    rwa [sba.compl_compl] at h1

theorem run1_disj_run0 (c : B) (k l : Nat) :
    sba.inf (run1 sba j c k) (run0 sba j c l) = sba.bot := by
  cases k with
  | zero => exact sba.bot_inf _
  | succ k =>
    cases l with
    | zero => exact sba.inf_bot _
    | succ l =>
      apply sba.le_antisymm _ (sba.bot_le _)
      have h1 : sba.le (run1 sba j c (k + 1)) c :=
        sba.le_trans (sba.inf_le_left _ _) (finInf_le sba _ (Nat.zero_lt_succ k))
      have h2 : sba.le (run0 sba j c (l + 1)) (sba.compl c) :=
        sba.le_trans (sba.inf_le_left _ _) (finInf_le sba _ (Nat.zero_lt_succ l))
      have h3 := sba.inf_mono h1 h2
      rwa [sba.inf_compl_self] at h3

theorem run1_disj_run1 (c : B) {k l : Nat} (hne : k ≠ l) :
    sba.inf (run1 sba j c k) (run1 sba j c l) = sba.bot := by
  cases k with
  | zero => exact sba.bot_inf _
  | succ k =>
    cases l with
    | zero => exact sba.inf_bot _
    | succ l =>
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · apply sba.le_antisymm _ (sba.bot_le _)
        have h1 : sba.le (run1 sba j c (k + 1)) (sba.compl (iterJ j (k + 1) c)) := sba.inf_le_right _ _
        have h2 : sba.le (run1 sba j c (l + 1)) (iterJ j (k + 1) c) :=
          sba.le_trans (sba.inf_le_left _ _) (finInf_le sba _ hlt)
        have h3 := sba.inf_mono h1 h2
        rwa [sba.inf_comm (sba.compl _), sba.inf_compl_self] at h3
      · apply sba.le_antisymm _ (sba.bot_le _)
        have h1 : sba.le (run1 sba j c (k + 1)) (iterJ j (l + 1) c) :=
          sba.le_trans (sba.inf_le_left _ _) (finInf_le sba _ hgt)
        have h2 : sba.le (run1 sba j c (l + 1)) (sba.compl (iterJ j (l + 1) c)) := sba.inf_le_right _ _
        have h3 := sba.inf_mono h1 h2
        rwa [sba.inf_compl_self] at h3

theorem run0_disj_run0 (c : B) {k l : Nat} (hne : k ≠ l) :
    sba.inf (run0 sba j c k) (run0 sba j c l) = sba.bot := by
  cases k with
  | zero => exact sba.bot_inf _
  | succ k =>
    cases l with
    | zero => exact sba.inf_bot _
    | succ l =>
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · apply sba.le_antisymm _ (sba.bot_le _)
        have h1 : sba.le (run0 sba j c (k + 1)) (iterJ j (k + 1) c) := sba.inf_le_right _ _
        have h2 : sba.le (run0 sba j c (l + 1)) (sba.compl (iterJ j (k + 1) c)) :=
          sba.le_trans (sba.inf_le_left _ _) (finInf_le sba _ hlt)
        have h3 := sba.inf_mono h1 h2
        rwa [sba.inf_compl_self] at h3
      · apply sba.le_antisymm _ (sba.bot_le _)
        have h1 : sba.le (run0 sba j c (k + 1)) (sba.compl (iterJ j (l + 1) c)) :=
          sba.le_trans (sba.inf_le_left _ _) (finInf_le sba _ hgt)
        have h2 : sba.le (run0 sba j c (l + 1)) (iterJ j (l + 1) c) := sba.inf_le_right _ _
        have h3 := sba.inf_mono h1 h2
        rwa [sba.inf_comm (sba.compl _), sba.inf_compl_self] at h3

/-- Helper: `j (run1 c (l+1)) ≤ c_{i+1}` for all `i ≤ l`, and `≤ ¬ c_{l+2}`. -/
theorem j_run1_le_pos (c : B) {l i : Nat} (hi : i < l + 1) :
    sba.le (j.fn (run1 sba j c (l + 1))) (iterJ j (i + 1) c) := by
  have h1 : sba.le (run1 sba j c (l + 1)) (iterJ j i c) :=
    sba.le_trans (sba.inf_le_left _ _) (finInf_le sba _ hi)
  exact j.map_le h1

theorem j_run1_le_neg (c : B) (l : Nat) :
    sba.le (j.fn (run1 sba j c (l + 1))) (sba.compl (iterJ j (l + 2) c)) := by
  have h1 : sba.le (run1 sba j c (l + 1)) (sba.compl (iterJ j (l + 1) c)) := sba.inf_le_right _ _
  have h2 := j.map_le h1
  rwa [j.map_compl] at h2

theorem j_run0_le_neg (c : B) {l i : Nat} (hi : i < l + 1) :
    sba.le (j.fn (run0 sba j c (l + 1))) (sba.compl (iterJ j (i + 1) c)) := by
  have h1 : sba.le (run0 sba j c (l + 1)) (sba.compl (iterJ j i c)) :=
    sba.le_trans (sba.inf_le_left _ _) (finInf_le sba _ hi)
  have h2 := j.map_le h1
  rwa [j.map_compl] at h2

theorem j_run0_le_pos (c : B) (l : Nat) :
    sba.le (j.fn (run0 sba j c (l + 1))) (iterJ j (l + 2) c) := by
  have h1 : sba.le (run0 sba j c (l + 1)) (iterJ j (l + 1) c) := sba.inf_le_right _ _
  exact j.map_le h1

/-- Key shift-disjointness for `run1`: `run1 c k ∧ j (run1 c l) = 0` unless `k = l + 1` (with `l ≥ 1`). -/
theorem run1_inf_j_run1_eq_bot (c : B) {k l : Nat} (hne : k ≠ l + 1) :
    sba.inf (run1 sba j c k) (j.fn (run1 sba j c l)) = sba.bot := by
  cases k with
  | zero => exact sba.bot_inf _
  | succ k' =>
    cases l with
    | zero => change sba.inf _ (j.fn sba.bot) = sba.bot; rw [j.map_bot]; exact sba.inf_bot _
    | succ l' =>
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · -- `k' + 1 < l' + 2`, so `k' < l' + 1`: `run1 (k'+1) ≤ ¬ c_{k'+1}` while `j(run1 (l'+1)) ≤ c_{k'+1}`
        apply sba.le_antisymm _ (sba.bot_le _)
        have h1 : sba.le (run1 sba j c (k' + 1)) (sba.compl (iterJ j (k' + 1) c)) := sba.inf_le_right _ _
        have h2 : sba.le (j.fn (run1 sba j c (l' + 1))) (iterJ j (k' + 1) c) :=
          j_run1_le_pos sba j c (Nat.lt_of_succ_lt_succ hlt)
        have h3 := sba.inf_mono h1 h2
        rwa [sba.inf_comm (sba.compl _), sba.inf_compl_self] at h3
      · -- `l' + 2 < k' + 1`: `run1 (k'+1) ≤ c_{l'+2}` while `j(run1 (l'+1)) ≤ ¬ c_{l'+2}`
        apply sba.le_antisymm _ (sba.bot_le _)
        have h1 : sba.le (run1 sba j c (k' + 1)) (iterJ j (l' + 2) c) :=
          sba.le_trans (sba.inf_le_left _ _) (finInf_le sba _ hgt)
        have h2 : sba.le (j.fn (run1 sba j c (l' + 1))) (sba.compl (iterJ j (l' + 2) c)) :=
          j_run1_le_neg sba j c l'
        have h3 := sba.inf_mono h1 h2
        rwa [sba.inf_compl_self] at h3

theorem run0_inf_j_run0_eq_bot (c : B) {k l : Nat} (hne : k ≠ l + 1) :
    sba.inf (run0 sba j c k) (j.fn (run0 sba j c l)) = sba.bot := by
  cases k with
  | zero => exact sba.bot_inf _
  | succ k' =>
    cases l with
    | zero => change sba.inf _ (j.fn sba.bot) = sba.bot; rw [j.map_bot]; exact sba.inf_bot _
    | succ l' =>
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · apply sba.le_antisymm _ (sba.bot_le _)
        have h1 : sba.le (run0 sba j c (k' + 1)) (iterJ j (k' + 1) c) := sba.inf_le_right _ _
        have h2 : sba.le (j.fn (run0 sba j c (l' + 1))) (sba.compl (iterJ j (k' + 1) c)) :=
          j_run0_le_neg sba j c (Nat.lt_of_succ_lt_succ hlt)
        have h3 := sba.inf_mono h1 h2
        rwa [sba.inf_compl_self] at h3
      · apply sba.le_antisymm _ (sba.bot_le _)
        have h1 : sba.le (run0 sba j c (k' + 1)) (sba.compl (iterJ j (l' + 2) c)) :=
          sba.le_trans (sba.inf_le_left _ _) (finInf_le sba _ hgt)
        have h2 : sba.le (j.fn (run0 sba j c (l' + 1))) (iterJ j (l' + 2) c) :=
          j_run0_le_pos sba j c l'
        have h3 := sba.inf_mono h1 h2
        rwa [sba.inf_comm (sba.compl _), sba.inf_compl_self] at h3

theorem run1_inf_j_run0_eq_bot (c : B) {k l : Nat} (hk : 2 ≤ k) :
    sba.inf (run1 sba j c k) (j.fn (run0 sba j c l)) = sba.bot := by
  cases k with
  | zero => nomatch hk
  | succ k' =>
    cases l with
    | zero => change sba.inf _ (j.fn sba.bot) = sba.bot; rw [j.map_bot]; exact sba.inf_bot _
    | succ l' =>
      apply sba.le_antisymm _ (sba.bot_le _)
      have h1 : sba.le (run1 sba j c (k' + 1)) (iterJ j 1 c) :=
        sba.le_trans (sba.inf_le_left _ _) (finInf_le sba _ hk)
      have h2 : sba.le (j.fn (run0 sba j c (l' + 1))) (sba.compl (iterJ j 1 c)) :=
        j_run0_le_neg sba j c (Nat.zero_lt_succ l')
      have h3 := sba.inf_mono h1 h2
      rwa [sba.inf_compl_self] at h3

theorem run0_inf_j_run1_eq_bot (c : B) {k l : Nat} (hk : 2 ≤ k) :
    sba.inf (run0 sba j c k) (j.fn (run1 sba j c l)) = sba.bot := by
  cases k with
  | zero => nomatch hk
  | succ k' =>
    cases l with
    | zero => change sba.inf _ (j.fn sba.bot) = sba.bot; rw [j.map_bot]; exact sba.inf_bot _
    | succ l' =>
      apply sba.le_antisymm _ (sba.bot_le _)
      have h1 : sba.le (run0 sba j c (k' + 1)) (sba.compl (iterJ j 1 c)) :=
        sba.le_trans (sba.inf_le_left _ _) (finInf_le sba _ hk)
      have h2 : sba.le (j.fn (run1 sba j c (l' + 1))) (iterJ j 1 c) :=
        j_run1_le_pos sba j c (Nat.zero_lt_succ l')
      have h3 := sba.inf_mono h1 h2
      rwa [sba.inf_comm (sba.compl _), sba.inf_compl_self] at h3

/-- Theorem X2-2 (The σ-Oscillation 3-Coloring Collapse Theorem — Choice-Free, Pure ZF!):
    Any `c : B` with `⨅ n, j^[n] c = 0` and `⨆ n, j^[n] c = 1` produces an explicit
    3-element partition `b₁, b₂, b₃` of `1` with `bᵢ ∧ j bᵢ = 0` (`i = 1, 2, 3`),
    so `(b₁ △ j b₁) ∨ (b₂ △ j b₂) ∨ (b₃ △ j b₃) = 1`. -/
theorem sigma_oscillation_three_coloring (c : B)
    (hinf : sba.iInf (fun n => iterJ j n c) = sba.bot)
    (hsup : sba.iSup (fun n => iterJ j n c) = sba.top) :
    ∃ b1 b2 b3 : B,
      sba.inf b1 b2 = sba.bot ∧
      sba.inf b1 b3 = sba.bot ∧
      sba.inf b2 b3 = sba.bot ∧
      sba.sup (sba.sup b1 b2) b3 = sba.top ∧
      sba.inf b1 (j.fn b1) = sba.bot ∧
      sba.inf b2 (j.fn b2) = sba.bot ∧
      sba.inf b3 (j.fn b3) = sba.bot ∧
      sba.sup (sba.sup (sba.symmDiff b1 (j.fn b1)) (sba.symmDiff b2 (j.fn b2)))
              (sba.symmDiff b3 (j.fn b3)) = sba.top := by
  let b1 : B := sba.iSup (fun m => sba.sup (run1 sba j c (2 * m + 2)) (run0 sba j c (2 * m + 2)))
  let b2 : B := sba.iSup (fun m => run1 sba j c (2 * m + 1))
  let b3 : B := sba.iSup (fun m => run0 sba j c (2 * m + 1))
  have hb12 : sba.inf b1 b2 = sba.bot := by
    rw [sba.iSup_inf_iSup]
    apply sba.le_antisymm _ (sba.bot_le _)
    apply sba.iSup_le; intro m; apply sba.iSup_le; intro n
    rw [sba.inf_sup_right, run1_disj_run1 sba j c (by omega),
        sba.inf_comm (run0 _ _ _ _), run1_disj_run0, sba.sup_bot]
    exact sba.le_refl _
  have hb13 : sba.inf b1 b3 = sba.bot := by
    rw [sba.iSup_inf_iSup]
    apply sba.le_antisymm _ (sba.bot_le _)
    apply sba.iSup_le; intro m; apply sba.iSup_le; intro n
    rw [sba.inf_sup_right, run1_disj_run0, run0_disj_run0 sba j c (by omega), sba.sup_bot]
    exact sba.le_refl _
  have hb23 : sba.inf b2 b3 = sba.bot := by
    rw [sba.iSup_inf_iSup]
    apply sba.le_antisymm _ (sba.bot_le _)
    apply sba.iSup_le; intro m; apply sba.iSup_le; intro n
    rw [run1_disj_run0]
    exact sba.le_refl _
  have hcover : sba.sup (sba.sup b1 b2) b3 = sba.top := by
    apply sba.le_antisymm (sba.le_top _)
    have htop : sba.top = sba.sup (sba.iSup (run1 sba j c)) (sba.iSup (run0 sba j c)) := by
      rw [iSup_run1_eq sba j c hinf, iSup_run0_eq sba j c hsup, sba.sup_compl_self]
    rw [htop]
    apply sba.sup_le
    · apply sba.iSup_le; intro k
      cases k with
      | zero => exact sba.bot_le _
      | succ k' =>
        by_cases hev : (k' + 1) % 2 = 0
        · have hk : k' + 1 = 2 * (k' / 2) + 2 := by omega
          rw [hk]
          exact sba.le_trans (sba.le_sup_left _ _)
            (sba.le_trans (sba.le_iSup (fun m => sba.sup (run1 sba j c (2 * m + 2)) (run0 sba j c (2 * m + 2))) (k' / 2))
              (sba.le_trans (sba.le_sup_left _ _) (sba.le_sup_left _ _)))
        · have hk : k' + 1 = 2 * (k' / 2) + 1 := by omega
          rw [hk]
          exact sba.le_trans (sba.le_iSup (fun m => run1 sba j c (2 * m + 1)) (k' / 2))
            (sba.le_trans (sba.le_sup_right _ _) (sba.le_sup_left _ _))
    · apply sba.iSup_le; intro k
      cases k with
      | zero => exact sba.bot_le _
      | succ k' =>
        by_cases hev : (k' + 1) % 2 = 0
        · have hk : k' + 1 = 2 * (k' / 2) + 2 := by omega
          rw [hk]
          exact sba.le_trans (sba.le_sup_right _ _)
            (sba.le_trans (sba.le_iSup (fun m => sba.sup (run1 sba j c (2 * m + 2)) (run0 sba j c (2 * m + 2))) (k' / 2))
              (sba.le_trans (sba.le_sup_left _ _) (sba.le_sup_left _ _)))
        · have hk : k' + 1 = 2 * (k' / 2) + 1 := by omega
          rw [hk]
          exact sba.le_trans (sba.le_iSup (fun m => run0 sba j c (2 * m + 1)) (k' / 2)) (sba.le_sup_right _ _)
  have hd1 : sba.inf b1 (j.fn b1) = sba.bot := by
    change sba.inf (sba.iSup _) (j.fn (sba.iSup _)) = sba.bot
    rw [j.map_iSup, sba.iSup_inf_iSup]
    apply sba.le_antisymm _ (sba.bot_le _)
    apply sba.iSup_le; intro m; apply sba.iSup_le; intro n
    rw [j.map_sup, sba.inf_sup_left, sba.inf_sup_right, sba.inf_sup_right,
        run1_inf_j_run1_eq_bot sba j c (by omega),
        run0_inf_j_run1_eq_bot sba j c (by omega),
        run1_inf_j_run0_eq_bot sba j c (by omega),
        run0_inf_j_run0_eq_bot sba j c (by omega),
        sba.sup_bot, sba.sup_bot]
    exact sba.le_refl _
  have hd2 : sba.inf b2 (j.fn b2) = sba.bot := by
    change sba.inf (sba.iSup _) (j.fn (sba.iSup _)) = sba.bot
    rw [j.map_iSup, sba.iSup_inf_iSup]
    apply sba.le_antisymm _ (sba.bot_le _)
    apply sba.iSup_le; intro m; apply sba.iSup_le; intro n
    rw [run1_inf_j_run1_eq_bot sba j c (by omega)]
    exact sba.le_refl _
  have hd3 : sba.inf b3 (j.fn b3) = sba.bot := by
    change sba.inf (sba.iSup _) (j.fn (sba.iSup _)) = sba.bot
    rw [j.map_iSup, sba.iSup_inf_iSup]
    apply sba.le_antisymm _ (sba.bot_le _)
    apply sba.iSup_le; intro m; apply sba.iSup_le; intro n
    rw [run0_inf_j_run0_eq_bot sba j c (by omega)]
    exact sba.le_refl _
  have hideal : sba.sup (sba.sup (sba.symmDiff b1 (j.fn b1)) (sba.symmDiff b2 (j.fn b2)))
                        (sba.symmDiff b3 (j.fn b3)) = sba.top := by
    have hle1 : sba.le b1 (sba.symmDiff b1 (j.fn b1)) :=
      sba.le_trans (sba.le_inf (sba.le_refl b1) ((sba.inf_eq_bot_iff_le_compl).mp hd1))
        (sba.le_sup_left _ _)
    have hle2 : sba.le b2 (sba.symmDiff b2 (j.fn b2)) :=
      sba.le_trans (sba.le_inf (sba.le_refl b2) ((sba.inf_eq_bot_iff_le_compl).mp hd2))
        (sba.le_sup_left _ _)
    have hle3 : sba.le b3 (sba.symmDiff b3 (j.fn b3)) :=
      sba.le_trans (sba.le_inf (sba.le_refl b3) ((sba.inf_eq_bot_iff_le_compl).mp hd3))
        (sba.le_sup_left _ _)
    apply sba.le_antisymm (sba.le_top _)
    rw [← hcover]
    exact sba.sup_mono (sba.sup_mono hle1 hle2) hle3
  exact ⟨b1, b2, b3, hb12, hb13, hb23, hcover, hd1, hd2, hd3, hideal⟩

end TheoremX2_2

/-! ## Section 7: Explicit Cascade 3-Coloring of `Col(ω, λ)` / `Col(ω, V_{λ+2})` -/

section CascadeCol

/-- Counter-decrement operator `T : (Nat → Int) → (Nat → Int)` modeling block indices
    `B_n(g) = -1` if `g(n) < κ₀`, `k` if `g(n) ∈ [κ_k, κ_{k+1})` under `j(κ_k) = κ_{k+1}`. -/
def decShift (b : Nat → Int) : Nat → Int :=
  fun n => if b n ≤ 0 then -1 else b n - 1

/-- Specification of a valid cascade witness `(L, m, idx)` for `b : Nat → Int`:
    `idx 0 < idx 1 < … < idx L` are the minimal indices where `b (idx k) ≥ k`,
    with `b (idx k) = k` for `k < L` and `b (idx L) = L + m` with `m ≥ 1`. -/
structure CascadeWitness (b : Nat → Int) where
  L : Nat
  m : Nat
  m_pos : 1 ≤ m
  idx : Nat → Nat
  strict_mono : ∀ k, k < L → idx k < idx (k + 1)
  min_zero : ∀ n, n < idx 0 → b n < 0
  min_step : ∀ k, k < L → ∀ n, idx k < n → n < idx (k + 1) → b n < (k + 1 : Int)
  val_lt : ∀ k, k < L → b (idx k) = (k : Int)
  val_top : b (idx L) = ((L + m : Nat) : Int)

/-- Explicit 3-coloring extracted from a `CascadeWitness b`. -/
def cascadeColor {b : Nat → Int} (w : CascadeWitness b) : Fin 3 :=
  if w.L = 0 then
    if w.m % 2 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  else
    if w.L % 2 = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩

/-- Uniqueness of `(L, m)` for any two cascade witnesses of the same sequence `b`. -/
theorem cascadeWitness_unique {b : Nat → Int} (w1 w2 : CascadeWitness b) :
    w1.L = w2.L ∧ w1.m = w2.m := by
  have hidx : ∀ k, k ≤ w1.L → k ≤ w2.L → w1.idx k = w2.idx k := by
    intro k
    induction k with
    | zero =>
      intro _ _
      by_cases hlt : w1.idx 0 < w2.idx 0
      · have hneg := w2.min_zero (w1.idx 0) hlt
        cases hL1 : w1.L with
        | zero =>
          have hv := w1.val_top; rw [hL1] at hv
          have hm := w1.m_pos; omega
        | succ _ =>
          have hv := w1.val_lt 0 (by omega); omega
      · by_cases hgt : w2.idx 0 < w1.idx 0
        · have hneg := w1.min_zero (w2.idx 0) hgt
          cases hL2 : w2.L with
          | zero =>
            have hv := w2.val_top; rw [hL2] at hv
            have hm := w2.m_pos; omega
          | succ _ =>
            have hv := w2.val_lt 0 (by omega); omega
        · omega
    | succ k ih =>
      intro hk1 hk2
      have hprev : w1.idx k = w2.idx k := ih (Nat.le_of_succ_le hk1) (Nat.le_of_succ_le hk2)
      have hgt1 : w1.idx k < w1.idx (k + 1) := w1.strict_mono k (Nat.lt_of_succ_le hk1)
      have hgt2 : w2.idx k < w2.idx (k + 1) := w2.strict_mono k (Nat.lt_of_succ_le hk2)
      by_cases hlt : w1.idx (k + 1) < w2.idx (k + 1)
      · have hsm := w2.min_step k (Nat.lt_of_succ_le hk2) (w1.idx (k + 1)) (hprev ▸ hgt1) hlt
        by_cases heq : k + 1 = w1.L
        · have hv := w1.val_top; rw [← heq] at hv; have hm := w1.m_pos; omega
        · have hv := w1.val_lt (k + 1) (by omega); omega
      · by_cases hgt : w2.idx (k + 1) < w1.idx (k + 1)
        · have hsm := w1.min_step k (Nat.lt_of_succ_le hk1) (w2.idx (k + 1)) (hprev.symm ▸ hgt2) hgt
          by_cases heq : k + 1 = w2.L
          · have hv := w2.val_top; rw [← heq] at hv; have hm := w2.m_pos; omega
          · have hv := w2.val_lt (k + 1) (by omega); omega
        · omega
  have hLeq : w1.L = w2.L := by
    by_cases hlt : w1.L < w2.L
    · have hi := hidx w1.L (Nat.le_refl _) (Nat.le_of_lt hlt)
      have h1 := w1.val_top
      have h2 := w2.val_lt w1.L hlt
      rw [← hi] at h2
      have hm := w1.m_pos; omega
    · by_cases hgt : w2.L < w1.L
      · have hi := hidx w2.L (Nat.le_of_lt hgt) (Nat.le_refl _)
        have h1 := w1.val_lt w2.L hgt
        have h2 := w2.val_top
        rw [hi] at h1
        have hm := w2.m_pos; omega
      · omega
  have hmeq : w1.m = w2.m := by
    have hi := hidx w1.L (Nat.le_refl _) (by omega)
    have h1 := w1.val_top
    have h2 := w2.val_top
    rw [← hLeq, ← hi] at h2
    omega
  exact ⟨hLeq, hmeq⟩

/-- Proper 3-coloring under `decShift`: whenever both `b` and `decShift b` have cascade witnesses,
    their colors are strictly distinct! -/
theorem cascade_three_coloring_proper {b : Nat → Int}
    (w : CascadeWitness b) (w' : CascadeWitness (decShift b)) :
    cascadeColor w ≠ cascadeColor w' := by
  by_cases hL0 : w.L = 0
  · by_cases hm1 : w.m = 1
    · -- `L = 0, m = 1`: `b(idx 0) = 1`, so `decShift b` has `(decShift b)(idx 0) = 0`, forcing `w'.L ≥ 1`!
      have hL' : 1 ≤ w'.L := by
        by_cases hz : w'.L = 0
        · -- Then `(decShift b)(w'.idx 0) ≥ 1`, so `b(w'.idx 0) ≥ 2`, hence `w'.idx 0 ≥ w.idx 0`,
          -- while `(decShift b)(w.idx 0) = 0 ≥ 0`, contradicting `w'.min_zero` if `w.idx 0 < w'.idx 0`!
          have hv' := w'.val_top; rw [hz] at hv'; have hm' := w'.m_pos
          have hb_w0 : decShift b (w.idx 0) = 0 := by
            unfold decShift; have hv := w.val_top; rw [hL0, hm1] at hv; simp [hv]
          by_cases hlt : w.idx 0 < w'.idx 0
          · have hneg := w'.min_zero (w.idx 0) hlt; omega
          · by_cases hgt : w'.idx 0 < w.idx 0
            · have hneg := w.min_zero (w'.idx 0) hgt
              unfold decShift at hv'; split at hv' <;> omega
            · have heq : w.idx 0 = w'.idx 0 := by omega
              rw [← heq] at hv'; omega
        · omega
      -- `cascadeColor w = 1`, while `cascadeColor w' ∈ {0, 2}` since `w'.L ≥ 1`
      unfold cascadeColor
      simp [hL0, hm1, (show w'.L ≠ 0 by omega)]
      split <;> intro h <;> cases h
    · -- `L = 0, m ≥ 2`: construct an explicit `CascadeWitness (decShift b)` with `L' = 0, m' = m - 1`!
      have hm2 : 2 ≤ w.m := by have := w.m_pos; omega
      let w0 : CascadeWitness (decShift b) :=
        { L := 0
          m := w.m - 1
          m_pos := by omega
          idx := w.idx
          strict_mono := fun k hk => by omega
          min_zero := fun n hn => by
            have hneg := w.min_zero n hn
            unfold decShift; split <;> omega
          min_step := fun k hk => by omega
          val_lt := fun k hk => by omega
          val_top := by
            have hv := w.val_top; rw [hL0] at hv
            unfold decShift; split <;> omega }
      have ⟨hLeq, hmeq⟩ := cascadeWitness_unique w' w0
      have hL'0 : w'.L = 0 := hLeq
      have hm' : w'.m = w.m - 1 := hmeq
      unfold cascadeColor
      simp [hL0, hL'0, hm']
      by_cases hev : w.m % 2 = 0
      · have hodd : (w.m - 1) % 2 ≠ 0 := by omega
        simp [hev, hodd]
      · have hev' : (w.m - 1) % 2 = 0 := by omega
        simp [hev, hev']
  · -- `L ≥ 1`: construct an explicit `CascadeWitness (decShift b)` with `L' = L - 1`!
    have hL1 : 1 ≤ w.L := by omega
    let w1 : CascadeWitness (decShift b) :=
      { L := w.L - 1
        m := w.m
        m_pos := w.m_pos
        idx := fun k => w.idx (k + 1)
        strict_mono := fun k hk => w.strict_mono (k + 1) (by omega)
        min_zero := fun n hn => by
          by_cases hlt0 : n < w.idx 0
          · have hneg := w.min_zero n hlt0; unfold decShift; split <;> omega
          · by_cases heq0 : n = w.idx 0
            · have hv0 := w.val_lt 0 (by omega); rw [heq0]; unfold decShift; simp [hv0]
            · have hms := w.min_step 0 (by omega) n (by omega) hn
              unfold decShift; split <;> omega
        min_step := fun k hk n hn1 hn2 => by
          have hms := w.min_step (k + 1) (by omega) n hn1 hn2
          unfold decShift; split <;> omega
        val_lt := fun k hk => by
          have hv := w.val_lt (k + 1) (by omega)
          unfold decShift; split <;> omega
        val_top := by
          have hv := w.val_top
          have hidx_eq : w.idx (w.L - 1 + 1) = w.idx w.L := by congr 1; omega
          rw [hidx_eq]
          unfold decShift; split <;> omega }
    have ⟨hLeq, _⟩ := cascadeWitness_unique w' w1
    have hL' : w'.L = w.L - 1 := hLeq
    unfold cascadeColor
    by_cases hL_eq1 : w.L = 1
    · have hL'0 : w'.L = 0 := by omega
      simp [hL_eq1, hL'0]
      split <;> intro h <;> cases h
    · have hL'ne0 : w'.L ≠ 0 := by omega
      simp [hL0, hL'ne0]
      by_cases hev : w.L % 2 = 0
      · have hodd : w'.L % 2 ≠ 0 := by omega
        simp [hev, hodd]
      · have hev' : w'.L % 2 = 0 := by omega
        simp [hev, hev']

/-- Constructive search for the least `n ∈ [start, M]` with `b n ≥ k`. -/
def findGe (b : Nat → Int) (M : Nat) (k : Int) : Nat → Nat → Nat
  | 0, start => start
  | fuel + 1, start => if k ≤ b start then start else findGe b M k fuel (start + 1)

theorem findGe_spec (b : Nat → Int) (M : Nat) (k : Int) :
    ∀ (fuel start : Nat), start + fuel = M → k ≤ b M →
      let n := findGe b M k fuel start
      start ≤ n ∧ n ≤ M ∧ (∀ r, start ≤ r → r < n → b r < k) ∧ k ≤ b n := by
  intro fuel
  induction fuel with
  | zero =>
    intro start hsum hM
    have hst : start = M := by omega
    subst hst
    simp only [findGe]
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun r h1 h2 => by omega, hM⟩
  | succ fuel ih =>
    intro start hsum hM
    simp only [findGe]
    by_cases h : k ≤ b start
    · simp only [if_pos h]
      exact ⟨Nat.le_refl _, by omega, fun r h1 h2 => by omega, h⟩
    · simp only [if_neg h]
      have ⟨h1, h2, h3, h4⟩ := ih (start + 1) (by omega) hM
      refine ⟨by omega, h2, ?_, h4⟩
      intro r hr1 hr2
      by_cases heq : r = start
      · rw [heq]; omega
      · exact h3 r (by omega) hr2

/-- Density of `CascadeWitness`: EVERY finite prefix `p` of length `M` extends to a sequence
    `b : Nat → Int` possessing a `CascadeWitness`! -/
theorem cascade_three_coloring_dense (M : Nat) (p : Nat → Int) :
    ∃ b : Nat → Int, (∀ n < M, b n = p n) ∧ Nonempty (CascadeWitness b) := by
  let b : Nat → Int := fun n => if n < M then p n else ((M + 1 : Nat) : Int)
  have hbM : b M = ((M + 1 : Nat) : Int) := by simp [b]
  let rec build (k : Nat) (start : Nat) (idx : Nat → Nat)
      (hstart : start ≤ M)
      (hstart0 : k = 0 → start = 0)
      (hk : k ≤ start)
      (hmono : ∀ i, i + 1 < k → idx i < idx (i + 1))
      (hlast : ∀ hkpos : 0 < k, idx (k - 1) + 1 = start)
      (hmin0 : 0 < k → ∀ n, n < idx 0 → b n < 0)
      (hmins : ∀ i, i + 1 < k → ∀ n, idx i < n → n < idx (i + 1) → b n < ((i + 1 : Nat) : Int))
      (hval : ∀ i, i < k → b (idx i) = (i : Int)) :
      CascadeWitness b :=
    let n := findGe b M (k : Int) (M - start) start
    have hn_spec : start ≤ n ∧ n ≤ M ∧ (∀ r, start ≤ r → r < n → b r < (k : Int)) ∧ (k : Int) ≤ b n :=
      findGe_spec b M (k : Int) (M - start) start (by omega) (by rw [hbM]; omega)
    let idx' : Nat → Nat := fun i => if i = k then n else idx i
    if hgt : (k : Int) < b n then
      let m_val : Nat := Int.toNat (b n - (k : Int))
      have hm_pos : 1 ≤ m_val := by
        dsimp only [m_val]; omega
      have htop_eq : b n = ((k + m_val : Nat) : Int) := by
        dsimp only [m_val]; omega
      { L := k
        m := m_val
        m_pos := hm_pos
        idx := idx'
        strict_mono := fun i hi => by
          dsimp only [idx']
          by_cases heq : i + 1 = k
          · have hlt : i ≠ k := by omega
            have hi_eq : i = k - 1 := by omega
            have hl := hlast (by omega)
            rw [if_neg hlt, if_pos heq, hi_eq]; omega
          · rw [if_neg (by omega), if_neg heq]
            exact hmono i (by omega)
        min_zero := fun r hr => by
          dsimp only [idx'] at hr
          by_cases hk0 : k = 0
          · have hst0 : start = 0 := hstart0 hk0
            subst hk0; simp only at hr
            exact hn_spec.2.2.1 r (by omega) hr
          · rw [if_neg (by omega)] at hr
            exact hmin0 (by omega) r hr
        min_step := fun i hi r hr1 hr2 => by
          dsimp only [idx'] at hr1 hr2
          by_cases heq : i + 1 = k
          · have hi_eq : i = k - 1 := by omega
            have hl := hlast (by omega)
            rw [if_neg (by omega)] at hr1
            rw [if_pos heq] at hr2
            have hr_ge : start ≤ r := by rw [← hl, ← hi_eq]; omega
            have hlt := hn_spec.2.2.1 r hr_ge hr2
            omega
          · rw [if_neg (by omega)] at hr1
            rw [if_neg heq] at hr2
            have hlt := hmins i (by omega) r hr1 hr2
            omega
        val_lt := fun i hi => by
          dsimp only [idx']; rw [if_neg (by omega)]
          exact hval i hi
        val_top := by
          dsimp only [idx']; rw [if_pos rfl]; exact htop_eq }
    else
      have hbn_eq : b n = (k : Int) := by omega
      have hn_lt_M : n < M := by
        by_cases heq : n = M
        · rw [heq, hbM] at hbn_eq; omega
        · omega
      build (k + 1) (n + 1) idx' (by omega) (fun h => by omega) (by omega)
        (fun i hi => by
          dsimp only [idx']
          by_cases heq : i + 1 = k
          · have hi_eq : i = k - 1 := by omega
            have hl := hlast (by omega)
            rw [if_neg (by omega), if_pos heq, hi_eq]; omega
          · rw [if_neg (by omega), if_neg heq]
            exact hmono i (by omega))
        (fun _ => by dsimp only [idx']; simp)
        (fun _ r hr => by
          dsimp only [idx'] at hr
          by_cases hk0 : k = 0
          · have hst0 : start = 0 := hstart0 hk0
            subst hk0; simp only at hr
            exact hn_spec.2.2.1 r (by omega) hr
          · rw [if_neg (by omega)] at hr
            exact hmin0 (by omega) r hr)
        (fun i hi r hr1 hr2 => by
          dsimp only [idx'] at hr1 hr2
          by_cases heq : i + 1 = k
          · have hi_eq : i = k - 1 := by omega
            have hl := hlast (by omega)
            rw [if_neg (by omega)] at hr1
            rw [if_pos heq] at hr2
            have hr_ge : start ≤ r := by rw [← hl, ← hi_eq]; omega
            have hlt := hn_spec.2.2.1 r hr_ge hr2
            omega
          · rw [if_neg (by omega)] at hr1
            rw [if_neg heq] at hr2
            exact hmins i (by omega) r hr1 hr2)
        (fun i hi => by
          dsimp only [idx']
          by_cases heq : i = k
          · rw [if_pos heq, heq]; exact hbn_eq
          · rw [if_neg heq]; exact hval i (by omega))
  termination_by M - start
  decreasing_by
    have : start ≤ n := hn_spec.1
    have : n < M := hn_lt_M
    change M - (n + 1) < M - start
    omega
  exact ⟨b, fun n hn => by simp [b, hn], ⟨build 0 0 (fun _ => 0) (Nat.zero_le M) (fun _ => rfl) (Nat.le_refl 0)
    (fun _ hi => by omega) (fun h => by omega) (fun h => by omega)
    (fun _ hi => by omega) (fun _ hi => by omega)⟩⟩

end CascadeCol

/-! ## Section 8: Theorem X2-3 Core (Schlutzenberg-Depth 2-Coloring) -/

section SchlutzenbergDepth

/-- Theorem X2-3 Core:
    Whenever `N, N' : α → Nat` satisfy `∀ x, 1 ≤ N x → N' x = N x - 1` (exact behavior of
    Schlutzenberg's eventual-fixation depth `N(x) = min {n | j_n(x) = x}` under `j(N) = N'`),
    the non-fixed domain `{x | 1 ≤ N x}` is choice-freely 2-colored by `E` and `O` with
    `E ∩ E' = ∅` and `O ∩ O' = ∅`! -/
theorem schlutzenberg_depth_two_coloring
    {α : Type u} (N N' : α → Nat)
    (hdrop : ∀ x, 1 ≤ N x → N' x = N x - 1) :
    let E  : α → Prop := fun x => 2 ≤ N x ∧ N x % 2 = 0
    let O  : α → Prop := fun x => 1 ≤ N x ∧ N x % 2 = 1
    let E' : α → Prop := fun x => 2 ≤ N' x ∧ N' x % 2 = 0
    let O' : α → Prop := fun x => 1 ≤ N' x ∧ N' x % 2 = 1
    (∀ x, 1 ≤ N x → (E x ∨ O x)) ∧
    (∀ x, ¬ (E x ∧ O x)) ∧
    (∀ x, ¬ (E x ∧ E' x)) ∧
    (∀ x, ¬ (O x ∧ O' x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hev : N x % 2 = 0
    · exact Or.inl ⟨by omega, hev⟩
    · exact Or.inr ⟨hx, by omega⟩
  · intro x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; omega
  · intro x ⟨⟨h2, hev⟩, ⟨_, hev'⟩⟩
    have hd := hdrop x (by omega)
    omega
  · intro x ⟨⟨h1, hodd⟩, ⟨h1', hodd'⟩⟩
    have hd := hdrop x h1
    omega

end SchlutzenbergDepth

/-! ## Section 9: Theorem X2-5 Core (Group-Conjugated Symmetric Lifting) -/

section SymmetricConjugation

/-- Minimal abstract group acting on a set `X` (e.g. `G = Sym(γ)` acting on `HS`). -/
structure GrpAct (G : Type u) (X : Type v) where
  one : G
  mul : G → G → G
  inv : G → G
  act : G → X → X
  mul_assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k)
  one_mul : ∀ g, mul one g = g
  inv_mul : ∀ g, mul (inv g) g = one
  mul_inv : ∀ g, mul g (inv g) = one
  act_one : ∀ x, act one x = x
  act_mul : ∀ g h x, act (mul g h) x = act g (act h x)

theorem GrpAct.inv_act_act {G : Type u} {X : Type v} (ga : GrpAct G X) (g : G) (x : X) :
    ga.act (ga.inv g) (ga.act g x) = x := by
  rw [← ga.act_mul, ga.inv_mul, ga.act_one]

theorem GrpAct.act_inv_act {G : Type u} {X : Type v} (ga : GrpAct G X) (g : G) (x : X) :
    ga.act g (ga.act (ga.inv g) x) = x := by
  rw [← ga.act_mul, ga.mul_inv, ga.act_one]

/-- Theorem X2-5 Core (Well-Definedness of Group-Conjugated Symmetric Lifting):
    If `π₁, π₂ ∈ G` both conjugate `x`'s support into the `j`-fixed small region, so there
    exists `ρ ∈ G` fixed by `j` (`j (ρ • y) = ρ • j y`) such that `ρ⁻¹ • π₂ • π₁⁻¹` fixes
    `π₁ • x` AND `π₁ • π₂⁻¹ • ρ` fixes `j (π₁ • x)`, then
      `π₁⁻¹ • j (π₁ • x) = π₂⁻¹ • j (π₂ • x)`. -/
theorem symmetric_conjugation_well_defined
    {G : Type u} {X : Type v} (ga : GrpAct G X) (j : X → X)
    (x : X) (π1 π2 ρ : G)
    (hj_rho : ∀ y, j (ga.act ρ y) = ga.act ρ (j y))
    (hstab_x : ga.act (ga.mul (ga.inv ρ) (ga.mul π2 (ga.inv π1))) (ga.act π1 x) = ga.act π1 x)
    (hstab_jx : ga.act (ga.mul (ga.mul π1 (ga.inv π2)) ρ) (j (ga.act π1 x)) = j (ga.act π1 x)) :
    ga.act (ga.inv π1) (j (ga.act π1 x)) = ga.act (ga.inv π2) (j (ga.act π2 x)) := by
  -- From `hstab_x`, derive `π2 • x = ρ • (π1 • x)`
  have h1 : ga.act π2 x = ga.act ρ (ga.act π1 x) := by
    have h := congrArg (ga.act ρ) hstab_x
    rw [← ga.act_mul, ← ga.mul_assoc, ga.mul_inv, ga.one_mul,
        ga.act_mul, ga.inv_act_act] at h
    exact h
  rw [h1, hj_rho]
  have h2 := congrArg (ga.act (ga.inv π1)) hstab_jx
  rw [← ga.act_mul, ← ga.mul_assoc, ← ga.mul_assoc, ga.inv_mul, ga.one_mul,
      ga.act_mul] at h2
  exact h2.symm

/-- Theorem X2-5 Core (`G`-Equivariance of Group-Conjugated Lifting):
    If `π` conjugates `x` and `π ∘ θ⁻¹` conjugates `θ • x`, then
      `(π ∘ θ⁻¹)⁻¹ • j ((π ∘ θ⁻¹) • (θ • x)) = θ • (π⁻¹ • j (π • x))`. -/
theorem symmetric_conjugation_equivariant
    {G : Type u} {X : Type v} (ga : GrpAct G X) (j : X → X)
    (x : X) (π θ : G)
    (hinv_mul : ga.inv (ga.mul π (ga.inv θ)) = ga.mul θ (ga.inv π)) :
    ga.act (ga.inv (ga.mul π (ga.inv θ))) (j (ga.act (ga.mul π (ga.inv θ)) (ga.act θ x))) =
    ga.act θ (ga.act (ga.inv π) (j (ga.act π x))) := by
  rw [hinv_mul, ga.act_mul π (ga.inv θ), ga.inv_act_act, ga.act_mul]

end SymmetricConjugation

end X2Cores

#print axioms X2Cores.generic_j_forward_iff_inv
#print axioms X2Cores.derangement_nondense_iff_compat
#print axioms X2Cores.shiftSup_eq_symmShiftSup
#print axioms X2Cores.shiftSup_eq_derangeSup
#print axioms X2Cores.le_fixRegion_iff
#print axioms X2Cores.le_fixRegion_iff_inf_eq
#print axioms X2Cores.shiftSup_eq_top_iff_derangements_dense
#print axioms X2Cores.fixRegion_filter_invariant
#print axioms X2Cores.complete_retraction_iff_master_iso
#print axioms X2Cores.finite_shift_coloring_iff_top_in_ideal
#print axioms X2Cores.sigma_oscillation_three_coloring
#print axioms X2Cores.cascade_three_coloring_proper
#print axioms X2Cores.cascade_three_coloring_dense
#print axioms X2Cores.schlutzenberg_depth_two_coloring
#print axioms X2Cores.symmetric_conjugation_well_defined
#print axioms X2Cores.symmetric_conjugation_equivariant

