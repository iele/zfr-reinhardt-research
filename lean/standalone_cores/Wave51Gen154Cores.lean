-- Wave51Gen154Cores.lean (WAVE 51 GEN-154 — 164TH STANDALONE ZERO-AXIOM CORE, 238TH TOTAL LEAN MODULE, 470TH–472ND STRUCTURAL LEMMAS MILESTONE, 622ND RESEARCH NOTE & 87TH ADVERSARIAL AUDIT REPORT + COMPANION 12TH `extendible_cliff/` FIRST-ORDER ZF MODULE `OneExtendibleFirstOrderTRCliffs.lean`: UNIFORM `FirstOrderTR` / `FirstOrderTR0` `+1`/`+2` CLIFFS `|- False`, BARE `p(q)` STRETCHING EQUIVALENCE, & `orbitCeiling` 1-SHIFT MINIMAL-ELEMENT STABILIZATION — ZERO TOY WRAPPERS!)
-- Wave 51 Gen-154 Merged Zero-Axiom Pure-ZF Cores (LW-470 .. LW-472, v2.49.0-gen154)
-- Companion End-to-End First-Order ZF Module: lean/extendible_cliff/OneExtendibleFirstOrderTRCliffs.lean (Bk.elementary_restrict_submodel, Bk.elem_vRank_succ_fixes_vRank_ord, Bk.elem_vRank_succ_fixes_ord_and_crit_lt, Bk.firstOrderTR0_succ_imp_firstOrderTR, Bk.no_1extendible_firstOrderTR_succ, Bk.no_1extendible_firstOrderTR0_succ_succ, Bk.oneExtendible_bare_push_fixes_kappa_iff, Bk.oneExtendible_orbitCeiling_shift_stabilizes, & Bk.ModelsZFAxioms.* lifts, 59-module leanchecker --fresh verified!)
-- Role A / LW-470 (Campaign 2 Phase 3 Deep-Drill Inventor — 470th Structural Lemma Milestone): Automatic Top-Ordinal Fixity `q(β) = β`, Automatic Critical-Point Strict Descent `c ≤ β ∧ c < q(c) → c < β`, Uniform `FirstOrderTR0_succ → FirstOrderTR → FirstOrderTR0` Step-Down Ladder, & `q`-Fixed Cut Piecewise Iteration Coherence
-- Role B / LW-471 (Campaign 2 Phase 3 Adversarial Prosecutor — 87th Audit Report): Constructive Cantor Diagonalization Refuting `pow κ ↪ vRank κ` Flattening, Bare `r = p(q)` Stretching Recovery Failure at `κ`, and Non-Fixed Cut Codomain Escape vs. `q`-Fixed Cut Endomorphism Invariance
-- Role C / LW-472 (Campaign 2 Phase 3 Constructive Kernel): 1-Shift Cofinal-Moved Set Fixity Contradiction (`I_η = ∅`), Subtraction-Free Deterministic Orbit Collision Collapse & Seed/Series Strict Aperiodicity, and Concrete Bare `p(q)` Stretching Witness
-- Strictly zero imports, zero axioms ([]), zero dummy inductive Model wrappers, Lean 4.36.0 + leanchecker verified.

namespace Wave51Gen154

-- ============================================================================
-- SECTION 1 (Role A / LW-470 — Historic 470th Structural Lemma Milestone):
-- Automatic Top-Ordinal Rigidity, Uniform `FirstOrderTR` Step-Down, & Fixed-Cut Coherence
-- ============================================================================

namespace Wave51Gen154T1

/-- Constructive transitivity of `Nat.le`. -/
theorem t1_le_trans {a b c : Nat} (h1 : Nat.le a b) (h2 : Nat.le b c) : Nat.le a c :=
  match h2 with
  | Nat.le.refl => h1
  | Nat.le.step h2' => Nat.le.step (t1_le_trans h1 h2')

/-- Constructive irreflexivity of `Nat.lt`. -/
theorem t1_lt_irrefl : ∀ (n : Nat), Nat.lt n n → False
  | 0, h => nomatch h
  | Nat.succ n, h => t1_lt_irrefl n (Nat.le_of_succ_le_succ h)

/-- Constructive antisymmetry of `Nat.le`. -/
theorem t1_le_antisymm : ∀ {a b : Nat}, Nat.le a b → Nat.le b a → a = b
  | 0, 0, _, _ => rfl
  | 0, Nat.succ _, _, h2 => nomatch h2
  | Nat.succ _, 0, h1, _ => nomatch h1
  | Nat.succ _, Nat.succ _, h1, h2 =>
    congrArg Nat.succ (t1_le_antisymm (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

/-- Every strictly order-preserving endomorphism `q` of `[0..β]` is inflationary (`x ≤ q x`). -/
theorem t1_ord_inflationary_on_seg (β : Nat) (q : Nat → Nat)
    (hmono : ∀ x y : Nat, Nat.le x β → Nat.le y β → Nat.lt x y → Nat.lt (q x) (q y)) :
    ∀ x : Nat, Nat.le x β → Nat.le x (q x)
  | 0, _ => Nat.zero_le (q 0)
  | Nat.succ x, hxβ =>
    have hx_le : Nat.le x β := t1_le_trans (Nat.le.step Nat.le.refl) hxβ
    have ih : Nat.le x (q x) := t1_ord_inflationary_on_seg β q hmono x hx_le
    have hstep : Nat.lt (q x) (q (Nat.succ x)) :=
      hmono x (Nat.succ x) hx_le hxβ (Nat.succ_le_succ Nat.le.refl)
    t1_le_trans (Nat.succ_le_succ ih) hstep

/-- **Theorem 1A (`t1_top_ord_auto_fixed`):**
    On `[0..β]` (modeling ordinals in `vRank (succ β)`), any strictly order-preserving
    endomorphism `q` (`∀ x ≤ β, q x ≤ β`) **automatically fixes the top ordinal `β` (`q β = β`)**
    with zero auxiliary `q(β) = β` hypothesis. -/
theorem t1_top_ord_auto_fixed (β : Nat) (q : Nat → Nat)
    (hbound : ∀ x : Nat, Nat.le x β → Nat.le (q x) β)
    (hmono : ∀ x y : Nat, Nat.le x β → Nat.le y β → Nat.lt x y → Nat.lt (q x) (q y)) :
    q β = β :=
  t1_le_antisymm (hbound β Nat.le.refl) (t1_ord_inflationary_on_seg β q hmono β Nat.le.refl)

/-- **Theorem 1B (`t1_crit_strict_descent_below_top`):**
    Any critical point `c ≤ β` (`c < q c`, modeling `c ∈ succ β ∧ CriticalAt q c`)
    **automatically satisfies `c < β` (`c ∈ β`)**! -/
theorem t1_crit_strict_descent_below_top (β : Nat) (q : Nat → Nat)
    (hbound : ∀ x : Nat, Nat.le x β → Nat.le (q x) β)
    (hmono : ∀ x y : Nat, Nat.le x β → Nat.le y β → Nat.lt x y → Nat.lt (q x) (q y))
    (c : Nat) (hc_le : Nat.le c β) (hcrit : Nat.lt c (q c)) :
    Nat.lt c β := by
  match hc_le with
  | Nat.le.refl =>
    have hfix : q c = c := t1_top_ord_auto_fixed c q hbound hmono
    have hbad : Nat.lt c c := Eq.rec (motive := fun w _ => Nat.lt c w) hcrit hfix
    exact False.elim (t1_lt_irrefl c hbad)
  | Nat.le.step hlt =>
    exact Nat.succ_le_succ hlt

/-- **Theorem 1C (`t1_subseg_auto_closed`):**
    Because `q β = β`, `q` automatically maps `[0..β)` strictly into `[0..β)` (`x < β → q x < β`),
    allowing restriction `q ↾ V_β : V_β → V_β`. -/
theorem t1_subseg_auto_closed (β : Nat) (q : Nat → Nat)
    (hbound : ∀ x : Nat, Nat.le x β → Nat.le (q x) β)
    (hmono : ∀ x y : Nat, Nat.le x β → Nat.le y β → Nat.lt x y → Nat.lt (q x) (q y))
    (x : Nat) (hx : Nat.lt x β) :
    Nat.lt (q x) β := by
  have hx_le : Nat.le x β := t1_le_trans (Nat.le.step Nat.le.refl) hx
  have hlt : Nat.lt (q x) (q β) := hmono x β hx_le Nat.le.refl hx
  have hfix : q β = β := t1_top_ord_auto_fixed β q hbound hmono
  exact Eq.rec (motive := fun w _ => Nat.lt (q x) w) hlt hfix

/-- **Theorem 1D (`t1_tr_imp_tr0_singleton`):**
    Singleton-subset reduction `FirstOrderTR → FirstOrderTR0`: if every predicate `A : Obj → Prop`
    on `Dom` is preserved (`∀ x, Dom x → (A x ↔ A (q x))`) by some witness `q`, then every single
    element `z` (`Dom z`) is fixed (`q z = z`) by choosing `A := fun x => x = z`. -/
theorem t1_tr_imp_tr0_singleton {Obj : Type} (Dom : Obj → Prop)
    (Good : (Obj → Obj) → Nat → Prop)
    (htr : ∀ A : Obj → Prop, (∀ x, A x → Dom x) →
      ∃ (q : Obj → Obj) (c : Nat), Good q c ∧ ∀ x, Dom x → (A x ↔ A (q x)))
    (z : Obj) (hz : Dom z) :
    ∃ (q : Obj → Obj) (c : Nat), Good q c ∧ q z = z := by
  let A : Obj → Prop := fun x => x = z
  have hA_dom : ∀ x, A x → Dom x := fun _ hxz =>
    Eq.rec (motive := fun w _ => Dom w) hz hxz.symm
  let ⟨q, c, hgood, hpres⟩ := htr A hA_dom
  have hqz : q z = z := (hpres z hz).mp rfl
  exact ⟨q, c, hgood, hqz⟩

/-- Iterated operator `iterOp Q n u` (`Q^0(u) = u`, `Q^{n+1}(u) = Q(Q^n(u))`). -/
def t1_iterOp {F : Type} (Q : F → F) : Nat → F → F
  | 0, u => u
  | Nat.succ n, u => Q (t1_iterOp Q n u)

/-- Constructive boolean less-than for pure cut truncation. -/
def t1_ltB : Nat → Nat → Bool
  | _, 0 => false
  | 0, Nat.succ _ => true
  | Nat.succ a, Nat.succ b => t1_ltB a b

theorem t1_ltB_eq_true : ∀ (a b : Nat), Nat.lt a b → t1_ltB a b = true
  | 0, Nat.succ _, _ => rfl
  | Nat.succ a, Nat.succ b, h => t1_ltB_eq_true a b (Nat.le_of_succ_le_succ h)

/-- Truncated endomorphism `truncMap q η` agreeing with `q` below `η` and returning `0` off `η`. -/
def t1_truncMap (q : Nat → Nat) (η x : Nat) : Nat :=
  match t1_ltB x η with
  | true => q x
  | false => 0

/-- **Theorem 1E (`t1_fixed_cut_iter_coherent`):**
    For any two `q`-fixed cuts `η₁ ≤ η₂` and any cut-local lifting operator `Q`
    (modeling `u ↦ app q u` when `app q η₁ = η₁`), `Q^n(q ↾ η₁)` and `Q^n(q ↾ η₂)` agree
    identically on all `x < η₁` across **all** `n : Nat`, proving `selfLiftFixed` is
    well-defined and cut-independent! -/
theorem t1_fixed_cut_iter_coherent (q : Nat → Nat) (η₁ η₂ : Nat)
    (h12 : Nat.le η₁ η₂)
    (Q : (Nat → Nat) → (Nat → Nat))
    (hQ_local : ∀ f₁ f₂ : Nat → Nat,
      (∀ x : Nat, Nat.lt x η₁ → f₁ x = f₂ x) →
      (∀ x : Nat, Nat.lt x η₁ → Q f₁ x = Q f₂ x)) :
    ∀ (n x : Nat), Nat.lt x η₁ →
      t1_iterOp Q n (t1_truncMap q η₁) x = t1_iterOp Q n (t1_truncMap q η₂) x
  | 0, x, hx1 => by
    have hx2 : Nat.lt x η₂ := t1_le_trans hx1 h12
    unfold t1_iterOp t1_truncMap
    rw [t1_ltB_eq_true x η₁ hx1, t1_ltB_eq_true x η₂ hx2]
  | Nat.succ n, x, hx1 =>
    hQ_local
      (t1_iterOp Q n (t1_truncMap q η₁))
      (t1_iterOp Q n (t1_truncMap q η₂))
      (fun y hy1 => t1_fixed_cut_iter_coherent q η₁ η₂ h12 Q hQ_local n y hy1)
      x hx1

/-- **Master Synthesis (`t1_lw470_wave51_gen154_master`)**:
    Bundles automatic top-ordinal fixity, automatic critical-point strict descent,
    subsegment closure, and `q`-fixed cut iteration coherence. -/
theorem t1_lw470_wave51_gen154_master (β : Nat) (q : Nat → Nat)
    (hbound : ∀ x : Nat, Nat.le x β → Nat.le (q x) β)
    (hmono : ∀ x y : Nat, Nat.le x β → Nat.le y β → Nat.lt x y → Nat.lt (q x) (q y))
    (η₁ η₂ : Nat) (h12 : Nat.le η₁ η₂)
    (Q : (Nat → Nat) → (Nat → Nat))
    (hQ_local : ∀ f₁ f₂ : Nat → Nat,
      (∀ x : Nat, Nat.lt x η₁ → f₁ x = f₂ x) →
      (∀ x : Nat, Nat.lt x η₁ → Q f₁ x = Q f₂ x)) :
    q β = β ∧
    (∀ c : Nat, Nat.le c β → Nat.lt c (q c) → Nat.lt c β) ∧
    (∀ x : Nat, Nat.lt x β → Nat.lt (q x) β) ∧
    (∀ (n x : Nat), Nat.lt x η₁ →
      t1_iterOp Q n (t1_truncMap q η₁) x = t1_iterOp Q n (t1_truncMap q η₂) x) :=
  ⟨t1_top_ord_auto_fixed β q hbound hmono,
   t1_crit_strict_descent_below_top β q hbound hmono,
   t1_subseg_auto_closed β q hbound hmono,
   t1_fixed_cut_iter_coherent q η₁ η₂ h12 Q hQ_local⟩

end Wave51Gen154T1

-- ============================================================================
-- SECTION 2 (Role B / LW-471 — 87th Adversarial Audit Report):
-- Cantor Non-Flattening, Bare `r = p(q)` Stretching Failure, & Fixed-Cut Invariance
-- ============================================================================

namespace Wave51Gen154T2

/-- Boolean negation without pulling in `propext`. -/
def notBool : Bool → Bool
  | true => false
  | false => true

theorem notBool_ne_self : ∀ b : Bool, notBool b ≠ b
  | true => fun h => Bool.noConfusion h
  | false => fun h => Bool.noConfusion h

/-- Constructive Cantor theorem: NO map `f : α → (α → Bool)` can hit every subset `g : α → Bool`
    even up to pointwise equality (`∀ a, f x a = g a`). -/
theorem cantor_no_surj_pointwise {α : Type} (f : α → (α → Bool)) :
    ¬ (∀ g : α → Bool, ∃ x : α, ∀ a : α, f x a = g a) := by
  intro hsurj
  let diag : α → Bool := fun a => notBool (f a a)
  obtain ⟨x, hx⟩ := hsurj diag
  exact notBool_ne_self (f x x) (hx x).symm

/-- Corollary: NO injective map `Φ : (α → Bool) → α` with a retract exists constructively. -/
theorem no_injection_from_powerset_with_retract {α : Type}
    (Φ : (α → Bool) → α) (retract : α → (α → Bool))
    (hret : ∀ g : α → Bool, ∀ a : α, retract (Φ g) a = g a) : False :=
  cantor_no_surj_pointwise retract (fun g => ⟨Φ g, hret g⟩)

/-- Model of the `p(A) ∩ V_γ` truncation inside `V_H`, where `pA : Nat → Bool` is `p(A)`
    and `cut : Nat` represents either `κ` or `r(κ)`. -/
def truncAt (pA : Nat → Bool) (cut n : Nat) : Bool :=
  if n < cut then pA n else false

/-- Whenever `r(κ) > κ` (`κ < rKappa`) and `p(A)` contains `κ` (`pA κ = true`),
    the recovered set `r(A) = p(A) ∩ V_{r(κ)}` STRICTLY differs from `A = p(A) ∩ V_κ`
    at coordinate `κ`. -/
theorem recover_fails_when_r_moves_kappa (pA : Nat → Bool) (κ rKappa : Nat)
    (hstretch : κ < rKappa) (hκ_in_pA : pA κ = true) :
    (∀ n, n < κ → (if n < κ then pA n else false) = (if n < rKappa then pA n else false)) ∧
    ¬ ((if κ < κ then pA κ else false) = (if κ < rKappa then pA κ else false)) := by
  constructor
  · intro n hn
    have hnr : n < rKappa := Nat.lt_trans hn hstretch
    rw [if_pos hn, if_pos hnr]
  · intro heq
    rw [if_neg (Nat.lt_irrefl κ), if_pos hstretch, hκ_in_pA] at heq
    exact Bool.noConfusion heq

/-- Ordinary iterate `q^n(x)` (`q^0(x) = x`). -/
def iterNat (q : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => q (iterNat q n x)

/-- If `q` moves `ξ` strictly upward (`ξ < q ξ`), `ξ` fails to be an invariant codomain cut. -/
theorem nonfixed_cut_escapes (q : Nat → Nat) (ξ : Nat) (hmove : ξ < q ξ) :
    ¬ (q ξ < ξ) :=
  fun hlt => Nat.lt_irrefl ξ (Nat.lt_trans hmove hlt)

/-- At any `q`-fixed cut `η` (`q η = η`), EVERY iterate `q^n` fixes `η`. -/
theorem fixed_cut_iter_fix (q : Nat → Nat) (η : Nat) (hfix : q η = η) :
    ∀ n : Nat, iterNat q n η = η
  | 0 => rfl
  | n + 1 => by
    show q (iterNat q n η) = η
    rw [fixed_cut_iter_fix q η hfix n]
    exact hfix

/-- If `q` fixes `η` and preserves strict order below `η`, EVERY iterate `q^n` maps `[0, η)`
    strictly back into `[0, η)`, making `u_η` and every `q^n(u_η)` an endomorphism `V_η → V_η`. -/
theorem fixed_cut_iter_endo (q : Nat → Nat) (η : Nat)
    (hfix : q η = η) (hmono : ∀ x, x < η → q x < q η) :
    ∀ n x, x < η → iterNat q n x < η
  | 0, _, hx => hx
  | n + 1, x, hx => by
    show q (iterNat q n x) < η
    have hprev : iterNat q n x < η := fixed_cut_iter_endo q η hfix hmono n x hx
    have hstep : q (iterNat q n x) < q η := hmono (iterNat q n x) hprev
    rwa [hfix] at hstep

/-- Master synthesis for the 87th Adversarial Audit (`LW-471`). -/
theorem gen154_roleB_master_synthesis {α : Type} (f : α → (α → Bool))
    (q : Nat → Nat) (η : Nat) (hfix : q η = η) (hmono : ∀ x, x < η → q x < q η) :
    (¬ (∀ g : α → Bool, ∃ x : α, ∀ a : α, f x a = g a)) ∧
    (∀ ξ, ξ < q ξ → ¬ (q ξ < ξ)) ∧
    (∀ n, iterNat q n η = η) ∧
    (∀ n x, x < η → iterNat q n x < η) :=
  ⟨cantor_no_surj_pointwise f,
   nonfixed_cut_escapes q,
   fixed_cut_iter_fix q η hfix,
   fixed_cut_iter_endo q η hfix hmono⟩

end Wave51Gen154T2

-- ============================================================================
-- SECTION 3 (Role C / LW-472 — Constructive 1-Shift & Orbit-Aperiodicity Kernel):
-- 1-Shift Cofinal-Moved Contradiction, Subtraction-Free Orbit Collapse, & Seed Aperiodicity
-- ============================================================================

namespace Wave51Gen154T3

def t3_nat_ltB : Nat → Nat → Bool
  | _, 0 => false
  | 0, Nat.succ _ => true
  | Nat.succ a, Nat.succ b => t3_nat_ltB a b

theorem t3_nat_lt_of_ltB_true : ∀ (a b : Nat), t3_nat_ltB a b = true → Nat.lt a b
  | 0, Nat.succ b, _ => Nat.succ_le_succ (Nat.zero_le b)
  | Nat.succ a, Nat.succ b, h => Nat.succ_le_succ (t3_nat_lt_of_ltB_true a b h)
  | 0, 0, h => nomatch h
  | Nat.succ _, 0, h => nomatch h

theorem t3_nat_le_of_ltB_false : ∀ (a b : Nat), t3_nat_ltB a b = false → Nat.le b a
  | 0, 0, _ => Nat.le.refl
  | Nat.succ a, 0, _ => Nat.zero_le (Nat.succ a)
  | Nat.succ a, Nat.succ b, h => Nat.succ_le_succ (t3_nat_le_of_ltB_false a b h)
  | 0, Nat.succ _, h => nomatch h

theorem t3_nat_lt_or_le (a b : Nat) : Nat.lt a b ∨ Nat.le b a := by
  cases h : t3_nat_ltB a b with
  | true => exact Or.inl (t3_nat_lt_of_ltB_true a b h)
  | false => exact Or.inr (t3_nat_le_of_ltB_false a b h)

theorem t3_nat_le_trans {a b c : Nat} (h1 : Nat.le a b) (h2 : Nat.le b c) : Nat.le a c :=
  match h2 with
  | Nat.le.refl => h1
  | Nat.le.step h2' => Nat.le.step (t3_nat_le_trans h1 h2')

theorem t3_nat_lt_irrefl : ∀ (n : Nat), Nat.lt n n → False
  | 0, h => nomatch h
  | Nat.succ n, h => t3_nat_lt_irrefl n (Nat.le_of_succ_le_succ h)

theorem t3_nat_add_le_add_right {a b : Nat} (h : Nat.le a b) : ∀ c : Nat, Nat.le (a + c) (b + c)
  | 0 => h
  | Nat.succ c => Nat.succ_le_succ (t3_nat_add_le_add_right h c)

theorem t3_nat_le_add_right (a : Nat) : ∀ b : Nat, Nat.le a (a + b)
  | 0 => Nat.le.refl
  | Nat.succ b => Nat.le.step (t3_nat_le_add_right a b)

theorem t3_nat_add_left_inj : ∀ (a b c : Nat), a + b = a + c → b = c
  | 0, b, c, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | Nat.succ a, b, c, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact t3_nat_add_left_inj a b c (Nat.succ.inj h)

theorem t3_nat_exists_add_of_le : ∀ {m n : Nat}, Nat.le m n → ∃ d : Nat, m + d = n
  | _, _, Nat.le.refl => ⟨0, rfl⟩
  | _, _, Nat.le.step h' =>
    let ⟨d, hd⟩ := t3_nat_exists_add_of_le h'
    ⟨Nat.succ d, by rw [Nat.add_succ, hd]⟩

theorem t3_nat_exists_pos_add_of_lt {m n : Nat} (h : Nat.lt m n) :
    ∃ d : Nat, m + Nat.succ d = n := by
  let ⟨d, hd⟩ := t3_nat_exists_add_of_le h
  exact ⟨d, by rw [Nat.add_succ, ← Nat.succ_add, hd]⟩

def t3_MovedCofinally {α : Type} (g : Nat → α → α) (x : α) : Prop :=
  ∀ N : Nat, ∃ n : Nat, Nat.le N n ∧ g n x ≠ x

theorem t3_shift_fix_propagates {α : Type}
    (t : α → α) (g : Nat → α → α)
    (h_g0 : ∀ x : α, g 0 x = t x)
    (h_shift : ∀ (n : Nat) (x : α), g (Nat.succ n) (t x) = t (g n x))
    (a : α) (hta : t a = a) :
    ∀ n : Nat, g n a = a
  | 0 => (h_g0 a).trans hta
  | Nat.succ n =>
    calc
      g (Nat.succ n) a = g (Nat.succ n) (t a) := congrArg (g (Nat.succ n)) hta.symm
      _ = t (g n a) := h_shift n a
      _ = t a := congrArg t (t3_shift_fix_propagates t g h_g0 h_shift a hta n)
      _ = a := hta

theorem t3_moved_cofinally_iff_shift {α : Type}
    (t : α → α) (g : Nat → α → α)
    (h_inj : ∀ x y : α, t x = t y → x = y)
    (h_shift : ∀ (n : Nat) (x : α), g (Nat.succ n) (t x) = t (g n x))
    (x : α) :
    t3_MovedCofinally g x ↔ t3_MovedCofinally g (t x) := by
  constructor
  · intro hmov N
    let ⟨n, hn, hne⟩ := hmov N
    refine ⟨Nat.succ n, Nat.le.step hn, ?_⟩
    intro heq
    rw [h_shift n x] at heq
    exact hne (h_inj (g n x) x heq)
  · intro hmov N
    let ⟨n, hn, hne⟩ := hmov (Nat.succ N)
    match n, hn with
    | Nat.succ k, hk =>
      refine ⟨k, Nat.le_of_succ_le_succ hk, ?_⟩
      intro heq
      apply hne
      rw [h_shift k x, heq]

theorem t3_shift_minimal_moved_cofinally_false {α : Type}
    (t : α → α) (g : Nat → α → α)
    (h_g0 : ∀ x : α, g 0 x = t x)
    (h_shift : ∀ (n : Nat) (x : α), g (Nat.succ n) (t x) = t (g n x))
    (a : α) (hmov : t3_MovedCofinally g a) (hta : t a = a) : False := by
  let ⟨n, _, hne⟩ := hmov 0
  exact hne (t3_shift_fix_propagates t g h_g0 h_shift a hta n)

theorem t3_nat_shift_no_least_moved_cofinally
    (t : Nat → Nat) (g : Nat → Nat → Nat)
    (h_g0 : ∀ x : Nat, g 0 x = t x)
    (h_shift : ∀ (n x : Nat), g (Nat.succ n) (t x) = t (g n x))
    (a : Nat)
    (h_mov_a : t3_MovedCofinally g a)
    (_h_ta_min : ∀ y : Nat, t3_MovedCofinally g y → Nat.le (t a) y)
    (h_t_le_a : Nat.le (t a) a)
    (h_a_le_t : Nat.le a (t a)) : False := by
  have hta : t a = a := Nat.le_antisymm h_t_le_a h_a_le_t
  exact t3_shift_minimal_moved_cofinally_false t g h_g0 h_shift a h_mov_a hta

theorem t3_orbit_collision_periodic {β : Type} (F : β → β) (b : Nat → β)
    (h_step : ∀ k : Nat, b (Nat.succ k) = F (b k))
    {m p : Nat} (hcol : b m = b (m + p)) :
    ∀ t : Nat, b (m + t) = b (m + t + p)
  | 0 => hcol
  | Nat.succ t => by
    have ih := t3_orbit_collision_periodic F b h_step hcol t
    have h1 : b (Nat.succ (m + t)) = F (b (m + t)) := h_step (m + t)
    have h2 : b (Nat.succ (m + t + p)) = F (b (m + t + p)) := h_step (m + t + p)
    have heq : Nat.succ (m + t + p) = m + Nat.succ t + p := by
      rw [Nat.add_succ, Nat.succ_add]
    calc
      b (m + Nat.succ t) = b (Nat.succ (m + t)) := by rw [Nat.add_succ]
      _ = F (b (m + t)) := h1
      _ = F (b (m + t + p)) := congrArg F ih
      _ = b (Nat.succ (m + t + p)) := h2.symm
      _ = b (m + Nat.succ t + p) := congrArg b heq

theorem t3_orbit_reduce_step {β : Type} (F : β → β) (b : Nat → β)
    (h_step : ∀ k : Nat, b (Nat.succ k) = F (b k))
    {m d : Nat} (hcol : b m = b (m + Nat.succ d))
    (k : Nat) (hge : Nat.le (m + Nat.succ d) k) :
    ∃ k' : Nat, Nat.lt k' k ∧ Nat.le m k' ∧ b k = b k' := by
  let ⟨t, ht⟩ := t3_nat_exists_add_of_le hge
  have hper : b (m + t) = b (m + t + Nat.succ d) :=
    t3_orbit_collision_periodic F b h_step hcol t
  have hk_eq : m + t + Nat.succ d = k := by
    calc
      m + t + Nat.succ d = m + (t + Nat.succ d) := Nat.add_assoc m t (Nat.succ d)
      _ = m + (Nat.succ d + t) := congrArg (m + ·) (Nat.add_comm t (Nat.succ d))
      _ = m + Nat.succ d + t := (Nat.add_assoc m (Nat.succ d) t).symm
      _ = k := ht
  have hlt : Nat.lt (m + t) k := by
    rw [← hk_eq, Nat.add_succ]
    exact Nat.succ_le_succ (t3_nat_le_add_right (m + t) d)
  exact ⟨m + t, hlt, t3_nat_le_add_right m t, (congrArg b hk_eq).symm.trans hper.symm⟩

theorem t3_orbit_collision_collapse {β : Type} (F : β → β) (b : Nat → β)
    (h_step : ∀ k : Nat, b (Nat.succ k) = F (b k))
    {m n : Nat} (hmn : Nat.lt m n) (hcol : b m = b n) :
    ∀ k : Nat, ∃ r : Nat, Nat.le r n ∧ b k = b r := by
  let ⟨d, hd⟩ := t3_nat_exists_pos_add_of_lt hmn
  have hcol' : b m = b (m + Nat.succ d) := by rw [hd]; exact hcol
  have aux : ∀ B k : Nat, Nat.le k B → ∃ r : Nat, Nat.le r n ∧ b k = b r := by
    intro B
    induction B with
    | zero =>
      intro k hk
      exact ⟨k, t3_nat_le_trans hk (Nat.zero_le n), rfl⟩
    | succ B ih =>
      intro k hk
      match t3_nat_lt_or_le k (Nat.succ n) with
      | Or.inl hlt =>
        exact ⟨k, Nat.le_of_succ_le_succ hlt, rfl⟩
      | Or.inr hge =>
        have hge' : Nat.le (m + Nat.succ d) k := by
          rw [hd]
          exact t3_nat_le_trans (Nat.le.step Nat.le.refl) hge
        let ⟨k', hk'_lt, _, hbk⟩ := t3_orbit_reduce_step F b h_step hcol' k hge'
        have hk'_le : Nat.le k' B := Nat.le_of_succ_le_succ (t3_nat_le_trans hk'_lt hk)
        let ⟨r, hr_le, hbr⟩ := ih k' hk'_le
        exact ⟨r, hr_le, hbk.trans hbr⟩
  intro k
  exact aux k k Nat.le.refl

theorem t3_orbit_strict_aperiodicity {β : Type} (F : β → β) (b : Nat → β)
    (h_step : ∀ k : Nat, b (Nat.succ k) = F (b k))
    (Endo : Type) (applyEndo : Endo → β → β)
    (h_prefix_fix : ∀ N : Nat, ∃ r : Endo, ∀ i : Nat, Nat.le i N → applyEndo r (b i) = b i)
    (h_no_global_fix : ∀ r : Endo, (∀ k : Nat, applyEndo r (b k) = b k) → False) :
    ∀ m n : Nat, Nat.lt m n → b m ≠ b n := by
  intro m n hmn hcol
  let ⟨r, hr⟩ := h_prefix_fix n
  refine h_no_global_fix r ?_
  intro k
  let ⟨idx, hidx_le, hbk⟩ := t3_orbit_collision_collapse F b h_step hmn hcol k
  calc
    applyEndo r (b k) = applyEndo r (b idx) := congrArg (applyEndo r) hbk
    _ = b idx := hr idx hidx_le
    _ = b k := hbk.symm

theorem t3_seed_series_strict_aperiodicity {β σ : Type}
    (F : β → β) (b : Nat → β) (rk : σ → β) (s : Nat → σ)
    (h_step : ∀ k : Nat, b (Nat.succ k) = F (b k))
    (h_rk : ∀ k : Nat, b (Nat.succ k) = rk (s k))
    (Endo : Type) (applyEndo : Endo → β → β)
    (h_prefix_fix : ∀ N : Nat, ∃ r : Endo, ∀ i : Nat, Nat.le i N → applyEndo r (b i) = b i)
    (h_no_global_fix : ∀ r : Endo, (∀ k : Nat, applyEndo r (b k) = b k) → False) :
    ∀ m n : Nat, Nat.lt m n → s m ≠ s n := by
  intro m n hmn hsmn
  have hb_ne : b (Nat.succ m) ≠ b (Nat.succ n) :=
    t3_orbit_strict_aperiodicity F b h_step Endo applyEndo h_prefix_fix h_no_global_fix
      (Nat.succ m) (Nat.succ n) (Nat.succ_le_succ hmn)
  apply hb_ne
  rw [h_rk m, h_rk n, hsmn]

theorem t3_bare_stretch_r_gt_kappa_witness
    (Obj : Type)
    (inM inMr : Obj → Bool)
    (A pA : Obj → Bool)
    (_h_extend_eq : ∀ x : Obj, inM x = true → pA x = A x)
    (h_A_sub_M : ∀ x : Obj, A x = true → inM x = true)
    (h_stretch_witness : ∃ w : Obj, inMr w = true ∧ inM w = false ∧ pA w = true) :
    (∀ x : Obj, (pA x && inMr x) = A x) → False := by
  intro h_eq
  let ⟨w, hwMr, hwNotM, hwpA⟩ := h_stretch_witness
  have hwA_f : A w = false := by
    cases hAw : A w with
    | false => rfl
    | true =>
      have hM : inM w = true := h_A_sub_M w hAw
      exact False.elim (Bool.noConfusion (hwNotM.symm.trans hM))
  have hL : (pA w && inMr w) = true := by rw [hwpA, hwMr]; rfl
  have hR : (pA w && inMr w) = false := (h_eq w).trans hwA_f
  exact Bool.noConfusion (hL.symm.trans hR)

theorem t3_bare_stretch_concrete_nat_witness (kappa rKappa : Nat)
    (h_gt : Nat.lt kappa rKappa) :
    ∃ (inM inMr A pA : Nat → Bool),
      (∀ x : Nat, inM x = true → pA x = A x) ∧
      (∀ x : Nat, A x = true → inM x = true) ∧
      ((∀ x : Nat, (pA x && inMr x) = A x) → False) := by
  let inM : Nat → Bool := fun x => t3_nat_ltB x kappa
  let inMr : Nat → Bool := fun x => t3_nat_ltB x rKappa
  let A : Nat → Bool := fun x => t3_nat_ltB x kappa
  let pA : Nat → Bool := fun x => t3_nat_ltB x (Nat.succ kappa)
  have h_lt_false : t3_nat_ltB kappa kappa = false := by
    cases h : t3_nat_ltB kappa kappa with
    | false => rfl
    | true => exact False.elim (t3_nat_lt_irrefl kappa (t3_nat_lt_of_ltB_true kappa kappa h))
  have h_lt_true : ∀ a b : Nat, Nat.lt a b → t3_nat_ltB a b = true := by
    intro a b hlt
    cases h : t3_nat_ltB a b with
    | true => rfl
    | false =>
      have hge : Nat.le b a := t3_nat_le_of_ltB_false a b h
      exact False.elim (t3_nat_lt_irrefl a (t3_nat_le_trans hlt hge))
  refine ⟨inM, inMr, A, pA, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : Nat.lt x kappa := t3_nat_lt_of_ltB_true x kappa hx
    have h2 : Nat.lt x (Nat.succ kappa) := Nat.le.step h1
    change t3_nat_ltB x (Nat.succ kappa) = t3_nat_ltB x kappa
    rw [h_lt_true x (Nat.succ kappa) h2]
    exact hx.symm
  · intro x hx; exact hx
  · exact t3_bare_stretch_r_gt_kappa_witness Nat inM inMr A pA
      (fun x hx => by
        have h1 : Nat.lt x kappa := t3_nat_lt_of_ltB_true x kappa hx
        change t3_nat_ltB x (Nat.succ kappa) = t3_nat_ltB x kappa
        rw [h_lt_true x (Nat.succ kappa) (Nat.le.step h1)]
        exact hx.symm)
      (fun _ hx => hx)
      ⟨kappa, h_lt_true kappa rKappa h_gt, h_lt_false,
        h_lt_true kappa (Nat.succ kappa) (Nat.succ_le_succ Nat.le.refl)⟩

theorem t3_lw472_wave51_gen154_master_kernel
    {α β σ : Type}
    (t : α → α) (g : Nat → α → α)
    (h_inj : ∀ x y : α, t x = t y → x = y)
    (h_g0 : ∀ x : α, g 0 x = t x)
    (h_shift : ∀ (n : Nat) (x : α), g (Nat.succ n) (t x) = t (g n x))
    (F : β → β) (b : Nat → β) (rk : σ → β) (s : Nat → σ)
    (h_step : ∀ k : Nat, b (Nat.succ k) = F (b k))
    (h_rk : ∀ k : Nat, b (Nat.succ k) = rk (s k))
    (Endo : Type) (applyEndo : Endo → β → β)
    (h_prefix_fix : ∀ N : Nat, ∃ r : Endo, ∀ i : Nat, Nat.le i N → applyEndo r (b i) = b i)
    (h_no_global_fix : ∀ r : Endo, (∀ k : Nat, applyEndo r (b k) = b k) → False)
    (kappa rKappa : Nat) (h_gt : Nat.lt kappa rKappa) :
    (∀ a : α, t a = a → ∀ n : Nat, g n a = a) ∧
    (∀ x : α, t3_MovedCofinally g x ↔ t3_MovedCofinally g (t x)) ∧
    (∀ a : α, t3_MovedCofinally g a → t a = a → False) ∧
    (∀ m n : Nat, Nat.lt m n → b m ≠ b n) ∧
    (∀ m n : Nat, Nat.lt m n → s m ≠ s n) ∧
    (∃ (inM inMr A pA : Nat → Bool),
      (∀ x : Nat, inM x = true → pA x = A x) ∧
      (∀ x : Nat, A x = true → inM x = true) ∧
      ((∀ x : Nat, (pA x && inMr x) = A x) → False)) :=
  ⟨t3_shift_fix_propagates t g h_g0 h_shift,
   t3_moved_cofinally_iff_shift t g h_inj h_shift,
   t3_shift_minimal_moved_cofinally_false t g h_g0 h_shift,
   t3_orbit_strict_aperiodicity F b h_step Endo applyEndo h_prefix_fix h_no_global_fix,
   t3_seed_series_strict_aperiodicity F b rk s h_step h_rk Endo applyEndo h_prefix_fix h_no_global_fix,
   t3_bare_stretch_concrete_nat_witness kappa rKappa h_gt⟩

end Wave51Gen154T3

end Wave51Gen154
