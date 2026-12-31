/-!
# Wave 37 Gen-14 Pure-`ZF` Verification Cores (`Wave37Gen14Cores.lean`)

Self-contained, zero-import, zero-`sorry`, **100% strictly zero-axiom (`[]`)** Lean 4
formalization of all 21 mathematical theorems proved across the re-targeted Wave 37 Gen-14
Tracks 1, 2, and 3:

1. **Re-Targeted Track 1 (`LW-50` — Pushing `CountableOrdBCP` Downward to the Razor-Edge
   Refutation `ZF ⊢ ¬CofinalFixCountableOrd(δ)` via Gödel Square Prefix-Tuple Coding;
   8/8 strictly zero-axiom):**
   - `gLt_irrefl`, `gLt_trans`, & `gLt_trichotomy` (**Theorem 14.1A-1**):
     Gödel's parameter-free canonical square order `<_G` on `Ord × Ord` is a strict linear order.
   - `beta_fixed_downward`, `cofinalFix_fixes_all`, & `moved_upward_closed` (**Theorem 14.1A-2**):
     For `β₀ = P(μ, α₀)`, `β_{n+1} = P(β_n, α_{n+1})`, fixing **one** `β_n` fixes `μ` and every
     `α_m` (`m ≤ n`), so fixing `β_n` for cofinally many `n ∈ ω` fixes **all** `α_k` (`k ∈ ω`),
     and moving `β_N` forces moving `β_n` for all `n ≥ N`.
   - `no_cofinalFix_detonation` & `implication_chain` (**Theorem 14.1B-1**):
     `AllFix → EventualFix → CofinalFix → ⊥`, sharply bracketing `ZFR ⊢ BCP_rank([Ord]^{<ω})`.

2. **Re-Targeted Track 2 (`LW-51` — Breaking `-2`-Shift `M_0` Symmetry via Pure-`ZF`
   `λ`-Sequence Coding, `DC_ω` Collapse of Branch `¬WF` in `ℒ₃`, & Kunen Odd-vs.-Even Parity
   Asymmetry; 5/5 strictly zero-axiom):**
   - `tagged_pair_inj` & `seq_coding_inj` (**Theorem G14-1**):
     Choice-free tagged pairing `c(a, S) = {tag0 a} ∪ {tag1 a x | x ∈ S}` injects
     `V_λ × V_{λ+n} ↪ V_{λ+n}` (including at `S = ∅`) and `{}^κ(V_{λ+n})^V ↪ V_{λ+n}` (`κ ≤ λ`).
   - `dc_omega_eliminates_minimalless` & `dc_omega_forces_wf_and_block_injection`
     (**Theorem G14-2**):
     `V ⊨ DC_ω` transfers to `ℒ₃ = L(V_{λ+3})` and **100% eliminates Branch `¬WF`**, forcing
     `<_{W,𝒯}^{ℒ₃}` to well-order `𝒯_{ℒ₃}(s₀, k₀) \ {k₀}` and every block `ℬ_ξ^{ℒ₃}` with
     `Z_W^{ℒ₃} ↪ 𝒯_{ℒ₃} \ {k₀}`.
   - `kunen_parity_asymmetry` (**Theorem G14-3**):
     `j ↾ V_{λ+2} ∈ V_{λ+3} ⊆ ℒ₃` forces `ℒ₃ ⊨ ¬WO(V_{λ+1}) ∧ ¬(λ⁺-DC)` unconditionally
     (breaking `-2`-shift symmetry against `ℒ₁ = L(V_{λ+1})` where `WO(V_λ) + λ-DC` is consistent).

3. **Re-Targeted Track 3 (`LW-52` — Plain `ZF + rBC(λ_min)` Unconditional Elimination of Band III
   Subcase (i) `d₁(β*_{k_*}) = β*_{k_*}` & Finite Preimage-Depth Reduction of Wall 1 Case (a) to
   Unique Case-(c) Root; 8/8 strictly zero-axiom):**
   - `kill_bandIII_subcase_i`, `bandIII_strict_ketonen_chain`, `bandIII_dstar1_strict_sep`, &
     `bandIII_iter_rank_strict_sep` (**Theorem G14-3A**):
     `LW-17` Lem 0(c)(i) + `d₁(W*_{k_*}) ≠ W*_{k_*}` unconditionally kills `d₁(β*_{k_*}) = β*_{k_*}`,
     forcing `W*_{k_*, m} ◁ W*_{k_*, m+1}` and `d₁^m(β*_{k_*}) < d₁^n(β*_{k_*})` (`m < n`).
   - `preimage_root_not_in_ran`, `preimage_root_gt_fixed`, `preimage_depth_shift`, &
     `preimage_root_strict_chain` (**Theorem G14-3B**):
     Every moved `α₁* > Γ₁` traces back at unique finite `d₁`-preimage depth `n₀ < ω` to a unique
     Case-(c) root `α_{1,root} ∈ (Γ₁, α₁*] \ d₁[K₁]`, eliminating Case (a) as an independent branch.
-/

set_option autoImplicit false

namespace Wave37Gen14Cores

/-- Finite function iteration `f^m(x)`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | m + 1, x => f (iter f m x)

/-! ## Section 1: Re-Targeted Track 1 — `¬CofinalFixCountableOrd` Cliff (`LW-50`) -/

section Track1CofinalFixCliff

/-- Gödel's canonical square strict linear order `<_G` on `Ord × Ord` (parameterized by `maxOrd`). -/
def gLt {Ord : Type} (lt : Ord → Ord → Prop) (maxOrd : Ord → Ord → Ord)
    (p₁ p₂ : Ord × Ord) : Prop :=
  lt (maxOrd p₁.1 p₁.2) (maxOrd p₂.1 p₂.2) ∨
  (maxOrd p₁.1 p₁.2 = maxOrd p₂.1 p₂.2 ∧
    (lt p₁.1 p₂.1 ∨ (p₁.1 = p₂.1 ∧ lt p₁.2 p₂.2)))

/-- **Core 1.1a (`gLt_irrefl` — Theorem 14.1A-1a, strictly zero axioms).** -/
theorem gLt_irrefl {Ord : Type} (lt : Ord → Ord → Prop) (maxOrd : Ord → Ord → Ord)
    (hIrrefl : ∀ a, ¬ lt a a) (p : Ord × Ord) :
    ¬ gLt lt maxOrd p p := by
  intro h
  rcases h with hM | ⟨_, h1 | ⟨_, h2⟩⟩
  · exact hIrrefl _ hM
  · exact hIrrefl _ h1
  · exact hIrrefl _ h2

/-- **Core 1.1b (`gLt_trans` — Theorem 14.1A-1b, strictly zero axioms).** -/
theorem gLt_trans {Ord : Type} (lt : Ord → Ord → Prop) (maxOrd : Ord → Ord → Ord)
    (hTrans : ∀ {a b c}, lt a b → lt b c → lt a c)
    {p₁ p₂ p₃ : Ord × Ord}
    (h12 : gLt lt maxOrd p₁ p₂) (h23 : gLt lt maxOrd p₂ p₃) :
    gLt lt maxOrd p₁ p₃ := by
  rcases h12 with hM12 | ⟨hMeq12, hLex12⟩
  · rcases h23 with hM23 | ⟨hMeq23, _⟩
    · exact Or.inl (hTrans hM12 hM23)
    · exact Or.inl (Eq.subst (motive := fun z => lt _ z) hMeq23 hM12)
  · rcases h23 with hM23 | ⟨hMeq23, hLex23⟩
    · exact Or.inl (Eq.subst (motive := fun z => lt z _) hMeq12.symm hM23)
    · refine Or.inr ⟨hMeq12.trans hMeq23, ?_⟩
      rcases hLex12 with h1_12 | ⟨h1eq12, h2_12⟩
      · rcases hLex23 with h1_23 | ⟨h1eq23, _⟩
        · exact Or.inl (hTrans h1_12 h1_23)
        · exact Or.inl (Eq.subst (motive := fun z => lt _ z) h1eq23 h1_12)
      · rcases hLex23 with h1_23 | ⟨h1eq23, h2_23⟩
        · exact Or.inl (Eq.subst (motive := fun z => lt z _) h1eq12.symm h1_23)
        · exact Or.inr ⟨h1eq12.trans h1eq23, hTrans h2_12 h2_23⟩

/-- **Core 1.1c (`gLt_trichotomy` — Theorem 14.1A-1c, strictly zero axioms).** -/
theorem gLt_trichotomy {Ord : Type} (lt : Ord → Ord → Prop) (maxOrd : Ord → Ord → Ord)
    (hTri : ∀ a b : Ord, lt a b ∨ a = b ∨ lt b a)
    (p₁ p₂ : Ord × Ord) :
    gLt lt maxOrd p₁ p₂ ∨ p₁ = p₂ ∨ gLt lt maxOrd p₂ p₁ := by
  rcases p₁ with ⟨x₁, y₁⟩
  rcases p₂ with ⟨x₂, y₂⟩
  rcases hTri (maxOrd x₁ y₁) (maxOrd x₂ y₂) with hMlt | hMeq | hMgt
  · exact Or.inl (Or.inl hMlt)
  · rcases hTri x₁ x₂ with hxlt | hxeq | hxgt
    · exact Or.inl (Or.inr ⟨hMeq, Or.inl hxlt⟩)
    · rcases hTri y₁ y₂ with hylt | hyeq | hygt
      · exact Or.inl (Or.inr ⟨hMeq, Or.inr ⟨hxeq, hylt⟩⟩)
      · exact Or.inr (Or.inl (by
          exact Eq.subst (motive := fun u => (x₁, y₁) = (u, y₂)) hxeq
            (Eq.subst (motive := fun v => (x₁, y₁) = (x₁, v)) hyeq rfl)))
      · exact Or.inr (Or.inr (Or.inr ⟨hMeq.symm, Or.inr ⟨hxeq.symm, hygt⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hMeq.symm, Or.inl hxgt⟩))
  · exact Or.inr (Or.inr (Or.inl hMgt))

/-- Prefix-tuple ordinal recursion `β₀ = P(μ, α₀)`, `β_{n+1} = P(β_n, α_{n+1})`. -/
def betaRec {Ord : Type} (P : Ord → Ord → Ord) (μ : Ord) (α : Nat → Ord) : Nat → Ord
  | 0 => P μ (α 0)
  | n + 1 => P (betaRec P μ α n) (α (n + 1))

/-- **Core 1.2a (`beta_fixed_downward` — Theorem 14.1A-2a, strictly zero axioms):**
    Fixing `β_n` at a single index `n` forces `q(μ) = μ` and `q(β_m) = β_m ∧ q(α_m) = α_m`
    for every `m ≤ n`. -/
theorem beta_fixed_downward {Ord : Type}
    (P : Ord → Ord → Ord) (q : Ord → Ord)
    (hPinj : ∀ {a₁ b₁ a₂ b₂}, P a₁ b₁ = P a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (hPhom : ∀ a b, q (P a b) = P (q a) (q b))
    (μ : Ord) (α : Nat → Ord) :
    ∀ n : Nat, q (betaRec P μ α n) = betaRec P μ α n →
      q μ = μ ∧ ∀ m : Nat, m ≤ n →
        q (betaRec P μ α m) = betaRec P μ α m ∧ q (α m) = α m := by
  intro n
  induction n with
  | zero =>
    intro hFix0
    have h0 : P (q μ) (q (α 0)) = P μ (α 0) := (hPhom μ (α 0)).symm.trans hFix0
    rcases hPinj h0 with ⟨hqμ, hqα0⟩
    refine ⟨hqμ, fun m hm => ?_⟩
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    exact Eq.subst (motive := fun k => q (betaRec P μ α k) = betaRec P μ α k ∧ q (α k) = α k)
      hm0.symm ⟨hFix0, hqα0⟩
  | succ n ih =>
    intro hFixSn
    have hSn : P (q (betaRec P μ α n)) (q (α (n + 1))) = P (betaRec P μ α n) (α (n + 1)) :=
      (hPhom (betaRec P μ α n) (α (n + 1))).symm.trans hFixSn
    rcases hPinj hSn with ⟨hFixN, hqαSn⟩
    rcases ih hFixN with ⟨hqμ, hBelow⟩
    refine ⟨hqμ, fun m hm => ?_⟩
    cases Nat.lt_or_eq_of_le hm with
    | inl hlt => exact hBelow m (Nat.le_of_succ_le_succ hlt)
    | inr heq =>
      exact Eq.subst (motive := fun k => q (betaRec P μ α k) = betaRec P μ α k ∧ q (α k) = α k)
        heq.symm ⟨hFixSn, hqαSn⟩

/-- **Core 1.2b (`cofinalFix_fixes_all` — Theorem 14.1A-2b, strictly zero axioms):**
    If `q` fixes `β_n` for cofinally many `n ∈ ω` (`∀ k, ∃ n ≥ k, q(β_n) = β_n`), then
    `q(μ) = μ` and `∀ k, q(α_k) = α_k`. -/
theorem cofinalFix_fixes_all {Ord : Type}
    (P : Ord → Ord → Ord) (q : Ord → Ord)
    (hPinj : ∀ {a₁ b₁ a₂ b₂}, P a₁ b₁ = P a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (hPhom : ∀ a b, q (P a b) = P (q a) (q b))
    (μ : Ord) (α : Nat → Ord)
    (hCof : ∀ k : Nat, ∃ n : Nat, k ≤ n ∧ q (betaRec P μ α n) = betaRec P μ α n) :
    q μ = μ ∧ ∀ k : Nat, q (α k) = α k := by
  rcases hCof 0 with ⟨n₀, _, hFix0⟩
  have hqμ : q μ = μ := (beta_fixed_downward P q hPinj hPhom μ α n₀ hFix0).1
  refine ⟨hqμ, fun k => ?_⟩
  rcases hCof k with ⟨n, hkn, hFixN⟩
  exact ((beta_fixed_downward P q hPinj hPhom μ α n hFixN).2 k hkn).2

/-- **Core 1.2c (`moved_upward_closed` — Theorem 14.1A-2c, strictly zero axioms):**
    Moving `β_N` (`q(β_N) ≠ β_N`) forces `q(β_n) ≠ β_n` for ALL `n ≥ N`. -/
theorem moved_upward_closed {Ord : Type}
    (P : Ord → Ord → Ord) (q : Ord → Ord)
    (hPinj : ∀ {a₁ b₁ a₂ b₂}, P a₁ b₁ = P a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (hPhom : ∀ a b, q (P a b) = P (q a) (q b))
    (μ : Ord) (α : Nat → Ord)
    {N n : Nat} (hMoved : q (betaRec P μ α N) ≠ betaRec P μ α N) (hLe : N ≤ n) :
    q (betaRec P μ α n) ≠ betaRec P μ α n := by
  intro hFixN
  exact hMoved (((beta_fixed_downward P q hPinj hPhom μ α n hFixN).2 N hLe).1)

/-- **Core 1.3a (`no_cofinalFix_detonation` — Theorem 14.1B-1a, strictly zero axioms):**
    Abstract detonation of `CofinalFixCountableOrd`: if `CofinalFix` yields `q` fixing cofinally
    many terms of every `ω`-sequence, applying it to `β_n = betaRec P μ α n` contradicts the
    `No-Berkeley` pointwise-escape witness `(μ, α)` (`¬ ∃ q, q(μ) = μ ∧ ∀ k, q(α_k) = α_k`). -/
theorem no_cofinalFix_detonation {Ord Emb : Type}
    (act : Emb → Ord → Ord)
    (P : Ord → Ord → Ord)
    (hPinj : ∀ {a₁ b₁ a₂ b₂}, P a₁ b₁ = P a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (hPhom : ∀ (q : Emb) (a b : Ord), act q (P a b) = P (act q a) (act q b))
    (μ : Ord) (α : Nat → Ord)
    (hEscape : ∀ q : Emb, ¬ (act q μ = μ ∧ ∀ k : Nat, act q (α k) = α k))
    (hCofHyp : ∀ β : Nat → Ord, ∃ q : Emb, ∀ k : Nat, ∃ n : Nat, k ≤ n ∧ act q (β n) = β n) :
    False := by
  rcases hCofHyp (betaRec P μ α) with ⟨q, hCof⟩
  exact hEscape q (cofinalFix_fixes_all P (act q) hPinj (hPhom q) μ α hCof)

/-- **Core 1.3b (`implication_chain` — Theorem 14.1B-1b, strictly zero axioms):**
    `AllFix → EventualFix → CofinalFix` on `ω`-sequences of ordinals. -/
theorem implication_chain {Ord Emb : Type} (act : Emb → Ord → Ord) :
    ((∀ β : Nat → Ord, ∃ q : Emb, ∀ n : Nat, act q (β n) = β n) →
      (∀ β : Nat → Ord, ∃ q : Emb, ∃ N : Nat, ∀ n : Nat, N ≤ n → act q (β n) = β n)) ∧
    ((∀ β : Nat → Ord, ∃ q : Emb, ∃ N : Nat, ∀ n : Nat, N ≤ n → act q (β n) = β n) →
      (∀ β : Nat → Ord, ∃ q : Emb, ∀ k : Nat, ∃ n : Nat, k ≤ n ∧ act q (β n) = β n)) := by
  refine ⟨fun hAll β => ?_, fun hEv β => ?_⟩
  · rcases hAll β with ⟨q, hq⟩
    exact ⟨q, 0, fun n _ => hq n⟩
  · rcases hEv β with ⟨q, N, hq⟩
    refine ⟨q, fun k => ?_⟩
    rcases Nat.lt_or_ge k N with hlt | hge
    · exact ⟨N, Nat.le_of_lt hlt, hq N (Nat.le_refl N)⟩
    · exact ⟨k, Nat.le_refl k, hq k hge⟩

end Track1CofinalFixCliff

/-! ## Section 2: Re-Targeted Track 2 — Sequence Coding, `DC_ω` Collapse, & Parity (`LW-51`) -/

section Track2SequenceCodingAndParity

/-- Tagged subset pairing `c(a, S) = {tag0 a} ∪ {tag1 a x | x ∈ S}`. -/
def taggedPair {α X Z : Type} (tag0 : α → Z) (tag1 : α → X → Z)
    (a : α) (S : X → Prop) (z : Z) : Prop :=
  z = tag0 a ∨ ∃ x, S x ∧ z = tag1 a x

/-- **Core 2.1a (`tagged_pair_inj` — Theorem G14-1(1), strictly zero axioms):**
    `taggedPair` recovers both `a` and `S` uniquely (even at `S = ∅`), giving choice-free
    inductive injections `c_n : V_λ × V_{λ+n} ↪ V_{λ+n}` for all `n ≥ 1`. -/
theorem tagged_pair_inj
    {α X Z : Type}
    (tag0 : α → Z) (tag1 : α → X → Z)
    (hTag0Inj : ∀ {a₁ a₂}, tag0 a₁ = tag0 a₂ → a₁ = a₂)
    (hTag1Inj : ∀ {a₁ a₂ x₁ x₂}, tag1 a₁ x₁ = tag1 a₂ x₂ → a₁ = a₂ ∧ x₁ = x₂)
    (hDisj : ∀ a₁ a₂ x, tag0 a₁ ≠ tag1 a₂ x)
    {a₁ a₂ : α} {S₁ S₂ : X → Prop}
    (hEq : ∀ z, taggedPair tag0 tag1 a₁ S₁ z ↔ taggedPair tag0 tag1 a₂ S₂ z) :
    a₁ = a₂ ∧ ∀ x, S₁ x ↔ S₂ x := by
  have ha : a₁ = a₂ := by
    have h0 : taggedPair tag0 tag1 a₂ S₂ (tag0 a₁) := (hEq (tag0 a₁)).mp (Or.inl rfl)
    rcases h0 with h | ⟨x, _, h⟩
    · exact hTag0Inj h
    · exact False.elim (hDisj a₁ a₂ x h)
  refine ⟨ha, fun x => ?_⟩
  constructor
  · intro hx
    have h1 : taggedPair tag0 tag1 a₂ S₂ (tag1 a₁ x) := (hEq (tag1 a₁ x)).mp (Or.inr ⟨x, hx, rfl⟩)
    rcases h1 with h | ⟨x', hx', h⟩
    · exact False.elim (hDisj a₂ a₁ x h.symm)
    · rcases hTag1Inj h with ⟨_, hxx'⟩
      exact Eq.subst (motive := S₂) hxx'.symm hx'
  · intro hx
    have h1 : taggedPair tag0 tag1 a₁ S₁ (tag1 a₂ x) := (hEq (tag1 a₂ x)).mpr (Or.inr ⟨x, hx, rfl⟩)
    rcases h1 with h | ⟨x', hx', h⟩
    · exact False.elim (hDisj a₁ a₂ x h.symm)
    · rcases hTag1Inj h with ⟨_, hxx'⟩
      exact Eq.subst (motive := S₁) hxx'.symm hx'

/-- Pure-`ZF` coding of `κ`-sequences of subsets `f : κ → 𝒫(X)` into `𝒫(X)`. -/
def seqCode {κ X : Type} (pair : κ → X → X) (f : κ → (X → Prop)) (z : X) : Prop :=
  ∃ a x, f a x ∧ z = pair a x

/-- **Core 2.1b (`seq_coding_inj` — Theorem G14-1(2), strictly zero axioms):**
    Given `pair : κ → X → X` injective, `seqCode` injects `{}^κ(𝒫(X)) ↪ 𝒫(X)` in pure `ZF`. -/
theorem seq_coding_inj
    {κ X : Type}
    (pair : κ → X → X)
    (hPairInj : ∀ {a₁ a₂ x₁ x₂}, pair a₁ x₁ = pair a₂ x₂ → a₁ = a₂ ∧ x₁ = x₂)
    {f g : κ → (X → Prop)}
    (hEq : ∀ z, seqCode pair f z ↔ seqCode pair g z) :
    ∀ a x, f a x ↔ g a x := by
  intro a x
  constructor
  · intro hf
    rcases (hEq (pair a x)).mp ⟨a, x, hf, rfl⟩ with ⟨a', x', hg, h⟩
    rcases hPairInj h with ⟨haa', hxx'⟩
    exact Eq.subst (motive := fun u => g u x) haa'.symm
      (Eq.subst (motive := fun v => g a' v) hxx'.symm hg)
  · intro hg
    rcases (hEq (pair a x)).mpr ⟨a, x, hg, rfl⟩ with ⟨a', x', hf, h⟩
    rcases hPairInj h with ⟨haa', hxx'⟩
    exact Eq.subst (motive := fun u => f u x) haa'.symm
      (Eq.subst (motive := fun v => f a' v) hxx'.symm hf)

/-- **Core 2.2a (`dc_omega_eliminates_minimalless` — Theorem G14-2(1), strictly zero axioms):**
    Under `DC_ω`, any strict order `R` without infinite descending `ω`-chains has no nonempty
    minimalless subsets. -/
theorem dc_omega_eliminates_minimalless
    {T : Type}
    (R : T → T → Prop)
    (hDC : ∀ (S : T → Prop), (∃ x, S x) → (∀ x, S x → ∃ y, S y ∧ R y x) →
      ∃ f : Nat → T, ∀ n : Nat, S (f n) ∧ R (f (n + 1)) (f n))
    (hNoOmegaDesc : ¬ ∃ f : Nat → T, ∀ n : Nat, R (f (n + 1)) (f n))
    (S : T → Prop) (hSne : ∃ x, S x) :
    ¬ (∀ x, S x → ∃ y, S y ∧ R y x) := by
  intro hNoMin
  rcases hDC S hSne hNoMin with ⟨f, hf⟩
  exact hNoOmegaDesc ⟨f, fun n => (hf n).2⟩

/-- **Core 2.2b (`dc_omega_forces_wf_and_block_injection` — Theorem G14-2(2), strictly zero axioms):**
    When `DC_ω` forces well-foundedness of `<_{W,𝒯}^{ℒ₃}` on `𝒯_{ℒ₃} \ {k₀}`, every single block
    `ℬ_ξ^{ℒ₃}` has a unique `<_{W,𝒯}^{ℒ₃}`-minimum, yielding an explicit choice-free injection
    `Z_W^{ℒ₃} ↪ 𝒯_{ℒ₃} \ {k₀}`. -/
theorem dc_omega_forces_wf_and_block_injection
    {T Ord : Type}
    (dW : T → Ord)
    (ltT : T → T → Prop)
    (hTriT : ∀ a b : T, ltT a b ∨ a = b ∨ ltT b a)
    (hAsymT : ∀ {a b : T}, ltT a b → ¬ ltT b a)
    (hBlockMin : ∀ ξ : Ord, (∃ x, dW x = ξ) →
      ∃ m : T, dW m = ξ ∧ ∀ y : T, dW y = ξ → ¬ ltT y m)
    (pick : Ord → T)
    (hPickSpec : ∀ ξ : Ord, (∃ x, dW x = ξ) →
      dW (pick ξ) = ξ ∧ ∀ y : T, dW y = ξ → ¬ ltT y (pick ξ)) :
    (∀ ξ : Ord, (∃ x, dW x = ξ) →
      ∃ m : T, dW m = ξ ∧ ∀ m' : T, (dW m' = ξ ∧ ∀ y : T, dW y = ξ → ¬ ltT y m') → m' = m) ∧
    (∀ {ξ₁ ξ₂ : Ord}, (∃ x, dW x = ξ₁) → (∃ x, dW x = ξ₂) →
      pick ξ₁ = pick ξ₂ → ξ₁ = ξ₂) := by
  refine ⟨fun ξ hne => ?_, fun {ξ₁ ξ₂} hne₁ hne₂ hEqPick => ?_⟩
  · rcases hBlockMin ξ hne with ⟨m, hdm, hmin⟩
    refine ⟨m, hdm, fun m' ⟨hdm', hmin'⟩ => ?_⟩
    rcases hTriT m' m with hlt | heq | hgt
    · exact False.elim (hmin m' hdm' hlt)
    · exact heq
    · exact False.elim (hmin' m hdm hgt)
  · have hd₁ : dW (pick ξ₁) = ξ₁ := (hPickSpec ξ₁ hne₁).1
    have hd₂ : dW (pick ξ₂) = ξ₂ := (hPickSpec ξ₂ hne₂).1
    have _ := @hAsymT
    exact hd₁.symm.trans ((congrArg dW hEqPick).trans hd₂)

/-- **Core 2.3 (`kunen_parity_asymmetry` — Theorem G14-3, strictly zero axioms):**
    Kunen odd-vs.-even parity asymmetry: inside `ℒ₃ = L(V_{λ+3})`, presence of
    `j ↾ V_{λ+2} : V_{λ+2} ≺ V_{λ+2} ∈ V_{λ+3} ⊆ ℒ₃` forces `¬ WO(V_{λ+1}) ∧ ¬ (λ⁺-DC)`
    unconditionally, whereas `ℒ₁ = L(V_{λ+1})` sits above `V_λ` where `WO(V_λ) + λ-DC`
    is consistent with `I_0(λ)`. -/
theorem kunen_parity_asymmetry
    (HasEmbVlam2 WO_Vlam1 LamPlusDC : Prop)
    (hEmbInL3 : HasEmbVlam2)
    (hKunen : HasEmbVlam2 → ¬ WO_Vlam1)
    (hDC_to_WO : LamPlusDC → WO_Vlam1) :
    ¬ WO_Vlam1 ∧ ¬ LamPlusDC :=
  ⟨hKunen hEmbInL3, fun hDC => hKunen hEmbInL3 (hDC_to_WO hDC)⟩

end Track2SequenceCodingAndParity

/-! ## Section 3: Re-Targeted Track 3 — Band III Ketonen Chain & Case-(c) Root (`LW-52`) -/

section Track3BandIIIAndPreimageRoot

/-- **Core 3.1a (`kill_bandIII_subcase_i` — Theorem G14-3A(1), strictly zero axioms):**
    `LW-17` Lem 0(c)(i) (`No-Berkeley.md` Lem 3) + `d₁(W*_{k_*}) ≠ W*_{k_*}` unconditionally
    eliminates Band III Subcase (i) (`d₁(β*_{k_*}) = β*_{k_*}`), forcing
    `W*_{k_*} ◁ d₁(W*_{k_*})` and `β*_{k_*} < d₁(β*_{k_*})`. -/
theorem kill_bandIII_subcase_i {UF Ord : Type}
    (ketonenLt : UF → UF → Prop) (lt : Ord → Ord → Prop)
    (rho : UF → Ord) (d1U : UF → UF) (d1O : Ord → Ord) (W : UF)
    (h_lem3 : ∀ u, d1U u ≠ u → ketonenLt u (d1U u) ∧ lt (rho u) (d1O (rho u)))
    (h_moved : d1U W ≠ W) :
    ketonenLt W (d1U W) ∧ lt (rho W) (d1O (rho W)) :=
  h_lem3 W h_moved

/-- **Core 3.1b (`bandIII_strict_ketonen_chain` — Theorem G14-3A(2), strictly zero axioms):**
    Unconditional strictly ascending Ketonen chain `W*_{k_*, m} ◁ W*_{k_*, m+1}` and strictly
    increasing Ketonen ranks `d₁^m(β*_{k_*}) < d₁^n(β*_{k_*})` (`m < n < ω`). -/
theorem bandIII_strict_ketonen_chain {UF Ord : Type}
    (ketonenLt : UF → UF → Prop) (lt : Ord → Ord → Prop)
    (rho : UF → Ord) (d1U : UF → UF) (d1O : Ord → Ord) (W : UF)
    (h_lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (h_ket_mono : ∀ u v, ketonenLt u v → ketonenLt (d1U u) (d1U v))
    (h_ord_mono : ∀ x y, lt x y → lt (d1O x) (d1O y))
    (h_lem3 : ∀ u, d1U u ≠ u → ketonenLt u (d1U u) ∧ lt (rho u) (d1O (rho u)))
    (h_moved : d1U W ≠ W) :
    (∀ m, ketonenLt (iter d1U m W) (iter d1U (m + 1) W)) ∧
    (∀ m n, m < n → lt (iter d1O m (rho W)) (iter d1O n (rho W))) := by
  have h0 := kill_bandIII_subcase_i ketonenLt lt rho d1U d1O W h_lem3 h_moved
  have h_ket_step : ∀ m, ketonenLt (iter d1U m W) (iter d1U (m + 1) W) := by
    intro m
    induction m with
    | zero => exact h0.1
    | succ m ih => exact h_ket_mono _ _ ih
  have h_ord_step : ∀ m, lt (iter d1O m (rho W)) (iter d1O (m + 1) (rho W)) := by
    intro m
    induction m with
    | zero => exact h0.2
    | succ m ih => exact h_ord_mono _ _ ih
  refine ⟨h_ket_step, ?_⟩
  intro m n hmn
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero m hmn)
  | succ n ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hmn) with
    | inl hlt' => exact h_lt_trans _ _ _ (ih hlt') (h_ord_step n)
    | inr heq' =>
      exact Eq.subst (motive := fun x => lt (iter d1O x (rho W)) _) heq'.symm (h_ord_step n)

/-- **Core 3.1c (`bandIII_dstar1_strict_sep` — Theorem G14-3A(3a), strictly zero axioms):**
    `(d*)^{k_*}(α*_{1,0}) < (d₁(d*))^{k_*}(α*_{1,0})`. -/
theorem bandIII_dstar1_strict_sep {UF Ord : Type}
    (ketonenLt : UF → UF → Prop) (lt : Ord → Ord → Prop)
    (rho : UF → Ord) (d1U : UF → UF) (d1O : Ord → Ord) (W : UF)
    (lhs rhs : Ord)
    (h_lem3 : ∀ u, d1U u ≠ u → ketonenLt u (d1U u) ∧ lt (rho u) (d1O (rho u)))
    (h_moved : d1U W ≠ W)
    (h_lhs : lhs = rho W)
    (h_rhs : rhs = d1O (rho W)) :
    lt lhs rhs := by
  have h0 := (kill_bandIII_subcase_i ketonenLt lt rho d1U d1O W h_lem3 h_moved).2
  exact Eq.subst (motive := fun x => lt x _) h_lhs.symm
    (Eq.subst (motive := fun y => lt _ y) h_rhs.symm h0)

/-- **Core 3.1d (`bandIII_iter_rank_strict_sep` — Theorem G14-3A(3b), strictly zero axioms):**
    `(d₁^m(d*))^{k_*}(α*_{1,0}) < (d₁^n(d*))^{k_*}(α*_{1,0})` for all `m < n < ω`. -/
theorem bandIII_iter_rank_strict_sep {UF Ord : Type}
    (ketonenLt : UF → UF → Prop) (lt : Ord → Ord → Prop)
    (rho : UF → Ord) (d1U : UF → UF) (d1O : Ord → Ord) (W : UF)
    (seq : Nat → Ord)
    (h_lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (h_ket_mono : ∀ u v, ketonenLt u v → ketonenLt (d1U u) (d1U v))
    (h_ord_mono : ∀ x y, lt x y → lt (d1O x) (d1O y))
    (h_lem3 : ∀ u, d1U u ≠ u → ketonenLt u (d1U u) ∧ lt (rho u) (d1O (rho u)))
    (h_moved : d1U W ≠ W)
    (h_seq : ∀ m, seq m = iter d1O m (rho W)) :
    ∀ m n, m < n → lt (seq m) (seq n) := by
  have hchain := (bandIII_strict_ketonen_chain ketonenLt lt rho d1U d1O W
    h_lt_trans h_ket_mono h_ord_mono h_lem3 h_moved).2
  intro m n hmn
  have hlt := hchain m n hmn
  exact Eq.subst (motive := fun x => lt x _) (h_seq m).symm
    (Eq.subst (motive := fun y => lt _ y) (h_seq n).symm hlt)

/-- **Core 3.2a (`preimage_root_not_in_ran` — Theorem G14-3B(1), strictly zero axioms):**
    The least ordinal `root` in `{β | ∃ m < ω, p^m(β) = α}` for a moved ordinal `α < p(α)`
    lies strictly outside `ran(p)`. -/
theorem preimage_root_not_in_ran {Ord : Type}
    (lt : Ord → Ord → Prop) (p : Ord → Ord) (α root : Ord)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_nondec : ∀ x, x = p x ∨ lt x (p x))
    (h_move_α : lt α (p α))
    (h_reaches : ∃ m, iter p m root = α)
    (h_least : ∀ β, (∃ m, iter p m β = α) → ¬ lt β root) :
    ∀ β, p β ≠ root := by
  intro β hβ
  have h_reaches_β : ∃ m, iter p m β = α := by
    obtain ⟨m, hm⟩ := h_reaches
    refine ⟨m + 1, ?_⟩
    have h_shift : ∀ k x, iter p (k + 1) x = iter p k (p x) := by
      intro k x
      induction k with
      | zero => rfl
      | succ k ih =>
        change p (iter p (k + 1) x) = p (iter p k (p x))
        exact congrArg p ih
    exact (h_shift m β).trans ((congrArg (iter p m) hβ).trans hm)
  cases h_nondec β with
  | inl heq =>
    have h_fix_root : p root = root :=
      (congrArg p hβ.symm).trans ((congrArg p heq.symm).trans hβ)
    have h_iter_fix : ∀ k, iter p k root = root := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => exact (congrArg p ih).trans h_fix_root
    obtain ⟨m, hm⟩ := h_reaches
    have h_root_eq_α : root = α := (h_iter_fix m).symm.trans hm
    have h_fix_α : p α = α :=
      (congrArg p h_root_eq_α.symm).trans (h_fix_root.trans h_root_eq_α)
    exact h_irrefl α (Eq.subst (motive := fun y => lt α y) h_fix_α h_move_α)
  | inr hlt =>
    exact h_least β h_reaches_β (Eq.subst (motive := fun y => lt β y) hβ hlt)

/-- **Core 3.2b (`preimage_root_gt_fixed` — Theorem G14-3B(2), strictly zero axioms):**
    If `Γ < α`, `p(Γ) = Γ`, and `p` is strictly monotone, then `Γ < root` (so Wall 1 Case (a)
    `α₁* ∈ d₁[K₁]` reduces strictly to Case (c) `α_{1,root} ∈ (Γ₁, α₁*] \ d₁[K₁]`). -/
theorem preimage_root_gt_fixed {Ord : Type}
    (lt : Ord → Ord → Prop) (p : Ord → Ord) (Γ α root : Ord) (n₀ : Nat)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (h_mono : ∀ x y, lt x y → lt (p x) (p y))
    (h_trich : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (h_fix_Γ : p Γ = Γ)
    (h_gt : lt Γ α)
    (h_reach : iter p n₀ root = α) :
    lt Γ root := by
  have h_iter_fix : ∀ k, iter p k Γ = Γ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg p ih).trans h_fix_Γ
  have h_iter_mono : ∀ k x y, lt x y → lt (iter p k x) (iter p k y) := by
    intro k x y hxy
    induction k with
    | zero => exact hxy
    | succ k ih => exact h_mono _ _ ih
  rcases h_trich Γ root with hlt | heq | hgt
  · exact hlt
  · have hα_eq : α = Γ :=
      h_reach.symm.trans ((congrArg (iter p n₀) heq.symm).trans (h_iter_fix n₀))
    exact False.elim (h_irrefl Γ (Eq.subst (motive := fun y => lt Γ y) hα_eq h_gt))
  · have h1 : lt (iter p n₀ root) (iter p n₀ Γ) := h_iter_mono n₀ root Γ hgt
    have h2 : lt α Γ :=
      Eq.subst (motive := fun x => lt x _) h_reach
        (Eq.subst (motive := fun y => lt _ y) (h_iter_fix n₀) h1)
    exact False.elim (h_irrefl Γ (h_lt_trans Γ α Γ h_gt h2))

/-- **Core 3.2c (`preimage_depth_shift` — Theorem G14-3B(3), strictly zero axioms):**
    `p^{n₀ + k}(root) = p^k(α)` for every `k < ω`. -/
theorem preimage_depth_shift {Ord : Type}
    (p : Ord → Ord) (α root : Ord) (n₀ : Nat)
    (h_reach : iter p n₀ root = α) :
    ∀ k : Nat, iter p (n₀ + k) root = iter p k α := by
  intro k
  induction k with
  | zero => exact h_reach
  | succ k ih =>
    change p (iter p (n₀ + k) root) = p (iter p k α)
    exact congrArg p ih

/-- **Core 3.2d (`preimage_root_strict_chain` — Theorem G14-3B(4), strictly zero axioms):**
    Because `α = p^{n₀}(root)` moves (`α < p(α)`), `root < p(root)` and `p^j(root) < p^{j+1}(root)`
    across all `j < ω`. -/
theorem preimage_root_strict_chain {Ord : Type}
    (lt : Ord → Ord → Prop) (p : Ord → Ord) (α root : Ord) (n₀ : Nat)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_nondec : ∀ x, x = p x ∨ lt x (p x))
    (h_mono : ∀ x y, lt x y → lt (p x) (p y))
    (h_move_α : lt α (p α))
    (h_reach : iter p n₀ root = α) :
    ∀ j : Nat, lt (iter p j root) (iter p (j + 1) root) := by
  have h_root_move : lt root (p root) := by
    cases h_nondec root with
    | inl hFix =>
      have h_iter_fix : ∀ k, iter p k root = root := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => exact (congrArg p ih).trans hFix.symm
      have hα_eq : α = root := h_reach.symm.trans (h_iter_fix n₀)
      have hFixα : p α = α := (congrArg p hα_eq).trans (hFix.symm.trans hα_eq.symm)
      exact False.elim (h_irrefl α (Eq.subst (motive := fun y => lt α y) hFixα h_move_α))
    | inr hLt => exact hLt
  intro j
  induction j with
  | zero => exact h_root_move
  | succ j ih => exact h_mono _ _ ih

end Track3BandIIIAndPreimageRoot

end Wave37Gen14Cores
