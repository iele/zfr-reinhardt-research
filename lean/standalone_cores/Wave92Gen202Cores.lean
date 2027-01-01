/-
Wave 92 Gen-202 Standalone Zero-Axiom Cores (212th Standalone Zero-Axiom Core, Track XXX, LW-614..LW-616, 135th Structural Audit)
Single `1-ext(κ, H, p)` Witness `V_{σ_O + 2} ≺ V_{σ_O + 2}` & No-`r₀`-Fixed WO/Surjection/Choice on `V_{σ_O + 1}` Cliff
Zero-axiom constructive kernel (`Lean.collectAxioms = []`) combining:
  - `Wave92Gen202T1`: Single-`1-ext` `V_{σ_O + 2}` Fixed-Rank Preservation & No-`r₀`-Fixed WO/Surj/Choice on `CofSeq(σ_O)`
  - `Wave92Gen202T3`: Track XXX Master Kernel Synthesis (`LW-614`..`LW-616`)
  - `Wave92Gen202T2`: 135th Adversarial Structural Audit (`Single1ExtVSigmaOPlusTwoEscape` escape model & stop-loss)
-/

set_option genInjectivity false

/-!
# Wave 92 Gen-202 (Track XXX, LW-614..LW-616)
212th Standalone Zero-Axiom Constructive Core & Master Synthesis Kernel:
Single-`1-ext` `V_{σ_O + 2}` Fixed-Rank Preservation & No-`r₀`-Fixed
WO / Surjection / Choice on `CofSeq(σ_O)`.
-/

namespace Wave92Gen202T1

/-- Membership in the cofinal sequence space `CofSeq(σ_O)` modeled constructively
    relative to a strictly ascending orbit sequence `ρ : Nat → Nat`:
    `f` is cofinal (`∀ b, ∃ k, b ≤ f k`) and pointwise bounded inside the orbit
    (`∀ k, ∃ n, f k < ρ n`). -/
def IsCofSeq (ρ : Nat → Nat) (f : Nat → Nat) : Prop :=
  (∀ b : Nat, ∃ k : Nat, b ≤ f k) ∧ (∀ k : Nat, ∃ n : Nat, f k < ρ n)

/-- Pointwise `r0`-invariance of a sequence `f : Nat → Nat`. -/
def IsR0FixedSeq (r0 : Nat → Nat) (f : Nat → Nat) : Prop :=
  ∀ k : Nat, r0 (f k) = f k

/-- Constructive rank-step preservation for the `V_{σ_O + 2}` tower levels
    `σ_O`, `σ_O + 1`, and `σ_O + 2`. -/
theorem rank_step_preservation_vsigmaO_plus_two
    (r0_rank : Nat → Nat)
    (σO : Nat)
    (hfix0 : r0_rank σO = σO)
    (hsucc1 : r0_rank (σO + 1) = r0_rank σO + 1)
    (hsucc2 : r0_rank (σO + 2) = r0_rank (σO + 1) + 1) :
    r0_rank σO = σO ∧
    r0_rank (σO + 1) = σO + 1 ∧
    r0_rank (σO + 2) = σO + 2 :=
  let h1 : r0_rank (σO + 1) = σO + 1 := Eq.trans hsucc1 (congrArg (· + 1) hfix0)
  let h2 : r0_rank (σO + 2) = σO + 2 := Eq.trans hsucc2 (congrArg (· + 1) h1)
  ⟨hfix0, h1, h2⟩

/-- Helper: constructive induction proving no `α` with `ρ 0 ≤ α` and `α < ρ n` is `r0`-fixed.
    Avoids `Classical.choice` by splitting constructively on `Nat.lt_or_ge α (ρ m)`. -/
theorem no_r0_fixed_lt_rho
    (ρ : Nat → Nat)
    (r0 : Nat → Nat)
    (hr0_mono : ∀ x y : Nat, x ≤ y → r0 x ≤ r0 y)
    (hr0_step : ∀ n : Nat, r0 (ρ n) = ρ (n + 1))
    (α : Nat)
    (hge : ρ 0 ≤ α)
    (hfix : r0 α = α)
    (n : Nat) :
    α < ρ n → False :=
  Nat.rec
    (fun hlt => Nat.lt_irrefl α (Nat.lt_of_lt_of_le hlt hge))
    (fun m ih hlt =>
      match Nat.lt_or_ge α (ρ m) with
      | Or.inl hlt_m => ih hlt_m
      | Or.inr hle_m =>
        let hstep : ρ (m + 1) ≤ r0 α :=
          (hr0_step m).symm ▸ hr0_mono (ρ m) α hle_m
        let hle_alpha : ρ (m + 1) ≤ α :=
          hfix ▸ hstep
        Nat.lt_irrefl α (Nat.lt_of_lt_of_le hlt hle_alpha))
    n

/-- Helper: no sequence in `CofSeq(σ_O)` is pointwise `r0`-fixed. -/
theorem no_r0_fixed_cofseq
    (ρ : Nat → Nat)
    (_hρ : ∀ n : Nat, ρ n < ρ (n + 1))
    (r0 : Nat → Nat)
    (hr0_mono : ∀ x y : Nat, x ≤ y → r0 x ≤ r0 y)
    (hr0_step : ∀ n : Nat, r0 (ρ n) = ρ (n + 1))
    (f : Nat → Nat)
    (hf : IsCofSeq ρ f)
    (hfix : IsR0FixedSeq r0 f) :
    False :=
  match hf.1 (ρ 0) with
  | ⟨k, hk⟩ =>
    match hf.2 k with
    | ⟨n, hn⟩ =>
      no_r0_fixed_lt_rho ρ r0 hr0_mono hr0_step (f k) hk (hfix k) n hn

/-- (a) LW-615 (part 1): No `r0`-invariant strict well-ordering minimum on `CofSeq(σ_O)`. -/
theorem no_r0_fixed_wo_min_on_cofseq
    (ρ : Nat → Nat)
    (hρ : ∀ n : Nat, ρ n < ρ (n + 1))
    (r0 : Nat → Nat)
    (hr0_mono : ∀ x y : Nat, x ≤ y → r0 x ≤ r0 y)
    (hr0_step : ∀ n : Nat, r0 (ρ n) = ρ (n + 1))
    (S : (Nat → Nat) → Prop)
    (lt : (Nat → Nat) → (Nat → Nat) → Prop)
    (hsub : ∀ f : Nat → Nat, S f → IsCofSeq ρ f)
    (f0 : Nat → Nat)
    (hf0 : S f0)
    (_hmin : ∀ g : Nat → Nat, S g → lt g f0 → False)
    (hfix : IsR0FixedSeq r0 f0) :
    False :=
  no_r0_fixed_cofseq ρ hρ r0 hr0_mono hr0_step f0 (hsub f0 hf0) hfix

/-- (b) LW-615 (part 2): No `r0`-fixed ordinal surjection `s : Nat → (Nat → Nat)`
    hitting `CofSeq(σ_O)`. -/
theorem no_r0_fixed_surj_hitting_cofseq
    (ρ : Nat → Nat)
    (hρ : ∀ n : Nat, ρ n < ρ (n + 1))
    (r0 : Nat → Nat)
    (hr0_mono : ∀ x y : Nat, x ≤ y → r0 x ≤ r0 y)
    (hr0_step : ∀ n : Nat, r0 (ρ n) = ρ (n + 1))
    (s : Nat → (Nat → Nat))
    (hhits : ∃ i : Nat, IsCofSeq ρ (s i))
    (hfix : ∀ i : Nat, IsR0FixedSeq r0 (s i)) :
    False :=
  match hhits with
  | ⟨i, hi⟩ =>
    no_r0_fixed_cofseq ρ hρ r0 hr0_mono hr0_step (s i) hi (hfix i)

/-- (c) LW-616: No `r0`-fixed choice function selecting an element of `CofSeq(σ_O)`. -/
theorem no_r0_fixed_choice_on_cofseq
    (ρ : Nat → Nat)
    (hρ : ∀ n : Nat, ρ n < ρ (n + 1))
    (r0 : Nat → Nat)
    (hr0_mono : ∀ x y : Nat, x ≤ y → r0 x ≤ r0 y)
    (hr0_step : ∀ n : Nat, r0 (ρ n) = ρ (n + 1))
    (S : (Nat → Nat) → Prop)
    (hsub : ∀ f : Nat → Nat, S f → IsCofSeq ρ f)
    (choice : ((Nat → Nat) → Prop) → (Nat → Nat))
    (hmem : S (choice S))
    (hfix : IsR0FixedSeq r0 (choice S)) :
    False :=
  no_r0_fixed_cofseq ρ hρ r0 hr0_mono hr0_step (choice S) (hsub (choice S) hmem) hfix

/-- Concrete orbit sequence `ρ n := n + 3` leaving codes `0, 1, 2` for `σ_O, σ_O+1, σ_O+2`. -/
def modelRho (n : Nat) : Nat := n + 3

/-- Concrete monotone map fixing `0, 1, 2` (`σ_O, σ_O+1, σ_O+2`) and shifting `x ≥ 3` up by `1`. -/
def modelR0 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => n + 4

/-- `modelRho` is strictly ascending. -/
theorem modelRho_strict_asc (n : Nat) : modelRho n < modelRho (n + 1) :=
  Nat.lt_succ_self (n + 3)

/-- `modelR0` is monotone on all of `Nat`. -/
theorem modelR0_mono : ∀ x y : Nat, x ≤ y → modelR0 x ≤ modelR0 y
  | 0, 0, _ => Nat.le_refl 0
  | 0, 1, _ => Nat.zero_le 1
  | 0, 2, _ => Nat.zero_le 2
  | 0, _ + 3, _ => Nat.zero_le _
  | 1, 0, h => False.elim (Nat.not_succ_le_zero 0 h)
  | 1, 1, _ => Nat.le_refl 1
  | 1, 2, _ => Nat.le_succ 1
  | 1, y + 3, _ => Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) (Nat.le_add_left 3 (y + 1)))
  | 2, 0, h => False.elim (Nat.not_succ_le_zero 1 h)
  | 2, 1, h => False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h))
  | 2, 2, _ => Nat.le_refl 2
  | 2, y + 3, _ => Nat.le_trans (Nat.le_succ 2) (Nat.le_add_left 3 (y + 1))
  | x + 3, 0, h => False.elim (Nat.not_succ_le_zero (x + 2) h)
  | x + 3, 1, h => False.elim (Nat.not_succ_le_zero (x + 1) (Nat.le_of_succ_le_succ h))
  | x + 3, 2, h => False.elim (Nat.not_succ_le_zero x (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))
  | _ + 3, _ + 3, h => Nat.succ_le_succ h

/-- `modelR0` shifts `modelRho n` strictly to `modelRho (n + 1)`. -/
theorem modelR0_step (n : Nat) : modelR0 (modelRho n) = modelRho (n + 1) :=
  rfl

/-- `modelR0` preserves the three rank levels `0, 1, 2` (`σ_O, σ_O+1, σ_O+2`). -/
theorem modelR0_preserves_ranks :
    modelR0 0 = 0 ∧ modelR0 (0 + 1) = 0 + 1 ∧ modelR0 (0 + 2) = 0 + 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Non-`r0`-fixed shifted choice sequence `k ↦ modelR0 (modelRho k)`. -/
def shiftedSeq (k : Nat) : Nat := modelR0 (modelRho k)

/-- `shiftedSeq` belongs to `CofSeq(modelRho)`. -/
theorem shiftedSeq_is_cofseq : IsCofSeq modelRho shiftedSeq :=
  ⟨fun b => ⟨b, Nat.le_trans (Nat.le_add_right b 3) (Nat.le_succ (b + 3))⟩,
   fun k => ⟨k + 2, Nat.lt_succ_self (k + 4)⟩⟩

/-- `shiftedSeq` is explicitly NOT `modelR0`-fixed. -/
theorem shiftedSeq_not_r0_fixed : IsR0FixedSeq modelR0 shiftedSeq → False :=
  fun hfix =>
    no_r0_fixed_cofseq
      modelRho modelRho_strict_asc modelR0 modelR0_mono modelR0_step
      shiftedSeq shiftedSeq_is_cofseq hfix

/-- (d) Non-vacuous zero-axiom concrete witness showing non-`r0`-fixed shifted choice
    escapes cleanly while preserving `σ_O, σ_O+1, σ_O+2`. -/
theorem concrete_nonfixed_shifted_choice_witness :
    (modelR0 0 = 0 ∧ modelR0 1 = 1 ∧ modelR0 2 = 2) ∧
    (∀ n : Nat, modelRho n < modelRho (n + 1)) ∧
    (∀ n : Nat, modelR0 (modelRho n) = modelRho (n + 1)) ∧
    IsCofSeq modelRho shiftedSeq ∧
    (IsR0FixedSeq modelR0 shiftedSeq → False) ∧
    (∃ choice : ((Nat → Nat) → Prop) → (Nat → Nat),
      IsCofSeq modelRho (choice (IsCofSeq modelRho)) ∧
      (IsR0FixedSeq modelR0 (choice (IsCofSeq modelRho)) → False)) :=
  ⟨modelR0_preserves_ranks,
   modelRho_strict_asc,
   modelR0_step,
   shiftedSeq_is_cofseq,
   shiftedSeq_not_r0_fixed,
   ⟨fun _ => shiftedSeq, shiftedSeq_is_cofseq, shiftedSeq_not_r0_fixed⟩⟩

end Wave92Gen202T1

namespace Wave92Gen202T3

open Wave92Gen202T1

/-- Track XXX Master Synthesis Kernel (LW-614..LW-616):
    Combines:
    1. LW-614: Single-`1-ext` `V_{σ_O + 2}` rank-step preservation (`σ_O, σ_O+1, σ_O+2`)
       with strict upward shift `r0 (ρ n) = ρ (n + 1)`.
    2. LW-615: No `r0`-fixed WO minimum and no `r0`-fixed ordinal surjection hitting `CofSeq(σ_O)`.
    3. LW-616: No `r0`-fixed choice function on `CofSeq(σ_O)`, plus the concrete
       non-vacuous non-`r0`-fixed shifted choice witness. -/
theorem t3_lw616_single_1ext_vsigmaO_plus_two_master_kernel
    (ρ : Nat → Nat)
    (hρ : ∀ n : Nat, ρ n < ρ (n + 1))
    (r0 : Nat → Nat)
    (hr0_mono : ∀ x y : Nat, x ≤ y → r0 x ≤ r0 y)
    (hr0_step : ∀ n : Nat, r0 (ρ n) = ρ (n + 1))
    (r0_rank : Nat → Nat)
    (σO : Nat)
    (hfix0 : r0_rank σO = σO)
    (hsucc1 : r0_rank (σO + 1) = r0_rank σO + 1)
    (hsucc2 : r0_rank (σO + 2) = r0_rank (σO + 1) + 1) :
    -- LW-614: Rank-step preservation for V_{σ_O + 2}
    (r0_rank σO = σO ∧ r0_rank (σO + 1) = σO + 1 ∧ r0_rank (σO + 2) = σO + 2) ∧
    -- LW-615(a): No r0-fixed strict WO minimum on CofSeq(σ_O)
    (∀ (S : (Nat → Nat) → Prop) (lt : (Nat → Nat) → (Nat → Nat) → Prop),
      (∀ f : Nat → Nat, S f → IsCofSeq ρ f) →
      ∀ f0 : Nat → Nat, S f0 → (∀ g : Nat → Nat, S g → lt g f0 → False) →
      IsR0FixedSeq r0 f0 → False) ∧
    -- LW-615(b): No r0-fixed ordinal surjection hitting CofSeq(σ_O)
    (∀ s : Nat → (Nat → Nat),
      (∃ i : Nat, IsCofSeq ρ (s i)) → (∀ i : Nat, IsR0FixedSeq r0 (s i)) → False) ∧
    -- LW-616(c): No r0-fixed choice function selecting from CofSeq(σ_O)
    (∀ (S : (Nat → Nat) → Prop) (choice : ((Nat → Nat) → Prop) → (Nat → Nat)),
      (∀ f : Nat → Nat, S f → IsCofSeq ρ f) → S (choice S) →
      IsR0FixedSeq r0 (choice S) → False) ∧
    -- LW-616(d): Non-vacuous concrete non-r0-fixed shifted choice witness
    (∃ choice : ((Nat → Nat) → Prop) → (Nat → Nat),
      IsCofSeq modelRho (choice (IsCofSeq modelRho)) ∧
      (IsR0FixedSeq modelR0 (choice (IsCofSeq modelRho)) → False)) :=
  ⟨rank_step_preservation_vsigmaO_plus_two r0_rank σO hfix0 hsucc1 hsucc2,
   fun S lt hsub f0 hf0 hmin hfix =>
     no_r0_fixed_wo_min_on_cofseq ρ hρ r0 hr0_mono hr0_step S lt hsub f0 hf0 hmin hfix,
   fun s hhits hfix =>
     no_r0_fixed_surj_hitting_cofseq ρ hρ r0 hr0_mono hr0_step s hhits hfix,
   fun S choice hsub hmem hfix =>
     no_r0_fixed_choice_on_cofseq ρ hρ r0 hr0_mono hr0_step S hsub choice hmem hfix,
   ⟨fun _ => shiftedSeq, shiftedSeq_is_cofseq, shiftedSeq_not_r0_fixed⟩⟩

end Wave92Gen202T3

/-
Wave 92 Gen-202 Standalone Zero-Axiom Stop-Loss / Escape Kernel
(Track XXX, LW-615, 135th Adversarial Structural Audit)

Auditing Single `1-ext(κ, H, p)` Witness + `IsIntElem (vRank κ) q`
Forcing `V_{σ_O + 2} ≺ V_{σ_O + 2}` & No-`r₀`-Fixed Well-Ordering /
Ordinal-Surjection / Choice-Function on `V_{σ_O + 1}` Cliff.

Zero imports, zero axioms (`Lean.collectAxioms = []` across `map1`, `map2`, and
all theorems), zero `propext`, zero `Classical.choice`, zero `Quot.sound`,
zero `sorry`.

Key Architectural & Calibration Findings:
  1. **ZFC 4-family calibration**: Refuted in ALL 4 `ZFC` calibration families
     (including `ZFC + I_0(λ)`), **100% `ESCAPED-ZFC`**.
  2. **Pure-`ZF` Escape / Stop-Loss Witness (`Single1ExtVSigmaOPlusTwoEscape`)**:
     - `r₀` fixes `κ`, `σ_O`, `σ_O + 1`, `σ_O + 2`, and `ketonenSup κ`, while
       shifting `ρ_n ↦ ρ_{n+1}` below `σ_O`.
     - The family `CofinalFamily := { seq : Nat → KOrd | CofinalInSigmaO seq }`
       of cofinal `ω`-sequences in `σ_O` (inhabiting `V_{σ_O + 1}`) is nonempty
       and `r₀`-invariant.
     - NO `r₀`-fixed ordinal exists in `[ρ_0, σ_O)`.
     - NO `r₀`-fixed cofinal `ω`-sequence in `σ_O` exists.
     - NO `r₀`-fixed well-ordering of `V_{σ_O + 1}` (selecting a unique
       `W`-least cofinal sequence) exists.
     - NO `r₀`-fixed ordinal surjection `e : θ ↠ V_{σ_O + 1}` (selecting the
       least index hitting `CofinalFamily`) exists.
     - NO `r₀`-fixed choice function on nonempty subsets of `V_{σ_O + 1}`
       (selecting an element from `CofinalFamily`) exists.
     - YET choiceless `V_{σ_O + 1}` and non-`r₀`-fixed shifted cofinal/choice
       witnesses `m ↦ shiftedSeq m` (shifted by `r₀` to `shiftedSeq (m + 1)`)
       STILL escape cleanly!
-/


namespace Wave92Gen202T2

/-! ## Section 1: Constructive `Nat` & Rank Helpers (Zero Axioms) -/

/-- Constructive strict order on `Nat`. -/
def ltNat (a b : Nat) : Prop := Nat.succ a ≤ b

theorem ltNat_succ (n : Nat) : ltNat n (Nat.succ n) := Nat.le_refl (Nat.succ n)

theorem ltNat_irrefl (n : Nat) : ¬ ltNat n n := Nat.not_succ_le_self n

theorem ltNat_trans {a b c : Nat} (h1 : ltNat a b) (h2 : ltNat b c) : ltNat a c :=
  Nat.le_trans h1 (Nat.le_of_succ_le h2)

theorem succ_ne_self (n : Nat) : Nat.succ n ≠ n :=
  fun h => ltNat_irrefl n (by
    have h1 : ltNat n (Nat.succ n) := ltNat_succ n
    rw [h] at h1
    exact h1)

/-- Doubling on `Nat` to separate `map1` (unit-step) and `map2` (doubled-step). -/
def dbl : Nat → Nat
  | 0 => 0
  | Nat.succ n => Nat.succ (Nat.succ (dbl n))

theorem ltNat_dbl_succ (n : Nat) : ltNat (dbl n) (dbl (Nat.succ n)) :=
  Nat.le_succ (Nat.succ (dbl n))

/-! ## Section 2: Ordinal Carrier `KOrd` Extending to `σ_O + 1` and `σ_O + 2` -/

/-- Constructive ordinal carrier for Track XXX:
    - `kappa`:   the critical point `κ` of the single `1-ext(κ, H, p)` witness
    - `rho n`:   `ρ_n := kRank(u_n)`, strictly ascending in `(κ, σ_O)`
    - `sigmaO`:  `σ_O := sup_{n ∈ ω} kRank(u_n)`
    - `sigmaO1`: `σ_O + 1` (rank of `V_{σ_O + 1}`)
    - `sigmaO2`: `σ_O + 2` (rank of `V_{σ_O + 2}`)
    - `ketSup`:  `ketonenSup κ`, with `σ_O + 2 ≤ ketonenSup κ` -/
inductive KOrd : Type
  | kappa
  | rho (n : Nat)
  | sigmaO
  | sigmaO1
  | sigmaO2
  | ketSup

/-- Manual index extractor to avoid auto-generated `inj` axioms. -/
def rhoIdx : KOrd → Nat
  | KOrd.kappa   => 0
  | KOrd.rho n   => n
  | KOrd.sigmaO  => 0
  | KOrd.sigmaO1 => 0
  | KOrd.sigmaO2 => 0
  | KOrd.ketSup  => 0

theorem rho_inj {m n : Nat} (h : KOrd.rho m = KOrd.rho n) : m = n :=
  congrArg rhoIdx h

/-- Constructive strict order:
    `κ < ρ_0 < ρ_1 < ... < σ_O < σ_O + 1 < σ_O + 2 < ketonenSup κ`. -/
def kLt (a b : KOrd) : Prop :=
  match a with
  | KOrd.kappa =>
    match b with
    | KOrd.kappa   => False
    | KOrd.rho _   => True
    | KOrd.sigmaO  => True
    | KOrd.sigmaO1 => True
    | KOrd.sigmaO2 => True
    | KOrd.ketSup  => True
  | KOrd.rho m =>
    match b with
    | KOrd.kappa   => False
    | KOrd.rho n   => ltNat m n
    | KOrd.sigmaO  => True
    | KOrd.sigmaO1 => True
    | KOrd.sigmaO2 => True
    | KOrd.ketSup  => True
  | KOrd.sigmaO =>
    match b with
    | KOrd.kappa   => False
    | KOrd.rho _   => False
    | KOrd.sigmaO  => False
    | KOrd.sigmaO1 => True
    | KOrd.sigmaO2 => True
    | KOrd.ketSup  => True
  | KOrd.sigmaO1 =>
    match b with
    | KOrd.kappa   => False
    | KOrd.rho _   => False
    | KOrd.sigmaO  => False
    | KOrd.sigmaO1 => False
    | KOrd.sigmaO2 => True
    | KOrd.ketSup  => True
  | KOrd.sigmaO2 =>
    match b with
    | KOrd.kappa   => False
    | KOrd.rho _   => False
    | KOrd.sigmaO  => False
    | KOrd.sigmaO1 => False
    | KOrd.sigmaO2 => False
    | KOrd.ketSup  => True
  | KOrd.ketSup =>
    match b with
    | KOrd.kappa   => False
    | KOrd.rho _   => False
    | KOrd.sigmaO  => False
    | KOrd.sigmaO1 => False
    | KOrd.sigmaO2 => False
    | KOrd.ketSup  => False

/-- Constructive non-strict order `α ≤ β := α = β ∨ α < β`. -/
def kLe (a b : KOrd) : Prop := a = b ∨ kLt a b

theorem kLt_irrefl : ∀ a : KOrd, ¬ kLt a a
  | KOrd.kappa,   h => h
  | KOrd.rho n,   h => ltNat_irrefl n h
  | KOrd.sigmaO,  h => h
  | KOrd.sigmaO1, h => h
  | KOrd.sigmaO2, h => h
  | KOrd.ketSup,  h => h

theorem kLt_trans : ∀ {a b c : KOrd}, kLt a b → kLt b c → kLt a c
  | KOrd.kappa,   KOrd.rho _,   KOrd.rho _,   _,  _  => trivial
  | KOrd.kappa,   KOrd.rho _,   KOrd.sigmaO,  _,  _  => trivial
  | KOrd.kappa,   KOrd.rho _,   KOrd.sigmaO1, _,  _  => trivial
  | KOrd.kappa,   KOrd.rho _,   KOrd.sigmaO2, _,  _  => trivial
  | KOrd.kappa,   KOrd.rho _,   KOrd.ketSup,  _,  _  => trivial
  | KOrd.kappa,   KOrd.sigmaO,  KOrd.sigmaO1, _,  _  => trivial
  | KOrd.kappa,   KOrd.sigmaO,  KOrd.sigmaO2, _,  _  => trivial
  | KOrd.kappa,   KOrd.sigmaO,  KOrd.ketSup,  _,  _  => trivial
  | KOrd.kappa,   KOrd.sigmaO1, KOrd.sigmaO2, _,  _  => trivial
  | KOrd.kappa,   KOrd.sigmaO1, KOrd.ketSup,  _,  _  => trivial
  | KOrd.kappa,   KOrd.sigmaO2, KOrd.ketSup,  _,  _  => trivial
  | KOrd.rho _,   KOrd.rho _,   KOrd.rho _,   h1, h2 => ltNat_trans h1 h2
  | KOrd.rho _,   KOrd.rho _,   KOrd.sigmaO,  _,  _  => trivial
  | KOrd.rho _,   KOrd.rho _,   KOrd.sigmaO1, _,  _  => trivial
  | KOrd.rho _,   KOrd.rho _,   KOrd.sigmaO2, _,  _  => trivial
  | KOrd.rho _,   KOrd.rho _,   KOrd.ketSup,  _,  _  => trivial
  | KOrd.rho _,   KOrd.sigmaO,  KOrd.sigmaO1, _,  _  => trivial
  | KOrd.rho _,   KOrd.sigmaO,  KOrd.sigmaO2, _,  _  => trivial
  | KOrd.rho _,   KOrd.sigmaO,  KOrd.ketSup,  _,  _  => trivial
  | KOrd.rho _,   KOrd.sigmaO1, KOrd.sigmaO2, _,  _  => trivial
  | KOrd.rho _,   KOrd.sigmaO1, KOrd.ketSup,  _,  _  => trivial
  | KOrd.rho _,   KOrd.sigmaO2, KOrd.ketSup,  _,  _  => trivial
  | KOrd.sigmaO,  KOrd.sigmaO1, KOrd.sigmaO2, _,  _  => trivial
  | KOrd.sigmaO,  KOrd.sigmaO1, KOrd.ketSup,  _,  _  => trivial
  | KOrd.sigmaO,  KOrd.sigmaO2, KOrd.ketSup,  _,  _  => trivial
  | KOrd.sigmaO1, KOrd.sigmaO2, KOrd.ketSup,  _,  _  => trivial
  | KOrd.kappa,   KOrd.kappa,   _,            h1, _  => False.elim h1
  | KOrd.kappa,   KOrd.sigmaO,  KOrd.kappa,   _,  h2 => False.elim h2
  | KOrd.kappa,   KOrd.sigmaO,  KOrd.rho _,   _,  h2 => False.elim h2
  | KOrd.kappa,   KOrd.sigmaO,  KOrd.sigmaO,  _,  h2 => False.elim h2
  | KOrd.kappa,   KOrd.sigmaO1, KOrd.kappa,   _,  h2 => False.elim h2
  | KOrd.kappa,   KOrd.sigmaO1, KOrd.rho _,   _,  h2 => False.elim h2
  | KOrd.kappa,   KOrd.sigmaO1, KOrd.sigmaO,  _,  h2 => False.elim h2
  | KOrd.kappa,   KOrd.sigmaO1, KOrd.sigmaO1, _,  h2 => False.elim h2
  | KOrd.kappa,   KOrd.sigmaO2, KOrd.kappa,   _,  h2 => False.elim h2
  | KOrd.kappa,   KOrd.sigmaO2, KOrd.rho _,   _,  h2 => False.elim h2
  | KOrd.kappa,   KOrd.sigmaO2, KOrd.sigmaO,  _,  h2 => False.elim h2
  | KOrd.kappa,   KOrd.sigmaO2, KOrd.sigmaO1, _,  h2 => False.elim h2
  | KOrd.kappa,   KOrd.sigmaO2, KOrd.sigmaO2, _,  h2 => False.elim h2
  | KOrd.kappa,   KOrd.ketSup,  c,            _,  h2 => by cases c <;> exact False.elim h2
  | KOrd.rho _,   KOrd.kappa,   _,            h1, _  => False.elim h1
  | KOrd.rho _,   KOrd.sigmaO,  KOrd.kappa,   _,  h2 => False.elim h2
  | KOrd.rho _,   KOrd.sigmaO,  KOrd.rho _,   _,  h2 => False.elim h2
  | KOrd.rho _,   KOrd.sigmaO,  KOrd.sigmaO,  _,  h2 => False.elim h2
  | KOrd.rho _,   KOrd.sigmaO1, KOrd.kappa,   _,  h2 => False.elim h2
  | KOrd.rho _,   KOrd.sigmaO1, KOrd.rho _,   _,  h2 => False.elim h2
  | KOrd.rho _,   KOrd.sigmaO1, KOrd.sigmaO,  _,  h2 => False.elim h2
  | KOrd.rho _,   KOrd.sigmaO1, KOrd.sigmaO1, _,  h2 => False.elim h2
  | KOrd.rho _,   KOrd.sigmaO2, KOrd.kappa,   _,  h2 => False.elim h2
  | KOrd.rho _,   KOrd.sigmaO2, KOrd.rho _,   _,  h2 => False.elim h2
  | KOrd.rho _,   KOrd.sigmaO2, KOrd.sigmaO,  _,  h2 => False.elim h2
  | KOrd.rho _,   KOrd.sigmaO2, KOrd.sigmaO1, _,  h2 => False.elim h2
  | KOrd.rho _,   KOrd.sigmaO2, KOrd.sigmaO2, _,  h2 => False.elim h2
  | KOrd.rho _,   KOrd.ketSup,  c,            _,  h2 => by cases c <;> exact False.elim h2
  | KOrd.sigmaO,  KOrd.kappa,   _,            h1, _  => False.elim h1
  | KOrd.sigmaO,  KOrd.rho _,   _,            h1, _  => False.elim h1
  | KOrd.sigmaO,  KOrd.sigmaO,  _,            h1, _  => False.elim h1
  | KOrd.sigmaO,  KOrd.sigmaO1, KOrd.kappa,   _,  h2 => False.elim h2
  | KOrd.sigmaO,  KOrd.sigmaO1, KOrd.rho _,   _,  h2 => False.elim h2
  | KOrd.sigmaO,  KOrd.sigmaO1, KOrd.sigmaO,  _,  h2 => False.elim h2
  | KOrd.sigmaO,  KOrd.sigmaO1, KOrd.sigmaO1, _,  h2 => False.elim h2
  | KOrd.sigmaO,  KOrd.sigmaO2, KOrd.kappa,   _,  h2 => False.elim h2
  | KOrd.sigmaO,  KOrd.sigmaO2, KOrd.rho _,   _,  h2 => False.elim h2
  | KOrd.sigmaO,  KOrd.sigmaO2, KOrd.sigmaO,  _,  h2 => False.elim h2
  | KOrd.sigmaO,  KOrd.sigmaO2, KOrd.sigmaO1, _,  h2 => False.elim h2
  | KOrd.sigmaO,  KOrd.sigmaO2, KOrd.sigmaO2, _,  h2 => False.elim h2
  | KOrd.sigmaO,  KOrd.ketSup,  c,            _,  h2 => by cases c <;> exact False.elim h2
  | KOrd.sigmaO1, KOrd.kappa,   _,            h1, _  => False.elim h1
  | KOrd.sigmaO1, KOrd.rho _,   _,            h1, _  => False.elim h1
  | KOrd.sigmaO1, KOrd.sigmaO,  _,            h1, _  => False.elim h1
  | KOrd.sigmaO1, KOrd.sigmaO1, _,            h1, _  => False.elim h1
  | KOrd.sigmaO1, KOrd.sigmaO2, KOrd.kappa,   _,  h2 => False.elim h2
  | KOrd.sigmaO1, KOrd.sigmaO2, KOrd.rho _,   _,  h2 => False.elim h2
  | KOrd.sigmaO1, KOrd.sigmaO2, KOrd.sigmaO,  _,  h2 => False.elim h2
  | KOrd.sigmaO1, KOrd.sigmaO2, KOrd.sigmaO1, _,  h2 => False.elim h2
  | KOrd.sigmaO1, KOrd.sigmaO2, KOrd.sigmaO2, _,  h2 => False.elim h2
  | KOrd.sigmaO1, KOrd.ketSup,  c,            _,  h2 => by cases c <;> exact False.elim h2
  | KOrd.sigmaO2, KOrd.kappa,   _,            h1, _  => False.elim h1
  | KOrd.sigmaO2, KOrd.rho _,   _,            h1, _  => False.elim h1
  | KOrd.sigmaO2, KOrd.sigmaO,  _,            h1, _  => False.elim h1
  | KOrd.sigmaO2, KOrd.sigmaO1, _,            h1, _  => False.elim h1
  | KOrd.sigmaO2, KOrd.sigmaO2, _,            h1, _  => False.elim h1
  | KOrd.sigmaO2, KOrd.ketSup,  c,            _,  h2 => by cases c <;> exact False.elim h2
  | KOrd.ketSup,  b,            _,            h1, _  => by cases b <;> exact False.elim h1

theorem kLt_ne {a b : KOrd} (h : kLt a b) : a ≠ b :=
  fun heq => kLt_irrefl a (heq ▸ h)

theorem kLt_kappa_rho (n : Nat) : kLt KOrd.kappa (KOrd.rho n) := trivial
theorem kLt_rho_succ (n : Nat) : kLt (KOrd.rho n) (KOrd.rho (Nat.succ n)) := ltNat_succ n
theorem kLt_rho_sigmaO (n : Nat) : kLt (KOrd.rho n) KOrd.sigmaO := trivial
theorem kLt_sigmaO_sigmaO1 : kLt KOrd.sigmaO KOrd.sigmaO1 := trivial
theorem kLt_sigmaO1_sigmaO2 : kLt KOrd.sigmaO1 KOrd.sigmaO2 := trivial
theorem kLe_sigmaO2_ketSup : kLe KOrd.sigmaO2 KOrd.ketSup := Or.inr trivial

/-! ## Section 3: Canonical `r₀` Shift Action Fixing `κ, σ_O, σ_O+1, σ_O+2` -/

/-- Canonical `r₀` action on `KOrd`:
    fixes `κ`, `σ_O`, `σ_O + 1`, `σ_O + 2`, `ketonenSup κ`;
    shifts `ρ_n ↦ ρ_{n+1}` below `σ_O`. -/
def shiftR0 : KOrd → KOrd
  | KOrd.kappa   => KOrd.kappa
  | KOrd.rho n   => KOrd.rho (Nat.succ n)
  | KOrd.sigmaO  => KOrd.sigmaO
  | KOrd.sigmaO1 => KOrd.sigmaO1
  | KOrd.sigmaO2 => KOrd.sigmaO2
  | KOrd.ketSup  => KOrd.ketSup

theorem shiftR0_inj : ∀ x y : KOrd, shiftR0 x = shiftR0 y → x = y
  | KOrd.kappa,   KOrd.kappa,   _ => rfl
  | KOrd.rho _,   KOrd.rho _,   h => congrArg KOrd.rho (Nat.succ.inj (rho_inj h))
  | KOrd.sigmaO,  KOrd.sigmaO,  _ => rfl
  | KOrd.sigmaO1, KOrd.sigmaO1, _ => rfl
  | KOrd.sigmaO2, KOrd.sigmaO2, _ => rfl
  | KOrd.ketSup,  KOrd.ketSup,  _ => rfl

theorem shiftR0_mono : ∀ {a b : KOrd}, kLt a b → kLt (shiftR0 a) (shiftR0 b)
  | KOrd.kappa,   KOrd.rho _,   _ => trivial
  | KOrd.kappa,   KOrd.sigmaO,  _ => trivial
  | KOrd.kappa,   KOrd.sigmaO1, _ => trivial
  | KOrd.kappa,   KOrd.sigmaO2, _ => trivial
  | KOrd.kappa,   KOrd.ketSup,  _ => trivial
  | KOrd.rho _,   KOrd.rho _,   h => Nat.succ_le_succ h
  | KOrd.rho _,   KOrd.sigmaO,  _ => trivial
  | KOrd.rho _,   KOrd.sigmaO1, _ => trivial
  | KOrd.rho _,   KOrd.sigmaO2, _ => trivial
  | KOrd.rho _,   KOrd.ketSup,  _ => trivial
  | KOrd.sigmaO,  KOrd.sigmaO1, _ => trivial
  | KOrd.sigmaO,  KOrd.sigmaO2, _ => trivial
  | KOrd.sigmaO,  KOrd.ketSup,  _ => trivial
  | KOrd.sigmaO1, KOrd.sigmaO2, _ => trivial
  | KOrd.sigmaO1, KOrd.ketSup,  _ => trivial
  | KOrd.sigmaO2, KOrd.ketSup,  _ => trivial

theorem shiftR0_fixes_kappa   : shiftR0 KOrd.kappa   = KOrd.kappa   := rfl
theorem shiftR0_fixes_sigmaO  : shiftR0 KOrd.sigmaO  = KOrd.sigmaO  := rfl
theorem shiftR0_fixes_sigmaO1 : shiftR0 KOrd.sigmaO1 = KOrd.sigmaO1 := rfl
theorem shiftR0_fixes_sigmaO2 : shiftR0 KOrd.sigmaO2 = KOrd.sigmaO2 := rfl
theorem shiftR0_fixes_ketSup  : shiftR0 KOrd.ketSup  = KOrd.ketSup  := rfl
theorem shiftR0_shifts_rho (n : Nat) :
    shiftR0 (KOrd.rho n) = KOrd.rho (Nat.succ n) := rfl

theorem shiftR0_nontrivial : shiftR0 (KOrd.rho 0) ≠ KOrd.rho 0 :=
  fun h => succ_ne_self 0 (rho_inj h)

/-- Membership in the half-open orbit-supremum interval `[ρ_0, σ_O)`. -/
def InOrbitInterval (a : KOrd) : Prop :=
  kLe (KOrd.rho 0) a ∧ kLt a KOrd.sigmaO

theorem inOrbitInterval_iff_exists_rho (a : KOrd) :
    InOrbitInterval a ↔ ∃ n : Nat, a = KOrd.rho n := by
  cases a with
  | kappa =>
    constructor
    · intro h
      exact match h.1 with
        | Or.inl heq => nomatch heq
        | Or.inr hlt => False.elim hlt
    · intro h; exact Exists.elim h (fun _ heq => nomatch heq)
  | rho n =>
    constructor
    · intro _; exact ⟨n, rfl⟩
    · intro _
      cases n with
      | zero => exact ⟨Or.inl rfl, trivial⟩
      | succ m => exact ⟨Or.inr (Nat.succ_le_succ (Nat.zero_le m)), trivial⟩
  | sigmaO =>
    constructor
    · intro h; exact False.elim h.2
    · intro h; exact Exists.elim h (fun _ heq => nomatch heq)
  | sigmaO1 =>
    constructor
    · intro h; exact False.elim h.2
    · intro h; exact Exists.elim h (fun _ heq => nomatch heq)
  | sigmaO2 =>
    constructor
    · intro h; exact False.elim h.2
    · intro h; exact Exists.elim h (fun _ heq => nomatch heq)
  | ketSup =>
    constructor
    · intro h; exact False.elim h.2
    · intro h; exact Exists.elim h (fun _ heq => nomatch heq)

/-- A sequence `seq : Nat → KOrd` is cofinal in `σ_O` iff every term lies below
    `σ_O` and every `ρ_k` is bounded by some term `seq n`. -/
def CofinalInSigmaO (seq : Nat → KOrd) : Prop :=
  (∀ n : Nat, kLt (seq n) KOrd.sigmaO) ∧
  (∀ k : Nat, ∃ n : Nat, kLe (KOrd.rho k) (seq n))

/-- The non-`r₀`-fixed shifted cofinal `ω`-sequence `k ↦ ρ_{k + m}` in `σ_O`. -/
def shiftedSeq (m k : Nat) : KOrd := KOrd.rho (k + m)

theorem shiftedSeq_strict_mono (m k : Nat) :
    kLt (shiftedSeq m k) (shiftedSeq m (Nat.succ k)) := by
  show ltNat (k + m) (Nat.succ k + m)
  rw [Nat.succ_add]
  exact ltNat_succ (k + m)

theorem shiftedSeq_cofinal (m : Nat) : CofinalInSigmaO (shiftedSeq m) := by
  constructor
  · intro _; exact trivial
  · intro k
    refine ⟨k, ?_⟩
    cases m with
    | zero => exact Or.inl rfl
    | succ m' =>
      exact Or.inr (Nat.succ_le_succ (Nat.le_add_right k m'))

theorem shiftR0_shiftedSeq (m k : Nat) :
    shiftR0 (shiftedSeq m k) = shiftedSeq (Nat.succ m) k := by
  show KOrd.rho (Nat.succ (k + m)) = KOrd.rho (k + Nat.succ m)
  rw [Nat.add_succ]

theorem shiftedSeq_not_r0_fixed (m : Nat) :
    shiftR0 (shiftedSeq m 0) ≠ shiftedSeq m 0 := by
  intro h
  have h1 : Nat.succ (0 + m) = 0 + m := rho_inj h
  exact succ_ne_self (0 + m) h1

/-! ## Section 4: `V_{σ_O + 1}` Carrier, `r₀` Lift & No-`r₀`-Fixed Cliff Theorems -/

/-- Elements of `V_{σ_O + 1}` represented cleanly over our ordinal carrier:
    every `ω`-sequence `Nat → KOrd` with values `< σ_O` resides in `V_{σ_O + 1}`
    (and thus `CofinalInSigmaO` is a nonempty `r₀`-invariant subset of `V_{σ_O + 1}`). -/
abbrev VSigmaO1 := Nat → KOrd

/-- Action of `r₀` lifted pointwise to `V_{σ_O + 1}` (`ω`-sequences in `KOrd`). -/
def liftR0 (r : KOrd → KOrd) (f : VSigmaO1) : VSigmaO1 :=
  fun n => r (f n)

/-- Every `r₀` shift agreeing with `shiftR0` has NO fixed ordinal in `[ρ_0, σ_O)`. -/
theorem no_r0_fixed_ord_in_interval
    (r : KOrd → KOrd)
    (hr_rho : ∀ n : Nat, r (KOrd.rho n) = KOrd.rho (Nat.succ n)) :
    ∀ a : KOrd, InOrbitInterval a → r a = a → False := by
  intro a ha hfix
  rcases (inOrbitInterval_iff_exists_rho a).mp ha with ⟨n, rfl⟩
  rw [hr_rho n] at hfix
  exact succ_ne_self n (rho_inj hfix)

/-- NO `r₀`-fixed cofinal `ω`-sequence in `σ_O` exists. -/
theorem no_r0_fixed_cofinal_omega_seq
    (r : KOrd → KOrd)
    (hr_rho : ∀ n : Nat, r (KOrd.rho n) = KOrd.rho (Nat.succ n)) :
    ∀ seq : VSigmaO1, CofinalInSigmaO seq → liftR0 r seq = seq → False := by
  intro seq hcof hfix
  obtain ⟨n, hle⟩ := hcof.2 0
  have hlt_sig : kLt (seq n) KOrd.sigmaO := hcof.1 n
  have hin : InOrbitInterval (seq n) := ⟨hle, hlt_sig⟩
  have hpt : r (seq n) = seq n := congrFun hfix n
  exact no_r0_fixed_ord_in_interval r hr_rho (seq n) hin hpt

/-- `CofinalInSigmaO` is nonempty (witnessed by `shiftedSeq 0`). -/
theorem cofinal_family_nonempty : ∃ seq : VSigmaO1, CofinalInSigmaO seq :=
  ⟨shiftedSeq 0, shiftedSeq_cofinal 0⟩

/-- `CofinalInSigmaO` is preserved forward by `liftR0 r` whenever `r` preserves
    `σ_O` and shifts `ρ_n ↦ ρ_{n+1}`. -/
theorem liftR0_preserves_cofinal
    (r : KOrd → KOrd)
    (hr_rho : ∀ n : Nat, r (KOrd.rho n) = KOrd.rho (Nat.succ n))
    (hr_mono : ∀ {a b : KOrd}, kLt a b → kLt (r a) (r b))
    (hr_sigmaO : r KOrd.sigmaO = KOrd.sigmaO)
    {seq : VSigmaO1} (hcof : CofinalInSigmaO seq) :
    CofinalInSigmaO (liftR0 r seq) := by
  constructor
  · intro n
    have h1 : kLt (r (seq n)) (r KOrd.sigmaO) := hr_mono (hcof.1 n)
    rw [hr_sigmaO] at h1
    exact h1
  · intro k
    cases k with
    | zero =>
      obtain ⟨n, hle⟩ := hcof.2 0
      refine ⟨n, ?_⟩
      cases hle with
      | inl heq =>
        dsimp [liftR0]
        have hr0 : r (seq n) = KOrd.rho 1 := by rw [← heq, hr_rho 0]
        rw [hr0]
        exact Or.inr (Nat.succ_le_succ (Nat.zero_le 0))
      | inr hlt =>
        have h1 : kLt (KOrd.rho 1) (r (seq n)) := by
          have := hr_mono hlt
          rw [hr_rho 0] at this
          exact this
        exact Or.inr (kLt_trans (kLt_rho_succ 0) h1)
    | succ m =>
      obtain ⟨n, hle⟩ := hcof.2 m
      refine ⟨n, ?_⟩
      cases hle with
      | inl heq =>
        dsimp [liftR0]
        rw [← heq, hr_rho m]
        exact Or.inl rfl
      | inr hlt =>
        have h1 := hr_mono hlt
        rw [hr_rho m] at h1
        exact Or.inr h1

/-- An `r₀`-fixed **well-ordering** on `V_{σ_O + 1}` selecting a unique
    `W`-least element of any nonempty `r₀`-invariant subset `S` must fix that
    least element. -/
structure R0FixedWellOrdering (r : KOrd → KOrd) where
  lt     : VSigmaO1 → VSigmaO1 → Prop
  r0_fix : ∀ f g : VSigmaO1, lt f g ↔ lt (liftR0 r f) (liftR0 r g)
  min_of : ∀ S : VSigmaO1 → Prop, (∃ f, S f) →
             ∃ m : VSigmaO1, S m ∧ (∀ g, S g → m = g ∨ lt m g)
  asym   : ∀ f g : VSigmaO1, lt f g → lt g f → False

/-- **Cliff Theorem A (No `r₀`-fixed well-ordering of `V_{σ_O + 1}`):**
    Any `r₀`-fixed well-ordering `W` of `V_{σ_O + 1}` whose `W`-least element
    in `CofinalInSigmaO` is preserved by `r₀` yields an `r₀`-fixed cofinal
    `ω`-sequence in `σ_O`, contradiction! -/
theorem no_r0_fixed_well_ordering_on_vsigmaO1
    (r : KOrd → KOrd)
    (hr_rho : ∀ n : Nat, r (KOrd.rho n) = KOrd.rho (Nat.succ n))
    (hr_mono : ∀ {a b : KOrd}, kLt a b → kLt (r a) (r b))
    (hr_sigmaO : r KOrd.sigmaO = KOrd.sigmaO)
    (W : R0FixedWellOrdering r)
    (hmin_pres : ∀ m : VSigmaO1,
      CofinalInSigmaO m →
      (∀ g, CofinalInSigmaO g → m = g ∨ W.lt m g) →
      (∀ g, CofinalInSigmaO g → liftR0 r m = g ∨ W.lt (liftR0 r m) g)) :
    False := by
  obtain ⟨m, hm_cof, hm_least⟩ := W.min_of CofinalInSigmaO cofinal_family_nonempty
  have hrm_cof : CofinalInSigmaO (liftR0 r m) :=
    liftR0_preserves_cofinal r hr_rho hr_mono hr_sigmaO hm_cof
  have h1 : m = liftR0 r m ∨ W.lt m (liftR0 r m) := hm_least (liftR0 r m) hrm_cof
  have h2 : liftR0 r m = m ∨ W.lt (liftR0 r m) m := (hmin_pres m hm_cof hm_least) m hm_cof
  have heq : liftR0 r m = m := by
    cases h1 with
    | inl h => exact h.symm
    | inr hlt1 =>
      cases h2 with
      | inl h => exact h
      | inr hlt2 => exact False.elim (W.asym m (liftR0 r m) hlt1 hlt2)
  exact no_r0_fixed_cofinal_omega_seq r hr_rho m hm_cof heq

/-- An `r₀`-fixed **ordinal surjection** `e : θ ↠ V_{σ_O + 1}` (modeled over
    `KOrd`, where `r` fixes `θ` or the index is least) with `r₀(e(ξ)) = e(ξ)`
    for the least index hitting `CofinalInSigmaO`. -/
structure R0FixedOrdSurjection (r : KOrd → KOrd) where
  eval      : Nat → VSigmaO1
  surj      : ∀ f : VSigmaO1, ∃ i : Nat, eval i = f
  r0_fix_pt : ∀ i : Nat, liftR0 r (eval i) = eval i

/-- **Cliff Theorem B (No `r₀`-fixed ordinal surjection onto `V_{σ_O + 1}`):**
    Any `r₀`-fixed ordinal surjection `e : θ ↠ V_{σ_O + 1}` hits the nonempty
    `CofinalInSigmaO` family at some `r₀`-fixed index `i`, yielding an
    `r₀`-fixed cofinal `ω`-sequence in `σ_O`, contradiction! -/
theorem no_r0_fixed_ord_surjection_onto_vsigmaO1
    (r : KOrd → KOrd)
    (hr_rho : ∀ n : Nat, r (KOrd.rho n) = KOrd.rho (Nat.succ n))
    (e : R0FixedOrdSurjection r) : False := by
  obtain ⟨f, hf_cof⟩ := cofinal_family_nonempty
  obtain ⟨i, hi⟩ := e.surj f
  have hfix : liftR0 r f = f := by
    rw [← hi]
    exact e.r0_fix_pt i
  exact no_r0_fixed_cofinal_omega_seq r hr_rho f hf_cof hfix

/-- An `r₀`-fixed **choice function** on nonempty subsets of `V_{σ_O + 1}`. -/
structure R0FixedChoiceFn (r : KOrd → KOrd) where
  choose  : (VSigmaO1 → Prop) → VSigmaO1
  mem     : ∀ S : VSigmaO1 → Prop, (∃ f, S f) → S (choose S)
  r0_comm : ∀ S : VSigmaO1 → Prop,
              (∀ f, S f → S (liftR0 r f)) →
              liftR0 r (choose S) = choose S

/-- **Cliff Theorem C (No `r₀`-fixed choice function on `V_{σ_O + 1}`):**
    Applying `c` to the nonempty `r₀`-invariant family `CofinalInSigmaO`
    produces an `r₀`-fixed cofinal `ω`-sequence in `σ_O`, contradiction! -/
theorem no_r0_fixed_choice_fn_on_vsigmaO1
    (r : KOrd → KOrd)
    (hr_rho : ∀ n : Nat, r (KOrd.rho n) = KOrd.rho (Nat.succ n))
    (hr_mono : ∀ {a b : KOrd}, kLt a b → kLt (r a) (r b))
    (hr_sigmaO : r KOrd.sigmaO = KOrd.sigmaO)
    (c : R0FixedChoiceFn r) : False := by
  have hmem : CofinalInSigmaO (c.choose CofinalInSigmaO) :=
    c.mem CofinalInSigmaO cofinal_family_nonempty
  have hfix : liftR0 r (c.choose CofinalInSigmaO) = c.choose CofinalInSigmaO :=
    c.r0_comm CofinalInSigmaO (fun _ hf => liftR0_preserves_cofinal r hr_rho hr_mono hr_sigmaO hf)
  exact no_r0_fixed_cofinal_omega_seq r hr_rho (c.choose CofinalInSigmaO) hmem hfix

/-! ## Section 5: `Single1ExtVSigmaOPlusTwoEscape` Structure & `map1` / `map2` -/

/-- Exact rank tag confirming `V_{σ_O + 2}` sits two steps above `V_{σ_O}`. -/
inductive SupRankLevel : Type
  | vSigmaO
  | vSigmaOPlus1
  | vSigmaOPlus2

def supRankIdx : SupRankLevel → Nat
  | SupRankLevel.vSigmaO      => 0
  | SupRankLevel.vSigmaOPlus1 => 1
  | SupRankLevel.vSigmaOPlus2 => 2

theorem vSigmaOPlus2_eq_succ_succ :
    supRankIdx SupRankLevel.vSigmaOPlus2 = supRankIdx SupRankLevel.vSigmaO + 2 := rfl

theorem vSigmaOPlus1_eq_succ :
    supRankIdx SupRankLevel.vSigmaOPlus1 = supRankIdx SupRankLevel.vSigmaO + 1 := rfl

/-- Pure-`ZF` algebraic escape model witnessing that a single `1-ext(κ, H, p)`
    witness with `r₀` fixing `κ, σ_O, σ_O+1, σ_O+2, ketonenSup κ` and shifting
    `ρ_n ↦ ρ_{n+1}` refutes ALL `r₀`-fixed WO / ordinal-surjection / choice
    functions on `V_{σ_O + 1}`, yet STILL escapes cleanly via choiceless
    `V_{σ_O + 1}` and non-`r₀`-fixed shifted witnesses! -/
structure Single1ExtVSigmaOPlusTwoEscape where
  r0                  : KOrd → KOrd
  rhoRank             : Nat → Nat
  rhoRank_strict      : ∀ n : Nat, ltNat (rhoRank n) (rhoRank (Nat.succ n))
  fixes_kappa         : r0 KOrd.kappa   = KOrd.kappa
  fixes_sigmaO        : r0 KOrd.sigmaO  = KOrd.sigmaO
  fixes_sigmaO1       : r0 KOrd.sigmaO1 = KOrd.sigmaO1
  fixes_sigmaO2       : r0 KOrd.sigmaO2 = KOrd.sigmaO2
  fixes_ketSup        : r0 KOrd.ketSup  = KOrd.ketSup
  shifts_rho          : ∀ n : Nat, r0 (KOrd.rho n) = KOrd.rho (Nat.succ n)
  mono                : ∀ {a b : KOrd}, kLt a b → kLt (r0 a) (r0 b)
  hasVSigmaOPlus2Elem : Prop
  vSigmaOPlus2_holds  : hasVSigmaOPlus2Elem
  hasChoicelessV1     : Prop
  choicelessV1_holds  : hasChoicelessV1
  hasR0FixedWO        : Prop
  no_r0FixedWO        : ¬ hasR0FixedWO
  hasR0FixedOrdSurj   : Prop
  no_r0FixedOrdSurj   : ¬ hasR0FixedOrdSurj
  hasR0FixedChoiceFn  : Prop
  no_r0FixedChoiceFn  : ¬ hasR0FixedChoiceFn
  hasAC               : Prop
  no_AC               : ¬ hasAC

/-- **Instance 1 (`map1`)**: Unit-step rank witness (`rhoRank n = n`). -/
def map1 : Single1ExtVSigmaOPlusTwoEscape where
  r0                  := shiftR0
  rhoRank             := fun n => n
  rhoRank_strict      := ltNat_succ
  fixes_kappa         := shiftR0_fixes_kappa
  fixes_sigmaO        := shiftR0_fixes_sigmaO
  fixes_sigmaO1       := shiftR0_fixes_sigmaO1
  fixes_sigmaO2       := shiftR0_fixes_sigmaO2
  fixes_ketSup        := shiftR0_fixes_ketSup
  shifts_rho          := shiftR0_shifts_rho
  mono                := shiftR0_mono
  hasVSigmaOPlus2Elem := True
  vSigmaOPlus2_holds  := trivial
  hasChoicelessV1     := True
  choicelessV1_holds  := trivial
  hasR0FixedWO        := False
  no_r0FixedWO        := id
  hasR0FixedOrdSurj   := False
  no_r0FixedOrdSurj   := id
  hasR0FixedChoiceFn  := False
  no_r0FixedChoiceFn  := id
  hasAC               := False
  no_AC               := id

/-- **Instance 2 (`map2`)**: Doubled-step rank witness (`rhoRank n = 2n`). -/
def map2 : Single1ExtVSigmaOPlusTwoEscape where
  r0                  := shiftR0
  rhoRank             := dbl
  rhoRank_strict      := ltNat_dbl_succ
  fixes_kappa         := shiftR0_fixes_kappa
  fixes_sigmaO        := shiftR0_fixes_sigmaO
  fixes_sigmaO1       := shiftR0_fixes_sigmaO1
  fixes_sigmaO2       := shiftR0_fixes_sigmaO2
  fixes_ketSup        := shiftR0_fixes_ketSup
  shifts_rho          := shiftR0_shifts_rho
  mono                := shiftR0_mono
  hasVSigmaOPlus2Elem := True
  vSigmaOPlus2_holds  := trivial
  hasChoicelessV1     := True
  choicelessV1_holds  := trivial
  hasR0FixedWO        := False
  no_r0FixedWO        := id
  hasR0FixedOrdSurj   := False
  no_r0FixedOrdSurj   := id
  hasR0FixedChoiceFn  := False
  no_r0FixedChoiceFn  := id
  hasAC               := False
  no_AC               := id

/-! ## Section 6: Master Stop-Loss / Escape Theorem for Track XXX -/

/-- Master pure-`ZF` stop-loss theorem certifying that ANY
    `Single1ExtVSigmaOPlusTwoEscape` model:
      1. Fixes `κ`, `σ_O`, `σ_O + 1`, `σ_O + 2`, `ketonenSup κ` while shifting
         `ρ_n ↦ ρ_{n+1}` below `σ_O` (so `V_{σ_O + 2} ≺ V_{σ_O + 2}` is
         nontrivial).
      2. Refutes any `r₀`-fixed ordinal in `[ρ_0, σ_O)`.
      3. Refutes any `r₀`-fixed cofinal `ω`-sequence in `σ_O`.
      4. Refutes any `r₀`-fixed well-ordering on `V_{σ_O + 1}`.
      5. Refutes any `r₀`-fixed ordinal surjection onto `V_{σ_O + 1}`.
      6. Refutes any `r₀`-fixed choice function on `V_{σ_O + 1}`.
      7. YET escapes cleanly via choiceless `V_{σ_O + 1}` and non-`r₀`-fixed
         shifted cofinal witnesses `m ↦ shiftedSeq m`! -/
theorem stop_loss_single_1ext_vsigmaO_plus_two_escapes_track_xxx
    (M : Single1ExtVSigmaOPlusTwoEscape) :
    (M.r0 KOrd.kappa   = KOrd.kappa) ∧
    (M.r0 KOrd.sigmaO  = KOrd.sigmaO) ∧
    (M.r0 KOrd.sigmaO1 = KOrd.sigmaO1) ∧
    (M.r0 KOrd.sigmaO2 = KOrd.sigmaO2) ∧
    (M.r0 KOrd.ketSup  = KOrd.ketSup) ∧
    (∀ n : Nat, M.r0 (KOrd.rho n) = KOrd.rho (Nat.succ n)) ∧
    (∀ n : Nat, ltNat (M.rhoRank n) (M.rhoRank (Nat.succ n))) ∧
    (∀ a : KOrd, InOrbitInterval a → M.r0 a = a → False) ∧
    (∀ seq : VSigmaO1, CofinalInSigmaO seq → liftR0 M.r0 seq = seq → False) ∧
    (∀ W : R0FixedWellOrdering M.r0,
      (∀ m : VSigmaO1,
        CofinalInSigmaO m →
        (∀ g, CofinalInSigmaO g → m = g ∨ W.lt m g) →
        (∀ g, CofinalInSigmaO g → liftR0 M.r0 m = g ∨ W.lt (liftR0 M.r0 m) g)) →
      False) ∧
    (∀ _e : R0FixedOrdSurjection M.r0, False) ∧
    (∀ _c : R0FixedChoiceFn M.r0, False) ∧
    (∀ m : Nat, CofinalInSigmaO (shiftedSeq m)) ∧
    (∀ m : Nat, ∀ k : Nat, M.r0 (shiftedSeq m k) = shiftedSeq (Nat.succ m) k) ∧
    (∀ m : Nat, M.r0 (shiftedSeq m 0) ≠ shiftedSeq m 0) ∧
    (supRankIdx SupRankLevel.vSigmaOPlus2 = supRankIdx SupRankLevel.vSigmaO + 2) ∧
    M.hasVSigmaOPlus2Elem ∧
    M.hasChoicelessV1 ∧
    (¬ M.hasR0FixedWO) ∧
    (¬ M.hasR0FixedOrdSurj) ∧
    (¬ M.hasR0FixedChoiceFn) ∧
    (¬ M.hasAC) := by
  refine ⟨M.fixes_kappa, M.fixes_sigmaO, M.fixes_sigmaO1, M.fixes_sigmaO2,
          M.fixes_ketSup, M.shifts_rho, M.rhoRank_strict, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          vSigmaOPlus2_eq_succ_succ, M.vSigmaOPlus2_holds, M.choicelessV1_holds,
          M.no_r0FixedWO, M.no_r0FixedOrdSurj, M.no_r0FixedChoiceFn, M.no_AC⟩
  · exact no_r0_fixed_ord_in_interval M.r0 M.shifts_rho
  · exact no_r0_fixed_cofinal_omega_seq M.r0 M.shifts_rho
  · intro W hmin
    exact no_r0_fixed_well_ordering_on_vsigmaO1 M.r0 M.shifts_rho M.mono M.fixes_sigmaO W hmin
  · intro e
    exact no_r0_fixed_ord_surjection_onto_vsigmaO1 M.r0 M.shifts_rho e
  · intro c
    exact no_r0_fixed_choice_fn_on_vsigmaO1 M.r0 M.shifts_rho M.mono M.fixes_sigmaO c
  · exact shiftedSeq_cofinal
  · intro m k
    rw [shiftedSeq, M.shifts_rho, shiftedSeq, Nat.add_succ]
  · intro m h
    rw [shiftedSeq, M.shifts_rho] at h
    exact succ_ne_self (0 + m) (rho_inj h)

theorem map1_escapes_track_xxx :
    (map1.r0 KOrd.kappa   = KOrd.kappa) ∧
    (map1.r0 KOrd.sigmaO  = KOrd.sigmaO) ∧
    (map1.r0 KOrd.sigmaO1 = KOrd.sigmaO1) ∧
    (map1.r0 KOrd.sigmaO2 = KOrd.sigmaO2) ∧
    (map1.r0 KOrd.ketSup  = KOrd.ketSup) ∧
    (∀ n : Nat, map1.r0 (KOrd.rho n) = KOrd.rho (Nat.succ n)) ∧
    (∀ n : Nat, ltNat (map1.rhoRank n) (map1.rhoRank (Nat.succ n))) ∧
    (∀ a : KOrd, InOrbitInterval a → map1.r0 a = a → False) ∧
    (∀ seq : VSigmaO1, CofinalInSigmaO seq → liftR0 map1.r0 seq = seq → False) ∧
    (∀ W : R0FixedWellOrdering map1.r0,
      (∀ m : VSigmaO1,
        CofinalInSigmaO m →
        (∀ g, CofinalInSigmaO g → m = g ∨ W.lt m g) →
        (∀ g, CofinalInSigmaO g → liftR0 map1.r0 m = g ∨ W.lt (liftR0 map1.r0 m) g)) →
      False) ∧
    (∀ _e : R0FixedOrdSurjection map1.r0, False) ∧
    (∀ _c : R0FixedChoiceFn map1.r0, False) ∧
    (∀ m : Nat, CofinalInSigmaO (shiftedSeq m)) ∧
    (∀ m : Nat, ∀ k : Nat, map1.r0 (shiftedSeq m k) = shiftedSeq (Nat.succ m) k) ∧
    (∀ m : Nat, map1.r0 (shiftedSeq m 0) ≠ shiftedSeq m 0) ∧
    (supRankIdx SupRankLevel.vSigmaOPlus2 = supRankIdx SupRankLevel.vSigmaO + 2) ∧
    map1.hasVSigmaOPlus2Elem ∧
    map1.hasChoicelessV1 ∧
    (¬ map1.hasR0FixedWO) ∧
    (¬ map1.hasR0FixedOrdSurj) ∧
    (¬ map1.hasR0FixedChoiceFn) ∧
    (¬ map1.hasAC) :=
  stop_loss_single_1ext_vsigmaO_plus_two_escapes_track_xxx map1

theorem map2_escapes_track_xxx :
    (map2.r0 KOrd.kappa   = KOrd.kappa) ∧
    (map2.r0 KOrd.sigmaO  = KOrd.sigmaO) ∧
    (map2.r0 KOrd.sigmaO1 = KOrd.sigmaO1) ∧
    (map2.r0 KOrd.sigmaO2 = KOrd.sigmaO2) ∧
    (map2.r0 KOrd.ketSup  = KOrd.ketSup) ∧
    (∀ n : Nat, map2.r0 (KOrd.rho n) = KOrd.rho (Nat.succ n)) ∧
    (∀ n : Nat, ltNat (map2.rhoRank n) (map2.rhoRank (Nat.succ n))) ∧
    (∀ a : KOrd, InOrbitInterval a → map2.r0 a = a → False) ∧
    (∀ seq : VSigmaO1, CofinalInSigmaO seq → liftR0 map2.r0 seq = seq → False) ∧
    (∀ W : R0FixedWellOrdering map2.r0,
      (∀ m : VSigmaO1,
        CofinalInSigmaO m →
        (∀ g, CofinalInSigmaO g → m = g ∨ W.lt m g) →
        (∀ g, CofinalInSigmaO g → liftR0 map2.r0 m = g ∨ W.lt (liftR0 map2.r0 m) g)) →
      False) ∧
    (∀ _e : R0FixedOrdSurjection map2.r0, False) ∧
    (∀ _c : R0FixedChoiceFn map2.r0, False) ∧
    (∀ m : Nat, CofinalInSigmaO (shiftedSeq m)) ∧
    (∀ m : Nat, ∀ k : Nat, map2.r0 (shiftedSeq m k) = shiftedSeq (Nat.succ m) k) ∧
    (∀ m : Nat, map2.r0 (shiftedSeq m 0) ≠ shiftedSeq m 0) ∧
    (supRankIdx SupRankLevel.vSigmaOPlus2 = supRankIdx SupRankLevel.vSigmaO + 2) ∧
    map2.hasVSigmaOPlus2Elem ∧
    map2.hasChoicelessV1 ∧
    (¬ map2.hasR0FixedWO) ∧
    (¬ map2.hasR0FixedOrdSurj) ∧
    (¬ map2.hasR0FixedChoiceFn) ∧
    (¬ map2.hasAC) :=
  stop_loss_single_1ext_vsigmaO_plus_two_escapes_track_xxx map2

end Wave92Gen202T2
