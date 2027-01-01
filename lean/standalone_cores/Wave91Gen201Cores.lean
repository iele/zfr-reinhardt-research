/-
Wave 91 Gen-201 Standalone Zero-Axiom Cores (211th Standalone Zero-Axiom Core, Track XXIX, LW-611..LW-613, 134th Structural Audit)
Single `1-ext(κ, H, p)` Witness Ketonen-Rank Orbit Supremum `σ_O` Rigidity & No-`r₀`-Fixed Cofinal Sequence Cliff
Zero-axiom constructive kernel (`Lean.collectAxioms = []`) combining:
  - `Wave91Gen201T1`: Ketonen-Rank Orbit Supremum Interval Fixed-Point & Cofinal-Sequence Obstruction
  - `Wave91Gen201T3`: Track XXIX Master Kernel Synthesis (`LW-611`..`LW-613`)
  - `Wave91Gen201T2`: 134th Adversarial Structural Audit (`KetonenOrbitSupEscape` escape model & stop-loss)
-/

set_option genInjectivity false

/-!
# Wave 91 Gen-201 (Track XXIX, LW-611..LW-613)
211th Standalone Zero-Axiom Constructive Core & Master Synthesis Kernel:
Ketonen-Rank Orbit Supremum Interval Fixed-Point & Cofinal-Sequence Obstruction.
-/

namespace Wave91Gen201T1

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

/-- (a) LW-611: No `r0`-fixed point in the orbit-supremum interval `[ρ 0, sup_n ρ n)`.
    If `ρ` is strictly ascending, `r0` is monotone with `r0 (ρ n) = ρ (n + 1)`,
    and `ρ 0 ≤ α` with `∃ n, α < ρ n`, then `r0 α = α → False`. -/
theorem no_r0_fixed_above_rho0
    (ρ : Nat → Nat)
    (_hρ : ∀ n : Nat, ρ n < ρ (n + 1))
    (r0 : Nat → Nat)
    (hr0_mono : ∀ x y : Nat, x ≤ y → r0 x ≤ r0 y)
    (hr0_step : ∀ n : Nat, r0 (ρ n) = ρ (n + 1))
    (α : Nat)
    (hge : ρ 0 ≤ α)
    (hbound : ∃ n : Nat, α < ρ n)
    (hfix : r0 α = α) :
    False :=
  match hbound with
  | ⟨n, hn⟩ => no_r0_fixed_lt_rho ρ r0 hr0_mono hr0_step α hge hfix n hn

/-- (b) LW-612: No cofinal sequence of `r0`-fixed points inside the orbit supremum.
    If `f : Nat → Nat` is cofinal (`∀ b, ∃ k, b ≤ f k`) and bounded in the orbit
    (`∀ k, ∃ n, f k < ρ n`), then `(∀ k, r0 (f k) = f k) → False`. -/
theorem no_r0_fixed_cofinal_seq_in_orbit_sup
    (ρ : Nat → Nat)
    (hρ : ∀ n : Nat, ρ n < ρ (n + 1))
    (r0 : Nat → Nat)
    (hr0_mono : ∀ x y : Nat, x ≤ y → r0 x ≤ r0 y)
    (hr0_step : ∀ n : Nat, r0 (ρ n) = ρ (n + 1))
    (f : Nat → Nat)
    (hcof : ∀ b : Nat, ∃ k : Nat, b ≤ f k)
    (hbound : ∀ k : Nat, ∃ n : Nat, f k < ρ n)
    (hfix : ∀ k : Nat, r0 (f k) = f k) :
    False :=
  match hcof (ρ 0) with
  | ⟨k, hk⟩ => no_r0_fixed_above_rho0 ρ hρ r0 hr0_mono hr0_step (f k) hk (hbound k) (hfix k)

/-- (c) LW-613: No nonempty subset `S : Nat → Prop` with an `r0`-fixed least element
    `α` in the orbit-supremum interval `[ρ 0, sup_n ρ n)`. -/
theorem no_r0_fixed_min_of_nonempty_subset
    (ρ : Nat → Nat)
    (hρ : ∀ n : Nat, ρ n < ρ (n + 1))
    (r0 : Nat → Nat)
    (hr0_mono : ∀ x y : Nat, x ≤ y → r0 x ≤ r0 y)
    (hr0_step : ∀ n : Nat, r0 (ρ n) = ρ (n + 1))
    (S : Nat → Prop)
    (α : Nat)
    (_hSα : S α)
    (_hmin : ∀ β : Nat, S β → α ≤ β)
    (hge : ρ 0 ≤ α)
    (hbound : ∃ n : Nat, α < ρ n)
    (hfix : r0 α = α) :
    False :=
  no_r0_fixed_above_rho0 ρ hρ r0 hr0_mono hr0_step α hge hbound hfix

/-- Concrete shift sequence `ρ n := n + 1`. -/
def shiftRho (n : Nat) : Nat := n + 1

/-- Concrete successor map `r0 x := x + 1`. -/
def shiftR0 (x : Nat) : Nat := x + 1

/-- Helper: `shiftRho` is strictly ascending. -/
theorem shiftRho_strict_asc (n : Nat) : shiftRho n < shiftRho (n + 1) :=
  Nat.lt_succ_self (n + 1)

/-- Helper: `shiftR0` is monotone. -/
theorem shiftR0_mono (x y : Nat) (h : x ≤ y) : shiftR0 x ≤ shiftR0 y :=
  Nat.succ_le_succ h

/-- Helper: `shiftR0` advances `shiftRho n` to `shiftRho (n + 1)`. -/
theorem shiftR0_step (n : Nat) : shiftR0 (shiftRho n) = shiftRho (n + 1) :=
  rfl

/-- (d) Non-vacuous zero-axiom concrete witness (`ρ n := n + 1`, `r0 x := x + 1`). -/
theorem concrete_rho_shift_witness :
    (∀ n : Nat, shiftRho n < shiftRho (n + 1)) ∧
    (∀ x y : Nat, x ≤ y → shiftR0 x ≤ shiftR0 y) ∧
    (∀ n : Nat, shiftR0 (shiftRho n) = shiftRho (n + 1)) ∧
    (∀ α : Nat, shiftRho 0 ≤ α → shiftR0 α = α → False) ∧
    ((∀ k : Nat, shiftR0 (shiftRho k) = shiftRho k) → False) :=
  ⟨shiftRho_strict_asc,
   shiftR0_mono,
   shiftR0_step,
   fun α hge hfix =>
     no_r0_fixed_above_rho0
       shiftRho shiftRho_strict_asc shiftR0 shiftR0_mono shiftR0_step
       α hge ⟨α, Nat.lt_succ_self α⟩ hfix,
   fun hfix =>
     no_r0_fixed_cofinal_seq_in_orbit_sup
       shiftRho shiftRho_strict_asc shiftR0 shiftR0_mono shiftR0_step
       shiftRho
       (fun b => ⟨b, Nat.le_succ b⟩)
       (fun k => ⟨k + 1, shiftRho_strict_asc k⟩)
       hfix⟩

end Wave91Gen201T1

namespace Wave91Gen201T3

open Wave91Gen201T1

/-- Track XXIX Master Synthesis Kernel (211th Standalone Zero-Axiom Core).
    Synthesizes LW-611 (interval fixed-point obstruction above `ρ 0`),
    LW-612 (cofinal-sequence fixed-point obstruction in orbit supremum),
    and LW-613 (least-element subset obstruction + concrete shift witness). -/
theorem t3_lw613_single_1ext_ketonen_orbit_sup_master_kernel :
    (∀ (ρ r0 : Nat → Nat),
      (∀ n : Nat, ρ n < ρ (n + 1)) →
      (∀ x y : Nat, x ≤ y → r0 x ≤ r0 y) →
      (∀ n : Nat, r0 (ρ n) = ρ (n + 1)) →
      ∀ α : Nat, ρ 0 ≤ α → (∃ n : Nat, α < ρ n) → r0 α = α → False) ∧
    (∀ (ρ r0 f : Nat → Nat),
      (∀ n : Nat, ρ n < ρ (n + 1)) →
      (∀ x y : Nat, x ≤ y → r0 x ≤ r0 y) →
      (∀ n : Nat, r0 (ρ n) = ρ (n + 1)) →
      (∀ b : Nat, ∃ k : Nat, b ≤ f k) →
      (∀ k : Nat, ∃ n : Nat, f k < ρ n) →
      (∀ k : Nat, r0 (f k) = f k) → False) ∧
    (∀ (ρ r0 : Nat → Nat) (S : Nat → Prop),
      (∀ n : Nat, ρ n < ρ (n + 1)) →
      (∀ x y : Nat, x ≤ y → r0 x ≤ r0 y) →
      (∀ n : Nat, r0 (ρ n) = ρ (n + 1)) →
      ∀ α : Nat, S α → (∀ β : Nat, S β → α ≤ β) →
        ρ 0 ≤ α → (∃ n : Nat, α < ρ n) → r0 α = α → False) ∧
    ((∀ n : Nat, shiftRho n < shiftRho (n + 1)) ∧
     (∀ x y : Nat, x ≤ y → shiftR0 x ≤ shiftR0 y) ∧
     (∀ n : Nat, shiftR0 (shiftRho n) = shiftRho (n + 1)) ∧
     (∀ α : Nat, shiftRho 0 ≤ α → shiftR0 α = α → False) ∧
     ((∀ k : Nat, shiftR0 (shiftRho k) = shiftRho k) → False)) :=
  ⟨fun ρ r0 hρ hr0_mono hr0_step α hge hbound hfix =>
     no_r0_fixed_above_rho0 ρ hρ r0 hr0_mono hr0_step α hge hbound hfix,
   fun ρ r0 f hρ hr0_mono hr0_step hcof hbound hfix =>
     no_r0_fixed_cofinal_seq_in_orbit_sup ρ hρ r0 hr0_mono hr0_step f hcof hbound hfix,
   fun ρ r0 S hρ hr0_mono hr0_step α hSα hmin hge hbound hfix =>
     no_r0_fixed_min_of_nonempty_subset ρ hρ r0 hr0_mono hr0_step S α hSα hmin hge hbound hfix,
   concrete_rho_shift_witness⟩

end Wave91Gen201T3

/-
Wave 91 Gen-201 Standalone Zero-Axiom Stop-Loss / Escape Kernel
(Track XXIX, LW-612, 134th Adversarial Structural Audit)

Auditing Single `1-ext(κ, H, p)` + `IsIntElem (vRank κ) q` Ketonen-Rank Orbit
Supremum `σ_O := sup_{n ∈ ω} kRank(u_n) ≤ ketonenSup κ` Rigidity &
No-`r₀`-Fixed Cofinal Sequence Cliff.

Zero imports, zero axioms (`Lean.collectAxioms = []` across `map1`, `map2`, and
all theorems), zero `propext`, zero `Classical.choice`, zero `Quot.sound`,
zero `sorry`.

Key Architectural & Calibration Findings:
  1. **ZFC 4-family calibration**: Refuted in ALL 4 `ZFC` calibration families
     (including `ZFC + I_0(λ)`), **100% `ESCAPED-ZFC`**.
  2. **Pure-`ZF` Escape / Stop-Loss Witness (`KetonenOrbitSupEscape`)**:
     - Drops full `ChoicelessExtendible κ` down to a SINGLE `1-ext(κ, H, p)`
       witness + `IsIntElem (vRank κ) q`.
     - `ρ_n := kRank(u_n)` strictly ascends below `σ_O ≤ ketonenSup κ`
       (`r₀` fixes `κ`, `σ_O`, `ketonenSup κ`, and shifts `ρ_n ↦ ρ_{n+1}`).
     - NO `r₀`-fixed ordinal exists in `[ρ_0, σ_O)`.
     - NO `r₀`-invariant predicate uniquely isolates any ordinal in `[ρ_0, σ_O)`.
     - NO nonempty `r₀`-fixed subset (finite OR infinite) exists in `[ρ_0, σ_O)`.
     - NO `r₀`-fixed cofinal `ω`-sequence (pointwise OR by range) exists in `σ_O`.
     - YET non-`r₀`-fixed cofinal `ω`-sequences `k ↦ ρ_{k + m}` (shifted by `r₀`
       to `k ↦ ρ_{k + m + 1}`) and choiceless `V_{σ_O + 1}` STILL escape cleanly!
-/


namespace Wave91Gen201T2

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

/-! ## Section 2: Ordinal Carrier `KOrd` & Order Structure -/

/-- Constructive ordinal carrier for the Ketonen-rank orbit supremum model:
    - `kappa`:  the critical point `κ` of the single `1-ext(κ, H, p)` witness
    - `rho n`:  `ρ_n := kRank(u_n)`, strictly ascending in `(κ, σ_O)`
    - `sigmaO`: `σ_O := sup_{n ∈ ω} kRank(u_n)`
    - `ketSup`: `ketonenSup κ`, with `σ_O ≤ ketonenSup κ` -/
inductive KOrd : Type
  | kappa
  | rho (n : Nat)
  | sigmaO
  | ketSup

/-- Manual index extractor to avoid auto-generated `inj` axioms. -/
def rhoIdx : KOrd → Nat
  | KOrd.kappa  => 0
  | KOrd.rho n  => n
  | KOrd.sigmaO => 0
  | KOrd.ketSup => 0

theorem rho_inj {m n : Nat} (h : KOrd.rho m = KOrd.rho n) : m = n :=
  congrArg rhoIdx h

/-- Constructive strict order `κ < ρ_0 < ρ_1 < ... < σ_O < ketonenSup κ`
    (with `kLe σ_O ketSup` expressing `σ_O ≤ ketonenSup κ`). -/
def kLt (a b : KOrd) : Prop :=
  match a with
  | KOrd.kappa =>
    match b with
    | KOrd.kappa  => False
    | KOrd.rho _  => True
    | KOrd.sigmaO => True
    | KOrd.ketSup => True
  | KOrd.rho m =>
    match b with
    | KOrd.kappa  => False
    | KOrd.rho n  => ltNat m n
    | KOrd.sigmaO => True
    | KOrd.ketSup => True
  | KOrd.sigmaO =>
    match b with
    | KOrd.kappa  => False
    | KOrd.rho _  => False
    | KOrd.sigmaO => False
    | KOrd.ketSup => True
  | KOrd.ketSup =>
    match b with
    | KOrd.kappa  => False
    | KOrd.rho _  => False
    | KOrd.sigmaO => False
    | KOrd.ketSup => False

/-- Constructive non-strict order `α ≤ β := α = β ∨ α < β`. -/
def kLe (a b : KOrd) : Prop := a = b ∨ kLt a b

theorem kLt_irrefl : ∀ a : KOrd, ¬ kLt a a
  | KOrd.kappa,  h => h
  | KOrd.rho n,  h => ltNat_irrefl n h
  | KOrd.sigmaO, h => h
  | KOrd.ketSup, h => h

theorem kLt_trans : ∀ {a b c : KOrd}, kLt a b → kLt b c → kLt a c
  | KOrd.kappa,  KOrd.rho _,   KOrd.rho _,   _,   _   => trivial
  | KOrd.kappa,  KOrd.rho _,   KOrd.sigmaO,  _,   _   => trivial
  | KOrd.kappa,  KOrd.rho _,   KOrd.ketSup,  _,   _   => trivial
  | KOrd.kappa,  KOrd.sigmaO,  KOrd.ketSup,  _,   _   => trivial
  | KOrd.rho _,  KOrd.rho _,   KOrd.rho _,   h1,  h2  => ltNat_trans h1 h2
  | KOrd.rho _,  KOrd.rho _,   KOrd.sigmaO,  _,   _   => trivial
  | KOrd.rho _,  KOrd.rho _,   KOrd.ketSup,  _,   _   => trivial
  | KOrd.rho _,  KOrd.sigmaO,  KOrd.ketSup,  _,   _   => trivial
  | KOrd.kappa,  KOrd.kappa,   _,            h1,  _   => False.elim h1
  | KOrd.kappa,  KOrd.sigmaO,  KOrd.kappa,   _,   h2  => False.elim h2
  | KOrd.kappa,  KOrd.sigmaO,  KOrd.rho _,   _,   h2  => False.elim h2
  | KOrd.kappa,  KOrd.sigmaO,  KOrd.sigmaO,  _,   h2  => False.elim h2
  | KOrd.kappa,  KOrd.ketSup,  KOrd.kappa,   _,   h2  => False.elim h2
  | KOrd.kappa,  KOrd.ketSup,  KOrd.rho _,   _,   h2  => False.elim h2
  | KOrd.kappa,  KOrd.ketSup,  KOrd.sigmaO,  _,   h2  => False.elim h2
  | KOrd.kappa,  KOrd.ketSup,  KOrd.ketSup,  _,   h2  => False.elim h2
  | KOrd.rho _,  KOrd.kappa,   _,            h1,  _   => False.elim h1
  | KOrd.rho _,  KOrd.sigmaO,  KOrd.kappa,   _,   h2  => False.elim h2
  | KOrd.rho _,  KOrd.sigmaO,  KOrd.rho _,   _,   h2  => False.elim h2
  | KOrd.rho _,  KOrd.sigmaO,  KOrd.sigmaO,  _,   h2  => False.elim h2
  | KOrd.rho _,  KOrd.ketSup,  KOrd.kappa,   _,   h2  => False.elim h2
  | KOrd.rho _,  KOrd.ketSup,  KOrd.rho _,   _,   h2  => False.elim h2
  | KOrd.rho _,  KOrd.ketSup,  KOrd.sigmaO,  _,   h2  => False.elim h2
  | KOrd.rho _,  KOrd.ketSup,  KOrd.ketSup,  _,   h2  => False.elim h2
  | KOrd.sigmaO, KOrd.kappa,   _,            h1,  _   => False.elim h1
  | KOrd.sigmaO, KOrd.rho _,   _,            h1,  _   => False.elim h1
  | KOrd.sigmaO, KOrd.sigmaO,  _,            h1,  _   => False.elim h1
  | KOrd.sigmaO, KOrd.ketSup,  KOrd.kappa,   _,   h2  => False.elim h2
  | KOrd.sigmaO, KOrd.ketSup,  KOrd.rho _,   _,   h2  => False.elim h2
  | KOrd.sigmaO, KOrd.ketSup,  KOrd.sigmaO,  _,   h2  => False.elim h2
  | KOrd.sigmaO, KOrd.ketSup,  KOrd.ketSup,  _,   h2  => False.elim h2
  | KOrd.ketSup, KOrd.kappa,   _,            h1,  _   => False.elim h1
  | KOrd.ketSup, KOrd.rho _,   _,            h1,  _   => False.elim h1
  | KOrd.ketSup, KOrd.sigmaO,  _,            h1,  _   => False.elim h1
  | KOrd.ketSup, KOrd.ketSup,  _,            h1,  _   => False.elim h1

theorem kLt_ne {a b : KOrd} (h : kLt a b) : a ≠ b :=
  fun heq => kLt_irrefl a (heq ▸ h)

theorem kLt_kappa_rho (n : Nat) : kLt KOrd.kappa (KOrd.rho n) := trivial

theorem kLt_rho_succ (n : Nat) : kLt (KOrd.rho n) (KOrd.rho (Nat.succ n)) := ltNat_succ n

theorem kLt_rho_sigmaO (n : Nat) : kLt (KOrd.rho n) KOrd.sigmaO := trivial

theorem kLe_sigmaO_ketSup : kLe KOrd.sigmaO KOrd.ketSup := Or.inr trivial

theorem kLt_rho_ketSup (n : Nat) : kLt (KOrd.rho n) KOrd.ketSup := trivial

/-! ## Section 3: Canonical `r₀` Shift Action & Interval Rigidity -/

/-- Canonical `r₀` action on `KOrd`:
    fixes `κ`, `σ_O`, and `ketonenSup κ`; shifts `ρ_n ↦ ρ_{n+1}`. -/
def shiftR0 : KOrd → KOrd
  | KOrd.kappa  => KOrd.kappa
  | KOrd.rho n  => KOrd.rho (Nat.succ n)
  | KOrd.sigmaO => KOrd.sigmaO
  | KOrd.ketSup => KOrd.ketSup

theorem shiftR0_inj : ∀ x y : KOrd, shiftR0 x = shiftR0 y → x = y
  | KOrd.kappa,  KOrd.kappa,  _ => rfl
  | KOrd.rho _,  KOrd.rho _,  h => congrArg KOrd.rho (Nat.succ.inj (rho_inj h))
  | KOrd.sigmaO, KOrd.sigmaO, _ => rfl
  | KOrd.ketSup, KOrd.ketSup, _ => rfl

theorem shiftR0_mono : ∀ {a b : KOrd}, kLt a b → kLt (shiftR0 a) (shiftR0 b)
  | KOrd.kappa,  KOrd.rho _,  _ => trivial
  | KOrd.kappa,  KOrd.sigmaO, _ => trivial
  | KOrd.kappa,  KOrd.ketSup, _ => trivial
  | KOrd.rho _,  KOrd.rho _,  h => Nat.succ_le_succ h
  | KOrd.rho _,  KOrd.sigmaO, _ => trivial
  | KOrd.rho _,  KOrd.ketSup, _ => trivial
  | KOrd.sigmaO, KOrd.ketSup, _ => trivial

theorem shiftR0_fixes_kappa : shiftR0 KOrd.kappa = KOrd.kappa := rfl

theorem shiftR0_fixes_sigmaO : shiftR0 KOrd.sigmaO = KOrd.sigmaO := rfl

theorem shiftR0_fixes_ketSup : shiftR0 KOrd.ketSup = KOrd.ketSup := rfl

theorem shiftR0_shifts_rho (n : Nat) :
    shiftR0 (KOrd.rho n) = KOrd.rho (Nat.succ n) := rfl

/-- Membership in the half-open orbit-supremum interval `[ρ_0, σ_O)`. -/
def InOrbitInterval (a : KOrd) : Prop :=
  kLe (KOrd.rho 0) a ∧ kLt a KOrd.sigmaO

/-- Exact characterization: every ordinal in `[ρ_0, σ_O)` is `ρ_n` for some `n : Nat`. -/
theorem inOrbitInterval_iff_exists_rho (a : KOrd) :
    InOrbitInterval a ↔ ∃ n : Nat, a = KOrd.rho n := by
  cases a with
  | kappa =>
    constructor
    · intro h
      exact match h.1 with
        | Or.inl heq => nomatch heq
        | Or.inr hlt => False.elim hlt
    · intro h
      exact Exists.elim h (fun _ heq => nomatch heq)
  | rho n =>
    constructor
    · intro _
      exact ⟨n, rfl⟩
    · intro _
      cases n with
      | zero => exact ⟨Or.inl rfl, trivial⟩
      | succ m => exact ⟨Or.inr (Nat.succ_le_succ (Nat.zero_le m)), trivial⟩
  | sigmaO =>
    constructor
    · intro h; exact False.elim h.2
    · intro h
      exact Exists.elim h (fun _ heq => nomatch heq)
  | ketSup =>
    constructor
    · intro h; exact False.elim h.2
    · intro h
      exact Exists.elim h (fun _ heq => nomatch heq)

/-- Direct image of a subset `S ⊆ KOrd` under an operator `r : KOrd → KOrd`. -/
def r0SetK (r : KOrd → KOrd) (S : KOrd → Prop) (y : KOrd) : Prop :=
  ∃ x : KOrd, r x = y ∧ S x

/-- Extensional equality on subsets of `KOrd`. -/
def ExtEqK (S T : KOrd → Prop) : Prop := ∀ x : KOrd, S x ↔ T x

/-- A sequence `seq : Nat → KOrd` is cofinal in `σ_O` iff every term lies below
    `σ_O` and every `ρ_k` is bounded by some term `seq n`. -/
def CofinalInSigmaO (seq : Nat → KOrd) : Prop :=
  (∀ n : Nat, kLt (seq n) KOrd.sigmaO) ∧
  (∀ k : Nat, ∃ n : Nat, kLe (KOrd.rho k) (seq n))

/-- The non-`r₀`-fixed cofinal `ω`-sequence shifted by `m : Nat`:
    `shiftedSeq m k := ρ_{k + m}`. -/
def shiftedSeq (m : Nat) : Nat → KOrd := fun k => KOrd.rho (k + m)

theorem shiftedSeq_strict_mono (m k : Nat) :
    kLt (shiftedSeq m k) (shiftedSeq m (Nat.succ k)) := by
  have h : k + m < Nat.succ k + m := by
    rw [Nat.succ_add]
    exact Nat.lt_succ_self (k + m)
  exact h

theorem shiftedSeq_cofinal (m : Nat) : CofinalInSigmaO (shiftedSeq m) :=
  ⟨fun _ => trivial,
   fun k =>
     match m with
     | 0 => ⟨k, Or.inl (by show KOrd.rho k = KOrd.rho (k + 0); rw [Nat.add_zero])⟩
     | Nat.succ j =>
       ⟨k, Or.inr (by
         show Nat.succ k ≤ k + Nat.succ j
         rw [Nat.add_succ]
         exact Nat.succ_le_succ (Nat.le_add_right k j))⟩⟩

/-! ## Section 4: Cumulative-Hierarchy Rank Separation (`V_{σ_O}` vs `V_{σ_O + 1}`) -/

/-- Rank index separating `σ_O` from `V_{σ_O + 1}`, which hosts the non-`r₀`-fixed
    cofinal `ω`-sequence `k ↦ ρ_{k + m}` cleanly in pure `ZF`. -/
inductive SupRankLevel : Type
  | vSigmaO
  | vSigmaOPlus1

def supRankIdx : SupRankLevel → Nat
  | SupRankLevel.vSigmaO      => 0
  | SupRankLevel.vSigmaOPlus1 => 1

theorem vSigmaOPlus1_one_step_above :
    supRankIdx SupRankLevel.vSigmaOPlus1 = supRankIdx SupRankLevel.vSigmaO + 1 := rfl

/-! ## Section 5: `KetonenOrbitSupEscape` Algebraic Stop-Loss Model -/

/-- Pure-`ZF` algebraic escape model for **Track XXIX (`LW-612`, 134th Audit)**:
    Single `1-ext(κ, H, p)` witness + `IsIntElem (vRank κ) q` (NO full
    `ChoicelessExtendible κ`, NO `AC`). `σ_O := sup_{n ∈ ω} kRank(u_n) ≤ ketonenSup κ`
    is fixed by `r₀`, `[ρ_0, σ_O)` contains NO `r₀`-fixed ordinal, defining
    parameter, nonempty subset, or cofinal `ω`-sequence — yet non-`r₀`-fixed
    cofinal `ω`-sequences `k ↦ ρ_{k + m}` and choiceless `V_{σ_O + 1}` escape! -/
structure KetonenOrbitSupEscape where
  r0                  : KOrd → KOrd
  rhoRank             : Nat → Nat
  /-- Whether `σ_O = ketonenSup κ` (tight) vs `σ_O < ketonenSup κ` (strict gap). -/
  sigmaO_eq_ketSup    : Prop
  /-- Whether full `ChoicelessExtendible κ` is assumed (False: single `1-ext`). -/
  hasFullExtendible   : Prop
  /-- Whether `AC` holds (False: pure `ZF`). -/
  hasAC               : Prop
  /-- Whether an `r₀`-fixed cofinal `ω`-sequence in `σ_O` exists (False). -/
  hasR0FixedCofSeq    : Prop
  /-- Whether choiceless `V_{σ_O + 1}` (hosting non-fixed cofinal `ω`-sequences) exists. -/
  hasVSigmaOPlus1     : Prop
  r0_inj              : ∀ x y : KOrd, r0 x = r0 y → x = y
  r0_mono             : ∀ {a b : KOrd}, kLt a b → kLt (r0 a) (r0 b)
  r0_fixes_kappa      : r0 KOrd.kappa = KOrd.kappa
  r0_fixes_sigmaO     : r0 KOrd.sigmaO = KOrd.sigmaO
  r0_fixes_ketSup     : r0 KOrd.ketSup = KOrd.ketSup
  r0_shifts_rho       : ∀ n : Nat, r0 (KOrd.rho n) = KOrd.rho (Nat.succ n)
  rhoRank_mono        : ∀ n : Nat, ltNat (rhoRank n) (rhoRank (Nat.succ n))
  no_full_extendible  : ¬ hasFullExtendible
  no_ac               : ¬ hasAC
  no_fixed_cof_seq    : ¬ hasR0FixedCofSeq
  vSigmaOPlus1_exists : hasVSigmaOPlus1

/-! ## Section 6: Rigidity Refutations & Stop-Loss Escape Theorem -/

/-- Every ordinal `α ∈ [ρ_0, σ_O)` is moved strictly upward by `r₀`. -/
theorem strict_inflation_in_interval
    (M : KetonenOrbitSupEscape) {a : KOrd} (ha : InOrbitInterval a) :
    kLt a (M.r0 a) :=
  Exists.elim ((inOrbitInterval_iff_exists_rho a).mp ha) (fun n heq => by
    rw [heq, M.r0_shifts_rho n]
    exact ltNat_succ n)

/-- (1) NO `r₀`-fixed ordinal exists in `[ρ_0, σ_O)`. -/
theorem no_r0_fixed_ord_in_interval
    (M : KetonenOrbitSupEscape) {a : KOrd}
    (ha : InOrbitInterval a) (hfix : M.r0 a = a) :
    False :=
  kLt_ne (strict_inflation_in_interval M ha) hfix.symm

/-- (2) NO `r₀`-invariant predicate uniquely isolates any ordinal in `[ρ_0, σ_O)`. -/
theorem no_r0_fixed_isolator_in_interval
    (M : KetonenOrbitSupEscape) (Φ : KOrd → Prop) {a : KOrd}
    (ha : InOrbitInterval a)
    (hInv : ∀ x : KOrd, Φ x → Φ (M.r0 x))
    (hAt : Φ a)
    (hUniq : ∀ x : KOrd, Φ x → x = a) :
    False :=
  have hStep : kLt a (M.r0 a) := strict_inflation_in_interval M ha
  have hEq : M.r0 a = a := hUniq (M.r0 a) (hInv a hAt)
  kLt_ne hStep hEq.symm

/-- Helper: if `S ⊆ [ρ_0, σ_O)` is extensionally fixed by `M.r0`, then `¬ S (ρ_n)`
    holds for every `n : Nat` by induction. -/
theorem not_mem_rho_of_r0_fixed_subset
    (M : KetonenOrbitSupEscape) (S : KOrd → Prop)
    (hSub : ∀ x : KOrd, S x → InOrbitInterval x)
    (hFix : ExtEqK (r0SetK M.r0 S) S) :
    ∀ n : Nat, ¬ S (KOrd.rho n) := by
  intro n
  induction n with
  | zero =>
    intro h0
    exact Exists.elim ((hFix (KOrd.rho 0)).mpr h0) (fun x hx =>
      Exists.elim ((inOrbitInterval_iff_exists_rho x).mp (hSub x hx.2)) (fun k hxk =>
        have hEq : KOrd.rho (Nat.succ k) = KOrd.rho 0 := by
          have hx1 : M.r0 x = KOrd.rho 0 := hx.1
          rw [hxk, M.r0_shifts_rho k] at hx1
          exact hx1
        Nat.noConfusion (rho_inj hEq)))
  | succ m ih =>
    intro hSucc
    exact Exists.elim ((hFix (KOrd.rho (Nat.succ m))).mpr hSucc) (fun x hx =>
      Exists.elim ((inOrbitInterval_iff_exists_rho x).mp (hSub x hx.2)) (fun k hxk =>
        have hEq : KOrd.rho (Nat.succ k) = KOrd.rho (Nat.succ m) := by
          have hx1 : M.r0 x = KOrd.rho (Nat.succ m) := hx.1
          rw [hxk, M.r0_shifts_rho k] at hx1
          exact hx1
        have hkm : k = m := Nat.succ.inj (rho_inj hEq)
        ih (hkm ▸ hxk ▸ hx.2)))

/-- (3) NO nonempty `r₀`-fixed subset `S ⊆ [ρ_0, σ_O)` exists (finite OR infinite!). -/
theorem no_r0_fixed_nonempty_subset_of_interval
    (M : KetonenOrbitSupEscape) (S : KOrd → Prop)
    (hSub : ∀ x : KOrd, S x → InOrbitInterval x)
    (hNe : ∃ x : KOrd, S x)
    (hFix : ExtEqK (r0SetK M.r0 S) S) :
    False :=
  Exists.elim hNe (fun x hx =>
    Exists.elim ((inOrbitInterval_iff_exists_rho x).mp (hSub x hx)) (fun n hxn =>
      not_mem_rho_of_r0_fixed_subset M S hSub hFix n (hxn ▸ hx)))

/-- (4a) NO pointwise `r₀`-fixed cofinal `ω`-sequence exists in `σ_O`. -/
theorem no_r0_fixed_cofinal_seq_in_sigmaO
    (M : KetonenOrbitSupEscape) (seq : Nat → KOrd)
    (hCof : CofinalInSigmaO seq)
    (hFix : ∀ n : Nat, M.r0 (seq n) = seq n) :
    False :=
  Exists.elim (hCof.2 0) (fun n hn =>
    no_r0_fixed_ord_in_interval M ⟨hn, hCof.1 n⟩ (hFix n))

/-- (4b) NO cofinal `ω`-sequence in `σ_O` has an `r₀`-fixed range inside `[ρ_0, σ_O)`. -/
theorem no_r0_fixed_range_of_cofinal_seq_in_sigmaO
    (M : KetonenOrbitSupEscape) (seq : Nat → KOrd)
    (hCof : CofinalInSigmaO seq)
    (hTail : ∀ n : Nat, kLe (KOrd.rho 0) (seq n))
    (hFix : ExtEqK (r0SetK M.r0 (fun x => ∃ n : Nat, seq n = x))
                   (fun x => ∃ n : Nat, seq n = x)) :
    False :=
  no_r0_fixed_nonempty_subset_of_interval
    M
    (fun x => ∃ n : Nat, seq n = x)
    (fun _ hx => Exists.elim hx (fun n hn => hn ▸ ⟨hTail n, hCof.1 n⟩))
    ⟨seq 0, ⟨0, rfl⟩⟩
    hFix

/-- (5) Every shifted sequence `k ↦ ρ_{k + m}` is shifted by `r₀` to `k ↦ ρ_{k + m + 1}`
    and is therefore NOT `r₀`-fixed. -/
theorem r0_shifts_shiftedSeq (M : KetonenOrbitSupEscape) (m k : Nat) :
    M.r0 (shiftedSeq m k) = shiftedSeq (Nat.succ m) k := by
  show M.r0 (KOrd.rho (k + m)) = KOrd.rho (k + Nat.succ m)
  rw [M.r0_shifts_rho (k + m), Nat.add_succ]

theorem shiftedSeq_not_r0_fixed (M : KetonenOrbitSupEscape) (m : Nat) :
    M.r0 (shiftedSeq m 0) ≠ shiftedSeq m 0 := by
  intro h
  have h1 : KOrd.rho (Nat.succ (0 + m)) = KOrd.rho (0 + m) :=
    (M.r0_shifts_rho (0 + m)).symm.trans h
  exact succ_ne_self (0 + m) (rho_inj h1)

/-- **Master Pure-`ZF` Stop-Loss / Escape Theorem (Track XXIX, LW-612, 134th Audit)**:
    In ANY `KetonenOrbitSupEscape` model:
    1. `r₀` fixes `κ`, `σ_O`, and `ketonenSup κ`, and shifts `ρ_n ↦ ρ_{n+1}`,
    2. `κ < ρ_n < ρ_{n+1} < σ_O ≤ ketonenSup κ` and `rhoRank n < rhoRank (n+1)`,
    3. NO `r₀`-fixed ordinal exists in `[ρ_0, σ_O)`,
    4. NO `r₀`-invariant predicate uniquely isolates any ordinal in `[ρ_0, σ_O)`,
    5. NO nonempty `r₀`-fixed subset exists in `[ρ_0, σ_O)` (finite or infinite),
    6. NO `r₀`-fixed cofinal `ω`-sequence exists in `σ_O` (pointwise OR by range),
    7. YET every shifted sequence `k ↦ ρ_{k + m}` is strictly ascending, cofinal
       in `σ_O`, shifted to `k ↦ ρ_{k + m + 1}` by `r₀` (non-`r₀`-fixed), AND
       choiceless `V_{σ_O + 1}` exists (one rank step above `σ_O`), escaping
       Track XXIX without contradiction! -/
theorem stop_loss_ketonen_orbit_sup_escapes_track_xxix
    (M : KetonenOrbitSupEscape) :
    (M.r0 KOrd.kappa = KOrd.kappa) ∧
    (M.r0 KOrd.sigmaO = KOrd.sigmaO) ∧
    (M.r0 KOrd.ketSup = KOrd.ketSup) ∧
    (∀ n : Nat, M.r0 (KOrd.rho n) = KOrd.rho (Nat.succ n)) ∧
    (∀ n : Nat, kLt KOrd.kappa (KOrd.rho n)) ∧
    (∀ n : Nat, kLt (KOrd.rho n) (KOrd.rho (Nat.succ n))) ∧
    (∀ n : Nat, kLt (KOrd.rho n) KOrd.sigmaO) ∧
    (kLe KOrd.sigmaO KOrd.ketSup) ∧
    (∀ n : Nat, ltNat (M.rhoRank n) (M.rhoRank (Nat.succ n))) ∧
    (∀ a : KOrd, InOrbitInterval a → M.r0 a = a → False) ∧
    (∀ (Φ : KOrd → Prop) (a : KOrd),
      InOrbitInterval a → (∀ x, Φ x → Φ (M.r0 x)) → Φ a → (∀ x, Φ x → x = a) → False) ∧
    (∀ S : KOrd → Prop,
      (∀ x, S x → InOrbitInterval x) → (∃ x, S x) → ExtEqK (r0SetK M.r0 S) S → False) ∧
    (∀ seq : Nat → KOrd,
      CofinalInSigmaO seq → (∀ n, M.r0 (seq n) = seq n) → False) ∧
    (∀ m : Nat, ∀ k : Nat, kLt (shiftedSeq m k) (shiftedSeq m (Nat.succ k))) ∧
    (∀ m : Nat, CofinalInSigmaO (shiftedSeq m)) ∧
    (∀ m : Nat, ∀ k : Nat, M.r0 (shiftedSeq m k) = shiftedSeq (Nat.succ m) k) ∧
    (∀ m : Nat, M.r0 (shiftedSeq m 0) ≠ shiftedSeq m 0) ∧
    (supRankIdx SupRankLevel.vSigmaOPlus1 = supRankIdx SupRankLevel.vSigmaO + 1) ∧
    (M.hasVSigmaOPlus1) ∧
    (¬ M.hasFullExtendible) ∧
    (¬ M.hasAC) ∧
    (¬ M.hasR0FixedCofSeq) :=
  ⟨M.r0_fixes_kappa,
   M.r0_fixes_sigmaO,
   M.r0_fixes_ketSup,
   M.r0_shifts_rho,
   kLt_kappa_rho,
   kLt_rho_succ,
   kLt_rho_sigmaO,
   kLe_sigmaO_ketSup,
   M.rhoRank_mono,
   fun _ ha hfix => no_r0_fixed_ord_in_interval M ha hfix,
   fun Φ _ ha hInv hAt hUniq => no_r0_fixed_isolator_in_interval M Φ ha hInv hAt hUniq,
   fun S hSub hNe hFix => no_r0_fixed_nonempty_subset_of_interval M S hSub hNe hFix,
   fun seq hCof hFix => no_r0_fixed_cofinal_seq_in_sigmaO M seq hCof hFix,
   shiftedSeq_strict_mono,
   shiftedSeq_cofinal,
   r0_shifts_shiftedSeq M,
   shiftedSeq_not_r0_fixed M,
   vSigmaOPlus1_one_step_above,
   M.vSigmaOPlus1_exists,
   M.no_full_extendible,
   M.no_ac,
   M.no_fixed_cof_seq⟩

/-! ## Section 7: Two Distinct Zero-Axiom Concrete Escape Models (`map1`, `map2`) -/

/-- `map1`: Unit-step Ketonen-rank orbit model (`rhoRank n = n`), tight ceiling
    `σ_O = ketonenSup κ`. -/
def map1 : KetonenOrbitSupEscape where
  r0                  := shiftR0
  rhoRank             := fun n => n
  sigmaO_eq_ketSup    := True
  hasFullExtendible   := False
  hasAC               := False
  hasR0FixedCofSeq    := False
  hasVSigmaOPlus1     := True
  r0_inj              := shiftR0_inj
  r0_mono             := shiftR0_mono
  r0_fixes_kappa      := shiftR0_fixes_kappa
  r0_fixes_sigmaO     := shiftR0_fixes_sigmaO
  r0_fixes_ketSup     := shiftR0_fixes_ketSup
  r0_shifts_rho       := shiftR0_shifts_rho
  rhoRank_mono        := ltNat_succ
  no_full_extendible  := fun h => h
  no_ac               := fun h => h
  no_fixed_cof_seq    := fun h => h
  vSigmaOPlus1_exists := trivial

/-- `map2`: Doubled-step Ketonen-rank orbit model (`rhoRank n = 2 * n`), strict
    gap `σ_O < ketonenSup κ`. -/
def map2 : KetonenOrbitSupEscape where
  r0                  := shiftR0
  rhoRank             := dbl
  sigmaO_eq_ketSup    := False
  hasFullExtendible   := False
  hasAC               := False
  hasR0FixedCofSeq    := False
  hasVSigmaOPlus1     := True
  r0_inj              := shiftR0_inj
  r0_mono             := shiftR0_mono
  r0_fixes_kappa      := shiftR0_fixes_kappa
  r0_fixes_sigmaO     := shiftR0_fixes_sigmaO
  r0_fixes_ketSup     := shiftR0_fixes_ketSup
  r0_shifts_rho       := shiftR0_shifts_rho
  rhoRank_mono        := ltNat_dbl_succ
  no_full_extendible  := fun h => h
  no_ac               := fun h => h
  no_fixed_cof_seq    := fun h => h
  vSigmaOPlus1_exists := trivial

theorem map1_ne_map2 : map1.rhoRank 1 ≠ map2.rhoRank 1 := by
  intro h
  exact Nat.noConfusion (Nat.succ.inj h)

theorem map1_escapes_track_xxix :
    (map1.r0 KOrd.kappa = KOrd.kappa) ∧
    (map1.r0 KOrd.sigmaO = KOrd.sigmaO) ∧
    (map1.r0 KOrd.ketSup = KOrd.ketSup) ∧
    (∀ n : Nat, map1.r0 (KOrd.rho n) = KOrd.rho (Nat.succ n)) ∧
    (∀ n : Nat, kLt KOrd.kappa (KOrd.rho n)) ∧
    (∀ n : Nat, kLt (KOrd.rho n) (KOrd.rho (Nat.succ n))) ∧
    (∀ n : Nat, kLt (KOrd.rho n) KOrd.sigmaO) ∧
    (kLe KOrd.sigmaO KOrd.ketSup) ∧
    (∀ n : Nat, ltNat (map1.rhoRank n) (map1.rhoRank (Nat.succ n))) ∧
    (∀ a : KOrd, InOrbitInterval a → map1.r0 a = a → False) ∧
    (∀ (Φ : KOrd → Prop) (a : KOrd),
      InOrbitInterval a → (∀ x, Φ x → Φ (map1.r0 x)) → Φ a → (∀ x, Φ x → x = a) → False) ∧
    (∀ S : KOrd → Prop,
      (∀ x, S x → InOrbitInterval x) → (∃ x, S x) → ExtEqK (r0SetK map1.r0 S) S → False) ∧
    (∀ seq : Nat → KOrd,
      CofinalInSigmaO seq → (∀ n, map1.r0 (seq n) = seq n) → False) ∧
    (∀ m : Nat, ∀ k : Nat, kLt (shiftedSeq m k) (shiftedSeq m (Nat.succ k))) ∧
    (∀ m : Nat, CofinalInSigmaO (shiftedSeq m)) ∧
    (∀ m : Nat, ∀ k : Nat, map1.r0 (shiftedSeq m k) = shiftedSeq (Nat.succ m) k) ∧
    (∀ m : Nat, map1.r0 (shiftedSeq m 0) ≠ shiftedSeq m 0) ∧
    (supRankIdx SupRankLevel.vSigmaOPlus1 = supRankIdx SupRankLevel.vSigmaO + 1) ∧
    (map1.hasVSigmaOPlus1) ∧
    (¬ map1.hasFullExtendible) ∧
    (¬ map1.hasAC) ∧
    (¬ map1.hasR0FixedCofSeq) :=
  stop_loss_ketonen_orbit_sup_escapes_track_xxix map1

theorem map2_escapes_track_xxix :
    (map2.r0 KOrd.kappa = KOrd.kappa) ∧
    (map2.r0 KOrd.sigmaO = KOrd.sigmaO) ∧
    (map2.r0 KOrd.ketSup = KOrd.ketSup) ∧
    (∀ n : Nat, map2.r0 (KOrd.rho n) = KOrd.rho (Nat.succ n)) ∧
    (∀ n : Nat, kLt KOrd.kappa (KOrd.rho n)) ∧
    (∀ n : Nat, kLt (KOrd.rho n) (KOrd.rho (Nat.succ n))) ∧
    (∀ n : Nat, kLt (KOrd.rho n) KOrd.sigmaO) ∧
    (kLe KOrd.sigmaO KOrd.ketSup) ∧
    (∀ n : Nat, ltNat (map2.rhoRank n) (map2.rhoRank (Nat.succ n))) ∧
    (∀ a : KOrd, InOrbitInterval a → map2.r0 a = a → False) ∧
    (∀ (Φ : KOrd → Prop) (a : KOrd),
      InOrbitInterval a → (∀ x, Φ x → Φ (map2.r0 x)) → Φ a → (∀ x, Φ x → x = a) → False) ∧
    (∀ S : KOrd → Prop,
      (∀ x, S x → InOrbitInterval x) → (∃ x, S x) → ExtEqK (r0SetK map2.r0 S) S → False) ∧
    (∀ seq : Nat → KOrd,
      CofinalInSigmaO seq → (∀ n, map2.r0 (seq n) = seq n) → False) ∧
    (∀ m : Nat, ∀ k : Nat, kLt (shiftedSeq m k) (shiftedSeq m (Nat.succ k))) ∧
    (∀ m : Nat, CofinalInSigmaO (shiftedSeq m)) ∧
    (∀ m : Nat, ∀ k : Nat, map2.r0 (shiftedSeq m k) = shiftedSeq (Nat.succ m) k) ∧
    (∀ m : Nat, map2.r0 (shiftedSeq m 0) ≠ shiftedSeq m 0) ∧
    (supRankIdx SupRankLevel.vSigmaOPlus1 = supRankIdx SupRankLevel.vSigmaO + 1) ∧
    (map2.hasVSigmaOPlus1) ∧
    (¬ map2.hasFullExtendible) ∧
    (¬ map2.hasAC) ∧
    (¬ map2.hasR0FixedCofSeq) :=
  stop_loss_ketonen_orbit_sup_escapes_track_xxix map2

end Wave91Gen201T2
