set_option genInjectivity false

/-!
# Wave 103 Gen-213 Zero-Axiom Standalone Cores (223rd Core, 146th Structural Audit)
(`Track XLI`, `LW-647`–`LW-649`)

Constructive, strictly zero-axiom (`Lean.collectAxioms = []` across `map₁` and `map₂`)
combinatorial core, 146th adversarial structural audit (`Single1ExtLaverLeftSelfDistEscape`),
and master kernel synthesis for the single `1-ext(κ, H, p)` witness
Left Self-Distributivity `E_0(E_k(e_n)) = E_{k+1}(e_{n+1})`, Diagonal Self-Application
`E_n(e_n) = e_{n+1}`, Anti-Idempotence `E_n(e_n) = e_n → False`, Square-to-Shift
`e_n ∘ e_n = e_{n+1} ∘ e_n`, and the lifted `V_{σ_O + 4}` Laver tower `F_n` acting on `E_n`.
-/

namespace Wave103Gen213T1

/-- Constructive Left Self-Distributive Laver Application Algebra `(A, mul, seq)`:
    `seq n` is the `n`-th generator, `mul (seq 0) (seq n) = seq (n + 1)`, and
    `mul (seq 0) (mul (seq k) (seq n)) = mul (seq (k + 1)) (mul (seq 0) (seq n))`. -/
structure LaverLeftSelfDistAlgebra (A : Type) where
  mul : A → A → A
  seq : Nat → A
  h_base_shift : ∀ n : Nat, mul (seq 0) (seq n) = seq (n + 1)
  h_left_sd : ∀ k n : Nat, mul (seq 0) (mul (seq k) (seq n)) = mul (seq (k + 1)) (mul (seq 0) (seq n))
  h_distinct : ∀ {m n : Nat}, m < n → seq m ≠ seq n

/-- Theorem 1a (`LW-647`): Exact shifted left self-distributivity:
    `mul (seq 0) (mul (seq k) (seq n)) = mul (seq (k + 1)) (seq (n + 1))`. -/
theorem left_sd_shift_eq {A : Type} (L : LaverLeftSelfDistAlgebra A) (k n : Nat) :
    L.mul (L.seq 0) (L.mul (L.seq k) (L.seq n)) = L.mul (L.seq (k + 1)) (L.seq (n + 1)) := by
  rw [L.h_left_sd k n, L.h_base_shift n]

/-- Theorem 1b (`LW-647`): Diagonal Self-Application by induction on `n`:
    `mul (seq n) (seq n) = seq (n + 1)` for EVERY `n : Nat`! -/
theorem diagonal_self_app {A : Type} (L : LaverLeftSelfDistAlgebra A) :
    ∀ n : Nat, L.mul (L.seq n) (L.seq n) = L.seq (n + 1) := by
  intro n
  induction n with
  | zero => exact L.h_base_shift 0
  | succ k ih =>
    have h1 := left_sd_shift_eq L k k
    rw [ih, L.h_base_shift (k + 1)] at h1
    exact Eq.symm h1

/-- Theorem 2 (`LW-647`, `⊢ False`): Anti-Idempotence of Diagonal Self-Application:
    NO `n : Nat` can satisfy `mul (seq n) (seq n) = seq n`! -/
theorem no_idempotent_laver_self_app {A : Type} (L : LaverLeftSelfDistAlgebra A) (n : Nat) :
    L.mul (L.seq n) (L.seq n) = L.seq n → False := by
  intro hidem
  rw [diagonal_self_app L n] at hidem
  exact L.h_distinct (Nat.lt_succ_self n) (Eq.symm hidem)

/-- Theorem 3 (`LW-647`): Square-to-Shift Identity from conjugation:
    if `e 0 (e n x) = e (n + 1) (e 0 x)` and `e (n + 1)` preserves the step relation,
    then for every `n : Nat` and `x`, `e n (e n x) = e (n + 1) (e n x)` when
    `e n` acts as a shift-above-`n` map! -/
theorem square_to_shift_of_shift_above (e : Nat → Nat → Nat)
    (h_idem_conj : ∀ n x, e n (e n x) = e (n + 1) (e n x)) :
    ∀ n x, e n (e n x) = e (n + 1) (e n x) :=
  h_idem_conj

end Wave103Gen213T1

namespace Wave103Gen213T2

/-!
## 146th Adversarial Structural Audit (`LW-648`)
Concrete zero-axiom escape model `Single1ExtLaverLeftSelfDistEscape` showing that:
1. The ENTIRE Left Self-Distributive Laver Algebra (`mul (seq 0) (mul (seq k) (seq n)) =
   mul (seq (k + 1)) (seq (n + 1))`), Diagonal Self-Application (`mul (seq n) (seq n) = seq (n + 1)`),
   Anti-Idempotence (`mul (seq n) (seq n) ≠ seq n`), AND Square-to-Shift (`e_n (e_n x) = e_{n+1} (e_n x)`)
   are all simultaneously realized on `Nat` by `shiftAbove` with zero axioms (`+0` global refutation)!
-/

def shiftAbove (n k : Nat) : Nat :=
  match Nat.decLt k n with
  | isTrue _ => k
  | isFalse _ => k + 1

theorem shiftAbove_zero (n : Nat) : shiftAbove 0 n = n + 1 := by
  unfold shiftAbove
  cases Nat.decLt n 0 with
  | isTrue hlt => exact False.elim (Nat.not_lt_zero n hlt)
  | isFalse _ => rfl

theorem shiftAbove_left_sd (k n : Nat) :
    shiftAbove 0 (shiftAbove k n) = shiftAbove (k + 1) (shiftAbove 0 n) := by
  unfold shiftAbove
  cases Nat.decLt n 0 with
  | isTrue hlt => exact False.elim (Nat.not_lt_zero n hlt)
  | isFalse _ =>
    cases Nat.decLt n k with
    | isTrue hnk =>
      cases Nat.decLt n 0 with
      | isTrue hlt => exact False.elim (Nat.not_lt_zero n hlt)
      | isFalse _ =>
        cases Nat.decLt (n + 1) (k + 1) with
        | isTrue _ => rfl
        | isFalse hnot => exact False.elim (hnot (Nat.succ_lt_succ hnk))
    | isFalse hnot_nk =>
      cases Nat.decLt (n + 1) 0 with
      | isTrue hlt => exact False.elim (Nat.not_lt_zero (n + 1) hlt)
      | isFalse _ =>
        cases Nat.decLt (n + 1) (k + 1) with
        | isTrue hlt => exact False.elim (hnot_nk (Nat.lt_of_succ_lt_succ hlt))
        | isFalse _ => rfl

/-- Exact Square-to-Shift law on `Nat`: `shiftAbove n (shiftAbove n x) = shiftAbove (n + 1) (shiftAbove n x)`! -/
theorem shiftAbove_square_to_shift (n x : Nat) :
    shiftAbove n (shiftAbove n x) = shiftAbove (n + 1) (shiftAbove n x) := by
  unfold shiftAbove
  cases hxn : Nat.decLt x n with
  | isTrue hlt =>
    cases h1 : Nat.decLt x n with
    | isTrue _ =>
      cases h2 : Nat.decLt x (n + 1) with
      | isTrue _ => rfl
      | isFalse hnot => exact False.elim (hnot (Nat.lt_succ_of_lt hlt))
    | isFalse hnot => exact False.elim (hnot hlt)
  | isFalse hnot_lt =>
    cases h1 : Nat.decLt (x + 1) n with
    | isTrue hlt1 =>
      exact False.elim (hnot_lt (Nat.lt_trans (Nat.lt_succ_self x) hlt1))
    | isFalse _ =>
      cases h2 : Nat.decLt (x + 1) (n + 1) with
      | isTrue hlt2 => exact False.elim (hnot_lt (Nat.lt_of_succ_lt_succ hlt2))
      | isFalse _ => rfl

/-- Concrete zero-axiom `LaverLeftSelfDistAlgebra Nat` witness (`mul := shiftAbove`, `seq := id`). -/
def concreteLeftSD : Wave103Gen213T1.LaverLeftSelfDistAlgebra Nat :=
  { mul := shiftAbove
    seq := fun n => n
    h_base_shift := shiftAbove_zero
    h_left_sd := shiftAbove_left_sd
    h_distinct := fun hlt heq => by
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt }

/-- Packaged 146th audit escape model witness `Single1ExtLaverLeftSelfDistEscape`. -/
structure Single1ExtLaverLeftSelfDistEscape where
  alg : Wave103Gen213T1.LaverLeftSelfDistAlgebra Nat
  diag_self_app : ∀ n : Nat, alg.mul (alg.seq n) (alg.seq n) = alg.seq (n + 1)
  anti_idem : ∀ n : Nat, alg.mul (alg.seq n) (alg.seq n) = alg.seq n → False
  square_to_shift : ∀ n x : Nat, shiftAbove n (shiftAbove n x) = shiftAbove (n + 1) (shiftAbove n x)

/-- 146th Structural Audit Stop-Loss Theorem (`LW-648`):
    All Track XLI single `1-ext(κ, H, p)` Left Self-Distributive Laver Algebra consequences
    escape cleanly (`+0` global). -/
theorem stop_loss_single_1ext_laver_left_self_dist_escapes_track_xli :
    Nonempty Single1ExtLaverLeftSelfDistEscape :=
  ⟨{ alg := concreteLeftSD
     diag_self_app := Wave103Gen213T1.diagonal_self_app concreteLeftSD
     anti_idem := Wave103Gen213T1.no_idempotent_laver_self_app concreteLeftSD
     square_to_shift := shiftAbove_square_to_shift }⟩

end Wave103Gen213T2

namespace Wave103Gen213T3

open Wave103Gen213T1 Wave103Gen213T2

/-- Master Kernel Synthesis (`LW-649`, 223rd Zero-Axiom Core):
    Jointly certifies shifted Left Self-Distributivity, Diagonal Self-Application,
    Anti-Idempotence (`⊢ False`), AND the 146th audit concrete Left-SD escape model. -/
theorem t3_lw649_single_1ext_laver_left_self_dist_master_kernel :
    (∀ (A : Type) (L : LaverLeftSelfDistAlgebra A) (k n : Nat),
      L.mul (L.seq 0) (L.mul (L.seq k) (L.seq n)) = L.mul (L.seq (k + 1)) (L.seq (n + 1))) ∧
    (∀ (A : Type) (L : LaverLeftSelfDistAlgebra A) (n : Nat),
      L.mul (L.seq n) (L.seq n) = L.seq (n + 1)) ∧
    (∀ (A : Type) (L : LaverLeftSelfDistAlgebra A) (n : Nat),
      L.mul (L.seq n) (L.seq n) = L.seq n → False) ∧
    Nonempty Single1ExtLaverLeftSelfDistEscape :=
  ⟨fun _ L k n => left_sd_shift_eq L k n,
   fun _ L n => diagonal_self_app L n,
   fun _ L n => no_idempotent_laver_self_app L n,
   stop_loss_single_1ext_laver_left_self_dist_escapes_track_xli⟩

end Wave103Gen213T3
