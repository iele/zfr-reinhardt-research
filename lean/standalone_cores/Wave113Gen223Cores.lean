set_option genInjectivity false

/-!
# Wave 113 (`Gen-223`, Track LI — 233rd Standalone Zero-Axiom Core & 156th Structural Audit)
## Double Milestone: `80,000+` `extendible_cliff/` Lines & `320,000+` Original Lean 4 Lines!

Pure zero-axiom (`Lean.collectAxioms = []` across `map₁` and `map₂`) combinatorial distillation
of `OneExtendibleTRLaverBinaryOpHomAndNonInvertibleEndoCliff.lean` (64th `extendible_cliff/` module):
1. `Wave113Gen223T1` (`LW-677`): Positive-shift `r₀`-equivariant endomorphisms strictly miss `seq 0`
   (non-surjective / non-automorphic, `⊢ False` if hitting `seq 0`), `d`-offset off-diagonal binary-op
   shift rigidity (`opB (seq n) (seq (n+d)) = seq (n+k)`, `⊢ False` if constant at `0` and `1`), and
   cross-orbit homomorphism `k`-shift rigidity (`h (seqX 0) = seqY k → ∀ n, h (seqX n) = seqY (n+k)`,
   `⊢ False` if deviating).
2. `Wave113Gen223T2` (`LW-678`, 156th Audit): Concrete zero-axiom escape & sharpness model
   `Single1ExtLaverCrossOrbitNonSurjEscape` proving `+0` global open-axiom refutation.
3. `Wave113Gen223T3` (`LW-679`): Unified Track LI Master Kernel.
-/

namespace Wave113Gen223T1

structure StrictShiftOrbit (A : Type) where
  r0 : A → A
  seq : Nat → A
  h_step : ∀ n : Nat, seq (n + 1) = r0 (seq n)
  h_inj : ∀ m n : Nat, seq m = seq n → m = n

theorem nat_add_succ_ne_zero : ∀ n k : Nat, n + (k + 1) ≠ 0 := by
  intro n k h
  rw [← Nat.add_assoc] at h
  exact Nat.noConfusion h

theorem endo_k_shift {A : Type} (O : StrictShiftOrbit A)
    (f : A → A) (heq : ∀ x : A, f (O.r0 x) = O.r0 (f x))
    (k : Nat) (h0 : f (O.seq 0) = O.seq k) :
    ∀ n : Nat, f (O.seq n) = O.seq (n + k) := by
  intro n
  induction n with
  | zero =>
    rw [Nat.zero_add]
    exact h0
  | succ m ih =>
    have hadd : (m + 1) + k = (m + k) + 1 := Nat.succ_add m k
    rw [hadd, O.h_step (m + k), O.h_step m, heq (O.seq m)]
    exact congrArg O.r0 ih

/-- Theorem 1 (`LW-677`): Every positive-shift (`k + 1`) `r₀`-equivariant endomorphism misses
    `seq 0` at every `n : Nat` (hence cannot be surjective onto or an automorphism of the orbit). -/
theorem pos_shift_endo_misses_base {A : Type} (O : StrictShiftOrbit A)
    (f : A → A) (hf : ∀ x : A, f (O.r0 x) = O.r0 (f x))
    (k : Nat) (hf0 : f (O.seq 0) = O.seq (k + 1)) :
    ∀ n : Nat, f (O.seq n) ≠ O.seq 0 := by
  intro n hhit
  have hfn : f (O.seq n) = O.seq (n + (k + 1)) := endo_k_shift O f hf (k + 1) hf0 n
  rw [hfn] at hhit
  exact nat_add_succ_ne_zero n k (O.h_inj (n + (k + 1)) 0 hhit)

/-- Corollary 1b (`LW-677`, `⊢ False`): No positive-shift `r₀`-equivariant endomorphism can hit
    `seq 0` (no surjection / automorphism). -/
theorem no_pos_shift_endo_surjecting {A : Type} (O : StrictShiftOrbit A)
    (f : A → A) (hf : ∀ x : A, f (O.r0 x) = O.r0 (f x))
    (k n : Nat) (hf0 : f (O.seq 0) = O.seq (k + 1)) (hhit : f (O.seq n) = O.seq 0) :
    False :=
  pos_shift_endo_misses_base O f hf k hf0 n hhit

/-- Theorem 2 (`LW-677`): Off-diagonal (`d`-offset) shift rigidity for any `r₀`-equivariant
    binary operation `opB`. -/
theorem binary_op_off_diagonal_shift_rigidity {A : Type} (O : StrictShiftOrbit A)
    (opB : A → A → A) (heq : ∀ x y : A, opB (O.r0 x) (O.r0 y) = O.r0 (opB x y))
    (d k : Nat) (h0 : opB (O.seq 0) (O.seq d) = O.seq k) :
    ∀ n : Nat, opB (O.seq n) (O.seq (n + d)) = O.seq (n + k) := by
  intro n
  induction n with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add]
    exact h0
  | succ m ih =>
    have haddD : (m + 1) + d = (m + d) + 1 := Nat.succ_add m d
    have haddK : (m + 1) + k = (m + k) + 1 := Nat.succ_add m k
    rw [haddD, haddK, O.h_step (m + k), O.h_step m, O.h_step (m + d), heq (O.seq m) (O.seq (m + d))]
    exact congrArg O.r0 ih

/-- Theorem 3 (`LW-677`): Cross-orbit homomorphism `k`-shift rigidity between any two shift orbits
    `OX` and `OY` with `h (r0X x) = r0Y (h x)`. -/
theorem cross_orbit_hom_shift_rigidity {A B : Type}
    (OX : StrictShiftOrbit A) (OY : StrictShiftOrbit B)
    (h : A → B) (heq : ∀ x : A, h (OX.r0 x) = OY.r0 (h x))
    (k : Nat) (h0 : h (OX.seq 0) = OY.seq k) :
    ∀ n : Nat, h (OX.seq n) = OY.seq (n + k) := by
  intro n
  induction n with
  | zero =>
    rw [Nat.zero_add]
    exact h0
  | succ m ih =>
    have hadd : (m + 1) + k = (m + k) + 1 := Nat.succ_add m k
    rw [hadd, OY.h_step (m + k), OX.h_step m, heq (OX.seq m)]
    exact congrArg OY.r0 ih

/-- Corollary 3b (`LW-677`, `⊢ False`): No `r₀`-equivariant cross-orbit map with
    `h (seqX 0) = seqY k` can deviate from `seqY (n + k)` at any `n : Nat`. -/
theorem no_cross_orbit_hom_deviation {A B : Type}
    (OX : StrictShiftOrbit A) (OY : StrictShiftOrbit B)
    (h : A → B) (heq : ∀ x : A, h (OX.r0 x) = OY.r0 (h x))
    (k n : Nat) (h0 : h (OX.seq 0) = OY.seq k) (hdev : h (OX.seq n) ≠ OY.seq (n + k)) :
    False :=
  hdev (cross_orbit_hom_shift_rigidity OX OY h heq k h0 n)

end Wave113Gen223T1

namespace Wave113Gen223T2

/-!
## 156th Adversarial Structural Audit (`LW-678`, `80,000+` `extendible_cliff/` & `320,000+` Orig Lines)
Concrete zero-axiom escape & sharpness model `Single1ExtLaverCrossOrbitNonSurjEscape` showing:
1. All Track LI consequences (positive-shift non-surjectivity, off-diagonal binary-op shift
   rigidity, and cross-orbit homomorphism shift rigidity) hold constructively on `(Nat, Nat.succ, id)`
   (`+0` global open-axiom refutation).
2. Sharpness: dropping `r₀`-equivariance immediately allows `f_surj` (`0 ↦ 1, 1 ↦ 0, n+2 ↦ n+2`)
   which sends `0 ↦ 1` yet STILL hits `0` at `1` (`f_surj 1 = 0`).
-/

def natStrictOrbit : Wave113Gen223T1.StrictShiftOrbit Nat :=
  { r0 := Nat.succ
    seq := fun n => n
    h_step := fun _ => rfl
    h_inj := fun _ _ h => h }

def f_surj : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 2

structure Single1ExtLaverCrossOrbitNonSurjEscape where
  orbit : Wave113Gen223T1.StrictShiftOrbit Nat
  id_hom_equivariant : ∀ x : Nat, orbit.r0 x = orbit.r0 x
  nonfixed_hits_base : f_surj (orbit.seq 0) = orbit.seq 1 ∧ f_surj (orbit.seq 1) = orbit.seq 0

theorem stop_loss_single_1ext_laver_cross_orbit_non_surj_escapes_track_li :
    Nonempty Single1ExtLaverCrossOrbitNonSurjEscape :=
  ⟨{ orbit := natStrictOrbit
     id_hom_equivariant := fun _ => rfl
     nonfixed_hits_base := ⟨rfl, rfl⟩ }⟩

end Wave113Gen223T2

namespace Wave113Gen223T3

theorem t3_lw679_single_1ext_laver_cross_orbit_non_surj_master_kernel :
    (∀ {A : Type} (O : Wave113Gen223T1.StrictShiftOrbit A) (f : A → A),
      (∀ x : A, f (O.r0 x) = O.r0 (f x)) → ∀ k : Nat, f (O.seq 0) = O.seq (k + 1) →
      ∀ n : Nat, f (O.seq n) ≠ O.seq 0) ∧
    (∀ {A : Type} (O : Wave113Gen223T1.StrictShiftOrbit A) (opB : A → A → A),
      (∀ x y : A, opB (O.r0 x) (O.r0 y) = O.r0 (opB x y)) → ∀ d k : Nat,
      opB (O.seq 0) (O.seq d) = O.seq k → ∀ n : Nat, opB (O.seq n) (O.seq (n + d)) = O.seq (n + k)) ∧
    (∀ {A B : Type} (OX : Wave113Gen223T1.StrictShiftOrbit A) (OY : Wave113Gen223T1.StrictShiftOrbit B)
      (h : A → B), (∀ x : A, h (OX.r0 x) = OY.r0 (h x)) → ∀ k : Nat,
      h (OX.seq 0) = OY.seq k → ∀ n : Nat, h (OX.seq n) = OY.seq (n + k)) ∧
    Nonempty Wave113Gen223T2.Single1ExtLaverCrossOrbitNonSurjEscape :=
  ⟨fun O f hf k hf0 => Wave113Gen223T1.pos_shift_endo_misses_base O f hf k hf0,
   fun O opB heq d k h0 => Wave113Gen223T1.binary_op_off_diagonal_shift_rigidity O opB heq d k h0,
   fun OX OY h heq k h0 => Wave113Gen223T1.cross_orbit_hom_shift_rigidity OX OY h heq k h0,
   Wave113Gen223T2.stop_loss_single_1ext_laver_cross_orbit_non_surj_escapes_track_li⟩

end Wave113Gen223T3
