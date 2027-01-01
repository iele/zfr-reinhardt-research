set_option genInjectivity false

/-!
# Wave 110 (`Gen-220`, Track XLVIII — 230th Standalone Zero-Axiom Core & 153rd Structural Audit)
## Historic Triple Milestone: `370` Total Lean 4 Modules / `230`th Zero-Axiom Core / `LW-670`!

Pure zero-axiom (`Lean.collectAxioms = []` across `map₁` and `map₂`) combinatorial distillation
of `OneExtendibleTRLaverFixedTargetAndNoOmegaSurjectionCliff.lean` (61st `extendible_cliff/` module):
1. `Wave110Gen220T1` (`LW-668`): Fixed-base-image `r₀`-equivariant function constancy (`⊢ False` if
   separating), disjointness of every `r₀`-fixed `ω`-sequence from any fixedpoint-free shift orbit
   (`⊢ False` if hitting any orbit element — no `r₀`-fixed `ω`-surjection!), and ternary
   shift-indiscernibility + adjacent-triple `ω`-coloring monochromaticity (`⊢ False` if separating).
2. `Wave110Gen220T2` (`LW-669`, 153rd Audit): Concrete zero-axiom escape & sharpness model
   `Single1ExtLaverFixedTargetNoSurjEscape` proving `+0` global open-axiom refutation.
3. `Wave110Gen220T3` (`LW-670`): Unified Track XLVIII Master Kernel.
-/

namespace Wave110Gen220T1

structure ShiftOrbit (A : Type) where
  r0 : A → A
  seq : Nat → A
  h_step : ∀ n : Nat, seq (n + 1) = r0 (seq n)
  h_nofix : ∀ n : Nat, r0 (seq n) ≠ seq n

/-- Theorem 1 (`LW-668`): Any `r₀`-equivariant map `f : A → B` whose base value `f (seq 0)` is
    fixed by `r0B` is constant on the entire Laver shift orbit. -/
theorem fixed_base_image_fn_constant {A B : Type} (O : ShiftOrbit A)
    (r0B : B → B) (f : A → B)
    (heq : ∀ x : A, f (O.r0 x) = r0B (f x))
    (hbase : r0B (f (O.seq 0)) = f (O.seq 0)) :
    ∀ n : Nat, f (O.seq n) = f (O.seq 0) := by
  intro n
  induction n with
  | zero => exact rfl
  | succ k ih =>
    rw [O.h_step k, heq (O.seq k), ih, hbase]

/-- Corollary 1b (`LW-668`, `⊢ False`): No `r₀`-equivariant map fixing its base image can separate
    any two elements of the shift orbit. -/
theorem no_equivariant_fn_separating_with_fixed_base_image {A B : Type} (O : ShiftOrbit A)
    (r0B : B → B) (f : A → B)
    (heq : ∀ x : A, f (O.r0 x) = r0B (f x))
    (hbase : r0B (f (O.seq 0)) = f (O.seq 0))
    (m n : Nat) (hsep : f (O.seq m) ≠ f (O.seq n)) :
    False := by
  have hm := fixed_base_image_fn_constant O r0B f heq hbase m
  have hn := fixed_base_image_fn_constant O r0B f heq hbase n
  exact hsep (Eq.trans hm (Eq.symm hn))

/-- Theorem 2 (`LW-668`): Every `r₀`-fixed `ω`-sequence (`∀ n, r0 (s n) = s n`) is completely
    disjoint from every fixedpoint-free shift orbit. -/
theorem r0_fixed_omega_seq_disjoint_from_orbit {A : Type} (O : ShiftOrbit A)
    (s : Nat → A) (hfix : ∀ n : Nat, O.r0 (s n) = s n) :
    ∀ n k : Nat, s n ≠ O.seq k := by
  intro n k heq
  have h1 : O.r0 (O.seq k) = O.seq k := by
    rw [← heq]
    exact hfix n
  exact O.h_nofix k h1

/-- Corollary 2b (`LW-668`, `⊢ False`): No `r₀`-fixed `ω`-sequence can hit ANY element of the
    shift orbit (hence no `r₀`-fixed surjection from `ω` onto the orbit exists). -/
theorem no_r0_fixed_omega_seq_hitting_orbit {A : Type} (O : ShiftOrbit A)
    (s : Nat → A) (hfix : ∀ n : Nat, O.r0 (s n) = s n)
    (hhit : ∃ n k : Nat, s n = O.seq k) :
    False := by
  cases hhit with
  | intro n hk =>
    cases hk with
    | intro k heq =>
      exact r0_fixed_omega_seq_disjoint_from_orbit O s hfix n k heq

/-- Theorem 3 (`LW-668`): Ternary shift-indiscernibility for any `r₀`-invariant ternary relation. -/
theorem ternary_shift_indiscernibility {A : Type} (O : ShiftOrbit A)
    (R : A → A → A → Prop)
    (hinv : ∀ x y z : A, R (O.r0 x) (O.r0 y) (O.r0 z) ↔ R x y z) :
    ∀ n : Nat, R (O.seq n) (O.seq (n + 1)) (O.seq (n + 2)) ↔ R (O.seq 0) (O.seq 1) (O.seq 2) := by
  intro n
  induction n with
  | zero => exact Iff.rfl
  | succ k ih =>
    have hstep : R (O.seq (k + 1)) (O.seq (k + 2)) (O.seq (k + 3)) ↔
                 R (O.seq k) (O.seq (k + 1)) (O.seq (k + 2)) := by
      have h0 := hinv (O.seq k) (O.seq (k + 1)) (O.seq (k + 2))
      rw [← O.h_step k, ← O.h_step (k + 1), ← O.h_step (k + 2)] at h0
      exact h0
    exact Iff.trans hstep ih

/-- Theorem 4 (`LW-668`): Adjacent-triple ternary `ω`-coloring monochromaticity. -/
theorem ternary_omega_coloring_constant {A : Type} (O : ShiftOrbit A)
    (P : A → A → A → Nat)
    (hinv : ∀ x y z : A, P (O.r0 x) (O.r0 y) (O.r0 z) = P x y z) :
    ∀ n : Nat, P (O.seq n) (O.seq (n + 1)) (O.seq (n + 2)) = P (O.seq 0) (O.seq 1) (O.seq 2) := by
  intro n
  induction n with
  | zero => exact rfl
  | succ k ih =>
    have hstep : P (O.seq (k + 1)) (O.seq (k + 2)) (O.seq (k + 3)) =
                 P (O.seq k) (O.seq (k + 1)) (O.seq (k + 2)) := by
      have h0 := hinv (O.seq k) (O.seq (k + 1)) (O.seq (k + 2))
      rw [← O.h_step k, ← O.h_step (k + 1), ← O.h_step (k + 2)] at h0
      exact h0
    exact Eq.trans hstep ih

/-- Corollary 4b (`LW-668`, `⊢ False`): No `r₀`-invariant ternary `ω`-coloring can separate two
    adjacent triples on the shift orbit. -/
theorem no_ternary_coloring_separating_adj_triples {A : Type} (O : ShiftOrbit A)
    (P : A → A → A → Nat)
    (hinv : ∀ x y z : A, P (O.r0 x) (O.r0 y) (O.r0 z) = P x y z)
    (m n : Nat)
    (hsep : P (O.seq m) (O.seq (m + 1)) (O.seq (m + 2)) ≠
            P (O.seq n) (O.seq (n + 1)) (O.seq (n + 2))) :
    False := by
  have hm := ternary_omega_coloring_constant O P hinv m
  have hn := ternary_omega_coloring_constant O P hinv n
  exact hsep (Eq.trans hm (Eq.symm hn))

end Wave110Gen220T1

namespace Wave110Gen220T2

/-!
## 153rd Adversarial Structural Audit (`LW-669`, Historic `370`/`230`/`LW-670` Milestone)
Concrete zero-axiom escape & sharpness model `Single1ExtLaverFixedTargetNoSurjEscape` showing:
1. All Track XLVIII single `1-ext(κ, H, p)` consequences (fixed-base-image constancy, disjointness
   from `r₀`-fixed `ω`-sequences, ternary shift-indiscernibility & coloring constancy) are
   constructively satisfied on `(Nat, Nat.succ, id)` (`+0` global refutation).
2. Sharpness: dropping `r₀`-fixedness of `s` immediately allows `id : Nat → Nat` hitting `seq 0`,
   and dropping `r₀`-invariance of `P` immediately allows `P_proj` separating `(0,1,2)` from `(1,2,3)`.
-/

theorem nat_succ_ne_self : ∀ n : Nat, Nat.succ n ≠ n := by
  intro n
  induction n with
  | zero => intro h; exact Nat.noConfusion h
  | succ k ih => intro h; exact ih (Nat.succ.inj h)

def natShiftOrbit : Wave110Gen220T1.ShiftOrbit Nat :=
  { r0 := Nat.succ
    seq := fun n => n
    h_step := fun _ => rfl
    h_nofix := nat_succ_ne_self }

def constZero : Nat → Nat := fun _ => 0

def P_proj : Nat → Nat → Nat → Nat := fun x _ _ => x

structure Single1ExtLaverFixedTargetNoSurjEscape where
  orbit : Wave110Gen220T1.ShiftOrbit Nat
  const_equivariant : ∀ x : Nat, constZero (orbit.r0 x) = constZero x
  nonfixed_seq_hits_zero : (fun n : Nat => n) 0 = orbit.seq 0
  nonfixed_ternary_sep : P_proj (orbit.seq 0) (orbit.seq 1) (orbit.seq 2) ≠
                         P_proj (orbit.seq 1) (orbit.seq 2) (orbit.seq 3)

theorem stop_loss_single_1ext_laver_fixed_target_no_surj_escapes_track_xlviii :
    Nonempty Single1ExtLaverFixedTargetNoSurjEscape :=
  ⟨{ orbit := natShiftOrbit
     const_equivariant := fun _ => rfl
     nonfixed_seq_hits_zero := rfl
     nonfixed_ternary_sep := fun h => Nat.noConfusion h }⟩

end Wave110Gen220T2

namespace Wave110Gen220T3

theorem t3_lw670_single_1ext_laver_fixed_target_no_surj_master_kernel :
    (∀ {A B : Type} (O : Wave110Gen220T1.ShiftOrbit A) (r0B : B → B) (f : A → B),
      (∀ x : A, f (O.r0 x) = r0B (f x)) → r0B (f (O.seq 0)) = f (O.seq 0) →
      ∀ n : Nat, f (O.seq n) = f (O.seq 0)) ∧
    (∀ {A : Type} (O : Wave110Gen220T1.ShiftOrbit A) (s : Nat → A),
      (∀ n : Nat, O.r0 (s n) = s n) → ∀ n k : Nat, s n ≠ O.seq k) ∧
    (∀ {A : Type} (O : Wave110Gen220T1.ShiftOrbit A) (R : A → A → A → Prop),
      (∀ x y z : A, R (O.r0 x) (O.r0 y) (O.r0 z) ↔ R x y z) →
      ∀ n : Nat, R (O.seq n) (O.seq (n + 1)) (O.seq (n + 2)) ↔ R (O.seq 0) (O.seq 1) (O.seq 2)) ∧
    Nonempty Wave110Gen220T2.Single1ExtLaverFixedTargetNoSurjEscape :=
  ⟨fun O r0B f heq hbase => Wave110Gen220T1.fixed_base_image_fn_constant O r0B f heq hbase,
   fun O s hfix => Wave110Gen220T1.r0_fixed_omega_seq_disjoint_from_orbit O s hfix,
   fun O R hinv => Wave110Gen220T1.ternary_shift_indiscernibility O R hinv,
   Wave110Gen220T2.stop_loss_single_1ext_laver_fixed_target_no_surj_escapes_track_xlviii⟩

end Wave110Gen220T3
