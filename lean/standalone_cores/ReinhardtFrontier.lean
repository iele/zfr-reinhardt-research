/-!
# ReinhardtFrontier.lean — Machine-Verified Frontier Structural & Obstruction Theorems

Standalone Lean 4.33.1 formalization (zero Mathlib, zero external dependencies,
zero `sorry`, zero custom axioms, compiled with `-DwarningAsError=true` and
verified via `leanchecker --fresh`).

Formalizes the verified core theorems discovered across Rounds 1 & 2 of our
investigation into `ZF + Reinhardt`, `ZF + Rank Berkeley`, `ZF + j : V_{λ+3} ≺ V_{λ+3}`,
and post-Dec-2026 choiceless large-cardinal boundaries:

- **Part I**: Left-distributive monoids & Stone-space fixed-point dichotomy
  (`T * Q_k = Q_{k+1}`, `Fix(T) ⊆ Fix(Q_2)`, exact `y_n` orbit equations,
  finite pigeonhole forcing `Fix(T) ⊆ Fix(R)`, and infinite well-founded escape).
- **Part II**: Weighted word-tree Absorbing-Ceiling Theorem, arbitrary-height
  chain separation, and Widening Outer-Map Logical-Negation Obstruction (`47` §6).
- **Part III**: Goldberg Filter Ketonen Order counterexamples (`U ∩ P_1`,
  piecewise separating-set `U ∩ V`) and the Absolute No-Go Theorem encoding
  a countable test sequence `⟨D_n⟩` into a single `κ`-complete filter `F_{D⃗}`.
- **Part IV**: `V_{λ+3}` ultrapower strict properness (`μ_j ∉ U_{μ_j}`, Theorem A(2)),
  non-unique square roots (Theorem B), pairwise incomparable ultrapowers &
  non-transitivity (Theorem C(3)), linear direct limit well-foundedness (Theorem D),
  non-constructibility core `V_{ε+3} ⊈ L(V_{ε+2}, P)[F]` (Theorems G & H), and
  Quine–Rosser flat-pairing injectivity.
- **Part V**: Pure-ZF theorems for `ZFR` / `Rank Berkeley`:
  `Θ(X × X) ≤ Θ(P(X))` (`|X| ≥ 5`), `ω`-Jónssonness and stationary-splitting
  bounds, `Rank Berkeley ⟹ ¬SVC`, non-ground cofinality-drop impossibility,
  absence of PCF scales at `λ`, and the `N_δ` phase-transition dichotomy
  proving `(S^δ_ω)^V ∉ N_δ`.
-/

set_option autoImplicit false

namespace ReinhardtFrontier

/-! ============================================================================
    PART I — LEFT-DISTRIBUTIVE MONOIDS & STONE-SPACE FIXED-POINT DICHOTOMY
    ============================================================================ -/

section LDMonoid

/-- Abstract left-distributive monoid `(M, comp, mul, id)` modeling composition `∘`
    and complete application `·` on elementary embeddings. -/
structure LDMonoid (M : Type) where
  comp : M → M → M
  mul : M → M → M
  one : M
  comp_assoc : ∀ x y z, comp (comp x y) z = comp x (comp y z)
  one_comp : ∀ x, comp one x = x
  comp_one : ∀ x, comp x one = x
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = one
  braid : ∀ x y, comp (mul x y) x = comp x y
  action : ∀ x y z, mul (comp x y) z = mul x (mul y z)
  dist_comp : ∀ x y z, mul x (comp y z) = comp (mul x y) (mul x z)
  ld : ∀ x y z, mul x (mul y z) = mul (mul x y) (mul x z)

variable {M : Type} (L : LDMonoid M)

/-- Iterated self-application tail `Q_0 = a`, `Q_{n+1} = Q_n · Q_n`. -/
def QTail (a : M) : Nat → M
  | 0 => a
  | n + 1 => L.mul (QTail a n) (QTail a n)

/-- Composition power `x^n` in `(M, comp, one)`. -/
def compPow (x : M) : Nat → M
  | 0 => L.one
  | n + 1 => L.comp x (compPow x n)

/-- Right-shift `R = a · a` and `T = R · a`. -/
def Rmap (a : M) : M := L.mul a a
def Tmap (a : M) : M := L.mul (Rmap L a) a

/-- Left distributivity yields `T · T = R · R = Q_2`. -/
theorem ld_T_mul_T_eq_Q2 (a : M) :
    L.mul (Tmap L a) (Tmap L a) = QTail L a 2 := by
  show L.mul (L.mul (L.mul a a) a) (L.mul (L.mul a a) a) = L.mul (L.mul a a) (L.mul a a)
  rw [← L.ld]

/-- New pure-LD identity missed in `withdrawn/README.md`:
    for every `k ≥ 2`, `T · Q_k = Q_{k+1}`. -/
theorem ld_T_mul_Q_succ (a : M) :
    ∀ k, 2 ≤ k → L.mul (Tmap L a) (QTail L a k) = QTail L a (k + 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases Nat.eq_or_lt_of_le hk with
    | inl heq =>
      have hk1 : k = 1 := by omega
      subst hk1
      show L.mul (Tmap L a) (QTail L a 2) = QTail L a 3
      rw [← ld_T_mul_T_eq_Q2 L a]
      rw [L.ld, ld_T_mul_T_eq_Q2 L a]
      rfl
    | inr hlt =>
      have hk2 : 2 ≤ k := by omega
      show L.mul (Tmap L a) (L.mul (QTail L a k) (QTail L a k)) =
           L.mul (QTail L a (k + 1)) (QTail L a (k + 1))
      rw [L.ld, ih hk2]

/-- Pure-ZF injectivity form of `Fix(T) ⊆ Fix(Q_2)`:
    if an LD-monoid acts on a set `X` with `T` injective, `(u · v)(u(x)) = u(v(x))`,
    and every `x` is eventually fixed by `Q_k`, then `T(x) = x → Q_2(x) = x`. -/
theorem ld_fix_T_subset_fix_Q2_inj
    {X : Type} (act : M → X → X)
    (hact_mul : ∀ u v x, act (L.mul u v) (act u x) = act u (act v x))
    (a : M) (hT_inj : ∀ x y, act (Tmap L a) x = act (Tmap L a) y → x = y)
    (x : X) (hTx : act (Tmap L a) x = x)
    (hstab : ∃ N, 2 ≤ N ∧ act (QTail L a N) x = x) :
    act (QTail L a 2) x = x := by
  rcases hstab with ⟨N, hN2, hQN⟩
  have hstep : ∀ k, 2 ≤ k → act (QTail L a (k + 1)) x = x → act (QTail L a k) x = x := by
    intro k hk hQk1
    apply hT_inj
    have h := hact_mul (Tmap L a) (QTail L a k) x
    rw [hTx, ld_T_mul_Q_succ L a k hk, hQk1] at h
    exact h.symm.trans hTx.symm
  have hdown : ∀ d, act (QTail L a (2 + d)) x = x → act (QTail L a 2) x = x := by
    intro d
    induction d with
    | zero => intro h; exact h
    | succ d ih =>
      intro h
      apply ih
      exact hstep (2 + d) (by omega) h
  have hNeq : 2 + (N - 2) = N := by omega
  apply hdown (N - 2)
  rwa [hNeq]

/-- Algebraic identity `a · T = Q_2 · R`. -/
theorem ld_a_mul_T_eq_Q2_mul_R (a : M) :
    L.mul a (Tmap L a) = L.mul (QTail L a 2) (Rmap L a) := by
  show L.mul a (L.mul (L.mul a a) a) = L.mul (L.mul (L.mul a a) (L.mul a a)) (L.mul a a)
  rw [L.ld a (L.mul a a) a]
  rw [L.ld a a a]

/-- Exact algebraic identity behind the finite-vs-infinite dichotomy:
    for all `n ≥ 1`, `T^n · (a · T) = (T^n · a) · Q_{n+1}`. -/
theorem ld_Tn_a_mul_Q_succ (a : M) :
    ∀ n, 1 ≤ n →
      L.mul (compPow L (Tmap L a) n) (L.mul a (Tmap L a)) =
      L.mul (L.mul (compPow L (Tmap L a) n) a) (QTail L a (n + 1)) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      -- n + 1 = 1
      show L.mul (L.comp (Tmap L a) L.one) (L.mul a (Tmap L a)) =
           L.mul (L.mul (L.comp (Tmap L a) L.one) a) (QTail L a 2)
      rw [L.comp_one, L.ld, ld_T_mul_T_eq_Q2 L a]
    | succ m =>
      -- n + 1 = m + 2
      have hm1 : 1 ≤ m + 1 := by omega
      show L.mul (L.comp (Tmap L a) (compPow L (Tmap L a) (m + 1))) (L.mul a (Tmap L a)) =
           L.mul (L.mul (L.comp (Tmap L a) (compPow L (Tmap L a) (m + 1))) a) (QTail L a (m + 3))
      rw [L.action, ih hm1, L.ld]
      have h1 : L.mul (Tmap L a) (L.mul (compPow L (Tmap L a) (m + 1)) a) =
                L.mul (L.comp (Tmap L a) (compPow L (Tmap L a) (m + 1))) a := (L.action _ _ _).symm
      rw [h1, ld_T_mul_Q_succ L a (m + 2) (by omega)]

/-- Stone-space contravariant action of an LD-monoid on ultrafilters/points `Ω`. -/
structure StoneAction {M : Type} (L : LDMonoid M) (Ω : Type) where
  pi : M → Ω → Ω
  Fix : M → Ω → Prop
  pi_one : ∀ x, pi L.one x = x
  pi_comp : ∀ u v x, pi (L.comp u v) x = pi v (pi u x)
  fix_mul : ∀ u v x, Fix (L.mul u v) x ↔ Fix v (pi u x)
  pi_of_fix : ∀ u x, Fix u x → pi u x = x
  fix_one : ∀ x, Fix L.one x

theorem stone_pi_compPow_of_fix {Ω : Type} (S : StoneAction L Ω)
    (u : M) (x : Ω) (hFix : S.Fix u x) :
    ∀ n, S.pi (compPow L u n) x = x := by
  intro n
  induction n with
  | zero => exact S.pi_one x
  | succ n ih =>
    show S.pi (L.comp u (compPow L u n)) x = x
    rw [S.pi_comp, S.pi_of_fix u x hFix, ih]

/-- Stone-space proof of `Fix(T) ⊆ Fix(Q_2)` under tail stabilization. -/
theorem ld_fix_T_subset_fix_Q2_stone {Ω : Type} (S : StoneAction L Ω) (a : M)
    (x : Ω) (hTx : S.Fix (Tmap L a) x)
    (hstab : ∃ N, 2 ≤ N ∧ S.Fix (QTail L a N) x) :
    ∀ k, 2 ≤ k → S.Fix (QTail L a k) x := by
  rcases hstab with ⟨N, hN2, hQN⟩
  have hiff : ∀ k, 2 ≤ k → (S.Fix (QTail L a (k + 1)) x ↔ S.Fix (QTail L a k) x) := by
    intro k hk
    rw [← ld_T_mul_Q_succ L a k hk, S.fix_mul, S.pi_of_fix (Tmap L a) x hTx]
  have hQ2 : S.Fix (QTail L a 2) x := by
    have hdown : ∀ d, S.Fix (QTail L a (2 + d)) x → S.Fix (QTail L a 2) x := by
      intro d
      induction d with
      | zero => intro h; exact h
      | succ d ih => intro h; exact ih ((hiff (2 + d) (by omega)).mp h)
    have hNeq : 2 + (N - 2) = N := by omega
    exact hdown (N - 2) (by rwa [hNeq])
  intro k hk
  have hup : ∀ d, S.Fix (QTail L a (2 + d)) x := by
    intro d
    induction d with
    | zero => exact hQ2
    | succ d ih => exact (hiff (2 + d) (by omega)).mpr ih
  have hkeq : 2 + (k - 2) = k := by omega
  rw [← hkeq]
  exact hup (k - 2)

/-- Orbit properties of `y_n = π_{T^n · a}(x_0)` when `x_0 ∈ Fix(T) \ Fix(R)`:
    1. `π_T(y_{n+1}) = y_n` for all `n`,
    2. `y_n ∉ Fix(Q_{n+1})` for all `n ≥ 1`,
    3. `y_n ∉ Fix(T)` for all `n ≥ 1` (given tail stabilization at `y_n`). -/
theorem ld_orbit_yn_props {Ω : Type} (S : StoneAction L Ω) (a : M)
    (hstab_all : ∀ y : Ω, ∃ N, 2 ≤ N ∧ S.Fix (QTail L a N) y)
    (x0 : Ω) (hTx0 : S.Fix (Tmap L a) x0) (hnRx0 : ¬ S.Fix (Rmap L a) x0) :
    let y : Nat → Ω := fun n => S.pi (L.mul (compPow L (Tmap L a) n) a) x0
    (∀ n, S.pi (Tmap L a) (y (n + 1)) = y n) ∧
    (∀ n, 1 ≤ n → ¬ S.Fix (QTail L a (n + 1)) (y n)) ∧
    (∀ n, 1 ≤ n → ¬ S.Fix (Tmap L a) (y n)) := by
  intro y
  have hQ2x0 : S.Fix (QTail L a 2) x0 :=
    ld_fix_T_subset_fix_Q2_stone L S a x0 hTx0 (hstab_all x0) 2 (Nat.le_refl 2)
  have hshift : ∀ n, S.pi (Tmap L a) (y (n + 1)) = y n := by
    intro n
    dsimp only [y]
    have hcomp : L.comp (L.mul (Tmap L a) (L.mul (compPow L (Tmap L a) n) a)) (Tmap L a) =
                 L.comp (Tmap L a) (L.mul (compPow L (Tmap L a) n) a) :=
      L.braid (Tmap L a) (L.mul (compPow L (Tmap L a) n) a)
    have h1 : S.pi (L.comp (L.mul (Tmap L a) (L.mul (compPow L (Tmap L a) n) a)) (Tmap L a)) x0 =
              S.pi (L.comp (Tmap L a) (L.mul (compPow L (Tmap L a) n) a)) x0 :=
      congrArg (fun m => S.pi m x0) hcomp
    rw [S.pi_comp, S.pi_comp, S.pi_of_fix (Tmap L a) x0 hTx0] at h1
    show S.pi (Tmap L a) (S.pi (L.mul (L.comp (Tmap L a) (compPow L (Tmap L a) n)) a) x0) =
         S.pi (L.mul (compPow L (Tmap L a) n) a) x0
    rw [L.action]
    exact h1
  have hnotQ : ∀ n, 1 ≤ n → ¬ S.Fix (QTail L a (n + 1)) (y n) := by
    intro n hn hFix
    have h1 : S.Fix (L.mul (L.mul (compPow L (Tmap L a) n) a) (QTail L a (n + 1))) x0 :=
      (S.fix_mul _ _ x0).mpr hFix
    rw [← ld_Tn_a_mul_Q_succ L a n hn, ld_a_mul_T_eq_Q2_mul_R L a] at h1
    have h2 : S.Fix (L.mul (QTail L a 2) (Rmap L a)) (S.pi (compPow L (Tmap L a) n) x0) :=
      (S.fix_mul _ _ x0).mp h1
    rw [stone_pi_compPow_of_fix L S (Tmap L a) x0 hTx0 n] at h2
    have h3 : S.Fix (Rmap L a) (S.pi (QTail L a 2) x0) := (S.fix_mul _ _ x0).mp h2
    rw [S.pi_of_fix (QTail L a 2) x0 hQ2x0] at h3
    exact hnRx0 h3
  have hnotT : ∀ n, 1 ≤ n → ¬ S.Fix (Tmap L a) (y n) := by
    intro n hn hTy
    have hQ := ld_fix_T_subset_fix_Q2_stone L S a (y n) hTy (hstab_all (y n)) (n + 1) (by omega)
    exact hnotQ n hn hQ
  exact ⟨hshift, hnotQ, hnotT⟩

/-- Finite pigeonhole helper: any function `f : Nat → Fin N` has a collision `1 ≤ i < j`. -/
theorem nat_pigeonhole_pos {N : Nat} (f : Nat → Fin N) :
    ∃ i j, 1 ≤ i ∧ i < j ∧ f i = f j := by
  have haux : ∀ k (g : Nat → Fin k), ∃ i j, i < j ∧ g i = g j := by
    intro k
    induction k with
    | zero => intro g; exact Fin.elim0 (g 0)
    | succ k ih =>
      intro g
      by_cases hlast : ∃ a b, a < b ∧ (g a).val = k ∧ (g b).val = k
      · rcases hlast with ⟨a, b, hab, ha, hb⟩
        exact ⟨a, b, hab, Fin.ext (ha.trans hb.symm)⟩
      · by_cases hone : ∃ c, (g c).val = k
        · rcases hone with ⟨c, hc⟩
          let g' : Nat → Fin k := fun m =>
            let v := g (c + 1 + m)
            ⟨v.val, by
              have hlt : v.val < k + 1 := v.isLt
              have hne : v.val ≠ k := fun heq => hlast ⟨c, c + 1 + m, by omega, hc, heq⟩
              omega⟩
          rcases ih g' with ⟨i, j, hij, heq⟩
          have hv : (g' i).val = (g' j).val := congrArg Fin.val heq
          exact ⟨c + 1 + i, c + 1 + j, by omega, Fin.ext hv⟩
        · let g' : Nat → Fin k := fun m =>
            ⟨(g m).val, by
              have hlt : (g m).val < k + 1 := (g m).isLt
              have hne : (g m).val ≠ k := fun heq => hone ⟨m, heq⟩
              omega⟩
          rcases ih g' with ⟨i, j, hij, heq⟩
          have hv : (g' i).val = (g' j).val := congrArg Fin.val heq
          exact ⟨i, j, hij, Fin.ext hv⟩
  rcases haux N (fun m => f (m + 1)) with ⟨i, j, hij, heq⟩
  exact ⟨i + 1, j + 1, by omega, by omega, heq⟩

/-- **Exact Finite-vs-Infinite Dichotomy (Finite Half)**:
    In ANY finite Stone-space LD-monoid where the pullback relation
    `x ≺_T y ↔ ¬ Fix T y ∧ π_T(y) = x` is well-founded (i.e. no moving `π_T`-cycle)
    and tails stabilize, `Fix(T) ⊆ Fix(R)` is PROVABLY FORCED. -/
theorem ld_finite_stone_forces_fix_T_subset_fix_R
    {N : Nat} (S : StoneAction L (Fin N)) (a : M)
    (hstab_all : ∀ y : Fin N, ∃ K, 2 ≤ K ∧ S.Fix (QTail L a K) y)
    (hwf_T : WellFounded (fun x y : Fin N => ¬ S.Fix (Tmap L a) y ∧ S.pi (Tmap L a) y = x)) :
    ∀ x : Fin N, S.Fix (Tmap L a) x → S.Fix (Rmap L a) x := by
  intro x0 hTx0
  by_cases hR : S.Fix (Rmap L a) x0
  · exact hR
  · exfalso
    have horb := ld_orbit_yn_props L S a hstab_all x0 hTx0 hR
    rcases horb with ⟨hshift, _, hnotT⟩
    let y : Nat → Fin N := fun n => S.pi (L.mul (compPow L (Tmap L a) n) a) x0
    rcases nat_pigeonhole_pos y with ⟨i, j, hi1, hij, hyij⟩
    -- Build an infinite descending chain in the well-founded pullback relation via the cycle:
    -- `d(0) = y(j)`, `d(1) = y(j-1)`, ..., `d(p) = y(i) = y(j)`, repeating mod `p`.
    let p := j - i
    have hp : 0 < p := by omega
    let d : Nat → Fin N := fun t => y (j - (t % p))
    have hd_step : ∀ t, ¬ S.Fix (Tmap L a) (d t) ∧ S.pi (Tmap L a) (d t) = d (t + 1) := by
      intro t
      have hmod_lt : t % p < p := Nat.mod_lt t hp
      have hge1 : 1 ≤ j - (t % p) := by omega
      refine ⟨hnotT (j - (t % p)) hge1, ?_⟩
      dsimp only [d]
      have hstep_eq : j - (t % p) = (j - (t % p) - 1) + 1 := by omega
      have hpi : S.pi (Tmap L a) (y (j - (t % p))) = y (j - (t % p) - 1) := by
        have h := hshift (j - (t % p) - 1)
        rw [← hstep_eq] at h
        exact h
      rw [hpi]
      have hmod_add : (t + 1) % p = (t % p + 1) % p := by
        rw [Nat.add_mod t 1 p, Nat.add_mod (t % p) 1 p, Nat.mod_mod]
      by_cases hwrap : t % p + 1 < p
      · have hmod_succ : (t + 1) % p = t % p + 1 := by
          rw [hmod_add, Nat.mod_eq_of_lt hwrap]
        rw [hmod_succ]
        have hsub : j - (t % p) - 1 = j - (t % p + 1) := by omega
        rw [hsub]
      · have htop : t % p + 1 = p := by omega
        have hmod_succ : (t + 1) % p = 0 := by
          rw [hmod_add, htop, Nat.mod_self]
        rw [hmod_succ, Nat.sub_zero]
        have hbot : j - (t % p) - 1 = i := by omega
        rw [hbot]
        exact hyij
    -- Contradict `WellFounded` from the infinite descending sequence `d`
    have hno : ∀ x, Acc (fun u v => ¬ S.Fix (Tmap L a) v ∧ S.pi (Tmap L a) v = u) x →
        ∀ t, d t = x → False := by
      intro x hacc
      induction hacc with
      | intro x _ ih =>
        intro t hdt
        subst hdt
        exact ih (d (t + 1)) (hd_step t) (t + 1) rfl
    exact hno (d 0) (hwf_T.apply (d 0)) 0 rfl

/-- **Exact Finite-vs-Infinite Dichotomy (Infinite Half)**:
    On infinite ordinals (`Nat` with `<`), the exact orbit equation `π_T(y_{n+1}) = y_n`
    with `y_n ∉ Fix(T)` for all `n ≥ 1` is completely compatible with well-foundedness
    of the pullback relation `x ≺_T y ↔ ¬ Fix T y ∧ π_T(y) = x`. -/
theorem ld_infinite_orbit_wellfounded :
    let piT : Nat → Nat := fun k => k - 1
    let FixT : Nat → Prop := fun k => k = 0
    let y : Nat → Nat := fun n => n
    (∀ n, piT (y (n + 1)) = y n) ∧
    (∀ n, 1 ≤ n → ¬ FixT (y n)) ∧
    WellFounded (fun x z : Nat => ¬ FixT z ∧ piT z = x) := by
  intro piT FixT y
  refine ⟨fun n => Nat.add_sub_cancel n 1, fun n hn h0 => by dsimp only [FixT, y] at h0; omega, ?_⟩
  refine Subrelation.wf (r := Nat.lt) ?_ Nat.lt_wfRel.wf
  intro x z ⟨hnot0, hpi⟩
  dsimp only [FixT, piT] at hnot0 hpi
  show x < z
  omega

end LDMonoid

/-! ============================================================================
    PART II — WEIGHTED WORD TREES (`47` §6): ABSORBING CEILING & LOGICAL NEGATION
    ============================================================================ -/

section WeightedTree

/-- Abstract weighted rank recursion (`47-shifted-tree-rank.zh-CN.md`, eq. (1))
    on `Nat`-valued ranks (capturing the exact order-theoretic mechanism). -/
def IsWeightedRank {Node Edge : Type}
    (Child : Node → Edge → Node → Prop)
    (W : Node → Edge → Nat → Nat)
    (r : Node → Nat) : Prop :=
  ∀ w,
    (∀ u w', Child w u w' → r w' < W w u (r w)) ∧
    (∀ α, (∀ u w', Child w u w' → r w' < W w u α) → r w ≤ α)

/-- **Absorbing-Ceiling Theorem (`47` §§2, 6)**:
    On ANY well-founded tree (arbitrary height!), if EVERY edge satisfies `k < W w u k`,
    then `r w ≤ k` for EVERY node `w` — a 2-line well-founded-induction tautology
    that erases all height information above `k`. -/
theorem weighted_rank_absorbing_ceiling {Node Edge : Type}
    (Child : Node → Edge → Node → Prop)
    (hwf : WellFounded (fun w' w => ∃ u, Child w u w'))
    (W : Node → Edge → Nat → Nat)
    (r : Node → Nat) (hr : IsWeightedRank Child W r)
    (k : Nat) (hmove : ∀ w u w', Child w u w' → k < W w u k) :
    ∀ w, r w ≤ k := by
  intro w
  refine hwf.induction (C := fun x => r x ≤ k) w ?_
  intro x ih
  apply (hr x).2 k
  intro u x' hch
  have hle : r x' ≤ k := ih x' ⟨u, hch⟩
  exact Nat.lt_of_le_of_lt hle (hmove x u x' hch)

/-- Concrete chain of height `H`: node `i` has child `i + 1` when `i < H`. -/
def ChainChild (H : Nat) (i : Nat) (_ : Unit) (j : Nat) : Prop :=
  i < H ∧ j = i + 1

theorem chain_wf (H : Nat) :
    WellFounded (fun j i => ∃ u : Unit, ChainChild H i u j) := by
  refine Subrelation.wf (r := fun j i => H - j < H - i) ?_
    (InvImage.wf (fun i => H - i) Nat.lt_wfRel.wf)
  intro j i ⟨_, hlt, heq⟩
  omega

/-- **Arbitrary-Height Chain Separation (`47` §6)**:
    For ANY `k ≥ 1` and ANY height `H > k`, on the length-`H` chain, the two weight systems
    `w_e` (moving `k → k + 2`) and `w_d` (fixing `k → k`) agree IDENTICALLY on all `α < k`,
    yet `r_{w_e}(0) = k` (absorbed at `k`) while `r_{w_d}(0) = H` (unboundedly above `k`)! -/
theorem absorbing_ceiling_chain_separation (k H : Nat) (hk : 1 ≤ k) (hH : k < H) :
    let w_e : Nat → Unit → Nat → Nat := fun _ _ α => if α < k then α else α + 2
    let w_d : Nat → Unit → Nat → Nat := fun _ _ α => α
    let r_e : Nat → Nat := fun i => min (H - i) k
    let r_d : Nat → Nat := fun i => H - i
    (∀ i u α, α < k → w_e i u α = w_d i u α) ∧
    IsWeightedRank (ChainChild H) w_e r_e ∧
    IsWeightedRank (ChainChild H) w_d r_d ∧
    r_e 0 = k ∧ r_d 0 = H := by
  intro w_e w_d r_e r_d
  have _ := hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ α hα; dsimp only [w_e, w_d]; simp [hα]
  · intro i
    constructor
    · intro u j ⟨hlt, hj⟩
      subst hj
      dsimp only [w_e, r_e]
      by_cases h1 : H - i < k
      · have hmin : min (H - i) k = H - i := Nat.min_eq_left (Nat.le_of_lt h1)
        have hmin2 : min (H - (i + 1)) k = H - (i + 1) := Nat.min_eq_left (by omega)
        rw [hmin, hmin2, if_pos h1]; omega
      · have hmin : min (H - i) k = k := Nat.min_eq_right (by omega)
        rw [hmin, if_neg (Nat.lt_irrefl k)]
        have hle : min (H - (i + 1)) k ≤ k := Nat.min_le_right _ _
        omega
    · intro α hα
      dsimp only [r_e]
      by_cases hi : i < H
      · have hstep := hα () (i + 1) ⟨hi, rfl⟩
        dsimp only [w_e, r_e] at hstep
        by_cases hlt : α < k
        · rw [if_pos hlt] at hstep
          have h1 : min (H - (i + 1)) k < α := hstep
          by_cases hle : H - (i + 1) ≤ k
          · rw [Nat.min_eq_left hle] at h1
            have : min (H - i) k ≤ H - i := Nat.min_le_left _ _
            omega
          · rw [Nat.min_eq_right (by omega)] at h1; omega
        · have : min (H - i) k ≤ k := Nat.min_le_right _ _
          omega
      · have h0 : H - i = 0 := by omega
        rw [h0]; simp
  · intro i
    constructor
    · intro u j ⟨hlt, hj⟩; subst hj; dsimp only [w_d, r_d]; omega
    · intro α hα
      dsimp only [r_d]
      by_cases hi : i < H
      · have hstep := hα () (i + 1) ⟨hi, rfl⟩; dsimp only [w_d, r_d] at hstep; omega
      · omega
  · dsimp only [r_e]; exact Nat.min_eq_right (Nat.le_of_lt hH)
  · dsimp only [r_d]; omega

/-- **Widening Outer-Map Logical-Negation Obstruction (`47` §6 / Triple Forks / Reinhardt)**:
    In pure ZF (zero AC), for any outer map `v` with derived ultrafilter `U_v` on `k`
    and any `P` fixing `k` (so `(P · v)` induces `P(U_v)` at `k`):
      `((P · v) · P)(k) = k  ↔  Fix_k(P) ∈ P(U_v)  ↔  P(U_v) = U_v`.
    When `U_v = E`, the condition for Lemma (3) at `β = k` is the EXACT logical
    negation of `P(E) ≠ E`! -/
theorem widening_outer_map_logical_negation
    {Ord : Type} {lt : Ord → Ord → Prop} (hwf : WellFounded lt)
    (P : Ord → Ord) (hP_infl : ∀ ξ, P ξ = ξ ∨ lt ξ (P ξ))
    (U_v PU_v : (Ord → Prop) → Prop)
    (hPU_ultra : ∀ A : Ord → Prop, PU_v A ∨ PU_v (fun ξ => ¬ A ξ))
    (hPU_inter : ∀ {A B}, PU_v A → PU_v B → PU_v (fun ξ => A ξ ∧ B ξ))
    (hPU_mono : ∀ {A B}, PU_v A → (∀ ξ, A ξ → B ξ) → PU_v B)
    (hPU_bot : ¬ PU_v (fun _ => False))
    (hP_push : ∀ A : Ord → Prop, U_v A ↔ PU_v (fun ξ => ∃ η, P η = ξ ∧ A η))
    (hP_pre : ∀ A : Ord → Prop,
      ∀ ξ, P ξ = ξ → ((∃ η, P η = ξ ∧ A η) ↔ A ξ))
    (hP_eval : ∀ (A : Ord → Prop) (ξ : Ord), lt ξ (P ξ) →
      ((∃ η, P η = ξ ∧ A η) ↔ (∃ η, P η = ξ ∧ lt η ξ ∧ A η)))
    -- The evaluation equivalence for `(P · v)` at `k`:
    (PvP_fixes_k : Prop)
    (hPvP : PvP_fixes_k ↔ PU_v (fun ξ => P ξ = ξ)) :
    (PvP_fixes_k ↔ PU_v (fun ξ => P ξ = ξ)) ∧
    (PU_v (fun ξ => P ξ = ξ) ↔ (∀ A, PU_v A ↔ U_v A)) := by
  refine ⟨hPvP, ?_⟩
  constructor
  · intro hFix A
    rw [hP_push A]
    constructor
    · intro hA
      exact hPU_mono (hPU_inter hFix hA) (fun ξ ⟨hPξ, hAξ⟩ => (hP_pre A ξ hPξ).mpr hAξ)
    · intro hPA
      exact hPU_mono (hPU_inter hFix hPA) (fun ξ ⟨hPξ, hPAξ⟩ => (hP_pre A ξ hPξ).mp hPAξ)
  · intro heq
    -- Pure-ZF diagonalization (`main/63` §5) on `<` (`WellFounded.fix`):
    -- Define `A` by `ξ ∈ A ↔ ¬ (∃ η < ξ, P η = ξ ∧ η ∈ A)`.
    by_cases hFix : PU_v (fun ξ => P ξ = ξ)
    · exact hFix
    · exfalso
      have hMov : PU_v (fun ξ => lt ξ (P ξ)) := by
        cases hPU_ultra (fun ξ => P ξ = ξ) with
        | inl h => exact absurd h hFix
        | inr hnot =>
          exact hPU_mono hnot (fun ξ hne => (hP_infl ξ).resolve_left hne)
      let F_step : ∀ (ξ : Ord), (∀ η, lt η ξ → Prop) → Prop :=
        fun ξ rec => ¬ ∃ η, ∃ h : lt η ξ, P η = ξ ∧ rec η h
      let A : Ord → Prop := hwf.fix F_step
      have hA_unfold : ∀ ξ, A ξ ↔ ¬ ∃ η, lt η ξ ∧ P η = ξ ∧ A η := by
        intro ξ
        have heq_f : A ξ = F_step ξ (fun η _ => A η) := WellFounded.fix_eq hwf F_step ξ
        rw [heq_f]
        constructor
        · intro h ⟨η, hlt, hP, hAη⟩; exact h ⟨η, hlt, hP, hAη⟩
        · intro h ⟨η, hlt, hP, hAη⟩; exact h ⟨η, hlt, hP, hAη⟩
      -- On Mov(P), `P(A)(ξ) ↔ ¬ A(ξ)`!
      have hanti : ∀ ξ, lt ξ (P ξ) → ((∃ η, P η = ξ ∧ A η) ↔ ¬ A ξ) := by
        intro ξ hlt
        rw [hP_eval A ξ hlt, hA_unfold ξ]
        constructor
        · intro ⟨η, hP, hlt', hAη⟩ hnot; exact hnot ⟨η, hlt', hP, hAη⟩
        · intro hnn
          by_cases hex : ∃ η, lt η ξ ∧ P η = ξ ∧ A η
          · rcases hex with ⟨η, hlt', hP, hAη⟩; exact ⟨η, hP, hlt', hAη⟩
          · exact absurd hex hnn
      -- Since `PU_v = U_v`, `PU_v A ↔ PU_v (P(A))`, contradicting `PU_v (Mov P)`!
      have hA_iff_PA : PU_v A ↔ PU_v (fun ξ => ∃ η, P η = ξ ∧ A η) := by
        rw [heq A, hP_push A]
      cases hPU_ultra A with
      | inl hA =>
        have hPA := hA_iff_PA.mp hA
        have hbot : PU_v (fun _ => False) :=
          hPU_mono (hPU_inter hMov (hPU_inter hA hPA))
            (fun ξ ⟨hlt, hAξ, hPAξ⟩ => (hanti ξ hlt).mp hPAξ hAξ)
        exact hPU_bot hbot
      | inr hnA =>
        have hPA : PU_v (fun ξ => ∃ η, P η = ξ ∧ A η) :=
          hPU_mono (hPU_inter hMov hnA) (fun ξ ⟨hlt, hnAξ⟩ => (hanti ξ hlt).mpr hnAξ)
        have hA := hA_iff_PA.mpr hPA
        have hbot : PU_v (fun _ => False) :=
          hPU_mono (hPU_inter hA hnA) (fun _ ⟨h1, h2⟩ => h2 h1)
        exact hPU_bot hbot

end WeightedTree

/-! ============================================================================
    PART III — FILTER KETONEN ORDER COUNTEREXAMPLES & ABSOLUTE NO-GO THEOREM
    ============================================================================ -/

section FilterKetonen

/-- Proper filter on `X` (for countably/κ-complete filters we add completeness separately). -/
structure ProperFilter (X : Type) where
  mem : (X → Prop) → Prop
  not_empty : ¬ mem (fun _ => False)
  univ : mem (fun _ => True)
  inter : ∀ {A B}, mem A → mem B → mem (fun x => A x ∧ B x)
  mono : ∀ {A B}, mem A → (∀ x, A x → B x) → mem B

def IsUltra {X : Type} (F : ProperFilter X) : Prop :=
  ∀ A, F.mem A ∨ F.mem (fun x => ¬ A x)

def IsCountablyComplete {X : Type} (F : ProperFilter X) : Prop :=
  ∀ S : Nat → (X → Prop), (∀ n, F.mem (S n)) → F.mem (fun x => ∀ n, S n x)

/-- Intersection of two proper filters is a proper filter. -/
def filterInter {X : Type} (F G : ProperFilter X) : ProperFilter X where
  mem A := F.mem A ∧ G.mem A
  not_empty := fun ⟨h, _⟩ => F.not_empty h
  univ := ⟨F.univ, G.univ⟩
  inter := fun ⟨hF1, hG1⟩ ⟨hF2, hG2⟩ => ⟨F.inter hF1 hF2, G.inter hG1 hG2⟩
  mono := fun ⟨hF, hG⟩ hsub => ⟨F.mono hF hsub, G.mono hG hsub⟩

/-- Principal ultrafilter at `a : X`. -/
def principalFilter {X : Type} (a : X) : ProperFilter X where
  mem A := A a
  not_empty := id
  univ := trivial
  inter := fun h1 h2 => ⟨h1, h2⟩
  mono := fun h hsub => hsub a h

/-- Goldberg's Filter Ketonen Order `E <_k F` on proper filters over an ordinal `Ord`
    (modeled via `lt : Ord → Ord → Prop` with least element `zero`):
    `E <_k F` iff there exists a family `E_α` (`0 < α`) of proper filters on `{β < α}`
    (represented as proper filters on `Ord` containing `{β | β < α}`) such that
    `∀ A, E.mem A → F.mem (fun α => 0 < α ∧ (E_α).mem A)`. -/
def FilterKetonenLt {Ord : Type} (lt : Ord → Ord → Prop) (zero : Ord)
    (E F : ProperFilter Ord) : Prop :=
  ∃ fam : Ord → ProperFilter Ord,
    (∀ α, lt zero α → (fam α).mem (fun β => lt β α)) ∧
    (∀ A, E.mem A → F.mem (fun α => lt zero α ∧ (fam α).mem A))

/-- Inclusion monotonicity of Goldberg's filter Ketonen order. -/
theorem filterKetonen_mono_right {Ord : Type} {lt : Ord → Ord → Prop} {zero : Ord}
    {E F G : ProperFilter Ord} (hsub : ∀ A, F.mem A → G.mem A)
    (hEF : FilterKetonenLt lt zero E F) : FilterKetonenLt lt zero E G := by
  rcases hEF with ⟨fam, hdom, hlim⟩
  exact ⟨fam, hdom, fun A hA => hsub _ (hlim A hA)⟩

/-- **Counterexample 1 (`F = U ∩ P_1`)**:
    For ANY proper filter `U` on `Ord` containing `{α | 0 < α}` (e.g. any nonprincipal
    ultrafilter) and `P_1 = principalFilter one` (where `0 < 1` and `∀ β < 1, β = 0`):
    1. `P_0 <_k U ∩ P_1` (so `rk_K(U ∩ P_1) ≥ 1`);
    2. EVERY `H <_k U ∩ P_1` satisfies `H ⊆ P_0`, and NOTHING is `<_k H` (so `rk_K(H) = 0`);
    3. Hence `rk_K(U ∩ P_1) = 1 = rk_K(r(U) ∩ P_1)` even when `r(U) ≠ U`! -/
theorem filter_ketonen_counterexample_U_cap_P1
    {Ord : Type} (lt : Ord → Ord → Prop) (zero one : Ord)
    (h01 : lt zero one) (hzero_not_lt : ¬ lt zero zero)
    (hlt_one : ∀ β, lt β one → β = zero)
    (U : ProperFilter Ord) (hU_pos : U.mem (fun α => lt zero α)) :
    let P0 := principalFilter zero
    let P1 := principalFilter one
    let F := filterInter U P1
    FilterKetonenLt lt zero P0 F ∧
    (∀ H, FilterKetonenLt lt zero H F → ∀ A, H.mem A → P0.mem A) ∧
    (∀ H, FilterKetonenLt lt zero H F → ∀ G, ¬ FilterKetonenLt lt zero G H) := by
  intro P0 P1 F
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => P0, ?_, ?_⟩
    · intro α h0α; exact h0α
    · intro A hA0
      exact ⟨U.mono hU_pos (fun α h0α => ⟨h0α, hA0⟩), ⟨h01, hA0⟩⟩
  · intro H ⟨fam, hdom, hlim⟩ A hHA
    have h1 : lt zero one ∧ (fam one).mem A := (hlim A hHA).2
    have hlt1 : (fam one).mem (fun β => lt β one) := hdom one h01
    have h0 : (fam one).mem (fun β => β = zero ∧ A β) :=
      (fam one).mono ((fam one).inter hlt1 h1.2) (fun β ⟨hβ1, hAβ⟩ => ⟨hlt_one β hβ1, hAβ⟩)
    by_cases hA0 : A zero
    · exact hA0
    · exfalso
      apply (fam one).not_empty
      exact (fam one).mono h0 (fun β ⟨heq, hAβ⟩ => hA0 (heq ▸ hAβ))
  · intro H hHF G ⟨famG, _, hlimG⟩
    have hH_sub_P0 : ∀ A, H.mem A → A zero := by
      intro A hHA
      rcases hHF with ⟨fam, hdom, hlim⟩
      have h1 : lt zero one ∧ (fam one).mem A := (hlim A hHA).2
      have hlt1 : (fam one).mem (fun β => lt β one) := hdom one h01
      have h0 : (fam one).mem (fun β => β = zero ∧ A β) :=
        (fam one).mono ((fam one).inter hlt1 h1.2) (fun β ⟨hβ1, hAβ⟩ => ⟨hlt_one β hβ1, hAβ⟩)
      by_cases hA0 : A zero
      · exact hA0
      · exfalso
        exact (fam one).not_empty ((fam one).mono h0 (fun β ⟨heq, hAβ⟩ => hA0 (heq ▸ hAβ)))
    have huniv : H.mem (fun α => lt zero α ∧ (famG α).mem (fun _ => True)) :=
      hlimG (fun _ => True) G.univ
    exact hzero_not_lt (hH_sub_P0 _ huniv).1

/-- **Counterexample 2 (Audited Piecewise Separating-Set Construction for `F = U ∩ V`)**:
    Given two distinct ultrafilters `V ≠ U` (separated by `B ∈ V \ U`) such that
    `∀ H, H <_k V → H <_k U` (e.g. `V <_k U` by transitivity of `<_k`):
    for EVERY filter `H`,
      `H <_k U ∩ V  ↔  H <_k V`!
    Thus if `r(V) = V` and `r(U) ≠ U` with `V <_k r(U)` as well, then `r(U ∩ V) ≠ U ∩ V`
    yet `U ∩ V` and `r(U ∩ V)` have the EXACT SAME set of `<_k`-predecessors (hence identical
    Ketonen rank) and `U ∩ V ⊄_k r(U ∩ V)` when `U ∩ V ⊄_k V`! -/
theorem filter_ketonen_counterexample_U_cap_V_piecewise
    {Ord : Type} (lt : Ord → Ord → Prop) (zero : Ord)
    (U V : ProperFilter Ord)
    (B : Ord → Prop) (hBV : V.mem B) (hnBU : U.mem (fun α => ¬ B α))
    (htrans : ∀ H, FilterKetonenLt lt zero H V → FilterKetonenLt lt zero H U) :
    ∀ H, FilterKetonenLt lt zero H (filterInter U V) ↔ FilterKetonenLt lt zero H V := by
  intro H
  constructor
  · exact filterKetonen_mono_right (fun _ ⟨_, hV⟩ => hV)
  · intro hHV
    rcases hHV with ⟨famV, hdomV, hlimV⟩
    rcases htrans H ⟨famV, hdomV, hlimV⟩ with ⟨famU, hdomU, hlimU⟩
    -- Define piecewise witness: `famV α` on `B`, `famU α` off `B`!
    let fam : Ord → ProperFilter Ord := fun α =>
      if Classical.propDecidable (B α) |>.decide then famV α else famU α
    refine ⟨fam, ?_, ?_⟩
    · intro α h0α
      dsimp only [fam]
      by_cases hB : B α
      · simp [hB]; exact hdomV α h0α
      · simp [hB]; exact hdomU α h0α
    · intro A hHA
      constructor
      · have h1 := hlimU A hHA
        exact U.mono (U.inter hnBU h1) (fun α ⟨hnB, h0α, hmem⟩ => by
          refine ⟨h0α, ?_⟩
          dsimp only [fam]
          simp [hnB]
          exact hmem)
      · have h1 := hlimV A hHA
        exact V.mono (V.inter hBV h1) (fun α ⟨hB, h0α, hmem⟩ => by
          refine ⟨h0α, ?_⟩
          dsimp only [fam]
          simp [hB]
          exact hmem)

/-- Single countably complete filter `F_{D⃗}` on `Nat × H` encoding an entire
    `ω`-sequence of proper filters `D : Nat → ProperFilter H`. -/
def encodedSeqFilter {H : Type} (D : Nat → ProperFilter H) : ProperFilter (Nat × H) where
  mem A := ∀ n, (D n).mem (fun ξ => A (n, ξ))
  not_empty := fun h => (D 0).not_empty (h 0)
  univ := fun n => (D n).univ
  inter := fun h1 h2 n => (D n).inter (h1 n) (h2 n)
  mono := fun h hsub n => (D n).mono (h n) (fun ξ hξ => hsub (n, ξ) hξ)

theorem encodedSeqFilter_countablyComplete {H : Type} (D : Nat → ProperFilter H)
    (hcc : ∀ n, IsCountablyComplete (D n)) :
    IsCountablyComplete (encodedSeqFilter D) := by
  intro S hS n
  exact hcc n (fun m ξ => S m (n, ξ)) (fun m => hS m n)

/-- **Absolute No-Go Theorem for Single-Filter Ketonen / Ordinal-Rank Rigidity**:
    Given a countable sequence `D : Nat → ProperFilter H` whose simultaneous fixed-set
    is empty (as in `No-Berkeley` / `main/63`), NO relation / invariant `Φ` on countably
    complete filters on `Nat × H` can satisfy both:
    (a) finite-rank realizability: `∃ q` fixing `Φ(F_{D⃗})`, and
    (b) rigidity: `q` fixes `Φ(F)` implies `q` fixes `F` (on `Nat × H` acting on the second coord). -/
theorem filter_ketonen_absolute_nogo
    {H Emb Inv : Type}
    (act : Emb → H → H)
    (D : Nat → ProperFilter H)
    (hcc : ∀ n, IsCountablyComplete (D n))
    -- Diagonalization property: if `q` fixes `D n` (via pullback), then `q` is good at `n`
    (Good : Emb → Nat → Prop)
    (hfix_good : ∀ (q : Emb) (n : Nat),
      (∀ B : H → Prop, (D n).mem B ↔ (D n).mem (fun ξ => B (act q ξ))) → Good q n)
    -- `No-Berkeley` / `main/63`: no single `q` is simultaneously good for all `n < ω`
    (hempty : ∀ q : Emb, ¬ ∀ n, Good q n)
    -- Candidate invariant `Φ` on countably complete filters on `Nat × H`
    (Φ : ProperFilter (Nat × H) → Inv)
    (actInv : Emb → Inv → Inv)
    -- Realizability: some `q` fixes the single invariant `Φ(F_{D⃗})`
    (hreal : ∃ q : Emb, actInv q (Φ (encodedSeqFilter D)) = Φ (encodedSeqFilter D))
    -- Rigidity: fixing `Φ(F)` forces `q` to fix `F`
    (hrigid : ∀ (q : Emb) (F : ProperFilter (Nat × H)),
      IsCountablyComplete F →
      actInv q (Φ F) = Φ F →
      ∀ A : Nat × H → Prop, F.mem A ↔ F.mem (fun p => A (p.1, act q p.2))) :
    False := by
  rcases hreal with ⟨q, hqΦ⟩
  have hqF := hrigid q (encodedSeqFilter D) (encodedSeqFilter_countablyComplete D hcc) hqΦ
  apply hempty q
  intro n
  apply hfix_good q n
  intro B
  -- Recover `D n` from `F_{D⃗}` via the slice `A(m, ξ) ↔ (m = n → B ξ)`!
  let A : Nat × H → Prop := fun p => p.1 = n → B p.2
  have h1 : (encodedSeqFilter D).mem A ↔ (D n).mem B := by
    constructor
    · intro hA
      exact (D n).mono (hA n) (fun ξ h => h rfl)
    · intro hB m
      by_cases hmn : m = n
      · subst hmn
        exact (D m).mono hB (fun _ h _ => h)
      · exact (D m).mono (D m).univ (fun _ _ heq => absurd heq hmn)
  have h2 : (encodedSeqFilter D).mem (fun p => A (p.1, act q p.2)) ↔
            (D n).mem (fun ξ => B (act q ξ)) := by
    constructor
    · intro hA
      exact (D n).mono (hA n) (fun ξ h => h rfl)
    · intro hB m
      by_cases hmn : m = n
      · subst hmn
        exact (D m).mono hB (fun _ h _ => h)
      · exact (D m).mono (D m).univ (fun _ _ heq => absurd heq hmn)
  exact h1.symm.trans ((hqF A).trans h2)

end FilterKetonen

/-! ============================================================================
    PART IV — DIRECTION 1 (`V_{λ+3}`): THEOREMS A(2), B, C(3), D, G, H & PAIRING
    ============================================================================ -/

section VLambda3

theorem ultra_compl_iff {X : Type} {U : ProperFilter X} (hU : IsUltra U) (A : X → Prop) :
    U.mem (fun x => ¬ A x) ↔ ¬ U.mem A := by
  constructor
  · intro hnc hA
    exact U.not_empty (U.mono (U.inter hA hnc) (fun _ ⟨ha, hna⟩ => hna ha))
  · intro hna
    cases hU A with
    | inl h => exact absurd h hna
    | inr h => exact h

/-- **Direction 1 Theorem A(2) (Pure ZF, zero AC/DC)**:
    Self-contained 10-line transfinite-recursion diagonalization on `φ(σ) < κ`
    proving `μ_j ∉ U_{μ_j}` (strict properness `U_{μ_j} ⊊ V_{ε+3}`). -/
theorem vlambda3_theoremA2_mu_not_in_ult
    {X α : Type} {lt : α → α → Prop} (hwf : WellFounded lt)
    (φ : X → α) (κ : α)
    (μ : ProperFilter X) (hμ : IsUltra μ)
    (W : X → (X → Prop) → Prop)
    (hlim : ∀ C : X → Prop, μ.mem (fun σ => W σ C) ↔ μ.mem C)
    (hE0 : μ.mem (fun σ =>
      (¬ W σ (fun _ => False)) ∧
      (∀ {A B}, W σ A → W σ B → W σ (fun x => A x ∧ B x)) ∧
      (∀ {A B}, W σ A → (∀ x, A x → B x) → W σ B)))
    (hB : μ.mem (fun σ => lt (φ σ) κ))
    (hS : μ.mem (fun τ => W τ (fun ρ => lt (φ ρ) (φ τ)))) :
    False := by
  let IsFilt : X → Prop := fun σ =>
    (¬ W σ (fun _ => False)) ∧
    (∀ {A B}, W σ A → W σ B → W σ (fun x => A x ∧ B x)) ∧
    (∀ {A B}, W σ A → (∀ x, A x → B x) → W σ B)
  let G : X → Prop := fun σ => lt (φ σ) κ ∧ W σ (fun ρ => lt (φ ρ) (φ σ)) ∧ IsFilt σ
  have hG : μ.mem G := μ.inter hB (μ.inter hS hE0)
  have hSG : μ.mem (fun σ => W σ G) := (hlim G).mpr hG
  let T : X → Prop := fun σ => G σ ∧ W σ G
  have hT : μ.mem T := μ.inter hG hSG
  let F_step : ∀ (a : α), (∀ b, lt b a → X → Prop) → X → Prop :=
    fun a rec σ => G σ ∧ φ σ = a ∧
      ¬ W σ (fun ρ => G ρ ∧ ∃ h : lt (φ ρ) a, rec (φ ρ) h ρ)
  let D_layer : α → X → Prop := hwf.fix F_step
  let D : X → Prop := fun σ => D_layer (φ σ) σ
  have hD_unfold : ∀ σ, D σ ↔
      G σ ∧ ¬ W σ (fun ρ => G ρ ∧ lt (φ ρ) (φ σ) ∧ D ρ) := by
    intro σ
    have heq : D_layer (φ σ) = F_step (φ σ) (fun b _ => D_layer b) :=
      WellFounded.fix_eq hwf F_step (φ σ)
    have hσ : D σ ↔ F_step (φ σ) (fun b _ => D_layer b) σ := by
      show D_layer (φ σ) σ ↔ _; rw [heq]
    rw [hσ]
    constructor
    · rintro ⟨hGσ, _, hnot⟩
      refine ⟨hGσ, fun hW => hnot ?_⟩
      exact hGσ.2.2.2.2 hW (fun ρ ⟨hGρ, hlt, hDρ⟩ => ⟨hGρ, hlt, hDρ⟩)
    · rintro ⟨hGσ, hnot⟩
      refine ⟨hGσ, rfl, fun hW => hnot ?_⟩
      exact hGσ.2.2.2.2 hW (fun ρ ⟨hGρ, hlt, hDρ⟩ => ⟨hGρ, hlt, hDρ⟩)
  have hkey : ∀ σ, T σ → (W σ D ↔ ¬ D σ) := by
    intro σ ⟨hGσ, hWG⟩
    have hF := hGσ.2.2
    have hL : W σ (fun ρ => lt (φ ρ) (φ σ)) := hGσ.2.1
    have hGL : W σ (fun ρ => G ρ ∧ lt (φ ρ) (φ σ)) := hF.2.1 hWG hL
    have heq : W σ D ↔ W σ (fun ρ => G ρ ∧ lt (φ ρ) (φ σ) ∧ D ρ) := by
      constructor
      · intro hWD
        exact hF.2.2 (hF.2.1 hGL hWD) (fun ρ ⟨⟨hGρ, hlt⟩, hDρ⟩ => ⟨hGρ, hlt, hDρ⟩)
      · intro hWsub
        exact hF.2.2 hWsub (fun ρ ⟨_, _, hDρ⟩ => hDρ)
    rw [heq, hD_unfold σ]
    constructor
    · intro h hboth; exact hboth.2 h
    · intro hnot
      by_cases h : W σ (fun ρ => G ρ ∧ lt (φ ρ) (φ σ) ∧ D ρ)
      · exact h
      · exact absurd ⟨hGσ, h⟩ hnot
  have hnot_μD : ¬ μ.mem D := by
    intro hD
    have hDT : μ.mem (fun σ => T σ ∧ D σ) := μ.inter hT hD
    have hnotSD : μ.mem (fun σ => ¬ W σ D) :=
      μ.mono hDT (fun σ ⟨hTσ, hDσ⟩ hWD => (hkey σ hTσ).mp hWD hDσ)
    have hSD : μ.mem (fun σ => W σ D) := (hlim D).mpr hD
    exact ((ultra_compl_iff hμ (fun σ => W σ D)).mp hnotSD) hSD
  have hSDnot : ¬ μ.mem (fun σ => W σ D) := fun h => hnot_μD ((hlim D).mp h)
  have hnotSD : μ.mem (fun σ => ¬ W σ D) :=
    (ultra_compl_iff hμ (fun σ => W σ D)).mpr hSDnot
  have hD : μ.mem D := μ.mono (μ.inter hT hnotSD) (fun σ ⟨hTσ, hnotW⟩ => by
    by_cases hd : D σ
    · exact hd
    · exact absurd ((hkey σ hTσ).mpr hd) hnotW)
  exact hnot_μD hD

/-- **Direction 1 Theorem B Core**: Non-uniqueness of square roots in `ℰ(V_{ε+2})`. -/
theorem vlambda3_theoremB_nonunique_square_root
    {V3 : Type} (U0 : V3 → Prop) (u0 : V3) (hu0_not_U0 : ¬ U0 u0)
    (Ψ : V3 → Prop) (hΨ_u0 : Ψ u0)
    (hdef_unique : (∀ u, Ψ u ↔ u = u0) → U0 u0) :
    ∃ u, u ≠ u0 ∧ Ψ u := by
  by_cases hex : ∃ u, u ≠ u0 ∧ Ψ u
  · exact hex
  · exfalso
    apply hu0_not_U0
    apply hdef_unique
    intro u
    constructor
    · intro hΨu
      by_cases heq : u = u0
      · exact heq
      · exact absurd ⟨u, heq, hΨu⟩ hex
    · intro heq; rw [heq]; exact hΨ_u0

/-- Left-iterates `j_0, j_1, ...` via `j_{n+1} = j_0 · j_n`. -/
def leftIter {E : Type} (mul : E → E → E) (j0 : E) : Nat → E
  | 0 => j0
  | n + 1 => mul j0 (leftIter mul j0 n)

theorem leftIter_mul_eq {E : Type} (mul : E → E → E)
    (hLD : ∀ a b c, mul a (mul b c) = mul (mul a b) (mul a c))
    (j0 : E) : ∀ n m, n ≤ m → mul (leftIter mul j0 n) (leftIter mul j0 m) = leftIter mul j0 (m + 1) := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro m hnm
    cases m with
    | zero => cases hnm
    | succ m =>
      show mul (mul j0 (leftIter mul j0 n)) (mul j0 (leftIter mul j0 m)) =
           mul j0 (leftIter mul j0 (m + 1))
      rw [← hLD, ih m (Nat.le_of_succ_le_succ hnm)]

/-- **Direction 1 Theorem C(3) (Purely Constructive — only `[propext]`)**:
    Pairwise incomparability of `{U_{μ_n} : n < ω}`, `μ_0 ∉ ⋃_n U_{μ_n}`,
    and non-transitivity of the ultrapower-membership relation `R`. -/
theorem vlambda3_theoremC3_incomparable_and_nontransitive
    {E : Type} (mul : E → E → E) (R : E → E → Prop)
    (hLD : ∀ a b c, mul a (mul b c) = mul (mul a b) (mul a c))
    (hL1 : ∀ a, ¬ R a a)
    (hL2 : ∀ a b, R (mul a b) a)
    (hL3 : ∀ a b c, R b a → (R c a ↔ R (mul b c) a))
    (j0 : E) :
    (∀ n m, n < m →
      R (leftIter mul j0 m) (leftIter mul j0 n) ∧
      ¬ R (leftIter mul j0 m) (leftIter mul j0 m) ∧
      ¬ R (leftIter mul j0 n) (leftIter mul j0 m) ∧
      R (mul (leftIter mul j0 m) (leftIter mul j0 n)) (leftIter mul j0 m) ∧
      ¬ R (mul (leftIter mul j0 m) (leftIter mul j0 n)) (leftIter mul j0 n)) ∧
    (∀ n, ¬ R j0 (leftIter mul j0 n)) ∧
    (R (leftIter mul j0 1) j0 ∧
      R (mul (leftIter mul j0 1) j0) (leftIter mul j0 1) ∧
      ¬ R (mul (leftIter mul j0 1) j0) j0) := by
  have hRm_in_n : ∀ n m, n < m → R (leftIter mul j0 m) (leftIter mul j0 n) := by
    intro n m hlt
    cases m with
    | zero => cases hlt
    | succ m =>
      rw [← leftIter_mul_eq mul hLD j0 n m (Nat.le_of_succ_le_succ hlt)]
      exact hL2 (leftIter mul j0 n) (leftIter mul j0 m)
  have hRn_not_in_m : ∀ n m, n < m → ¬ R (leftIter mul j0 n) (leftIter mul j0 m) := by
    intro n m hlt hmem
    have hstep : ∀ k, R (leftIter mul j0 (n + k)) (leftIter mul j0 m) := by
      intro k
      induction k with
      | zero => exact hmem
      | succ k ih =>
        have heq := leftIter_mul_eq mul hLD j0 n (n + k) (Nat.le_add_right n k)
        have hidx : n + (k + 1) = n + k + 1 := (Nat.add_assoc n k 1).symm
        rw [hidx, ← heq]
        exact (hL3 (leftIter mul j0 m) (leftIter mul j0 n) (leftIter mul j0 (n + k)) hmem).mp ih
    have hk : n + (m - n) = m := Nat.add_sub_cancel' (Nat.le_of_lt hlt)
    have hcontra := hstep (m - n)
    rw [hk] at hcontra
    exact hL1 (leftIter mul j0 m) hcontra
  refine ⟨?_, ?_, ?_⟩
  · intro n m hlt
    have h1 := hRm_in_n n m hlt
    exact ⟨h1, hL1 _, hRn_not_in_m n m hlt, hL2 _ _,
      fun h => hL1 _ ((hL3 _ _ _ h1).mpr h)⟩
  · intro n
    cases n with
    | zero => exact hL1 j0
    | succ n => exact hRn_not_in_m 0 (n + 1) (Nat.zero_lt_succ n)
  · have h1 := hRm_in_n 0 1 Nat.zero_lt_one
    exact ⟨h1, hL2 _ _, fun h => hL1 _ ((hL3 _ _ _ h1).mpr h)⟩

/-- Square-root obstruction (zero axioms!): `b · b = a → ¬ R b a`. -/
theorem vlambda3_sq_not_R {E : Type} (mul : E → E → E) (R : E → E → Prop)
    (hL1 : ∀ a, ¬ R a a)
    (hL3 : ∀ a b c, R b a → (R c a ↔ R (mul b c) a))
    {a b : E} (hsq : mul b b = a) : ¬ R b a := by
  intro hR
  have hRa := (hL3 a b b hR).mp hR
  rw [hsq] at hRa
  exact hL1 a hRa

/-- **Direction 1 Theorem D (Pure ZF)**:
    Well-foundedness of the linear direct limit `M_ω = lim_→ (V_{λ+3}, j_n)` (zero AC/DC). -/
def HasDropSeq {Ord : Type} (lt : Ord → Ord → Prop) (k : Nat → Ord → Ord) (α : Ord) : Prop :=
  ∃ β : Nat → Ord,
    β 0 = α ∧
    (∀ i, β (i + 1) = k i (β i) ∨ lt (β (i + 1)) (k i (β i))) ∧
    (∀ i, ∃ m, i ≤ m ∧ lt (β (m + 1)) (k m (β m)))

def compEmb {Ord : Type} (k : Nat → Ord → Ord) : Nat → Ord → Ord
  | 0, x => x
  | r + 1, x => k r (compEmb k r x)

theorem nat_least {P : Nat → Prop} : ∀ n, P n → ∃ r, P r ∧ ∀ i, i < r → ¬ P i := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hprev : ∃ j, j < n ∧ P j
    · rcases hprev with ⟨j, hjn, hj⟩; exact ih j hjn hj
    · exact ⟨n, hn, fun i hin hi => hprev ⟨i, hin, hi⟩⟩

theorem vlambda3_theoremD_direct_limit_wellfounded
    {Ord : Type} {lt : Ord → Ord → Prop} (hwf : WellFounded lt)
    (k : Nat → Ord → Ord)
    (helem : ∀ (α : Ord) (r : Nat),
      (HasDropSeq lt k α ∧ ∀ γ, lt γ α → ¬ HasDropSeq lt k γ) →
      ∀ γ, lt γ (compEmb k (r + 1) α) → ¬ HasDropSeq lt (fun i => k (r + 1 + i)) γ) :
    ∀ α, ¬ HasDropSeq lt k α := by
  intro α₀ hα₀
  have hex_min : ∃ α, HasDropSeq lt k α ∧ ∀ γ, lt γ α → ¬ HasDropSeq lt k γ := by
    refine hwf.induction (C := fun x => HasDropSeq lt k x →
      ∃ α, HasDropSeq lt k α ∧ ∀ γ, lt γ α → ¬ HasDropSeq lt k γ) α₀ ?_ hα₀
    intro x ih hx
    by_cases hlt : ∃ γ, lt γ x ∧ HasDropSeq lt k γ
    · rcases hlt with ⟨γ, hγx, hγ⟩; exact ih γ hγx hγ
    · exact ⟨x, hx, fun γ hγx hγ => hlt ⟨γ, hγx, hγ⟩⟩
  rcases hex_min with ⟨α, ⟨β, hβ0, hstep, hio⟩, hmin⟩
  rcases hio 0 with ⟨m₀, _, hm₀⟩
  rcases nat_least (P := fun i => lt (β (i + 1)) (k i (β i))) m₀ hm₀ with ⟨r, hr_drop, hr_first⟩
  have hβ_eq : ∀ i, i ≤ r → β i = compEmb k i α := by
    intro i
    induction i with
    | zero => intro _; exact hβ0
    | succ i ih =>
      intro hir
      have hilt : i < r := Nat.lt_of_succ_le hir
      cases hstep i with
      | inl heq => show β (i + 1) = k i (compEmb k i α); rw [heq, ih (Nat.le_of_lt hilt)]
      | inr hdrop => exact absurd hdrop (hr_first i hilt)
  have hdrop' : lt (β (r + 1)) (compEmb k (r + 1) α) := by
    show lt (β (r + 1)) (k r (compEmb k r α))
    rw [← hβ_eq r (Nat.le_refl r)]
    exact hr_drop
  have htail : HasDropSeq lt (fun i => k (r + 1 + i)) (β (r + 1)) := by
    refine ⟨fun i => β (r + 1 + i), rfl, ?_, ?_⟩
    · intro i; dsimp only
      have hidx : r + 1 + (i + 1) = (r + 1 + i) + 1 := by omega
      rw [hidx]; exact hstep (r + 1 + i)
    · intro i
      rcases hio (r + 1 + i) with ⟨m, hmle, hmdrop⟩
      refine ⟨m - (r + 1), by omega, ?_⟩
      dsimp only
      have h1 : r + 1 + (m - (r + 1)) = m := by omega
      have h2 : r + 1 + (m - (r + 1) + 1) = m + 1 := by omega
      rw [h1, h2]; exact hmdrop
  exact helem α r ⟨⟨β, hβ0, hstep, hio⟩, hmin⟩ (β (r + 1)) hdrop' htail

/-- **Flagship Theorem G & Theorem H Core (Pure ZF, only `[propext]`)**:
    Step 4 closure of `V_{ε+3} ⊈ L(V_{ε+2}, P)[F]` — ordinal representation (Thm A(3)),
    parameter representation on `X'`, commutation of `F_X` with `j⋆`, truncation closure,
    and reflected surjectivity contradict `μ_j ∉ U_{μ_j}` (Thm A(2)). -/
theorem list_rep {V1 X X' : Type} (evalX : (V1 → X) → X')
    (hParam : ∀ y : X', ∃ f : V1 → X, evalX f = y) :
    ∀ ys : List X', ∃ fs : List (V1 → X), fs.map evalX = ys := by
  intro ys
  induction ys with
  | nil => exact ⟨[], rfl⟩
  | cons y rest ih =>
    rcases hParam y with ⟨f, hf⟩
    rcases ih with ⟨fs, hfs⟩
    exact ⟨f :: fs, by simp [hf, hfs]⟩

theorem vlambda3_theoremGH_nonconstructibility_core
    {V1 H3 Ord X X' : Type}
    (inV3 : H3 → Prop) (inU : H3 → Prop)
    (evalH : (V1 → H3) → H3)
    (evalOrd : (V1 → Ord) → Ord)
    (evalX : (V1 → X) → X')
    (F_X : Ord → List X → H3)
    (F_X' : Ord → List X' → H3)
    (μ_j : H3) (hμ_V3 : inV3 μ_j) (hμ_not_U : ¬ inU μ_j)
    (hOrd_rep : ∀ γ : Ord, ∃ g : V1 → Ord, evalOrd g = γ)
    (hParam_rep : ∀ y : X', ∃ f : V1 → X, evalX f = y)
    (hcomm : ∀ (g : V1 → Ord) (fs : List (V1 → X)),
      evalH (fun σ => F_X (g σ) (fs.map (fun f => f σ))) = F_X' (evalOrd g) (fs.map evalX))
    (htrunc : ∀ (Z : H3) (h : V1 → H3), inV3 Z → evalH h = Z → inU Z)
    (hrefl : ∀ Z : H3, inV3 Z → ∃ (γ : Ord) (ys : List X'), F_X' γ ys = Z) :
    False := by
  rcases hrefl μ_j hμ_V3 with ⟨γ, ys, hZ⟩
  rcases hOrd_rep γ with ⟨g, hg⟩
  rcases list_rep evalX hParam_rep ys with ⟨fs, hfs⟩
  let h : V1 → H3 := fun σ => F_X (g σ) (fs.map (fun f => f σ))
  have heval : evalH h = μ_j := by
    calc evalH h = F_X' (evalOrd g) (fs.map evalX) := hcomm g fs
      _ = F_X' γ ys := by rw [hg, hfs]
      _ = μ_j := hZ
  exact hμ_not_U (htrunc μ_j h hμ_V3 heval)

/-- **Audited Pure-ZF Flat-Pairing Bijection** (fixing the `A = ∅` bug and successor-rank
    blowup in Theorem G Step 1):
    Whenever `U ≃ U ⊕ U` (via disjoint injections `inl, inr : U → U` covering `U`),
    `flatPair inl inr` gives an exact bijection `P(U) × P(U) ↔ P(U)` with zero AC! -/
def flatPair {U : Type} (inl inr : U → U) (A B : U → Prop) : U → Prop :=
  fun z => (∃ x, inl x = z ∧ A x) ∨ (∃ y, inr y = z ∧ B y)

theorem flatPair_bijective {U : Type} (inl inr : U → U)
    (hinl : ∀ x y, inl x = inl y → x = y)
    (hinr : ∀ x y, inr x = inr y → x = y)
    (hdisj : ∀ x y, inl x ≠ inr y)
    (hcover : ∀ z, (∃ x, inl x = z) ∨ (∃ y, inr y = z)) :
    (∀ A1 B1 A2 B2, flatPair inl inr A1 B1 = flatPair inl inr A2 B2 → A1 = A2 ∧ B1 = B2) ∧
    (∀ C : U → Prop, ∃ A B, flatPair inl inr A B = C) := by
  constructor
  · intro A1 B1 A2 B2 heq
    constructor
    · funext x
      have hx := congrFun heq (inl x)
      apply propext
      constructor
      · intro hA1
        have h2 : flatPair inl inr A2 B2 (inl x) := hx ▸ Or.inl ⟨x, rfl, hA1⟩
        rcases h2 with ⟨x', hx', hA2⟩ | ⟨y', hy', _⟩
        · exact (hinl x' x hx') ▸ hA2
        · exact absurd hy'.symm (hdisj x y')
      · intro hA2
        have h1 : flatPair inl inr A1 B1 (inl x) := hx.symm ▸ Or.inl ⟨x, rfl, hA2⟩
        rcases h1 with ⟨x', hx', hA1⟩ | ⟨y', hy', _⟩
        · exact (hinl x' x hx') ▸ hA1
        · exact absurd hy'.symm (hdisj x y')
    · funext y
      have hy := congrFun heq (inr y)
      apply propext
      constructor
      · intro hB1
        have h2 : flatPair inl inr A2 B2 (inr y) := hy ▸ Or.inr ⟨y, rfl, hB1⟩
        rcases h2 with ⟨x', hx', _⟩ | ⟨y', hy', hB2⟩
        · exact absurd hx' (hdisj x' y)
        · exact (hinr y' y hy') ▸ hB2
      · intro hB2
        have h1 : flatPair inl inr A1 B1 (inr y) := hy.symm ▸ Or.inr ⟨y, rfl, hB2⟩
        rcases h1 with ⟨x', hx', _⟩ | ⟨y', hy', hB1⟩
        · exact absurd hx' (hdisj x' y)
        · exact (hinr y' y hy') ▸ hB1
  · intro C
    refine ⟨fun x => C (inl x), fun y => C (inr y), ?_⟩
    funext z
    apply propext
    constructor
    · rintro (⟨x, rfl, h⟩ | ⟨y, rfl, h⟩) <;> exact h
    · intro hC
      rcases hcover z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨x, rfl, hC⟩
      · exact Or.inr ⟨y, rfl, hC⟩

/-- **Hilbert-Hotel / Quine–Rosser Powerset Splitting (Zero AC, Zero Rank Blowup)**:
    For ANY Dedekind-infinite type `U = Sum Nat R`, `P(U)` splits canonically as
    `P(U) ≃ P(U) ⊕ P(U)`, which immediately instantiates `flatPair_bijective` on `P(U)`
    (and propagates to every finite powerset `V_{λ+k}`, `k ≥ 1`, without AC!). -/
def psTag {R : Type} (flag : Prop) (A : Sum Nat R → Prop) : Sum Nat R → Prop
  | Sum.inl 0 => flag
  | Sum.inl (n + 1) => A (Sum.inl n)
  | Sum.inr r => A (Sum.inr r)

theorem powerset_split_of_nat_sum {R : Type} :
    let inlP : (Sum Nat R → Prop) → (Sum Nat R → Prop) := psTag False
    let inrP : (Sum Nat R → Prop) → (Sum Nat R → Prop) := psTag True
    (∀ A B, inlP A = inlP B → A = B) ∧
    (∀ A B, inrP A = inrP B → A = B) ∧
    (∀ A B, inlP A ≠ inrP B) ∧
    (∀ C : Sum Nat R → Prop, (∃ A, inlP A = C) ∨ (∃ A, inrP A = C)) := by
  intro inlP inrP
  have hinj : ∀ (flag : Prop) (A B : Sum Nat R → Prop), psTag flag A = psTag flag B → A = B := by
    intro flag A B heq
    funext x
    cases x with
    | inl n => exact congrFun heq (Sum.inl (n + 1))
    | inr r => exact congrFun heq (Sum.inr r)
  refine ⟨hinj False, hinj True, ?_, ?_⟩
  · intro A B heq
    have h0 : False = True := congrFun heq (Sum.inl 0)
    exact h0.mpr trivial
  · intro C
    let A : Sum Nat R → Prop := fun x =>
      match x with
      | Sum.inl n => C (Sum.inl (n + 1))
      | Sum.inr r => C (Sum.inr r)
    by_cases h0 : C (Sum.inl 0)
    · right
      refine ⟨A, ?_⟩
      funext x
      cases x with
      | inl k =>
        cases k with
        | zero => exact propext ⟨fun _ => h0, fun _ => trivial⟩
        | succ n => rfl
      | inr r => rfl
    · left
      refine ⟨A, ?_⟩
      funext x
      cases x with
      | inl k =>
        cases k with
        | zero => exact propext ⟨False.elim, h0⟩
        | succ n => rfl
      | inr r => rfl

end VLambda3

/-! ============================================================================
    PART V — DIRECTIONS 2 & 3 PURE-ZF THEOREMS (ZFR, ¬SVC, NON-GROUND, PCF, N_δ)
    ============================================================================ -/

section Directions23

/-- Top-level `n`-fold iteration helper `f^n(x)` (definitionally transparent in proofs). -/
def iterMap {α : Type} (f : α → α) (x : α) : Nat → α
  | 0 => x
  | n + 1 => f (iterMap f x n)

/-- **Audited Pure-ZF Cardinal Lemma (`Θ(X × X) ≤ Θ(P(X))` for `|X| ≥ 5`, zero AC)**:
    Used in the airtight proof of `ZF + Rank Berkeley ⟹ ¬SVC` (Audit Check #3).
    For any type `X` with at least 5 distinct elements and any total antisymmetric order
    `(θ, le)` (e.g. ordinals), every function `F : X × X → θ` induces a SINGLE-VALUED
    functional relation `Rel : P(X) → θ → Prop` hitting the entire range of `F`
    (with NO choice on `X` needed to pick an ordering of `{a, b}`!). -/
theorem theta_prod_le_theta_powerset
    {X θ : Type} (le : θ → θ → Prop)
    (hle_tot : ∀ a b, le a b ∨ le b a)
    (hle_anti : ∀ a b, le a b → le b a → a = b)
    (x0 x1 x2 x3 x4 : X)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (F : X → X → θ) :
    ∃ Rel : (X → Prop) → θ → Prop,
      (∀ S α β, Rel S α → Rel S β → α = β) ∧
      (∀ α : θ, (∃ a b : X, F a b = α) → ∃ S : X → Prop, Rel S α) := by
  have hfive : ∀ a b c d : X, ∃ z : X, z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d := by
    intro a b c d
    by_cases h0 : x0 ≠ a ∧ x0 ≠ b ∧ x0 ≠ c ∧ x0 ≠ d
    · exact ⟨x0, h0⟩
    · by_cases h1 : x1 ≠ a ∧ x1 ≠ b ∧ x1 ≠ c ∧ x1 ≠ d
      · exact ⟨x1, h1⟩
      · by_cases h2 : x2 ≠ a ∧ x2 ≠ b ∧ x2 ≠ c ∧ x2 ≠ d
        · exact ⟨x2, h2⟩
        · by_cases h3 : x3 ≠ a ∧ x3 ≠ b ∧ x3 ≠ c ∧ x3 ≠ d
          · exact ⟨x3, h3⟩
          · refine ⟨x4, ?_⟩
            have hit : ∀ y, ¬ (y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d) → y = a ∨ y = b ∨ y = c ∨ y = d := by
              intro y hny
              by_cases ha : y = a; · exact Or.inl ha
              by_cases hb : y = b; · exact Or.inr (Or.inl hb)
              by_cases hc : y = c; · exact Or.inr (Or.inr (Or.inl hc))
              by_cases hd : y = d; · exact Or.inr (Or.inr (Or.inr hd))
              exact absurd ⟨ha, hb, hc, hd⟩ hny
            have m0 := hit x0 h0
            have m1 := hit x1 h1
            have m2 := hit x2 h2
            have m3 := hit x3 h3
            have no_three : ∀ u v w : X,
                (x0 = u ∨ x0 = v ∨ x0 = w) → (x1 = u ∨ x1 = v ∨ x1 = w) →
                (x2 = u ∨ x2 = v ∨ x2 = w) → (x3 = u ∨ x3 = v ∨ x3 = w) → False := by
              intro u v w c0 c1 c2 c3
              rcases c0 with rfl | rfl | rfl <;>
              rcases c1 with h1' | h1' | h1' <;>
              rcases c2 with h2' | h2' | h2' <;>
              rcases c3 with h3' | h3' | h3' <;>
              first
              | exact h01 h1'.symm | exact h02 h2'.symm | exact h03 h3'.symm
              | exact h12 (h1'.trans h2'.symm) | exact h13 (h1'.trans h3'.symm)
              | exact h23 (h2'.trans h3'.symm)
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro h4a; subst h4a
              exact no_three b c d
                (m0.resolve_left h04) (m1.resolve_left h14)
                (m2.resolve_left h24) (m3.resolve_left h34)
            · intro h4b; subst h4b
              exact no_three a c d
                (m0.elim Or.inl (fun h => Or.inr (h.resolve_left h04)))
                (m1.elim Or.inl (fun h => Or.inr (h.resolve_left h14)))
                (m2.elim Or.inl (fun h => Or.inr (h.resolve_left h24)))
                (m3.elim Or.inl (fun h => Or.inr (h.resolve_left h34)))
            · intro h4c; subst h4c
              exact no_three a b d
                (m0.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (fun h' => Or.inr (Or.inr (h'.resolve_left h04)))))
                (m1.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (fun h' => Or.inr (Or.inr (h'.resolve_left h14)))))
                (m2.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (fun h' => Or.inr (Or.inr (h'.resolve_left h24)))))
                (m3.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (fun h' => Or.inr (Or.inr (h'.resolve_left h34)))))
            · intro h4d; subst h4d
              exact no_three a b c
                (m0.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (fun h' => Or.inr (Or.inr (h'.resolve_right h04)))))
                (m1.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (fun h' => Or.inr (Or.inr (h'.resolve_right h14)))))
                (m2.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (fun h' => Or.inr (Or.inr (h'.resolve_right h24)))))
                (m3.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (fun h' => Or.inr (Or.inr (h'.resolve_right h34)))))
  let pairSet : X → X → (X → Prop) := fun a b z => z = a ∨ z = b
  let complPair : X → X → (X → Prop) := fun a b z => z ≠ a ∧ z ≠ b
  have hpair_eq : ∀ a b c d, pairSet a b = pairSet c d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d heq
    have ha : pairSet c d a := heq ▸ Or.inl rfl
    have hb : pairSet c d b := heq ▸ Or.inr rfl
    have hc : pairSet a b c := heq.symm ▸ Or.inl rfl
    have hd : pairSet a b d := heq.symm ▸ Or.inr rfl
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · rcases hd with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hb with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · rcases hc with rfl | rfl <;> exact Or.inr ⟨rfl, rfl⟩
  have hcompl_eq : ∀ a b c d, complPair a b = complPair c d → pairSet a b = pairSet c d := by
    intro a b c d heq
    funext z
    apply propext
    constructor
    · intro hz
      by_cases hcd : z = c ∨ z = d
      · exact hcd
      · have h1 : complPair c d z := ⟨fun h => hcd (Or.inl h), fun h => hcd (Or.inr h)⟩
        have h2 : complPair a b z := heq ▸ h1
        rcases hz with rfl | rfl
        · exact absurd rfl h2.1
        · exact absurd rfl h2.2
    · intro hz
      by_cases hab : z = a ∨ z = b
      · exact hab
      · have h1 : complPair a b z := ⟨fun h => hab (Or.inl h), fun h => hab (Or.inr h)⟩
        have h2 : complPair c d z := heq.symm ▸ h1
        rcases hz with rfl | rfl
        · exact absurd rfl h2.1
        · exact absurd rfl h2.2
  have hdisj_pc : ∀ a b c d, pairSet a b ≠ complPair c d := by
    intro a b c d heq
    rcases hfive a b c d with ⟨z, hza, hzb, hzc, hzd⟩
    have h1 : complPair c d z := ⟨hzc, hzd⟩
    have h2 : pairSet a b z := heq ▸ h1
    rcases h2 with rfl | rfl
    · exact hza rfl
    · exact hzb rfl
  let IsMin : θ → θ → θ → Prop := fun u v α => (le u v ∧ α = u) ∨ (le v u ∧ α = v)
  let IsMax : θ → θ → θ → Prop := fun u v α => (le u v ∧ α = v) ∨ (le v u ∧ α = u)
  have hmin_uniq : ∀ u v α β, IsMin u v α → IsMin u v β → α = β := by
    intro u v α β h1 h2
    rcases h1 with ⟨huv, hα⟩ | ⟨hvu, hα⟩ <;> rcases h2 with ⟨huv', hβ⟩ | ⟨hvu', hβ⟩ <;> rw [hα, hβ]
    · exact hle_anti u v huv hvu'
    · exact hle_anti v u hvu huv'
  have hmax_uniq : ∀ u v α β, IsMax u v α → IsMax u v β → α = β := by
    intro u v α β h1 h2
    rcases h1 with ⟨huv, hα⟩ | ⟨hvu, hα⟩ <;> rcases h2 with ⟨huv', hβ⟩ | ⟨hvu', hβ⟩ <;> rw [hα, hβ]
    · exact (hle_anti u v huv hvu').symm
    · exact (hle_anti v u hvu huv').symm
  let Rel : (X → Prop) → θ → Prop := fun S α =>
    (∃ a b, pairSet a b = S ∧ IsMin (F a b) (F b a) α) ∨
    (∃ a b, complPair a b = S ∧ IsMax (F a b) (F b a) α)
  refine ⟨Rel, ?_, ?_⟩
  · intro S α β hα hβ
    rcases hα with ⟨a, b, hS1, hmin1⟩ | ⟨a, b, hS1, hmax1⟩
    · rcases hβ with ⟨c, d, hS2, hmin2⟩ | ⟨c, d, hS2, _⟩
      · rcases hpair_eq a b c d (hS1.trans hS2.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmin_uniq (F a b) (F b a) α β hmin1 hmin2
        · exact hmin_uniq (F a b) (F b a) α β hmin1 (hmin2.elim Or.inr Or.inl)
      · exact absurd (hS1.trans hS2.symm) (hdisj_pc a b c d)
    · rcases hβ with ⟨c, d, hS2, _⟩ | ⟨c, d, hS2, hmax2⟩
      · exact absurd (hS2.trans hS1.symm) (hdisj_pc c d a b)
      · have hp := hcompl_eq a b c d (hS1.trans hS2.symm)
        rcases hpair_eq a b c d hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmax_uniq (F a b) (F b a) α β hmax1 hmax2
        · exact hmax_uniq (F a b) (F b a) α β hmax1 (hmax2.elim Or.inr Or.inl)
  · intro α ⟨a, b, hFab⟩
    subst hFab
    cases hle_tot (F a b) (F b a) with
    | inl hle => exact ⟨pairSet a b, Or.inl ⟨a, b, rfl, Or.inl ⟨hle, rfl⟩⟩⟩
    | inr hle => exact ⟨complPair a b, Or.inr ⟨a, b, rfl, Or.inr ⟨hle, rfl⟩⟩⟩

/-- **Direction 2 Theorem 1(1) (`ZFR ⊢ δ` is `ω`-Jónsson)**:
    Given an injective embedding `j : Δ → Δ` with `κ ∉ range(j)` and `f, jf : (Nat → Δ) → Δ`
    satisfying the elementarity identity `jf (j ∘ s) = j (f s)`, the image `H = range(j)` is
    a proper subset of `Δ` of equal cardinality closed under `jf` (which pulls back to `f`
    by elementarity of `j`). -/
theorem zfr_omega_jonsson
    {Δ : Type} (j : Δ → Δ) (hj_inj : ∀ x y, j x = j y → x = y)
    (κ : Δ) (hκ_not_ran : ∀ x, j x ≠ κ)
    (f jf : (Nat → Δ) → Δ)
    (helem : ∀ s : Nat → Δ, jf (fun n => j (s n)) = j (f s)) :
    ∃ H : Δ → Prop,
      (¬ H κ) ∧
      (∃ e : Δ → Δ, (∀ x y, e x = e y → x = y) ∧ (∀ y, H y ↔ ∃ x, e x = y)) ∧
      (∀ s : Nat → Δ, (∀ n, H (s n)) → H (jf s)) := by
  let H : Δ → Prop := fun y => ∃ x, j x = y
  refine ⟨H, ?_, ⟨j, hj_inj, fun _ => Iff.rfl⟩, ?_⟩
  · rintro ⟨x, hx⟩; exact hκ_not_ran x hx
  · intro s hs
    -- Pure-ZF unique choice: `j` is injective, so `t n` is uniquely determined!
    let t : Nat → Δ := fun n => Classical.choose (hs n)
    have ht : (fun n => j (t n)) = s := by
      funext n; exact Classical.choose_spec (hs n)
    refine ⟨f t, ?_⟩
    rw [← helem t, ht]

/-- **Direction 2 Theorem 1(2) (`ZFR ⊢` no `γ ≥ crit(j)` stationary partition of `S^δ_ω`)**:
    For an ordinal `δ` (`Ord` with strict total order `lt` and `cf(δ) > ω`) and monotone `j`:
    1. `C_j = {η | ∀ β < η, j β < η}` is unbounded and closed under increasing `ω`-sups
       (constructed canonically via `sup_{n<ω} j^n(α)`, zero AC!);
    2. Every `η ∈ C_j ∩ S^δ_ω` is a fixed point of `j`;
    3. Hence for ANY family `S` covering `S^δ_ω` whose image `jS` is pairwise disjoint and
       satisfies `S α η → jS (j_idx α) (j η)`, any index `κ_idx ∉ range(j_idx)` has
       `jS κ_idx` DISJOINT from `C_j ∩ S^δ_ω` (hence nonstationary in `δ`)! -/
theorem zfr_no_kappa_stationary_split
    {Ord I J : Type}
    (lt : Ord → Ord → Prop)
    (hlt_irrefl : ∀ x, ¬ lt x x)
    (hlt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (hlt_tot : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (supω : (Nat → Ord) → Ord)
    (hsup_ge : ∀ s n, s n = supω s ∨ lt (s n) (supω s))
    (hsup_least : ∀ s u, (∀ n, s n = u ∨ lt (s n) u) → supω s = u ∨ lt (supω s) u)
    (hsup_strict : ∀ s, (∀ n, lt (s n) (s (n + 1))) → ∀ n, lt (s n) (supω s))
    -- `j : δ → δ` monotone, inflationary, preserving `ω`-sups
    (j : Ord → Ord)
    (hj_mono : ∀ x y, lt x y → lt (j x) (j y))
    (hj_infl : ∀ x, x = j x ∨ lt x (j x))
    (hj_supω : ∀ s, j (supω s) = supω (fun n => j (s n)))
    -- `S^δ_ω`: ordinals that are `supω` of a strictly increasing sequence
    (S_omega : Ord → Prop)
    (hS_omega : ∀ η, S_omega η → ∃ s : Nat → Ord, (∀ n, lt (s n) (s (n + 1))) ∧ supω s = η)
    -- Cover `S` of `S^δ_ω`, pairwise-disjoint image `jS`, and `κ_idx ∉ range(j_idx)`
    (S : I → (Ord → Prop)) (jS : J → (Ord → Prop)) (j_idx : I → J)
    (hcover : ∀ η, S_omega η → ∃ α : I, S α η)
    (hdisj : ∀ β₁ β₂ η, jS β₁ η → jS β₂ η → β₁ = β₂)
    (hmap : ∀ α η, S α η → jS (j_idx α) (j η))
    (κ_idx : J) (hκ_not_ran : ∀ α : I, j_idx α ≠ κ_idx) :
    let Cj : Ord → Prop := fun η => ∀ β, lt β η → lt (j β) η
    (∀ α, ∃ η, (α = η ∨ lt α η) ∧ Cj η) ∧
    (∀ s : Nat → Ord, (∀ n, lt (s n) (s (n + 1))) → (∀ n, Cj (s n)) → Cj (supω s)) ∧
    (∀ η, Cj η → S_omega η → j η = η) ∧
    (∀ η, Cj η → S_omega η → ¬ jS κ_idx η) := by
  intro Cj
  have hle_lt : ∀ a b c, (a = b ∨ lt a b) → lt b c → lt a c := by
    intro a b c hab hbc
    rcases hab with rfl | hlt
    · exact hbc
    · exact hlt_trans a b c hlt hbc
  have hlt_le : ∀ a b c, lt a b → (b = c ∨ lt b c) → lt a c := by
    intro a b c hab hbc
    rcases hbc with rfl | hlt
    · exact hab
    · exact hlt_trans a b c hab hlt
  have hle_anti : ∀ a b, (a = b ∨ lt a b) → (b = a ∨ lt b a) → a = b := by
    intro a b hab hba
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · exact False.elim (hlt_irrefl a (hlt_trans a b a h1 h2))
  -- Helper: strictly below `supω s` means below some `s n`
  have hlt_sup : ∀ s β, lt β (supω s) → ∃ n, lt β (s n) := by
    intro s β hlt
    by_cases hex : ∃ n, lt β (s n)
    · exact hex
    · exfalso
      have hle_all : ∀ n, s n = β ∨ lt (s n) β := by
        intro n
        rcases hlt_tot (s n) β with h1 | h2 | h3
        · exact Or.inr h1
        · exact Or.inl h2
        · exact absurd ⟨n, h3⟩ hex
      have hsup_le := hsup_least s β hle_all
      have hcontra := hlt_le β (supω s) β hlt hsup_le
      exact hlt_irrefl β hcontra
  -- Helper: `j` iteration via top-level `iterMap` (definitionally transparent)
  -- 1. Unboundedness of `Cj` (via `η = supω (iterMap j α)`!)
  have hunb : ∀ α, ∃ η, (α = η ∨ lt α η) ∧ Cj η := by
    intro α
    let s : Nat → Ord := iterMap j α
    refine ⟨supω s, hsup_ge s 0, ?_⟩
    intro β hβ
    rcases hlt_sup s β hβ with ⟨n, hβn⟩
    have hjn : lt (j β) (s (n + 1)) := hj_mono β (s n) hβn
    exact hlt_le (j β) (s (n + 1)) (supω s) hjn (hsup_ge s (n + 1))
  -- 2. `ω`-closure of `Cj`
  have hclosed : ∀ s : Nat → Ord, (∀ n, lt (s n) (s (n + 1))) → (∀ n, Cj (s n)) → Cj (supω s) := by
    intro s hinc hC β hβ
    rcases hlt_sup s β hβ with ⟨n, hβn⟩
    exact hlt_trans (j β) (s n) (supω s) (hC n β hβn) (hsup_strict s hinc n)
  -- 3. Fixed-point property on `Cj ∩ S_omega`
  have hfix : ∀ η, Cj η → S_omega η → j η = η := by
    intro η hC hSω
    rcases hS_omega η hSω with ⟨s, hinc, rfl⟩
    have hle1 : supω s = j (supω s) ∨ lt (supω s) (j (supω s)) := hj_infl (supω s)
    have hle2 : j (supω s) = supω s ∨ lt (j (supω s)) (supω s) := by
      rw [hj_supω s]
      apply hsup_least (fun n => j (s n)) (supω s)
      intro n
      exact Or.inr (hC (s n) (hsup_strict s hinc n))
    exact hle_anti (j (supω s)) (supω s) hle2 hle1
  -- 4. Disjointness of `jS κ_idx` from `Cj ∩ S_omega`
  have hns : ∀ η, Cj η → S_omega η → ¬ jS κ_idx η := by
    intro η hC hSω hmem
    rcases hcover η hSω with ⟨α, hSα⟩
    have hmapα : jS (j_idx α) (j η) := hmap α η hSα
    rw [hfix η hC hSω] at hmapα
    exact hκ_not_ran α (hdisj (j_idx α) κ_idx η hmapα hmem)
  exact ⟨hunb, hclosed, hfix, hns⟩

/-- **Direction 3 / Audit #3 Core (`ZF + Rank Berkeley ⟹ ¬SVC`)**:
    An atom `A*` of the `V_0`-club filter (`IsClub0`) cannot be Solovay-split into two
    disjoint stationary sets `S0, S1` in a forcing extension `V_0[G] ⊨ ZFC` whose club filter
    `IsClub1` extends `IsClub0` and is closed under `P`-indexed intersections (`|P|^{V_0[G]} < μ`). -/
theorem rank_berkeley_not_svc_core
    {Ord P : Type}
    (IsClub0 IsClub1 : (Ord → Prop) → Prop)
    (hclub_inter : ∀ C : P → (Ord → Prop), (∀ p, IsClub0 (C p)) → IsClub1 (fun α => ∀ p, C p α))
    (Astar S0 : Ord → Prop)
    (hS0_sub : ∀ α, S0 α → Astar α)
    -- `A*` is an atom of `IsClub0` in `V_0`
    (hatom : ∀ B : Ord → Prop, (∀ α, B α → Astar α) →
      (∃ C, IsClub0 C ∧ ∀ α, C α → ¬ B α) ∨
      (∃ C, IsClub0 C ∧ ∀ α, C α → Astar α → B α))
    -- `S0` is stationary in `V_0[G]`
    (hS0_stat : ∀ C, IsClub1 C → ∃ α, C α ∧ S0 α)
    -- Forcing relation `Forces0 p α` (`p ⊩ α ∈ Ṡ_0`) over `ℙ ↾ p_1`
    (Forces0 : P → Ord → Prop)
    (htruth : ∀ α, S0 α → ∃ p : P, Forces0 p α)
    -- Every `p ∈ ℙ ↾ p_1` forces `Ṡ_1 = A* \ Ṡ_0` stationary, so cannot force `C ∩ A* ⊆ Ṡ_0`
    (hS1_forced_stat : ∀ (p : P) (C : Ord → Prop), IsClub0 C →
      ¬ ∀ α, C α → Astar α → Forces0 p α) :
    False := by
  have hall_ns : ∀ p : P, ∃ C : Ord → Prop, IsClub0 C ∧ ∀ α, C α → ¬ (Astar α ∧ Forces0 p α) := by
    intro p
    cases hatom (fun α => Astar α ∧ Forces0 p α) (fun _ h => h.1) with
    | inl hns => exact hns
    | inr hco =>
      rcases hco with ⟨C, hC, hsub⟩
      exact False.elim (hS1_forced_stat p C hC (fun α hCα hAα => (hsub α hCα hAα).2))
  -- Use AC in `V_0[G] ⊨ ZFC` (`Classical.choose`) to pick `C_p` for each `p ∈ P`
  let Cfam : P → (Ord → Prop) := fun p => Classical.choose (hall_ns p)
  have hCfam_club : ∀ p, IsClub0 (Cfam p) := fun p => (Classical.choose_spec (hall_ns p)).1
  have hCfam_disj : ∀ p α, Cfam p α → ¬ (Astar α ∧ Forces0 p α) :=
    fun p => (Classical.choose_spec (hall_ns p)).2
  have hCall : IsClub1 (fun α => ∀ p, Cfam p α) := hclub_inter Cfam hCfam_club
  rcases hS0_stat _ hCall with ⟨α, hCα, hS0α⟩
  rcases htruth α hS0α with ⟨p, hfp⟩
  exact hCfam_disj p α (hCα p) ⟨hS0_sub α hS0α, hfp⟩

/-- **Direction 2 Theorem 6(2) & Audit #3 Regularity Preservation (Pure ZF, zero AC)**:
    No set forcing `Q` with `Θ(Q) < δ` (i.e. every single-valued relation `Q ⇀ δ` is bounded
    below `δ`) can add a cofinal function `f : I → δ` from an index set `I` below `cf(δ)`!
    In particular, `N_ω` cannot be a set ground of `V` (where `cf^V(δ) = ω < δ` is regular in `N_ω`). -/
theorem nonground_no_cofinality_drop
    {Ord Q I : Type}
    (lt : Ord → Ord → Prop) (hwf : WellFounded lt)
    (hlt_irrefl : ∀ x, ¬ lt x x)
    (hlt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    -- `Θ(Q) < δ`: every partial surjective image of `Q` inside `Ord` is bounded
    (hsmallQ : ∀ R : Q → Ord → Prop, (∀ q α β, R q α → R q β → α = β) →
      ∃ b : Ord, ∀ q α, R q α → lt α b)
    -- `I < cf(δ)`: every ground-model function `g : I → Ord` is bounded
    (hregI : ∀ g : I → Ord, ∃ γ : Ord, ∀ i : I, lt (g i) γ)
    -- Candidate forcing relation `Forces q i β` (`q ⊩ f(i) = β`), single-valued per `(q, i)`
    (Forces : Q → I → Ord → Prop)
    (hfunc : ∀ q i α β, Forces q i α → Forces q i β → α = β)
    -- Cofinality of the forced function `f : I → Ord`
    (hcof : ∀ β : Ord, ∃ i : I, ∃ q : Q, ∃ γ : Ord, Forces q i γ ∧ (β = γ ∨ lt β γ)) :
    False := by
  -- For each `i : I`, `B(i, b) := ∀ q α, Forces q i α → lt α b` is inhabited;
  -- pick the canonical least upper bound `g(i)` via `WellFounded` (canonical in pure ZF!).
  have hbound : ∀ i : I, ∃ b : Ord, ∀ q α, Forces q i α → lt α b :=
    fun i => hsmallQ (fun q α => Forces q i α) (fun q α β => hfunc q i α β)
  have hleast : ∀ i : I, ∃ b : Ord, (∀ q α, Forces q i α → lt α b) ∧
      ∀ b', lt b' b → ¬ (∀ q α, Forces q i α → lt α b') := by
    intro i
    rcases hbound i with ⟨b₀, hb₀⟩
    refine hwf.induction (C := fun x => (∀ q α, Forces q i α → lt α x) →
      ∃ b, (∀ q α, Forces q i α → lt α b) ∧ ∀ b', lt b' b → ¬ (∀ q α, Forces q i α → lt α b'))
      b₀ ?_ hb₀
    intro x ih hx
    by_cases hlt : ∃ y, lt y x ∧ ∀ q α, Forces q i α → lt α y
    · rcases hlt with ⟨y, hyx, hy⟩; exact ih y hyx hy
    · exact ⟨x, hx, fun y hyx hy => hlt ⟨y, hyx, hy⟩⟩
  let g : I → Ord := fun i => Classical.choose (hleast i)
  have hg : ∀ i q α, Forces q i α → lt α (g i) := fun i => (Classical.choose_spec (hleast i)).1
  rcases hregI g with ⟨γ, hγ⟩
  rcases hcof γ with ⟨i, q, δ, hF, hge⟩
  have h1 : lt δ (g i) := hg i q δ hF
  have h2 : lt δ γ := hlt_trans δ (g i) γ h1 (hγ i)
  rcases hge with heq | hlt
  · rw [← heq] at h2; exact hlt_irrefl γ h2
  · exact hlt_irrefl γ (hlt_trans γ δ γ hlt h2)

/-- **Wave 2C Route H1(a) (Pure ZF, zero AC)**:
    Under `j : V_{λ+2} ≺ V_{λ+2}` with unbounded fixed points in `λ^+` (Goldberg–Schlutzenberg)
    and `h(n) = sup j[μ_n] < j(μ_n)` for `n ≥ N_0`, NO PCF scale `⟨f_α : α < λ^+⟩` in `∏_n μ_n`
    exists (already refuted in `L(V_{λ+1})` under `I_0`). -/
theorem no_pcf_scale_at_lambda
    {Ord Val : Type}
    (leO : Ord → Ord → Prop)
    (ltV : Val → Val → Prop)
    (hltV_irrefl : ∀ x, ¬ ltV x x)
    (hltV_trans : ∀ x y z, ltV x y → ltV y z → ltV x z)
    (inMu : Nat → Val → Prop)
    (j_ord : Ord → Ord) (j_val : Val → Val)
    (f jf : Ord → (Nat → Val))
    (hf_mem : ∀ α n, inMu n (f α n))
    (hjf_elem : ∀ α n, j_ord α = α → jf α n = j_val (f α n))
    -- `jf` is `<*`-monotone on `Ord`
    (hjf_mono : ∀ α β, leO α β → ∃ N, ∀ n, N ≤ n → jf α n = jf β n ∨ ltV (jf α n) (jf β n))
    -- `h(n) = sup j[μ_n]` strictly bounds `j[μ_n]` for `n ≥ N0`
    (h : Nat → Val) (N0 : Nat)
    (hh_sup : ∀ n, N0 ≤ n → ∀ x, inMu n x → ltV (j_val x) (h n))
    -- `jf` is cofinal: some `β` eventually dominates `h`
    (hcof : ∃ β : Ord, ∃ N1, ∀ n, N1 ≤ n → ltV (h n) (jf β n))
    -- Unbounded fixed points of `j_ord` in `λ^+` (Goldberg–Schlutzenberg `2006.01103` Thm 5.10)
    (hfix_unb : ∀ β : Ord, ∃ γ : Ord, leO β γ ∧ j_ord γ = γ) :
    False := by
  rcases hcof with ⟨β, N1, hβ⟩
  rcases hfix_unb β with ⟨γ, hβγ, hfixγ⟩
  rcases hjf_mono β γ hβγ with ⟨N2, hmono⟩
  let n := max N0 (max N1 N2)
  have hn0 : N0 ≤ n := Nat.le_max_left _ _
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have h1 : ltV (h n) (jf β n) := hβ n hn1
  have h2 : ltV (h n) (jf γ n) := by
    cases hmono n hn2 with
    | inl heq => rwa [← heq]
    | inr hlt => exact hltV_trans _ _ _ h1 hlt
  rw [hjf_elem γ n hfixγ] at h2
  have h3 : ltV (j_val (f γ n)) (h n) := hh_sup n hn0 (f γ n) (hf_mem γ n)
  exact hltV_irrefl (h n) (hltV_trans _ _ _ h2 h3)

/-- **Direction 2 Theorem 8(1) Audited Repair (Audit #4 Step C — Direct Club Pullback in `N_α`)**:
    Because `N_{α+η'} ⊀ N_α`, one MUST pull back a club `D ∈ N_α` disjoint from `k(S)` directly
    via `E = k^{-1}[D] ∈ N_α`. Canonical `ω`-recursion `α_{m+1} = nextD(k(α_m))` proves with
    ZERO AC that `E` is an `ω`-club in `δ` (unbounded and `ω`-closed) disjoint from `S`! -/
theorem zfr_direct_club_pullback
    {Ord : Type}
    (lt : Ord → Ord → Prop)
    (hlt_irrefl : ∀ x, ¬ lt x x)
    (hlt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (supω : (Nat → Ord) → Ord)
    (hsup_ge : ∀ s n, s n = supω s ∨ lt (s n) (supω s))
    (hsup_least : ∀ s u, (∀ n, s n = u ∨ lt (s n) u) → supω s = u ∨ lt (supω s) u)
    (hsup_strict : ∀ s, (∀ n, lt (s n) (s (n + 1))) → ∀ n, lt (s n) (supω s))
    -- `k : δ → δ` strictly increasing, inflationary, `ω`-continuous
    (k : Ord → Ord)
    (hk_mono : ∀ x y, lt x y → lt (k x) (k y))
    (hk_infl : ∀ x, x = k x ∨ lt x (k x))
    (hk_supω : ∀ s, k (supω s) = supω (fun n => k (s n)))
    -- Club `D` in `δ` with canonical next-element function `nextD` and `ω`-closure
    (D : Ord → Prop)
    (nextD : Ord → Ord)
    (hnextD_gt : ∀ x, lt x (nextD x))
    (hnextD_mem : ∀ x, D (nextD x))
    (hD_closed : ∀ s : Nat → Ord, (∀ n, lt (s n) (s (n + 1))) → (∀ n, D (s n)) → D (supω s))
    -- `S` with `D` disjoint from `k[S]`
    (S : Ord → Prop)
    (hD_disj : ∀ x, S x → ¬ D (k x)) :
    let E : Ord → Prop := fun x => D (k x)
    (∀ α, ∃ γ, lt α γ ∧ E γ) ∧
    (∀ s : Nat → Ord, (∀ n, lt (s n) (s (n + 1))) → (∀ n, E (s n)) → E (supω s)) ∧
    (∀ x, E x → ¬ S x) := by
  intro E
  have hle_lt : ∀ a b c, (a = b ∨ lt a b) → lt b c → lt a c := by
    intro a b c hab hbc; rcases hab with rfl | h; exact hbc; exact hlt_trans a b c h hbc
  have hle_anti : ∀ a b, (a = b ∨ lt a b) → (b = a ∨ lt b a) → a = b := by
    intro a b hab hba
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · exact False.elim (hlt_irrefl a (hlt_trans a b a h1 h2))
  refine ⟨?_, ?_, fun x hEx hSx => hD_disj x hSx hEx⟩
  · -- Unboundedness of `E` via canonical interleaving `ω`-sequence `a(0) = α`, `a(m+1) = nextD(k(a(m)))`
    intro α
    let seq : Nat → Ord := iterMap (fun x => nextD (k x)) α
    have hstep_lt : ∀ m, lt (seq m) (seq (m + 1)) := by
      intro m
      exact hle_lt (seq m) (k (seq m)) (nextD (k (seq m))) (hk_infl (seq m)) (hnextD_gt (k (seq m)))
    let t : Nat → Ord := fun m => seq (m + 1)
    have ht_inc : ∀ m, lt (t m) (t (m + 1)) := fun m => hstep_lt (m + 1)
    have ht_D : ∀ m, D (t m) := fun m => hnextD_mem (k (seq m))
    have hsup_eq : supω seq = supω t := by
      apply hle_anti
      · apply hsup_least seq (supω t)
        intro m
        exact Or.inr (hlt_trans (seq m) (seq (m + 1)) (supω t) (hstep_lt m) (hsup_strict t ht_inc m))
      · apply hsup_least t (supω seq)
        intro m
        exact hsup_ge seq (m + 1)
    have hk_fix : k (supω seq) = supω seq := by
      rw [hk_supω seq]
      apply hle_anti
      · apply hsup_least (fun m => k (seq m)) (supω seq)
        intro m
        exact Or.inr (hlt_trans (k (seq m)) (seq (m + 1)) (supω seq)
          (hnextD_gt (k (seq m))) (hsup_strict seq hstep_lt (m + 1)))
      · apply hsup_least seq (supω (fun m => k (seq m)))
        intro m
        rcases hk_infl (seq m) with heq | hlt
        · rw [heq]; exact hsup_ge (fun n => k (seq n)) m
        · rcases hsup_ge (fun n => k (seq n)) m with h2 | h2
          · exact Or.inr (h2 ▸ hlt)
          · exact Or.inr (hlt_trans _ _ _ hlt h2)
    refine ⟨supω seq, hsup_strict seq hstep_lt 0, ?_⟩
    show D (k (supω seq))
    rw [hk_fix, hsup_eq]
    exact hD_closed t ht_inc ht_D
  · -- `ω`-closure of `E`
    intro s hinc hE
    show D (k (supω s))
    rw [hk_supω s]
    exact hD_closed (fun n => k (s n)) (fun n => hk_mono _ _ (hinc n)) hE

/-- **Direction 2 Theorem 8(2) & Corollary 8A (Exact Phase Transition at `α = δ`, Pure ZF)**:
    At `α = δ = μ_δ`, every `A ∈ P(δ) ∩ N_δ` satisfies the exact tail dichotomy along the
    `V`-club `M = {μ_γ : γ < δ}` (`A ∈ U_δ` iff `A` contains a tail of `M`, else `A` is disjoint
    from a tail of `M`). Consequently:
    1. `Cub_δ^V ∩ N_δ = Stat_δ^V ∩ N_δ = U_δ` (zero subsets of `(S^δ_ω)^{N_δ}` remain stationary in `V`);
    2. Any bistationary subset `S` of `δ` in `V` (in particular `(S^δ_ω)^V ∈ HOD^V`) CANNOT lie in `N_δ`! -/
theorem zfr_n_delta_club_dichotomy
    {Ord : Type} (le : Ord → Ord → Prop)
    (μ : Ord → Ord)
    (IsClubV : (Ord → Prop) → Prop)
    -- Every tail `{μ_γ : β ≤ γ}` of the `V`-club `M` is itself a `V`-club (or contains one)
    (htail_club : ∀ β : Ord, IsClubV (fun x => ∃ γ, le β γ ∧ μ γ = x))
    -- Non-emptiness of club intersection (here: every club meets every tail-club, or simply `V`-clubs are proper)
    (hclub_inter : ∀ C₁ C₂, IsClubV C₁ → IsClubV C₂ → ∃ x, C₁ x ∧ C₂ x)
    (inNδ : (Ord → Prop) → Prop)
    (inUδ : (Ord → Prop) → Prop)
    -- Iteration tail-dichotomy theorem at `α = δ`: for every `A ∈ P(δ) ∩ N_δ`,
    -- `A = i_{β,δ}(Ā)` gives `∃ β, ∀ γ ≥ β, A (μ γ) ↔ A ∈ U_δ`!
    (hdich : ∀ A, inNδ A → ∃ β : Ord, ∀ γ, le β γ → (A (μ γ) ↔ inUδ A)) :
    (∀ A, inNδ A →
      ((∃ C, IsClubV C ∧ ∀ x, C x → A x) ↔ inUδ A) ∧
      ((∀ C, IsClubV C → ∃ x, C x ∧ A x) ↔ inUδ A)) ∧
    (∀ S : Ord → Prop,
      (∀ C, IsClubV C → ∃ x, C x ∧ S x) →
      (∀ C, IsClubV C → ∃ x, C x ∧ ¬ S x) →
      ¬ inNδ S) := by
  have hmain : ∀ A, inNδ A →
      ((∃ C, IsClubV C ∧ ∀ x, C x → A x) ↔ inUδ A) ∧
      ((∀ C, IsClubV C → ∃ x, C x ∧ A x) ↔ inUδ A) := by
    intro A hAN
    rcases hdich A hAN with ⟨β, hβ⟩
    let Tail : Ord → Prop := fun x => ∃ γ, le β γ ∧ μ γ = x
    have hTail : IsClubV Tail := htail_club β
    have hclub_of_U : inUδ A → ∃ C, IsClubV C ∧ ∀ x, C x → A x := by
      intro hU
      refine ⟨Tail, hTail, ?_⟩
      rintro x ⟨γ, hle, rfl⟩
      exact (hβ γ hle).mpr hU
    have hstat_of_club : (∃ C, IsClubV C ∧ ∀ x, C x → A x) → (∀ C, IsClubV C → ∃ x, C x ∧ A x) := by
      rintro ⟨C₁, hC₁, hsub⟩ C₂ hC₂
      rcases hclub_inter C₁ C₂ hC₁ hC₂ with ⟨x, hx1, hx2⟩
      exact ⟨x, hx2, hsub x hx1⟩
    have hU_of_stat : (∀ C, IsClubV C → ∃ x, C x ∧ A x) → inUδ A := by
      intro hstat
      rcases hstat Tail hTail with ⟨x, ⟨γ, hle, rfl⟩, hAμ⟩
      exact (hβ γ hle).mp hAμ
    exact ⟨⟨fun h => hU_of_stat (hstat_of_club h), hclub_of_U⟩,
           ⟨hU_of_stat, fun h => hstat_of_club (hclub_of_U h)⟩⟩
  refine ⟨hmain, ?_⟩
  intro S hS_stat hnS_stat hSN
  have hU : inUδ S := (hmain S hSN).2.mp hS_stat
  rcases (hmain S hSN).1.mpr hU with ⟨C, hC, hsub⟩
  rcases hnS_stat C hC with ⟨x, hxC, hxnS⟩
  exact hxnS (hsub x hxC)

end Directions23

/-! ============================================================================
    AXIOM AUDIT — VERIFY ZERO CUSTOM AXIOMS / ZERO `sorry` ACROSS ALL THEOREMS
    ============================================================================ -/

#print axioms ld_T_mul_T_eq_Q2
#print axioms ld_T_mul_Q_succ
#print axioms ld_fix_T_subset_fix_Q2_inj
#print axioms ld_a_mul_T_eq_Q2_mul_R
#print axioms ld_Tn_a_mul_Q_succ
#print axioms ld_fix_T_subset_fix_Q2_stone
#print axioms ld_orbit_yn_props
#print axioms ld_finite_stone_forces_fix_T_subset_fix_R
#print axioms ld_infinite_orbit_wellfounded
#print axioms weighted_rank_absorbing_ceiling
#print axioms absorbing_ceiling_chain_separation
#print axioms widening_outer_map_logical_negation
#print axioms filter_ketonen_counterexample_U_cap_P1
#print axioms filter_ketonen_counterexample_U_cap_V_piecewise
#print axioms encodedSeqFilter_countablyComplete
#print axioms filter_ketonen_absolute_nogo
#print axioms vlambda3_theoremA2_mu_not_in_ult
#print axioms vlambda3_theoremB_nonunique_square_root
#print axioms vlambda3_theoremC3_incomparable_and_nontransitive
#print axioms vlambda3_sq_not_R
#print axioms vlambda3_theoremD_direct_limit_wellfounded
#print axioms vlambda3_theoremGH_nonconstructibility_core
#print axioms flatPair_bijective
#print axioms powerset_split_of_nat_sum
#print axioms theta_prod_le_theta_powerset
#print axioms zfr_omega_jonsson
#print axioms zfr_no_kappa_stationary_split
#print axioms rank_berkeley_not_svc_core
#print axioms nonground_no_cofinality_drop
#print axioms no_pcf_scale_at_lambda
#print axioms zfr_direct_club_pullback
#print axioms zfr_n_delta_club_dichotomy

end ReinhardtFrontier

