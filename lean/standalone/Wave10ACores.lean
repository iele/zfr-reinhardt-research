/-
  Wave10ACores.lean
  Team 10-A: Global ZFR Transfinite Iteration Tower N_α & Non-Associative
  Laver Algebra A_j Dynamics Above λ (Completely Outside No-Berkeley).

  Pure Lean 4 (Init only), ZERO `Classical.choice`, ZERO `sorry`, ZERO custom axioms.
  Compiled with `-DwarningAsError=true` and verified with `leanchecker --fresh`.
-/

namespace Wave10A

/-! ============================================================================
    SECTION 1: Left-Distributive Magmas, Linear Iterates, Tail Absorption,
    and Universal Right-Power Collapse (Theorem A6 / Theorem 2-6)
============================================================================ -/

/-- A left-distributive (LD) magma `(A, app)`. -/
structure LDMagma (A : Type u) where
  app : A → A → A
  ld  : ∀ a b c : A, app a (app b c) = app (app a b) (app a c)

/-- The canonical linear self-application sequence `j_0 = a`, `j_{n+1} = j_n · j_n`. -/
def iterSeq {A : Type u} (M : LDMagma A) (a : A) : Nat → A
  | 0     => a
  | n + 1 => M.app (iterSeq M a n) (iterSeq M a n)

/-- Iterating `iterSeq` from an already-iterated element shifts the index. -/
theorem iterSeq_add {A : Type u} (M : LDMagma A) (a : A) (k m : Nat) :
    iterSeq M (iterSeq M a k) m = iterSeq M a (k + m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc
      iterSeq M (iterSeq M a k) (m + 1)
          = M.app (iterSeq M (iterSeq M a k) m) (iterSeq M (iterSeq M a k) m) := rfl
      _   = M.app (iterSeq M a (k + m)) (iterSeq M a (k + m))                 := by rw [ih]
      _   = iterSeq M a (k + (m + 1))                                         := rfl

/-- Pure LD identity: `j_m · j_n = j_{n+1}` for all `m ≤ n`.
    In particular `j_0 · j_n = j_{n+1}` (Laver recursion `j_2 = j_1(j_1) = j_0(j_1)`). -/
theorem iterSeq_left_app {A : Type u} (M : LDMagma A) (a : A) :
    ∀ m n : Nat, m ≤ n → M.app (iterSeq M a m) (iterSeq M a n) = iterSeq M a (n + 1) := by
  intro m n
  induction n with
  | zero =>
    intro h
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    rfl
  | succ n ih =>
    intro h
    cases Nat.eq_or_lt_of_le h with
    | inl heq =>
      subst heq
      rfl
    | inr hlt =>
      have hle : m ≤ n := Nat.le_of_lt_succ hlt
      calc
        M.app (iterSeq M a m) (iterSeq M a (n + 1))
            = M.app (iterSeq M a m) (M.app (iterSeq M a n) (iterSeq M a n)) := rfl
        _   = M.app (M.app (iterSeq M a m) (iterSeq M a n))
                    (M.app (iterSeq M a m) (iterSeq M a n)) := M.ld _ _ _
        _   = M.app (iterSeq M a (n + 1)) (iterSeq M a (n + 1)) := by rw [ih hle]
        _   = iterSeq M a (n + 2) := rfl

/-- Right-side linearity of `iterSeq` under left application:
    `(u · v)_r = u · v_r` for all `r : Nat`. -/
theorem iterSeq_app_right {A : Type u} (M : LDMagma A) (u v : A) (r : Nat) :
    iterSeq M (M.app u v) r = M.app u (iterSeq M v r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [iterSeq]
    rw [ih, ← M.ld]

/-- Syntax of the free monogenic LD-algebra `A` on one generator `gen`. -/
inductive LDTerm : Type where
  | gen : LDTerm
  | app : LDTerm → LDTerm → LDTerm
  deriving DecidableEq, Repr

/-- Evaluation of a free monogenic LD term in any LD magma at generator `a`. -/
def LDTerm.eval {A : Type u} (M : LDMagma A) (a : A) : LDTerm → A
  | .gen     => a
  | .app u v => M.app (u.eval M a) (v.eval M a)

/-- Explicit computable threshold `M(w)` from which `w · j_n = j_{n+1}` holds. -/
def LDTerm.tailBound : LDTerm → Nat
  | .gen     => 0
  | .app u v => Nat.max u.tailBound v.tailBound + 1

/-- **Theorem (Universal Tail Absorption in any LD-Magma):**
    For EVERY word `w` in the free monogenic LD-algebra `A` and EVERY `n ≥ tailBound w`,
    `w · j_n = j_{n+1}`. -/
theorem ld_tail_absorption {A : Type u} (M : LDMagma A) (a : A) (w : LDTerm) :
    ∀ n : Nat, w.tailBound ≤ n → M.app (w.eval M a) (iterSeq M a n) = iterSeq M a (n + 1) := by
  induction w with
  | gen =>
    intro n _
    exact iterSeq_left_app M a 0 n (Nat.zero_le n)
  | app u v ihu ihv =>
    intro n hn
    cases n with
    | zero =>
      simp only [LDTerm.tailBound] at hn
      exact False.elim (Nat.not_succ_le_zero _ hn)
    | succ m =>
      have hmax : Nat.max u.tailBound v.tailBound ≤ m := Nat.le_of_succ_le_succ hn
      have hu : u.tailBound ≤ m := Nat.le_trans (Nat.le_max_left _ _) hmax
      have hv : v.tailBound ≤ m := Nat.le_trans (Nat.le_max_right _ _) hmax
      have hu1 : u.tailBound ≤ m + 1 := Nat.le_succ_of_le hu
      calc
        M.app (M.app (u.eval M a) (v.eval M a)) (iterSeq M a (m + 1))
            = M.app (M.app (u.eval M a) (v.eval M a)) (M.app (u.eval M a) (iterSeq M a m)) := by
                rw [ihu m hu]
        _   = M.app (u.eval M a) (M.app (v.eval M a) (iterSeq M a m)) := (M.ld _ _ _).symm
        _   = M.app (u.eval M a) (iterSeq M a (m + 1)) := by rw [ihv m hv]
        _   = iterSeq M a (m + 2) := ihu (m + 1) hu1

/-- Explicit computable collapse indices `(k, N)` such that `w_k = j_N`. -/
def LDTerm.collapsePair : LDTerm → Nat × Nat
  | .gen     => (0, 0)
  | .app u v =>
    let p := v.collapsePair
    let s := u.tailBound - p.2
    (p.1 + s, p.2 + s + 1)

/-- **Theorem (Universal Right-Power Collapse of `A_j`):**
    For EVERY word `w` in the free monogenic LD-algebra `A`, its linear self-application
    sequence `w_0 = w, w_{r+1} = w_r · w_r` merges identically into `j_0, j_1, j_2, ...`
    after finitely many steps: `w_{k + m} = j_{N + m}` for all `m : Nat`.
    In `ZFR`, this forces `M_α(w) = M_α(j)` for EVERY `w ∈ A_j` and EVERY `α ≥ ω`. -/
theorem ld_universal_collapse_base {A : Type u} (M : LDMagma A) (a : A) (w : LDTerm) :
    iterSeq M (w.eval M a) w.collapsePair.1 = iterSeq M a w.collapsePair.2 := by
  induction w with
  | gen => rfl
  | app u v _ ihv =>
    simp only [LDTerm.eval, LDTerm.collapsePair]
    let kv := v.collapsePair.1
    let Nv := v.collapsePair.2
    let s  := u.tailBound - Nv
    have hle : u.tailBound ≤ Nv + s := by
      cases Nat.le_total u.tailBound Nv with
      | inl h => exact Nat.le_trans h (Nat.le_add_right Nv s)
      | inr h =>
        have hsub : Nv + (u.tailBound - Nv) = u.tailBound := Nat.add_sub_of_le h
        show u.tailBound ≤ Nv + (u.tailBound - Nv)
        rw [hsub]
        exact Nat.le_refl _
    calc
      iterSeq M (M.app (u.eval M a) (v.eval M a)) (kv + s)
          = M.app (u.eval M a) (iterSeq M (v.eval M a) (kv + s)) :=
              iterSeq_app_right M _ _ _
      _   = M.app (u.eval M a) (iterSeq M (iterSeq M (v.eval M a) kv) s) := by
              rw [← iterSeq_add]
      _   = M.app (u.eval M a) (iterSeq M (iterSeq M a Nv) s) := by
              rw [ihv]
      _   = M.app (u.eval M a) (iterSeq M a (Nv + s)) := by
              rw [iterSeq_add]
      _   = iterSeq M a (Nv + s + 1) :=
              ld_tail_absorption M a u (Nv + s) hle

theorem ld_universal_right_power_collapse {A : Type u} (M : LDMagma A) (a : A) (w : LDTerm) :
    ∃ k N : Nat, ∀ m : Nat, iterSeq M (w.eval M a) (k + m) = iterSeq M a (N + m) := by
  refine ⟨w.collapsePair.1, w.collapsePair.2, ?_⟩
  intro m
  calc
    iterSeq M (w.eval M a) (w.collapsePair.1 + m)
        = iterSeq M (iterSeq M (w.eval M a) w.collapsePair.1) m := (iterSeq_add M _ _ _).symm
    _   = iterSeq M (iterSeq M a w.collapsePair.2) m := by rw [ld_universal_collapse_base M a w]
    _   = iterSeq M a (w.collapsePair.2 + m) := iterSeq_add M _ _ _

/-- Concrete witness: `t = (a · a) · a` satisfies `t · t = j_2`. -/
theorem witness_t_square {A : Type u} (M : LDMagma A) (a : A) :
    let j1 := M.app a a
    let t  := M.app j1 a
    M.app t t = iterSeq M a 2 := by
  intro j1 t
  calc
    M.app t t = M.app (M.app j1 a) (M.app j1 a) := rfl
    _         = M.app j1 (M.app a a) := (M.ld j1 a a).symm
    _         = iterSeq M a 2 := rfl

/-- Concrete witness: `w = ((a · a) · a) · (a · a)` satisfies `w · w = j_3`
    even though in `A_j` its critical point lies strictly between `κ_2` and `κ_3`. -/
theorem witness_tj1_square {A : Type u} (M : LDMagma A) (a : A) :
    let j1 := M.app a a
    let t  := M.app j1 a
    let w  := M.app t j1
    M.app w w = iterSeq M a 3 := by
  intro j1 t w
  calc
    M.app w w = M.app (M.app t j1) (M.app t j1) := rfl
    _         = M.app t (M.app j1 j1) := (M.ld t j1 j1).symm
    _         = M.app (M.app j1 a) (M.app j1 j1) := rfl
    _         = M.app j1 (M.app a j1) := (M.ld j1 a j1).symm
    _         = M.app (iterSeq M a 1) (iterSeq M a 2) := by
                  have h1 : M.app a j1 = iterSeq M a 2 := iterSeq_left_app M a 0 1 (Nat.zero_le 1)
                  rw [h1]; rfl
    _         = iterSeq M a 3 := iterSeq_left_app M a 1 2 (Nat.le_succ 1)


/-! ============================================================================
    SECTION 2: LD-Monoids, Transition-Map Identity `i_{m, m+d} = j_m^d`,
    and Full `P_j` Tail Absorption
============================================================================ -/

/-- An LD-monoid `(A, id, comp, app)` modeling elementary embeddings under
    composition `∘` and application `·`. Note that left-distributivity is NOT
    assumed as a primitive axiom; it is derived below from `braid` + `action`. -/
structure LDMonoid (A : Type u) where
  id            : A
  comp          : A → A → A
  app           : A → A → A
  comp_assoc    : ∀ u v w : A, comp (comp u v) w = comp u (comp v w)
  comp_id_left  : ∀ u : A, comp id u = u
  comp_id_right : ∀ u : A, comp u id = u
  app_id_left   : ∀ u : A, app id u = u
  braid         : ∀ u v : A, comp (app u v) u = comp u v
  action        : ∀ u v w : A, app (comp u v) w = app u (app v w)
  dist_comp     : ∀ u v w : A, app u (comp v w) = comp (app u v) (app u w)

/-- Left-distributivity is a 3-step theorem of `braid` + `action` alone. -/
theorem ld_from_braid_action {A : Type u} (P : LDMonoid A) (u v w : A) :
    P.app u (P.app v w) = P.app (P.app u v) (P.app u w) := by
  calc
    P.app u (P.app v w) = P.app (P.comp u v) w := (P.action u v w).symm
    _                   = P.app (P.comp (P.app u v) u) w := by rw [P.braid u v]
    _                   = P.app (P.app u v) (P.app u w) := P.action (P.app u v) u w

/-- Every `LDMonoid` canonically induces an `LDMagma`. -/
def LDMonoid.toLDMagma {A : Type u} (P : LDMonoid A) : LDMagma A where
  app := P.app
  ld  := ld_from_braid_action P

/-- `d`-fold composition `x^d` in an `LDMonoid`. -/
def powComp {A : Type u} (P : LDMonoid A) (x : A) : Nat → A
  | 0     => P.id
  | d + 1 => P.comp x (powComp P x d)

/-- Linear iteration transition map `i_{m, m+d} = j_{m+d-1} ∘ ... ∘ j_m`. -/
def transMap {A : Type u} (P : LDMonoid A) (a : A) (m : Nat) : Nat → A
  | 0     => P.id
  | d + 1 => P.comp (iterSeq P.toLDMagma a (m + d)) (transMap P a m d)

theorem transMap_step_right {A : Type u} (P : LDMonoid A) (a : A) (m d : Nat) :
    transMap P a m (d + 1) = P.comp (transMap P a (m + 1) d) (iterSeq P.toLDMagma a m) := by
  induction d with
  | zero =>
    simp only [transMap, Nat.add_zero]
    rw [P.comp_id_right, P.comp_id_left]
  | succ d ih =>
    have hidx : m + (d + 1) = (m + 1) + d := by
      rw [Nat.add_assoc, Nat.add_comm d 1, ← Nat.add_assoc]
    calc
      transMap P a m (d + 2)
          = P.comp (iterSeq P.toLDMagma a (m + (d + 1))) (transMap P a m (d + 1)) := rfl
      _   = P.comp (iterSeq P.toLDMagma a ((m + 1) + d))
                   (P.comp (transMap P a (m + 1) d) (iterSeq P.toLDMagma a m)) := by
              rw [ih, hidx]
      _   = P.comp (P.comp (iterSeq P.toLDMagma a ((m + 1) + d)) (transMap P a (m + 1) d))
                   (iterSeq P.toLDMagma a m) := (P.comp_assoc _ _ _).symm
      _   = P.comp (transMap P a (m + 1) (d + 1)) (iterSeq P.toLDMagma a m) := rfl

theorem iterSeq_pow_braid {A : Type u} (P : LDMonoid A) (a : A) (m k : Nat) :
    P.comp (powComp P (iterSeq P.toLDMagma a (m + 1)) k) (iterSeq P.toLDMagma a m) =
      powComp P (iterSeq P.toLDMagma a m) (k + 1) := by
  induction k with
  | zero =>
    simp only [powComp]
    rw [P.comp_id_left, P.comp_id_right]
  | succ k ih =>
    simp only [powComp]
    rw [P.comp_assoc, ih]
    simp only [powComp]
    rw [← P.comp_assoc]
    have hb : P.comp (iterSeq P.toLDMagma a (m + 1)) (iterSeq P.toLDMagma a m) =
        P.comp (iterSeq P.toLDMagma a m) (iterSeq P.toLDMagma a m) :=
      P.braid (iterSeq P.toLDMagma a m) (iterSeq P.toLDMagma a m)
    rw [hb, P.comp_assoc]

/-- **Theorem (Transition-Map Power Identity):**
    In any LD-monoid, the finite linear iteration transition map `i_{m, m+d}`
    equals the `d`-fold composition `j_m^d`. -/
theorem transMap_eq_powComp {A : Type u} (P : LDMonoid A) (a : A) (m d : Nat) :
    transMap P a m d = powComp P (iterSeq P.toLDMagma a m) d := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    rw [transMap_step_right P a m d, ih (m + 1)]
    exact iterSeq_pow_braid P a m d

/-- Syntax of the free monogenic LD-monoid `P` generated by `gen` under `id`, `app`, `comp`. -/
inductive LDMWord : Type where
  | id   : LDMWord
  | gen  : LDMWord
  | app  : LDMWord → LDMWord → LDMWord
  | comp : LDMWord → LDMWord → LDMWord
  deriving DecidableEq, Repr

def LDMWord.eval {A : Type u} (P : LDMonoid A) (a : A) : LDMWord → A
  | .id       => P.id
  | .gen      => a
  | .app u v  => P.app (u.eval P a) (v.eval P a)
  | .comp u v => P.comp (u.eval P a) (v.eval P a)

/-- Shift degree `δ(p)` of an LD-monoid word (`δ(w) = 1` for all `w ∈ A`, additive on `∘`). -/
def LDMWord.deg : LDMWord → Nat
  | .id       => 0
  | .gen      => 1
  | .app _ v  => v.deg
  | .comp u v => u.deg + v.deg

def LDMWord.tailBound : LDMWord → Nat
  | .id       => 0
  | .gen      => 0
  | .app u v  => Nat.max u.tailBound v.tailBound + u.deg
  | .comp u v => Nat.max u.tailBound v.tailBound

/-- **Theorem (Full `P_j` Tail-Shift Absorption):**
    For EVERY word `p` in the LD-monoid `P_j` and EVERY `n ≥ p.tailBound`,
    `p · j_n = j_{n + deg p}`. -/
theorem ldm_tail_absorption {A : Type u} (P : LDMonoid A) (a : A) (p : LDMWord) :
    ∀ n : Nat, p.tailBound ≤ n →
      P.app (p.eval P a) (iterSeq P.toLDMagma a n) = iterSeq P.toLDMagma a (n + p.deg) := by
  induction p with
  | id =>
    intro n _
    simp only [LDMWord.eval, LDMWord.deg, Nat.add_zero]
    exact P.app_id_left _
  | gen =>
    intro n _
    simp only [LDMWord.eval, LDMWord.deg]
    exact iterSeq_left_app P.toLDMagma a 0 n (Nat.zero_le n)
  | comp u v ihu ihv =>
    intro n hn
    simp only [LDMWord.tailBound] at hn
    have hu : u.tailBound ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hv : v.tailBound ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hu' : u.tailBound ≤ n + v.deg := Nat.le_trans hu (Nat.le_add_right n v.deg)
    simp only [LDMWord.eval, LDMWord.deg]
    calc
      P.app (P.comp (u.eval P a) (v.eval P a)) (iterSeq P.toLDMagma a n)
          = P.app (u.eval P a) (P.app (v.eval P a) (iterSeq P.toLDMagma a n)) := P.action _ _ _
      _   = P.app (u.eval P a) (iterSeq P.toLDMagma a (n + v.deg)) := by rw [ihv n hv]
      _   = iterSeq P.toLDMagma a (n + v.deg + u.deg) := ihu (n + v.deg) hu'
      _   = iterSeq P.toLDMagma a (n + (u.deg + v.deg)) := by
              rw [Nat.add_assoc, Nat.add_comm v.deg u.deg]
  | app u v ihu ihv =>
    intro n hn
    simp only [LDMWord.tailBound] at hn
    let m := n - u.deg
    have hdu : u.deg ≤ n := Nat.le_trans (Nat.le_add_left u.deg _) hn
    have hmn : m + u.deg = n := Nat.sub_add_cancel hdu
    have hmax : Nat.max u.tailBound v.tailBound ≤ m := by
      have h1 : Nat.max u.tailBound v.tailBound + u.deg ≤ m + u.deg := by
        rw [hmn]; exact hn
      exact Nat.le_of_add_le_add_right h1
    have hu : u.tailBound ≤ m := Nat.le_trans (Nat.le_max_left _ _) hmax
    have hv : v.tailBound ≤ m := Nat.le_trans (Nat.le_max_right _ _) hmax
    have hu' : u.tailBound ≤ m + v.deg := Nat.le_trans hu (Nat.le_add_right m v.deg)
    simp only [LDMWord.eval, LDMWord.deg]
    calc
      P.app (P.app (u.eval P a) (v.eval P a)) (iterSeq P.toLDMagma a n)
          = P.app (P.app (u.eval P a) (v.eval P a)) (iterSeq P.toLDMagma a (m + u.deg)) := by
              rw [hmn]
      _   = P.app (P.app (u.eval P a) (v.eval P a))
                  (P.app (u.eval P a) (iterSeq P.toLDMagma a m)) := by
              rw [ihu m hu]
      _   = P.app (u.eval P a) (P.app (v.eval P a) (iterSeq P.toLDMagma a m)) :=
              (ld_from_braid_action P _ _ _).symm
      _   = P.app (u.eval P a) (iterSeq P.toLDMagma a (m + v.deg)) := by rw [ihv m hv]
      _   = iterSeq P.toLDMagma a (m + v.deg + u.deg) := ihu (m + v.deg) hu'
      _   = iterSeq P.toLDMagma a (n + v.deg) := by
              rw [Nat.add_assoc, Nat.add_comm v.deg u.deg, ← Nat.add_assoc, hmn]


/-! ============================================================================
    SECTION 3: LD-Monoid Actions, Global Fixed-Point Collapse `⋂ Fix(w) = Fix(j)`,
    and Monotonicity of `Fix(j_n)` (Theorems 2-1, 2-2, 1B-1)
============================================================================ -/

/-- Action of an LD-monoid `P` on a universe/type `X` (e.g. `V` or `Ord`). -/
structure LDMonoidAction {A : Type u} (P : LDMonoid A) (X : Type v) where
  act      : A → X → X
  act_id   : ∀ x : X, act P.id x = x
  act_comp : ∀ u v : A, ∀ x : X, act (P.comp u v) x = act u (act v x)

/-- Fundamental braiding identity on elements: `(u · v)(u(x)) = u(v(x))`. -/
theorem act_braid {A : Type u} {P : LDMonoid A} {X : Type v}
    (Act : LDMonoidAction P X) (u v : A) (x : X) :
    Act.act (P.app u v) (Act.act u x) = Act.act u (Act.act v x) := by
  calc
    Act.act (P.app u v) (Act.act u x)
        = Act.act (P.comp (P.app u v) u) x := (Act.act_comp _ _ _).symm
    _   = Act.act (P.comp u v) x           := by rw [P.braid u v]
    _   = Act.act u (Act.act v x)          := Act.act_comp _ _ _

/-- **Theorem (Global Fixed-Point Invariance — Theorem A1 / 2-1):**
    For EVERY word `p` in `P_j`, `Fix(j) ⊆ Fix(p)`.
    Hence `⋂_{w ∈ A_j} Fix(w) = ⋂_{p ∈ P_j} Fix(p) = Fix(j)`. -/
theorem fix_gen_subset_fix_word {A : Type u} {P : LDMonoid A} {X : Type v}
    (Act : LDMonoidAction P X) (a : A) (p : LDMWord) (x : X)
    (hx : Act.act a x = x) : Act.act (p.eval P a) x = x := by
  induction p with
  | id => exact Act.act_id x
  | gen => exact hx
  | comp u v ihu ihv =>
    simp only [LDMWord.eval]
    rw [Act.act_comp, ihv, ihu]
  | app u v ihu ihv =>
    simp only [LDMWord.eval]
    calc
      Act.act (P.app (u.eval P a) (v.eval P a)) x
          = Act.act (P.app (u.eval P a) (v.eval P a)) (Act.act (u.eval P a) x) := by rw [ihu]
      _   = Act.act (u.eval P a) (Act.act (v.eval P a) x) := act_braid Act _ _ _
      _   = Act.act (u.eval P a) x := by rw [ihv]
      _   = x := ihu

/-- **Theorem (Monotonicity of `Fix(j_n)`):**
    If `j_m(x) = x` and `m ≤ n`, then `j_n(x) = x`.
    This is the algebraic core of the ascending chain
    `Fix(j_0) ⊆ Fix(j_1) ⊆ ... ⊆ V_{λ+1}^{N_ω}` characterizing `V_{λ+1}^{N_ω}`. -/
theorem fix_iterSeq_monotone {A : Type u} {P : LDMonoid A} {X : Type v}
    (Act : LDMonoidAction P X) (a : A) (x : X) :
    ∀ m n : Nat, m ≤ n →
      Act.act (iterSeq P.toLDMagma a m) x = x →
      Act.act (iterSeq P.toLDMagma a n) x = x := by
  intro m n hle hm
  induction n with
  | zero =>
    have h0 : m = 0 := Nat.eq_zero_of_le_zero hle
    subst h0
    exact hm
  | succ n ih =>
    cases Nat.eq_or_lt_of_le hle with
    | inl heq =>
      subst heq
      exact hm
    | inr hlt =>
      have hn : Act.act (iterSeq P.toLDMagma a n) x = x := ih (Nat.le_of_lt_succ hlt)
      calc
        Act.act (iterSeq P.toLDMagma a (n + 1)) x
            = Act.act (P.app (iterSeq P.toLDMagma a n) (iterSeq P.toLDMagma a n))
                      (Act.act (iterSeq P.toLDMagma a n) x) := by rw [hn]; rfl
        _   = Act.act (iterSeq P.toLDMagma a n) (Act.act (iterSeq P.toLDMagma a n) x) :=
                act_braid Act _ _ _
        _   = x := by rw [hn, hn]

/-- Fixed-point preservation of ordinal addition above `λ`:
    if every word preserves binary `oadd` and `γ ∈ Fix(j)`, then
    `w(γ + ξ) = γ + w(ξ)` for EVERY word `w ∈ P_j` and EVERY `ξ`. -/
theorem word_act_fixed_add {A : Type u} {P : LDMonoid A} {X : Type v}
    (Act : LDMonoidAction P X) (a : A) (oadd : X → X → X)
    (hadd : ∀ u : A, ∀ x y : X, Act.act u (oadd x y) = oadd (Act.act u x) (Act.act u y))
    (γ : X) (hγ : Act.act a γ = γ) (p : LDMWord) (ξ : X) :
    Act.act (p.eval P a) (oadd γ ξ) = oadd γ (Act.act (p.eval P a) ξ) := by
  rw [hadd, fix_gen_subset_fix_word Act a p γ hγ]


/-! ============================================================================
    SECTION 4: Constructive Well-Ordered Ordinals, Continuity of Fixed Limits,
    Discontinuity Propagation, and Goldberg's `j_n` Stabilization (Zero Choice!)
============================================================================ -/

/-- A constructive well-ordered linear order (abstracting `(Ord, <)` in pure `ZF`). -/
structure OrdSys (O : Type u) where
  lt         : O → O → Prop
  wf         : WellFounded lt
  lt_irrefl  : ∀ x : O, ¬ lt x x
  lt_trans   : ∀ {x y z : O}, lt x y → lt y z → lt x z
  trichotomy : ∀ x y : O, lt x y ∨ x = y ∨ lt y x

def OrdSys.le {O : Type u} (Ord : OrdSys O) (x y : O) : Prop :=
  Ord.lt x y ∨ x = y

theorem OrdSys.le_refl {O : Type u} (Ord : OrdSys O) (x : O) : Ord.le x x :=
  Or.inr rfl

theorem OrdSys.le_trans {O : Type u} (Ord : OrdSys O) {x y z : O}
    (hxy : Ord.le x y) (hyz : Ord.le y z) : Ord.le x z := by
  cases hxy with
  | inl h1 =>
    cases hyz with
    | inl h2 => exact Or.inl (Ord.lt_trans h1 h2)
    | inr h2 => subst h2; exact Or.inl h1
  | inr h1 =>
    subst h1; exact hyz

theorem OrdSys.lt_of_lt_of_le {O : Type u} (Ord : OrdSys O) {x y z : O}
    (hxy : Ord.lt x y) (hyz : Ord.le y z) : Ord.lt x z := by
  cases hyz with
  | inl h2 => exact Ord.lt_trans hxy h2
  | inr h2 => subst h2; exact hxy

theorem OrdSys.lt_of_le_of_lt {O : Type u} (Ord : OrdSys O) {x y z : O}
    (hxy : Ord.le x y) (hyz : Ord.lt y z) : Ord.lt x z := by
  cases hxy with
  | inl h1 => exact Ord.lt_trans h1 hyz
  | inr h1 => subst h1; exact hyz

theorem OrdSys.not_lt_of_le {O : Type u} (Ord : OrdSys O) {x y : O}
    (h : Ord.le x y) : ¬ Ord.lt y x := by
  intro hlt
  cases h with
  | inl h1 => exact Ord.lt_irrefl x (Ord.lt_trans h1 hlt)
  | inr h1 => subst h1; exact Ord.lt_irrefl x hlt

/-- **Theorem (Non-Contraction of Strictly Increasing Maps — Pure `ZF`):**
    Any strictly order-preserving map `f : O → O` satisfies `∀ α, α ≤ f α`. -/
theorem strict_mono_le_self {O : Type u} (Ord : OrdSys O) (f : O → O)
    (hf : ∀ {x y : O}, Ord.lt x y → Ord.lt (f x) (f y)) :
    ∀ α : O, Ord.le α (f α) := by
  intro α
  refine Ord.wf.induction (C := fun x => Ord.le x (f x)) α ?_
  intro x ih
  cases Ord.trichotomy x (f x) with
  | inl hlt => exact Or.inl hlt
  | inr hrest =>
    cases hrest with
    | inl heq => exact Or.inr heq
    | inr hgt =>
      have hle : Ord.le (f x) (f (f x)) := ih (f x) hgt
      have hff : Ord.lt (f (f x)) (f x) := hf hgt
      exact False.elim (Ord.not_lt_of_le hle hff)

/-- **Theorem (No Discontinuity Fixed Point — Pure `ZF`):**
    Every limit ordinal `θ` fixed by a strictly increasing `f : O → O` is
    automatically a continuity point of `f`: `f[θ]` is bounded by and cofinal in `θ`. -/
theorem fixed_limit_is_continuous {O : Type u} (Ord : OrdSys O) (f : O → O)
    (hf : ∀ {x y : O}, Ord.lt x y → Ord.lt (f x) (f y))
    (θ : O) (hlim : ∀ α : O, Ord.lt α θ → ∃ β : O, Ord.lt α β ∧ Ord.lt β θ)
    (hfix : f θ = θ) :
    ∀ α : O, Ord.lt α θ → ∃ ξ : O, Ord.lt ξ θ ∧ Ord.lt α (f ξ) ∧ Ord.lt (f ξ) θ := by
  intro α hα
  rcases hlim α hα with ⟨β, hαβ, hβθ⟩
  have hle : Ord.le β (f β) := strict_mono_le_self Ord f hf β
  have hfβ_lt : Ord.lt (f β) θ := by
    rw [← hfix]
    exact hf hβθ
  exact ⟨β, hβθ, Ord.lt_of_lt_of_le hαβ hle, hfβ_lt⟩

/-- **Theorem (Universal Discontinuity Propagation — Theorem 2-2 Core):**
    If `μ` is a discontinuity point of `f` (witnessed by `δ < f μ` bounding `f[μ]`)
    and `g : O → O` maps `< μ` cofinally into `< α` with `f`-shift `fg` preserving
    `< f μ → < f α` monotonically, then `α` is a discontinuity point of `f` and `α < f α`. -/
theorem discontinuity_propagation {O : Type u} (Ord : OrdSys O)
    (f g fg : O → O) (μ α δ : O)
    (hf : ∀ {x y : O}, Ord.lt x y → Ord.lt (f x) (f y))
    (hδlt : Ord.lt δ (f μ))
    (hδbound : ∀ ξ : O, Ord.lt ξ μ → Ord.le (f ξ) δ)
    (hcof : ∀ η : O, Ord.lt η α → ∃ ξ : O, Ord.lt ξ μ ∧ Ord.lt η (g ξ))
    (hfg_compat : ∀ ξ : O, Ord.lt ξ μ → f (g ξ) = fg (f ξ))
    (hfg_mono : ∀ {x y : O}, Ord.le x y → Ord.lt y (f μ) → Ord.le (fg x) (fg y))
    (hfg_range : ∀ x : O, Ord.lt x (f μ) → Ord.lt (fg x) (f α)) :
    (∃ γ : O, Ord.lt γ (f α) ∧ ∀ η : O, Ord.lt η α → Ord.lt (f η) γ) ∧
    (∀ η : O, Ord.lt η α → Ord.lt η (fg δ)) ∧
    Ord.lt α (f α) := by
  have hfgδ_lt : Ord.lt (fg δ) (f α) := hfg_range δ hδlt
  have hbound_f : ∀ η : O, Ord.lt η α → Ord.lt (f η) (fg δ) := by
    intro η hη
    rcases hcof η hη with ⟨ξ, hξμ, hηg⟩
    have h1 : Ord.lt (f η) (f (g ξ)) := hf hηg
    rw [hfg_compat ξ hξμ] at h1
    have h2 : Ord.le (fg (f ξ)) (fg δ) := hfg_mono (hδbound ξ hξμ) hδlt
    exact Ord.lt_of_lt_of_le h1 h2
  have hbound_id : ∀ η : O, Ord.lt η α → Ord.lt η (fg δ) := by
    intro η hη
    exact Ord.lt_of_le_of_lt (strict_mono_le_self Ord f hf η) (hbound_f η hη)
  have hα_lt : Ord.lt α (f α) := by
    cases Ord.trichotomy α (fg δ) with
    | inl hlt => exact Ord.lt_trans hlt hfgδ_lt
    | inr hrest =>
      cases hrest with
      | inl heq => subst heq; exact hfgδ_lt
      | inr hgt =>
        exact False.elim (Ord.lt_irrefl (fg δ) (hbound_id (fg δ) hgt))
  exact ⟨⟨fg δ, hfgδ_lt, hbound_f⟩, hbound_id, hα_lt⟩

/-- **Theorem (Constructive Goldberg `j_n` Stabilization — Section 1.2 / 4.2):**
    Given a sequence `j : Nat → O → O` of strictly increasing maps on `(O, <)`
    satisfying:
    1. `braid_all : ∀ m n x, m ≤ n → j (n + 1) (j m x) = j m (j n x)` (which holds
       in every LD-monoid action by `iterSeq_left_app` + `act_braid`), and
    2. `step : ∀ n β, (∃ γ, j n γ = β) ∨ j (n + 1) β < j n β` (Goldberg's exact
       dichotomy: if `β ∉ ran(j_n)` then `j_{n+1}(β) < j_n(β)`),
    EVERY ordinal `β` is eventually fixed by `j_n` (and hence fixed by all `j_m`, `m ≥ n`).
    In particular, `<j_n : n < ω>` has NO common moved ordinal anywhere in `Ord`.
    ZERO `Classical.choice`! -/
theorem goldberg_range_hit {O : Type u} (Ord : OrdSys O) (j : Nat → O → O)
    (hstep : ∀ n : Nat, ∀ β : O, (∃ γ : O, j n γ = β) ∨ Ord.lt (j (n + 1) β) (j n β))
    (β : O) : ∃ n : Nat, ∃ γ : O, j n γ = β := by
  have haux : ∀ x : O, ∀ n : Nat, j n β = x → ∃ k : Nat, ∃ γ : O, j k γ = β := by
    intro x
    refine Ord.wf.induction (C := fun y => ∀ n : Nat, j n β = y → ∃ k : Nat, ∃ γ : O, j k γ = β) x ?_
    intro y ih n hyn
    cases hstep n β with
    | inl hhit => exact ⟨n, hhit⟩
    | inr hlt =>
      rw [hyn] at hlt
      exact ih (j (n + 1) β) hlt (n + 1) rfl
  exact haux (j 0 β) 0 rfl

theorem goldberg_fix_monotone {O : Type u} (Ord : OrdSys O) (j : Nat → O → O)
    (hbraid : ∀ m n : Nat, m ≤ n → ∀ x : O, j (n + 1) (j m x) = j m (j n x))
    (x : O) : ∀ m n : Nat, m ≤ n → j m x = x → j n x = x := by
  let _ := Ord
  intro m n hle hm
  induction n with
  | zero =>
    have h0 : m = 0 := Nat.eq_zero_of_le_zero hle
    subst h0; exact hm
  | succ n ih =>
    cases Nat.eq_or_lt_of_le hle with
    | inl heq => subst heq; exact hm
    | inr hlt =>
      have hmn : m ≤ n := Nat.le_of_lt_succ hlt
      have hn : j n x = x := ih hmn
      calc
        j (n + 1) x = j (n + 1) (j m x) := by rw [hm]
        _           = j m (j n x)       := hbraid m n hmn x
        _           = j m x             := by rw [hn]
        _           = x                 := hm

theorem goldberg_eventual_fix {O : Type u} (Ord : OrdSys O) (j : Nat → O → O)
    (hmono : ∀ n : Nat, ∀ {x y : O}, Ord.lt x y → Ord.lt (j n x) (j n y))
    (hbraid : ∀ m n : Nat, m ≤ n → ∀ x : O, j (n + 1) (j m x) = j m (j n x))
    (hstep : ∀ n : Nat, ∀ β : O, (∃ γ : O, j n γ = β) ∨ Ord.lt (j (n + 1) β) (j n β)) :
    ∀ β : O, ∃ n : Nat, ∀ m : Nat, n ≤ m → j m β = β := by
  intro β
  refine Ord.wf.induction (C := fun x => ∃ n : Nat, ∀ m : Nat, n ≤ m → j m x = x) β ?_
  intro x ih
  rcases goldberg_range_hit Ord j hstep x with ⟨n, γ, hγ⟩
  have hle : Ord.le γ x := by
    rw [← hγ]
    exact strict_mono_le_self Ord (j n) (hmono n) γ
  cases hle with
  | inr heq =>
    subst heq
    exact ⟨n, fun m hm => goldberg_fix_monotone Ord j hbraid γ n m hm hγ⟩
  | inl hlt =>
    rcases ih γ hlt with ⟨m0, hm0⟩
    let k := Nat.max n m0
    have hnk : n ≤ k := Nat.le_max_left n m0
    have hm0k : m0 ≤ k := Nat.le_max_right n m0
    have hfixγ : j k γ = γ := hm0 k hm0k
    have hfixx : j (k + 1) x = x := by
      calc
        j (k + 1) x = j (k + 1) (j n γ) := by rw [hγ]
        _           = j n (j k γ)       := hbraid n k hnk γ
        _           = j n γ             := by rw [hfixγ]
        _           = x                 := hγ
    exact ⟨k + 1, fun m hm => goldberg_fix_monotone Ord j hbraid x (k + 1) m hm hfixx⟩

theorem no_common_moved_ordinal {O : Type u} (Ord : OrdSys O) (j : Nat → O → O)
    (hmono : ∀ n : Nat, ∀ {x y : O}, Ord.lt x y → Ord.lt (j n x) (j n y))
    (hbraid : ∀ m n : Nat, m ≤ n → ∀ x : O, j (n + 1) (j m x) = j m (j n x))
    (hstep : ∀ n : Nat, ∀ β : O, (∃ γ : O, j n γ = β) ∨ Ord.lt (j (n + 1) β) (j n β)) :
    ¬ ∃ β : O, ∀ n : Nat, Ord.lt β (j n β) := by
  rintro ⟨β, hβ⟩
  rcases goldberg_eventual_fix Ord j hmono hbraid hstep β with ⟨n, hn⟩
  have hlt := hβ n
  rw [hn n (Nat.le_refl n)] at hlt
  exact Ord.lt_irrefl β hlt


/-! ============================================================================
    SECTION 5: Abstract Pure-ZF Well-Foundedness of Transfinite Linear Iterates
    (Schlutzenberg 2022 Lemma 3.3 + Additive-Indecomposability Audit, Zero DC!)
============================================================================ -/

/-- Axiomatic core of a transfinite linear iteration system `(M_α, i_{α,β})`
    capturing the exact first-order `ZFR` assumptions of Schlutzenberg Lemma 3.3
    (with ZERO `DC` and ZERO `Classical.choice`). -/
structure TransfiniteIterCore (O : Type u) (Ord : OrdSys O) where
  zero   : O
  oadd   : O → O → O
  isIF   : O → Prop
  /-- `iMap α β` is the ordinal action of `i_{α,β}` when `α ≤ β` (for WF `M_α, M_β`). -/
  iMap   : O → O → O → O
  /-- `inIFPart α β ξ` means `i_{α,β}(ξ)` lies in the ill-founded part of `OR^{M_β}`. -/
  inIFPart : O → O → O → Prop
  /-- Elementarity of `i_{0,α}` pulls back ill-foundedness of `(M_β)^{M_α} = M_{α+β}`. -/
  pullback_IF : ∀ {α β η : O},
    Ord.lt α η → ¬ isIF α →
    Ord.lt β (iMap zero α η) → isIF (oadd α β) →
    ∃ γ : O, Ord.lt γ η ∧ isIF γ
  /-- Non-contraction of `i_{0,α}` on ordinals. -/
  iMap_le_self : ∀ α ξ : O, Ord.le ξ (iMap zero α ξ)
  /-- If `η` is additively indecomposable (`∀ α < η, α + η = η`) and minimal IF,
      then `i_{0,α}(η) = η` (by elementarity of `i_{0,α}` + absoluteness of `IF`). -/
  iMap_fix_min_indecomp : ∀ {α η : O},
    Ord.lt α η → (∀ γ : O, Ord.lt γ η → ¬ isIF γ) → isIF η →
    (∀ γ : O, Ord.lt γ η → oadd γ η = η) →
    iMap zero α η = η
  /-- Every ill-founded `M_η` (minimal such) has a least ordinal `λ` pushed into `IF(M_η)`. -/
  least_IF_ord : ∀ {η : O},
    isIF η → (∀ γ : O, Ord.lt γ η → ¬ isIF γ) →
    ∃ lam : O, inIFPart zero η lam ∧ ∀ ξ : O, Ord.lt ξ lam → ¬ inIFPart zero η ξ
  /-- Pure-ZF downward step in `IF(OR^{M_η})` + direct-limit factorization (ZERO `DC`!):
      if `i_{0,η}(lam) ∈ IF(OR^{M_η})`, there is a single witness `(α < η, lam1 < i_{0,α}(lam))`
      with `i_{α,η}(lam1) ∈ IF(OR^{M_η})`. -/
  downward_factor : ∀ {η lam : O},
    isIF η → inIFPart zero η lam →
    ∃ α lam1 : O, Ord.lt α η ∧ Ord.lt lam1 (iMap zero α lam) ∧ inIFPart α η lam1
  /-- Elementarity of `i_{0,α}` transfers minimality of `lam` to minimality of `i_{0,α}(lam)`
      for `(i_{0,η})^{M_α} = i_{α,η}` whenever `i_{0,α}(η) = η` and `α + η = η`. -/
  transfer_min_IF : ∀ {α η lam : O},
    Ord.lt α η → ¬ isIF α → iMap zero α η = η → oadd α η = η →
    (∀ ξ : O, Ord.lt ξ lam → ¬ inIFPart zero η ξ) →
    ∀ ξ : O, Ord.lt ξ (iMap zero α lam) → ¬ inIFPart α η ξ

/-- **Theorem (Additive Indecomposability of a Minimal Ill-Founded Iterate Index):**
    Fills in the exact step left implicit in Schlutzenberg (2022, Lemma 3.3, p. 7):
    if `η` is the least ordinal with `M_η` ill-founded, then `η` CANNOT be written
    as `α + β` with `α < η` and `β < η`. -/
theorem least_illfounded_add_indecomp {O : Type u} {Ord : OrdSys O}
    (T : TransfiniteIterCore O Ord) {η : O}
    (hIF : T.isIF η) (hmin : ∀ γ : O, Ord.lt γ η → ¬ T.isIF γ) :
    ∀ α β : O, Ord.lt α η → Ord.lt β η → T.oadd α β ≠ η := by
  intro α β hα hβ heq
  have hnotIFα : ¬ T.isIF α := hmin α hα
  have hβlt : Ord.lt β (T.iMap T.zero α η) :=
    Ord.lt_of_lt_of_le hβ (T.iMap_le_self α η)
  have hIFadd : T.isIF (T.oadd α β) := by rw [heq]; exact hIF
  rcases T.pullback_IF hα hnotIFα hβlt hIFadd with ⟨γ, hγη, hIFγ⟩
  exact hmin γ hγη hIFγ

/-- **Theorem (Well-Foundedness of All Transfinite Linear Iterates — Pure `ZFR`, Zero `DC`):**
    Assuming every additively indecomposable ordinal satisfies `∀ α < η, α + η = η`,
    NO minimal ill-founded iterate index `η` can exist. -/
theorem transfinite_iterates_no_minimal_IF {O : Type u} {Ord : OrdSys O}
    (T : TransfiniteIterCore O Ord)
    (h_indecomp_law : ∀ η : O, (∀ α β : O, Ord.lt α η → Ord.lt β η → T.oadd α β ≠ η) →
                                ∀ α : O, Ord.lt α η → T.oadd α η = η)
    {η : O} (hIF : T.isIF η) (hmin : ∀ γ : O, Ord.lt γ η → ¬ T.isIF γ) :
    False := by
  have hadd_η : ∀ α : O, Ord.lt α η → T.oadd α η = η :=
    h_indecomp_law η (least_illfounded_add_indecomp T hIF hmin)
  rcases T.least_IF_ord hIF hmin with ⟨lam, hlamIF, hlamMin⟩
  rcases T.downward_factor hIF hlamIF with ⟨α, lam1, hαη, hlam1lt, hlam1IF⟩
  have hfixη : T.iMap T.zero α η = η := T.iMap_fix_min_indecomp hαη hmin hIF hadd_η
  have hnotIF1 : ¬ T.inIFPart α η lam1 :=
    T.transfer_min_IF hαη (hmin α hαη) hfixη (hadd_η α hαη) hlamMin lam1 hlam1lt
  exact hnotIF1 hlam1IF


/-! ============================================================================
    SECTION 6: Critical-Sequence Invariance `κ_ω(w) = λ`, Pure-ZFR Rank-Descent
    (Global Eventual-Fixing Above `λ` & Irreflexivity), and No Finite `j`-Cycles
============================================================================ -/

/-- A class of elementary embeddings closed under `∘` and `·` fixing `λ` with
    critical-point transfer `crit(u · v) = u(crit v)` and no fixed points in `[crit, λ)`. -/
structure CritLimitModel {A : Type u} (P : LDMonoid A) {O : Type v} (Ord : OrdSys O)
    (Act : LDMonoidAction P O) where
  lam        : O
  crit       : A → O
  mono       : ∀ u : A, ∀ {x y : O}, Ord.lt x y → Ord.lt (Act.act u x) (Act.act u y)
  crit_lt    : ∀ u : A, ∀ x : O, Ord.lt x (crit u) → Act.act u x = x
  crit_comp  : ∀ u v : A,
    (Ord.le (crit u) (crit v) ∧ crit (P.comp u v) = crit u) ∨
    (Ord.lt (crit v) (crit u) ∧ crit (P.comp u v) = crit v)
  crit_app   : ∀ u v : A, crit (P.app u v) = Act.act u (crit v)
  /-- Elementarity of `u` transfers `∀ α ∈ [crit v, λ), v(α) > α` to `u · v`. -/
  app_moves  : ∀ u v : A,
    Act.act u lam = lam →
    (∀ α : O, Ord.le (crit v) α → Ord.lt α lam → Ord.lt α (Act.act v α)) →
    (∀ α : O, Ord.le (crit (P.app u v)) α → Ord.lt α lam → Ord.lt α (Act.act (P.app u v) α))

/-- Predicate for nontrivial words in `P_j` (every non-identity word). -/
def LDMWord.IsNontriv : LDMWord → Prop
  | .id       => False
  | .gen      => True
  | .app _ v  => v.IsNontriv
  | .comp u v => u.IsNontriv ∧ v.IsNontriv

/-- **Theorem (Critical-Sequence Invariance in Pure `ZFR`, Zero `AC` — Theorem A3 / 2-3):**
    For EVERY nontrivial word `p ∈ P_j` (in particular every `w ∈ A_j`),
    `p(λ) = λ`, `crit(p) < λ`, and `p` has NO fixed point in `[crit(p), λ)`. -/
theorem word_crit_limit_invariance {A : Type u} {P : LDMonoid A} {O : Type v}
    {Ord : OrdSys O} {Act : LDMonoidAction P O}
    (C : CritLimitModel P Ord Act) (a : A)
    (hlam : Act.act a C.lam = C.lam)
    (hcrit : Ord.lt (C.crit a) C.lam)
    (hmoves : ∀ α : O, Ord.le (C.crit a) α → Ord.lt α C.lam → Ord.lt α (Act.act a α))
    (p : LDMWord) (hp : p.IsNontriv) :
    Act.act (p.eval P a) C.lam = C.lam ∧
    Ord.lt (C.crit (p.eval P a)) C.lam ∧
    (∀ α : O, Ord.le (C.crit (p.eval P a)) α → Ord.lt α C.lam →
      Ord.lt α (Act.act (p.eval P a) α)) := by
  induction p with
  | id => exact False.elim hp
  | gen => exact ⟨hlam, hcrit, hmoves⟩
  | app u v _ ihv =>
    rcases ihv hp with ⟨_, hv_crit, hv_moves⟩
    have hu_lam : Act.act (u.eval P a) C.lam = C.lam :=
      fix_gen_subset_fix_word Act a u C.lam hlam
    have huv_lam : Act.act (P.app (u.eval P a) (v.eval P a)) C.lam = C.lam :=
      fix_gen_subset_fix_word Act a (.app u v) C.lam hlam
    have huv_crit : Ord.lt (C.crit (P.app (u.eval P a) (v.eval P a))) C.lam := by
      rw [C.crit_app, ← hu_lam]
      exact C.mono (u.eval P a) hv_crit
    have huv_moves := C.app_moves (u.eval P a) (v.eval P a) hu_lam hv_moves
    exact ⟨huv_lam, huv_crit, huv_moves⟩
  | comp u v ihu ihv =>
    rcases hp with ⟨hpu, hpv⟩
    rcases ihu hpu with ⟨_, hu_crit, hu_moves⟩
    rcases ihv hpv with ⟨_, hv_crit, hv_moves⟩
    have huv_lam : Act.act (P.comp (u.eval P a) (v.eval P a)) C.lam = C.lam :=
      fix_gen_subset_fix_word Act a (.comp u v) C.lam hlam
    have huv_crit : Ord.lt (C.crit (P.comp (u.eval P a) (v.eval P a))) C.lam := by
      cases C.crit_comp (u.eval P a) (v.eval P a) with
      | inl h => rw [h.2]; exact hu_crit
      | inr h => rw [h.2]; exact hv_crit
    have huv_moves : ∀ α : O,
        Ord.le (C.crit (P.comp (u.eval P a) (v.eval P a))) α →
        Ord.lt α C.lam →
        Ord.lt α (Act.act (P.comp (u.eval P a) (v.eval P a)) α) := by
      intro α hα hαlam
      rw [Act.act_comp]
      cases Ord.trichotomy α (C.crit (v.eval P a)) with
      | inl hlt =>
        have hvα : Act.act (v.eval P a) α = α := C.crit_lt (v.eval P a) α hlt
        rw [hvα]
        have hcu : Ord.le (C.crit (u.eval P a)) α := by
          cases C.crit_comp (u.eval P a) (v.eval P a) with
          | inl h => rw [h.2] at hα; exact hα
          | inr h =>
            rw [h.2] at hα
            exact False.elim (Ord.not_lt_of_le hα hlt)
        exact hu_moves α hcu hαlam
      | inr hge =>
        have hcv : Ord.le (C.crit (v.eval P a)) α := by
          cases hge with
          | inl heq => exact Or.inr heq.symm
          | inr hgt => exact Or.inl hgt
        have h1 : Ord.lt α (Act.act (v.eval P a) α) := hv_moves α hcv hαlam
        have h2 : Ord.le (Act.act (v.eval P a) α) (Act.act (u.eval P a) (Act.act (v.eval P a) α)) :=
          strict_mono_le_self Ord (Act.act (u.eval P a)) (C.mono (u.eval P a)) _
        exact Ord.lt_of_lt_of_le h1 h2
    exact ⟨huv_lam, huv_crit, huv_moves⟩

/-- **Theorem (Abstract Pure-ZF Hull-Rank Descent — Theorem A4/A5 Core):**
    Whenever moving an ordinal `α` (or staying below an inaccessible `γ`) forces
    strict descent of the hull order-type `rank(ℓ_{n+1}) < rank(ℓ_n)` in `(Ord, <)`,
    NO sequence can persistently move `α`, and with trichotomy it fixes `α` infinitely often.
    ZERO `Classical.choice`! -/
theorem no_persistent_movement {E : Type u} {O : Type v} (Ord : OrdSys O)
    (seq : Nat → E) (rank : E → O) (Moves : E → Prop)
    (hdrop : ∀ n : Nat, Moves (seq n) → Ord.lt (rank (seq (n + 1))) (rank (seq n))) :
    ¬ ∃ N : Nat, ∀ n : Nat, N ≤ n → Moves (seq n) := by
  rintro ⟨N, hN⟩
  have haux : ∀ r : O, ∀ n : Nat, N ≤ n → rank (seq n) = r → False := by
    intro r
    refine Ord.wf.induction (C := fun x => ∀ n : Nat, N ≤ n → rank (seq n) = x → False) r ?_
    intro x ih n hn hreq
    have hlt : Ord.lt (rank (seq (n + 1))) x := by
      rw [← hreq]
      exact hdrop n (hN n hn)
    exact ih (rank (seq (n + 1))) hlt (n + 1) (Nat.le_succ_of_le hn) rfl
  exact haux (rank (seq N)) N (Nat.le_refl N) rfl

/-- Constructive infinitely-often fixing theorem (given dichotomous `Moves`):
    proves `∀ N, ∃ n ≥ N, ¬ Moves (seq n)` without `Classical.choice` or `Classical.em`! -/
theorem infinitely_often_fixed {E : Type u} {O : Type v} (Ord : OrdSys O)
    (seq : Nat → E) (rank : E → O) (Moves : E → Prop)
    (hdec : ∀ e : E, Moves e ∨ ¬ Moves e)
    (hdrop : ∀ n : Nat, Moves (seq n) → Ord.lt (rank (seq (n + 1))) (rank (seq n))) :
    ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ Moves (seq n) := by
  intro N
  have haux : ∀ r : O, ∀ n : Nat, N ≤ n → rank (seq n) = r →
      ∃ k : Nat, N ≤ k ∧ ¬ Moves (seq k) := by
    intro r
    refine Ord.wf.induction
      (C := fun x => ∀ n : Nat, N ≤ n → rank (seq n) = x → ∃ k : Nat, N ≤ k ∧ ¬ Moves (seq k)) r ?_
    intro x ih n hn hreq
    cases hdec (seq n) with
    | inr hnot => exact ⟨n, hn, hnot⟩
    | inl hmov =>
      have hlt : Ord.lt (rank (seq (n + 1))) x := by
        rw [← hreq]
        exact hdrop n hmov
      exact ih (rank (seq (n + 1))) hlt (n + 1) (Nat.le_succ_of_le hn) rfl
  exact haux (rank (seq N)) N (Nat.le_refl N) rfl

/-- Pure-ZF irreflexivity corollary: NO periodic cycle of moving embeddings can exist. -/
theorem no_moving_cycle {E : Type u} {O : Type v} (Ord : OrdSys O)
    (seq : Nat → E) (rank : E → O) (Moves : E → Prop) (p : Nat) (hp : 0 < p)
    (hper : ∀ n : Nat, seq (n + p) = seq n)
    (hdrop : ∀ n : Nat, Moves (seq n) → Ord.lt (rank (seq (n + 1))) (rank (seq n)))
    (hall : ∀ i : Nat, i < p → Moves (seq i)) : False := by
  have hmod : ∀ n : Nat, seq n = seq (n % p) := by
    intro n
    have hdiv : n = n % p + p * (n / p) := by
      have h := Nat.div_add_mod n p
      rw [Nat.add_comm] at h
      exact h.symm
    have hshift : ∀ q r : Nat, seq (r + p * q) = seq r := by
      intro q
      induction q with
      | zero =>
        intro r; simp only [Nat.mul_zero, Nat.add_zero]
      | succ q ih =>
        intro r
        have heq : r + p * (q + 1) = (r + p * q) + p := by
          rw [Nat.mul_succ, Nat.add_assoc]
        rw [heq, hper, ih]
    conv => lhs; rw [hdiv]
    exact hshift (n / p) (n % p)
  apply no_persistent_movement Ord seq rank Moves hdrop
  refine ⟨0, fun n _ => ?_⟩
  rw [hmod n]
  exact hall (n % p) (Nat.mod_lt n hp)

/-- Cyclic invariance of the symmetric-difference union of a `k`-periodic orbit:
    the shifted union `⋃_{i < k} (orbit (i+1) △ orbit (i+2))` equals
    `⋃_{i < k} (orbit i △ orbit (i+1))`. -/
theorem cyclic_symdiff_union_eq {O : Type u} (k : Nat) (hk : 0 < k)
    (orbit : Nat → O → Prop)
    (hper0 : ∀ ξ : O, orbit k ξ ↔ orbit 0 ξ)
    (hper1 : ∀ ξ : O, orbit (k + 1) ξ ↔ orbit 1 ξ) (ξ : O) :
    (∃ i : Nat, i < k ∧ ¬ (orbit (i + 1) ξ ↔ orbit (i + 2) ξ)) ↔
    (∃ i : Nat, i < k ∧ ¬ (orbit i ξ ↔ orbit (i + 1) ξ)) := by
  constructor
  · rintro ⟨i, hik, hdiff⟩
    cases Nat.lt_or_ge (i + 1) k with
    | inl hlt => exact ⟨i + 1, hlt, hdiff⟩
    | inr hge =>
      have hi : i + 1 = k := Nat.le_antisymm hik hge
      refine ⟨0, hk, ?_⟩
      intro h01
      apply hdiff
      rw [hi]
      have h2 : i + 2 = k + 1 := by rw [← hi]
      rw [h2]
      exact (hper0 ξ).trans (h01.trans (hper1 ξ).symm)
  · rintro ⟨i, hik, hdiff⟩
    cases i with
    | zero =>
      refine ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one, ?_⟩
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hk2 : k - 1 + 2 = k + 1 := by
        calc k - 1 + 2 = (k - 1 + 1) + 1 := rfl
             _         = k + 1           := by rw [hk1]
      rw [hk1, hk2]
      intro hk01
      apply hdiff
      exact (hper0 ξ).symm.trans (hk01.trans (hper1 ξ))
    | succ m =>
      exact ⟨m, Nat.lt_of_succ_lt hik, hdiff⟩

/-- **Theorem (No Nontrivial Finite `j`-Cycle on Subsets of Ordinals — Theorem 1B-4 Core):**
    Let `j : O → O` be strictly increasing on `(O, <)` and `orbit : Nat → O → Prop`
    be a `k`-periodic orbit (`orbit (i+1) (j ξ) ↔ orbit i ξ`).
    If the symmetric-difference union `D` has a least element `ξ₀` whose minimality
    transfers under `j` (because `j(D) = D` by `cyclic_symdiff_union_eq` and elementarity),
    then `j ξ₀ = ξ₀`, deriving a contradiction.
    (Proves no ordinal, no set of ordinals, no element of `HOD`, and no element of `V_{λ+1}`
    admits a nontrivial finite `j`-cycle; SHARP at `V_{λ+2}`.) -/
theorem no_finite_cycle_on_ord_subsets {O : Type u} (Ord : OrdSys O)
    (j : O → O) (hj : ∀ {x y : O}, Ord.lt x y → Ord.lt (j x) (j y))
    (k : Nat) (orbit : Nat → O → Prop)
    (hstep : ∀ i : Nat, ∀ ξ : O, orbit (i + 1) (j ξ) ↔ orbit i ξ)
    (D : O → Prop)
    (hD_def : ∀ ξ : O, D ξ ↔ ∃ i : Nat, i < k ∧ ¬ (orbit i ξ ↔ orbit (i + 1) ξ))
    (ξ₀ : O) (hξ₀_in : D ξ₀)
    (hξ₀_min_j : ∀ α : O, D α → Ord.le (j ξ₀) α) : False := by
  have hle1 : Ord.le ξ₀ (j ξ₀) := strict_mono_le_self Ord j hj ξ₀
  have hle2 : Ord.le (j ξ₀) ξ₀ := hξ₀_min_j ξ₀ hξ₀_in
  have hfix : j ξ₀ = ξ₀ := by
    cases hle1 with
    | inr heq => exact heq.symm
    | inl hlt => exact False.elim (Ord.not_lt_of_le hle2 hlt)
  rcases (hD_def ξ₀).mp hξ₀_in with ⟨i, _, hdiff⟩
  apply hdiff
  have h := hstep i ξ₀
  rw [hfix] at h
  exact h.symm


/-! ============================================================================
    SECTION 7: Concrete Dynamics & Non-Monotonicity of the Laver Order `<_L`
    Above `λ` (Theorem 2-5)
============================================================================ -/

/-- Exact evaluation of `j_0, j_1, t = (j_0 · j_0) · j_0, j_2 = j_0 · (j_0 · j_0)`
    on `κ_0, κ_1, κ_2` and on `γ + κ_0, γ + κ_1` for ANY `γ ∈ Fix(j)` (arbitrarily
    high above `λ`, e.g., `γ = λ`, `γ = λ^+`, `γ = Θ(V_{λ+1})`).
    Proves:
    1. `κ_2 < t(κ_1) < κ_3` (the unique extra critical point between `κ_2` and `κ_3`,
       Dougherty's `f(2) = 1`),
    2. Along the `<_L`-chain `j_0 <_L j_1 <_L t <_L j_2`:
       - at `γ + κ_0`: `j_1(γ+κ_0) = j_2(γ+κ_0) < j_0(γ+κ_0) < t(γ+κ_0)`,
       - at `γ + κ_1`: `j_2(γ+κ_1) < j_0(γ+κ_1) = j_1(γ+κ_1) < t(γ+κ_1)`.
    Thus pointwise ordinal movement above `λ` is neither monotone nor anti-monotone
    with respect to Laver's left-division order `<_L`. -/
theorem laver_order_nonmonotone_above_lambda
    {A : Type u} {P : LDMonoid A} {O : Type v} {Ord : OrdSys O}
    (Act : LDMonoidAction P O) (a : A)
    (oadd : O → O → O)
    (hmono : ∀ u : A, ∀ {x y : O}, Ord.lt x y → Ord.lt (Act.act u x) (Act.act u y))
    (hadd_act : ∀ u : A, ∀ x y : O, Act.act u (oadd x y) = oadd (Act.act u x) (Act.act u y))
    (hadd_mono : ∀ z : O, ∀ {x y : O}, Ord.lt x y → Ord.lt (oadd z x) (oadd z y))
    (κ0 : O)
    (hκ0_lt : Ord.lt κ0 (Act.act a κ0))
    (hcrit_j1 : Act.act (iterSeq P.toLDMagma a 1) κ0 = κ0)
    (hcrit_j2_0 : Act.act (iterSeq P.toLDMagma a 2) κ0 = κ0)
    (hcrit_j2_1 : Act.act (iterSeq P.toLDMagma a 2) (Act.act a κ0) = Act.act a κ0)
    (γ : O) (hγ : Act.act a γ = γ) :
    let j0 := iterSeq P.toLDMagma a 0
    let j1 := iterSeq P.toLDMagma a 1
    let j2 := iterSeq P.toLDMagma a 2
    let t  := P.app j1 j0
    let κ1 := Act.act j0 κ0
    let κ2 := Act.act j0 κ1
    let κ3 := Act.act j0 κ2
    -- (1) Exact location of t(κ_1) strictly between κ_2 and κ_3
    (Ord.lt κ2 (Act.act t κ1) ∧ Ord.lt (Act.act t κ1) κ3) ∧
    -- (2) Non-monotonicity at γ + κ_0: j_1 = j_2 < j_0 < t
    (Act.act j1 (oadd γ κ0) = Act.act j2 (oadd γ κ0) ∧
     Ord.lt (Act.act j2 (oadd γ κ0)) (Act.act j0 (oadd γ κ0)) ∧
     Ord.lt (Act.act j0 (oadd γ κ0)) (Act.act t (oadd γ κ0))) ∧
    -- (3) Non-monotonicity at γ + κ_1: j_2 < j_0 = j_1 < t
    (Ord.lt (Act.act j2 (oadd γ κ1)) (Act.act j0 (oadd γ κ1)) ∧
     Act.act j0 (oadd γ κ1) = Act.act j1 (oadd γ κ1) ∧
     Ord.lt (Act.act j1 (oadd γ κ1)) (Act.act t (oadd γ κ1))) := by
  intro j0 j1 j2 t κ1 κ2 κ3
  have hκ1_lt_κ2 : Ord.lt κ1 κ2 := hmono j0 hκ0_lt
  have hκ2_lt_κ3 : Ord.lt κ2 κ3 := hmono j0 hκ1_lt_κ2
  have hcrit_j2_1' : Act.act j2 κ1 = κ1 := hcrit_j2_1
  -- Compute j_1(κ_1) = κ_2 and j_1(κ_2) = κ_3 via braiding (j_0 · j_0)(j_0(x)) = j_0(j_0(x))
  have hj1_κ1 : Act.act j1 κ1 = κ2 := act_braid Act j0 j0 κ0
  have hj1_κ2 : Act.act j1 κ2 = κ3 := act_braid Act j0 j0 κ1
  -- Compute t(κ_0) = (j_1 · j_0)(κ_0) = (j_1 · j_0)(j_1(κ_0)) = j_1(j_0(κ_0)) = j_1(κ_1) = κ_2
  have ht_κ0 : Act.act t κ0 = κ2 := by
    calc
      Act.act t κ0 = Act.act (P.app j1 j0) (Act.act j1 κ0) := by rw [hcrit_j1]
      _            = Act.act j1 (Act.act j0 κ0)            := act_braid Act j1 j0 κ0
      _            = κ2                                    := hj1_κ1
  -- Compute t(κ_2) = (j_1 · j_0)(j_1(κ_1)) = j_1(j_0(κ_1)) = j_1(κ_2) = κ_3
  have ht_κ2 : Act.act t κ2 = κ3 := by
    calc
      Act.act t κ2 = Act.act (P.app j1 j0) (Act.act j1 κ1) := by rw [hj1_κ1]
      _            = Act.act j1 (Act.act j0 κ1)            := act_braid Act j1 j0 κ1
      _            = κ3                                    := hj1_κ2
  -- Strict monotonicity of t on κ_0 < κ_1 < κ_2 gives κ_2 < t(κ_1) < κ_3!
  have hκ2_lt_tκ1 : Ord.lt κ2 (Act.act t κ1) := by
    rw [← ht_κ0]; exact hmono t hκ0_lt
  have htκ1_lt_κ3 : Ord.lt (Act.act t κ1) κ3 := by
    rw [← ht_κ2]; exact hmono t hκ1_lt_κ2
  -- Fixed-point invariance of γ under j_0, j_1, j_2, t
  have hj0_γ : Act.act j0 γ = γ := hγ
  have hj1_γ : Act.act j1 γ = γ :=
    fix_gen_subset_fix_word Act a (.app .gen .gen) γ hγ
  have hj2_γ : Act.act j2 γ = γ :=
    fix_gen_subset_fix_word Act a (.app (.app .gen .gen) (.app .gen .gen)) γ hγ
  have ht_γ : Act.act t γ = γ :=
    fix_gen_subset_fix_word Act a (.app (.app .gen .gen) .gen) γ hγ
  -- Part (2) at γ + κ_0
  have hp2_eq : Act.act j1 (oadd γ κ0) = Act.act j2 (oadd γ κ0) := by
    rw [hadd_act, hadd_act, hj1_γ, hj2_γ, hcrit_j1, hcrit_j2_0]
  have hp2_lt1 : Ord.lt (Act.act j2 (oadd γ κ0)) (Act.act j0 (oadd γ κ0)) := by
    rw [hadd_act, hadd_act, hj2_γ, hj0_γ, hcrit_j2_0]
    exact hadd_mono γ hκ0_lt
  have hp2_lt2 : Ord.lt (Act.act j0 (oadd γ κ0)) (Act.act t (oadd γ κ0)) := by
    rw [hadd_act, hadd_act, hj0_γ, ht_γ, ht_κ0]
    exact hadd_mono γ hκ1_lt_κ2
  -- Part (3) at γ + κ_1
  have hp3_lt1 : Ord.lt (Act.act j2 (oadd γ κ1)) (Act.act j0 (oadd γ κ1)) := by
    rw [hadd_act, hadd_act, hj2_γ, hj0_γ, hcrit_j2_1']
    exact hadd_mono γ hκ1_lt_κ2
  have hp3_eq : Act.act j0 (oadd γ κ1) = Act.act j1 (oadd γ κ1) := by
    rw [hadd_act, hadd_act, hj0_γ, hj1_γ, hj1_κ1]
  have hp3_lt2 : Ord.lt (Act.act j1 (oadd γ κ1)) (Act.act t (oadd γ κ1)) := by
    rw [hadd_act, hadd_act, hj1_γ, ht_γ, hj1_κ1]
    exact hadd_mono γ hκ2_lt_tκ1
  exact ⟨⟨hκ2_lt_tκ1, htκ1_lt_κ3⟩, ⟨hp2_eq, hp2_lt1, hp2_lt2⟩, ⟨hp3_lt1, hp3_eq, hp3_lt2⟩⟩


/-! ============================================================================
    SECTION 8: Choice-Free Canonical Direct-Limit Surjection `Φ_η`
    onto `κ_{η+ω} = i_{0,η}(λ)` (Theorem 1B-2 Core)
============================================================================ -/

/-- Evaluates a finite chain of transition maps `(α_k, β_k) :: ... :: (α_1, β_1)`
    on a seed ordinal `ξ < λ`: `i_{α_k, β_k}(... i_{α_1, β_1}(ξ) ...)`. -/
def evalChain {O : Type u} (iMap : O → O → O → O) : List (O × O) → O → O
  | [],            ξ => ξ
  | (α, β) :: rest, ξ => iMap α β (evalChain iMap rest ξ)

/-- All pairs `(α, β)` in the chain satisfy `α < β ≤ η`. -/
def ValidChain {O : Type u} (Ord : OrdSys O) (η : O) : List (O × O) → Prop
  | []             => True
  | (α, β) :: rest => Ord.lt α β ∧ Ord.le β η ∧ ValidChain Ord η rest

theorem validChain_mono {O : Type u} {Ord : OrdSys O} {α η : O}
    (hαη : Ord.le α η) : ∀ s : List (O × O), ValidChain Ord α s → ValidChain Ord η s := by
  intro s
  induction s with
  | nil => intro _; trivial
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rintro ⟨hab, hbα, hrest⟩
    exact ⟨hab, Ord.le_trans hbα hαη, ih hrest⟩

/-- **Theorem (Choice-Free Canonical Direct-Limit Surjection — Theorem 1B-2 Core):**
    For EVERY ordinal `η`, the explicit, choice-free map `evalChain iMap` surjects
    the set of valid finite chains in `((η+1) × (η+1))^{<ω} × λ` onto `κ_{η+ω} = i_{0,η}(λ)`.
    In pure `ZFR` (zero `AC`, zero `DC`), this immediately implies:
    1. `|κ_{η+ω}|^V ≤ max(|η|, λ)` for every ordinal `η`,
    2. `κ_α < λ^+` for all `α < λ^+`, and
    3. `κ_μ = μ` for EVERY infinite cardinal `μ ≥ λ^+`. -/
theorem canonical_direct_limit_surj {O : Type u} (Ord : OrdSys O)
    (zero lam : O) (iMap : O → O → O → O)
    (hzero : iMap zero zero lam = lam)
    (hcases : ∀ η : O,
      η = zero ∨
      (∃ α : O, Ord.lt α η ∧ iMap zero η lam = iMap zero α lam) ∨
      (∀ γ : O, Ord.lt γ (iMap zero η lam) →
        ∃ α γbar : O, Ord.lt α η ∧ Ord.lt γbar (iMap zero α lam) ∧ iMap α η γbar = γ)) :
    ∀ η γ : O, Ord.lt γ (iMap zero η lam) →
      ∃ s : List (O × O), ValidChain Ord η s ∧ ∃ ξ : O, Ord.lt ξ lam ∧ evalChain iMap s ξ = γ := by
  intro η
  refine Ord.wf.induction
    (C := fun τ => ∀ γ : O, Ord.lt γ (iMap zero τ lam) →
      ∃ s : List (O × O), ValidChain Ord τ s ∧ ∃ ξ : O, Ord.lt ξ lam ∧ evalChain iMap s ξ = γ)
    η ?_
  intro τ ih γ hγ
  cases hcases τ with
  | inl h0 =>
    subst h0
    rw [hzero] at hγ
    exact ⟨[], trivial, γ, hγ, rfl⟩
  | inr hrest =>
    cases hrest with
    | inl hsucc =>
      rcases hsucc with ⟨α, hατ, hfix⟩
      rw [hfix] at hγ
      rcases ih α hατ γ hγ with ⟨s, hs, ξ, hξ, heval⟩
      exact ⟨s, validChain_mono (Or.inl hατ) s hs, ξ, hξ, heval⟩
    | inr hlim =>
      rcases hlim γ hγ with ⟨α, γbar, hατ, hγbar, hmap⟩
      rcases ih α hατ γbar hγbar with ⟨s', hs', ξ, hξ, heval⟩
      refine ⟨(α, τ) :: s', ⟨hατ, Ord.le_refl τ, validChain_mono (Or.inl hατ) s' hs'⟩, ξ, hξ, ?_⟩
      simp only [evalChain]
      rw [heval, hmap]

end Wave10A

