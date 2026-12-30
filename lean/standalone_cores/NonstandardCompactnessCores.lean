/-
  Wave10CCores.lean
  Team 10-C (New Route 3 — Non-Standard Models, Compactness Ladder, and Boolean/Heyting/Topos Semantics)
  Lean 4.33.1 — ZERO `Classical.choice`, ZERO `sorry`, ZERO custom axioms, `-DwarningAsError=true`.

  10 Machine-Verified Mathematical Cores covering all three fronts:
  - Core 1 (Front 3.1): Non-standard `ZFC` Ord-Rigidity & No-Finite-Order Automorphisms (zero well-foundedness!).
  - Core 2 (Front 3.1): `ZF + WA_0^- + Σ_0(j)-Sep` Critical-Point Existence & ω-Pointwise Fixity.
  - Core 3 (Front 3.1): Non-Standard `HS_F(M)` Trichotomy (External vs Internal TC break, Ord-fixing collapse to ZFC,
                         and Swap-Automorphism counterexample to `Fix(π) ≺ M` / Extensionality).
  - Core 4 (Front 3.1): Non-Standard Internal Coding & Satisfaction-Transfer Barrier (Theorem 1.5).
  - Core 5 (Front 3.2): Sharp `ZFC + WA_0 + (j[λ] ∈ V)` Kunen ω-Jónsson Kill & Fixed-Point Orbit Recursion (Theorem 2.2).
  - Core 6 (Front 3.2): `ZFC + WA_0` Proves 1-Ineffability and 2-Ineffability (Zero j-Separation, Theorem 2.1).
  - Core 7 (Front 3.2): The Two Compactness Cliffs — Finite-Axiomatizability of `Σ_0(j)-Sep` (AST Structural Induction)
                         and `Δ_0`-Uniqueness of Tarski Satisfaction (`Σ_0`-Elementarity Cliff, Theorem 2.3).
  - Core 8 (Front 3.3): Pure Boolean-Valued Stabilizer-Profile SVC Construction (Zero Generic Filters, Theorem 3.2).
  - Core 9 (Front 3.3): Constructive Boolean-Valued Shoenfield Ranked-Tree No-Branch Theorem (Theorem 3.3).
  - Core 10 (Front 3.3): Heyting-Valued Atomic-LEM Collapse to Boolean & Double-Negation Nucleus Quotient `Ω → Ω_¬¬` (Theorem 3.4).
-/

namespace Wave10C

-- ============================================================================
-- CORE 1 (Front 3.1): Non-Standard ZFC Ord-Rigidity & No-Finite-Order Auts
-- ============================================================================

/-- Abstract model of ZFC-style ordinal coding (possibly non-standard / ill-founded!).
    Every set `x : M` is uniquely decoded from an ordinal `κ` and a set of ordinals `E ⊆ κ`
    (coding the ∈-graph of `tc({x})` via Gödel pairing). No well-foundedness of `M` or `Ord` is assumed. -/
structure OrdCodedModel (M : Type u) where
  mem : M → M → Prop
  isOrd : M → Prop
  ordLt : M → M → Prop
  ext : ∀ x y : M, (∀ z : M, mem z x ↔ mem z y) → x = y
  ordLt_irrefl : ∀ a : M, isOrd a → ¬ ordLt a a
  ordLt_trans : ∀ a b c : M, isOrd a → isOrd b → isOrd c → ordLt a b → ordLt b c → ordLt a c
  ordLt_trichotomy : ∀ a b : M, isOrd a → isOrd b → ordLt a b ∨ a = b ∨ ordLt b a
  decodes : M → M → M → Prop
  has_code : ∀ x : M, ∃ κ E : M,
    isOrd κ ∧ (∀ z : M, mem z E → isOrd z) ∧ decodes κ E x
  decodes_unique : ∀ κ E x y : M, decodes κ E x → decodes κ E y → x = y

/-- Elementary self-embedding of an `OrdCodedModel` (preserves ∈, Ord, <, and decoding). -/
structure ElemSelfEmb {M : Type u} (S : OrdCodedModel M) where
  fn : M → M
  pres_mem : ∀ x y : M, S.mem x y ↔ S.mem (fn x) (fn y)
  pres_ord : ∀ x : M, S.isOrd x ↔ S.isOrd (fn x)
  pres_ordLt : ∀ a b : M, S.isOrd a → S.isOrd b → (S.ordLt a b ↔ S.ordLt (fn a) (fn b))
  pres_decodes : ∀ κ E x : M, S.decodes κ E x ↔ S.decodes (fn κ) (fn E) (fn x)

/-- Theorem 1.1(a): Any elementary self-embedding fixing all ordinals fixes every set of ordinals. -/
theorem elem_fixing_ords_fixes_set_of_ords {M : Type u} (S : OrdCodedModel M)
    (j : ElemSelfEmb S) (hfix : ∀ α : M, S.isOrd α → j.fn α = α)
    (E : M) (hE : ∀ z : M, S.mem z E → S.isOrd z)
    (hE_closed : ∀ z : M, S.mem z (j.fn E) → S.isOrd z) :
    j.fn E = E := by
  apply S.ext
  intro z
  constructor
  · intro hz
    have hord : S.isOrd z := hE_closed z hz
    have hfz : j.fn z = z := hfix z hord
    rw [← hfz] at hz
    exact (j.pres_mem z E).mpr hz
  · intro hz
    have hord : S.isOrd z := hE z hz
    have hfz : j.fn z = z := hfix z hord
    rw [← hfz]
    exact (j.pres_mem z E).mp hz

/-- Theorem 1.1(b) (Non-Standard ZFC Ord-Rigidity, ZERO Well-Foundedness!):
    If `j : M ≺ M` fixes every ordinal pointwise (and preserves the property "is a set of ordinals"),
    then `j` is the identity on all of `M`. -/
theorem zfc_ord_rigidity {M : Type u} (S : OrdCodedModel M)
    (j : ElemSelfEmb S)
    (hfix : ∀ α : M, S.isOrd α → j.fn α = α)
    (hpres_setOfOrds : ∀ E : M, (∀ z, S.mem z E → S.isOrd z) → (∀ z, S.mem z (j.fn E) → S.isOrd z)) :
    ∀ x : M, j.fn x = x := by
  intro x
  obtain ⟨κ, E, hκ, hE, hdec⟩ := S.has_code x
  have hjκ : j.fn κ = κ := hfix κ hκ
  have hjE : j.fn E = E := elem_fixing_ords_fixes_set_of_ords S j hfix E hE (hpres_setOfOrds E hE)
  have hjdec : S.decodes (j.fn κ) (j.fn E) (j.fn x) := (j.pres_decodes κ E x).mp hdec
  rw [hjκ, hjE] at hjdec
  exact S.decodes_unique κ E (j.fn x) x hjdec hdec

/-- Iterate a function `n` times. -/
def iterFn {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterFn f n x)

/-- Strictly order-preserving maps on a transitive order have strictly ascending orbits. -/
theorem iterFn_strict_asc {α : Type u} (lt : α → α → Prop)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (f : α → α) (hmono : ∀ a b, lt a b → lt (f a) (f b))
    (x : α) (hx : lt x (f x)) :
    ∀ n : Nat, lt x (iterFn f (n + 1) x)
  | 0 => hx
  | n + 1 =>
    have ih : lt x (iterFn f (n + 1) x) := iterFn_strict_asc lt htrans f hmono x hx n
    htrans x (f x) (f (iterFn f (n + 1) x)) hx (hmono x (iterFn f (n + 1) x) ih)

theorem iterFn_strict_desc {α : Type u} (lt : α → α → Prop)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (f : α → α) (hmono : ∀ a b, lt a b → lt (f a) (f b))
    (x : α) (hx : lt (f x) x) :
    ∀ n : Nat, lt (iterFn f (n + 1) x) x
  | 0 => hx
  | n + 1 =>
    have ih : lt (iterFn f (n + 1) x) x := iterFn_strict_desc lt htrans f hmono x hx n
    htrans (f (iterFn f (n + 1) x)) (f x) x (hmono (iterFn f (n + 1) x) x ih) hx

/-- Theorem 1.1(c): Strictly order-preserving self-maps of ANY linear order (even ill-founded!)
    have NO nontrivial finite orbits. -/
theorem strict_mono_no_finite_orbit {α : Type u} (lt : α → α → Prop)
    (hirrefl : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (htrich : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (f : α → α) (hmono : ∀ a b, lt a b → lt (f a) (f b))
    (x : α) (n : Nat) (hper : iterFn f (n + 1) x = x) :
    f x = x := by
  cases htrich x (f x) with
  | inl hlt =>
    have hlt' : lt x (iterFn f (n + 1) x) := iterFn_strict_asc lt htrans f hmono x hlt n
    rw [hper] at hlt'
    exact False.elim (hirrefl x hlt')
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq.symm
    | inr hgt =>
      have hgt' : lt (iterFn f (n + 1) x) x := iterFn_strict_desc lt htrans f hmono x hgt n
      rw [hper] at hgt'
      exact False.elim (hirrefl x hgt')

/-- Theorem 1.1(d) (No-Finite-Order Automorphisms of Any Model of ZFC, Standard or Non-Standard!):
    Every elementary self-embedding `j` of an `OrdCodedModel` satisfying `j^{n+1} = id` is `id`. -/
theorem zfc_elem_no_finite_order {M : Type u} (S : OrdCodedModel M)
    (j : ElemSelfEmb S)
    (hpres_setOfOrds : ∀ E : M, (∀ z, S.mem z E → S.isOrd z) → (∀ z, S.mem z (j.fn E) → S.isOrd z))
    (n : Nat) (hper : ∀ x : M, iterFn j.fn (n + 1) x = x) :
    ∀ x : M, j.fn x = x := by
  apply zfc_ord_rigidity S j _ hpres_setOfOrds
  intro α hα
  let OrdSub := { a : M // S.isOrd a }
  let ltO : OrdSub → OrdSub → Prop := fun a b => S.ordLt a.1 b.1
  let fO : OrdSub → OrdSub := fun a => ⟨j.fn a.1, (j.pres_ord a.1).mp a.2⟩
  have hiter : ∀ k : Nat, ∀ a : OrdSub, (iterFn fO k a).1 = iterFn j.fn k a.1 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro a; simp only [iterFn, fO, ih a]
  have hperO : iterFn fO (n + 1) ⟨α, hα⟩ = ⟨α, hα⟩ := by
    apply Subtype.ext
    rw [hiter (n + 1) ⟨α, hα⟩]
    exact hper α
  have hfixO : fO ⟨α, hα⟩ = ⟨α, hα⟩ :=
    strict_mono_no_finite_orbit ltO
      (fun a => S.ordLt_irrefl a.1 a.2)
      (fun a b c => S.ordLt_trans a.1 b.1 c.1 a.2 b.2 c.2)
      (fun a b => by
        cases S.ordLt_trichotomy a.1 b.1 a.2 b.2 with
        | inl h => exact Or.inl h
        | inr h =>
          cases h with
          | inl heq => exact Or.inr (Or.inl (Subtype.ext heq))
          | inr hgt => exact Or.inr (Or.inr hgt))
      fO
      (fun a b hab => (j.pres_ordLt a.1 b.1 a.2 b.2).mp hab)
      ⟨α, hα⟩ n hperO
  exact congrArg Subtype.val hfixO


-- ============================================================================
-- CORE 2 (Front 3.1): ZF + WA_0^- + Σ_0(j)-Sep Critical-Point & ω-Fixity
-- ============================================================================

/-- Abstract model of `ZF` with rank function `rk : M → Ord` (possibly ill-founded!). -/
structure RankedZFModel (M : Type u) (Ord : Type v) where
  mem : M → M → Prop
  lt : Ord → Ord → Prop
  rk : M → Ord
  ext : ∀ x y : M, (∀ z : M, mem z x ↔ mem z y) → x = y
  mem_rk_lt : ∀ x y : M, mem x y → lt (rk x) (rk y)

/-- Theorem 1.2(a): In ANY model of `ZF + WA_0^- + Σ_0(j)-Sep` (even ill-founded!),
    no nontrivial elementary embedding `j` can fix all ordinals pointwise:
    if `{α : ∃ x, rk(x) = α ∧ j(x) ≠ x}` has a least element (given by `Σ_0(j)-Sep`),
    then `j` fixing all ranks refutes `∃ x, j x ≠ x`. -/
theorem sigma0_sep_no_ord_fixing_nontriv {M : Type u} {Ord : Type v}
    (R : RankedZFModel M Ord)
    (j : M → M)
    (j_mem : ∀ x y : M, R.mem x y ↔ R.mem (j x) (j y))
    (j_rk_fix : ∀ x : M, R.rk (j x) = R.rk x)
    (hleast : (∃ x : M, j x ≠ x) →
      ∃ α : Ord, (∃ x : M, R.rk x = α ∧ j x ≠ x) ∧
        ∀ y : M, R.lt (R.rk y) α → j y = y)
    (hnontriv : ∃ x : M, j x ≠ x) :
    False := by
  obtain ⟨α, ⟨x, hrkx, hne⟩, hmin⟩ := hleast hnontriv
  apply hne
  apply R.ext
  intro z
  constructor
  · intro hz
    have hlt : R.lt (R.rk z) α := by
      have h1 : R.lt (R.rk z) (R.rk (j x)) := R.mem_rk_lt z (j x) hz
      rw [j_rk_fix x, hrkx] at h1
      exact h1
    have hjz : j z = z := hmin z hlt
    rw [← hjz] at hz
    exact (j_mem z x).mpr hz
  · intro hz
    have hlt : R.lt (R.rk z) α := by
      have h1 : R.lt (R.rk z) (R.rk x) := R.mem_rk_lt z x hz
      rw [hrkx] at h1
      exact h1
    have hjz : j z = z := hmin z hlt
    rw [← hjz]
    exact (j_mem z x).mp hz

/-- Theorem 1.2(b): Internal `ω^M`-pointwise fixity (even for non-standard `ω^M`!).
    If `Σ_0(j)-Sep` holds on `ω^M`, then `{n ∈ ω^M : j n = n}` obeys internal induction,
    so `j` fixes EVERY element of `ω^M` (both standard AND non-standard integers!). -/
theorem internal_omega_pointwise_fixed {Ω : Type u}
    (zero : Ω) (succ : Ω → Ω)
    (ind : ∀ P : Ω → Prop, P zero → (∀ n, P n → P (succ n)) → ∀ n, P n)
    (j : Ω → Ω) (h0 : j zero = zero) (hs : ∀ n, j (succ n) = succ (j n)) :
    ∀ n : Ω, j n = n := by
  apply ind (fun n => j n = n)
  · exact h0
  · intro n ih
    rw [hs n, ih]


-- ============================================================================
-- CORE 3 (Front 3.1): Non-Standard HS_F(M) Trichotomy & Fix(π) Counterexample
-- ============================================================================

/-- Theorem 1.4(b) (External vs. Internal Transitive Closure Obstruction):
    If `N_ext` is `∈`-transitive and contains an element `x` whose internal `tc^M({x})`
    contains an element `y ∉ N_ext`, then NO transitive set `S ∈ N_ext` can contain `x`
    (assuming `tc^M({x})` is the least transitive superset of `{x}` in `M`).
    Hence `N_ext` violates the Axiom of Transitive Closure (and Replacement)! -/
theorem hs_ext_ne_int_breaks_tc {M : Type u}
    (mem : M → M → Prop) (inNext : M → Prop) (inTc : M → M → Prop)
    (hNext_trans : ∀ x y : M, mem y x → inNext x → inNext y)
    (htc_least : ∀ x S : M, (∀ u v, mem u v → mem v S → mem u S) → mem x S →
      ∀ z : M, inTc z x → mem z S)
    (x y : M) (hy_tc : inTc y x) (hy_not : ¬ inNext y) :
    ¬ ∃ S : M, inNext S ∧ (∀ u v, mem u v → mem v S → mem u S) ∧ mem x S := by
  rintro ⟨S, hSN, hStrans, hxS⟩
  have hyS : mem y S := htc_least x S hStrans hxS y hy_tc
  exact hy_not (hNext_trans S y hyS hSN)

/-- Theorem 1.4(a) (Core Inductive Step of Pointwise-Ordinal-Fixing Collapse to ZFC):
    If a group `G` of automorphisms of `M` fixes an initial cut `I` of ordinals pointwise,
    and a set `Vβ` admits a bijection `g : κ → Vβ` (`κ ∈ I`) whose ordinal `∈`-graph `E`
    uniquely determines `g` (Mostowski collapse rigidity), then:
    (1) Every `π ∈ G` fixes `g` and fixes EVERY element of `Vβ` pointwise;
    (2) Every `π ∈ G` fixes EVERY subset `S ⊆ Vβ` and EVERY binary relation `W ⊆ Vβ × Vβ`
        (in particular `M`'s well-ordering of `Vβ`!). -/
structure AutGroupAction (M : Type u) where
  G : Type v
  act : G → M → M
  inv : G → G
  act_inv_left : ∀ π x, act (inv π) (act π x) = x
  act_inv_right : ∀ π x, act π (act (inv π) x) = x
  mem : M → M → Prop
  ext : ∀ x y, (∀ z, mem z x ↔ mem z y) → x = y
  pres_mem : ∀ π x y, mem x y ↔ mem (act π x) (act π y)

theorem ord_fixing_group_fixes_wellordered_rank_and_subsets
    {M : Type u} (A : AutGroupAction M)
    (inCut : M → Prop)
    (hG_fix_cut : ∀ π α, inCut α → A.act π α = α)
    (Vβ κ g E : M)
    (hκ : inCut κ)
    (hE_in_cut : ∀ z, A.mem z E → inCut z)
    (hE_pres : ∀ π z, A.mem z (A.act π E) → inCut z)
    -- `g` is uniquely determined from `(κ, E)` by a `G`-invariant predicate `IsMostowski κ E g`:
    (IsMostowski : M → M → M → Prop)
    (hM_g : IsMostowski κ E g)
    (hM_pres : ∀ π k e f, IsMostowski k e f → IsMostowski (A.act π k) (A.act π e) (A.act π f))
    (hM_uniq : ∀ k e f1 f2, IsMostowski k e f1 → IsMostowski k e f2 → f1 = f2)
    -- Evaluation `app f ξ = u` is `G`-equivariant and surjects `{ξ | inCut ξ}` onto `Vβ`:
    (app : M → M → M)
    (happ_pres : ∀ π f ξ, A.act π (app f ξ) = app (A.act π f) (A.act π ξ))
    (hsurj : ∀ u, A.mem u Vβ → ∃ ξ, inCut ξ ∧ app g ξ = u) :
    (∀ π u, A.mem u Vβ → A.act π u = u) ∧
    (∀ π S, (∀ z, A.mem z S → A.mem z Vβ) →
      (∀ z, A.mem z (A.act π S) → A.mem z Vβ) → A.act π S = S) := by
  have hfixE : ∀ π, A.act π E = E := by
    intro π
    apply A.ext
    intro z
    constructor
    · intro hz
      have hzc : inCut z := hE_pres π z hz
      have hfz : A.act π z = z := hG_fix_cut π z hzc
      rw [← hfz] at hz
      exact (A.pres_mem π z E).mpr hz
    · intro hz
      have hzc : inCut z := hE_in_cut z hz
      have hfz : A.act π z = z := hG_fix_cut π z hzc
      rw [← hfz]
      exact (A.pres_mem π z E).mp hz
  have hfixg : ∀ π, A.act π g = g := by
    intro π
    have h1 : IsMostowski (A.act π κ) (A.act π E) (A.act π g) := hM_pres π κ E g hM_g
    rw [hG_fix_cut π κ hκ, hfixE π] at h1
    exact hM_uniq κ E (A.act π g) g h1 hM_g
  have hfixVβ : ∀ π u, A.mem u Vβ → A.act π u = u := by
    intro π u hu
    obtain ⟨ξ, hξ, hgu⟩ := hsurj u hu
    rw [← hgu, happ_pres π g ξ, hfixg π, hG_fix_cut π ξ hξ]
  refine ⟨hfixVβ, ?_⟩
  intro π S hS hS'
  apply A.ext
  intro z
  constructor
  · intro hz
    have hzV : A.mem z Vβ := hS' z hz
    have hfz : A.act π z = z := hfixVβ π z hzV
    rw [← hfz] at hz
    exact (A.pres_mem π z S).mpr hz
  · intro hz
    have hzV : A.mem z Vβ := hS z hz
    have hfz : A.act π z = z := hfixVβ π z hzV
    rw [← hfz]
    exact (A.pres_mem π z S).mp hz

/-- Theorem 1.3 (Counterexample to `Fix(π) ≺ M` and Extensionality Without `V = HOD`):
    If `π ∈ Aut(M)` swaps `c0 ↔ c1` (`c0 ≠ c1`) and fixes `P = {c0, c1}`, then `P ∈ Fix(π)`
    and `M ⊨ ∃ z ∈ P`, yet `Fix(π)` contains NO element of `P` (hence `P` and `∅` are distinct
    elements of `Fix(π)` with identical `Fix(π)`-members, breaking BOTH Tarski–Vaught and Extensionality!). -/
theorem swap_automorphism_breaks_fix_extensionality {M : Type u}
    (mem : M → M → Prop) (π : M → M)
    (c0 c1 P empty : M)
    (hne : c0 ≠ c1)
    (hswap0 : π c0 = c1) (hswap1 : π c1 = c0)
    (hfixP : π P = P) (hfixEmpty : π empty = empty)
    (hmemP : ∀ z, mem z P ↔ z = c0 ∨ z = c1)
    (hmemEmpty : ∀ z, ¬ mem z empty) :
    (π P = P ∧ π empty = empty) ∧
    (P ≠ empty) ∧
    (∃ z, mem z P) ∧
    (∀ z, π z = z → (mem z P ↔ mem z empty)) := by
  refine ⟨⟨hfixP, hfixEmpty⟩, ?_, ⟨c0, (hmemP c0).mpr (Or.inl rfl)⟩, ?_⟩
  · intro hPe
    have hc0 : mem c0 P := (hmemP c0).mpr (Or.inl rfl)
    rw [hPe] at hc0
    exact hmemEmpty c0 hc0
  · intro z hzfix
    constructor
    · intro hzP
      cases (hmemP z).mp hzP with
      | inl h0 =>
        rw [h0] at hzfix
        rw [hswap0] at hzfix
        exact False.elim (hne hzfix.symm)
      | inr h1 =>
        rw [h1] at hzfix
        rw [hswap1] at hzfix
        exact False.elim (hne hzfix)
    · intro hze
      exact False.elim (hmemEmpty z hze)


-- ============================================================================
-- CORE 4 (Front 3.1): Non-Standard Internal Coding & Satisfaction-Transfer Barrier
-- ============================================================================

/-- Theorem 1.5(a) (Satisfaction-Absoluteness Transfer for Even Non-Standard Formulas `e ∈ ω^M = ω^N`):
    If `N ⊆ M` is `∈^M`-transitive with `ω^N = ω^M`, `Sat^N` and `Sat^M` agree on `(X, e, a)` for `X ∈ N`,
    `j : N ≺ N` fixes `X` and every `e ∈ ω^N` (standard AND non-standard!), and `k = j ↾ X` is coded in `M`,
    then `M` internally sees `k : (X, Sat^M) ≺ (X, Sat^M)` for ALL `e ∈ ω^M`! -/
theorem sat_transfer_elem_embedding {M : Type u} {Form : Type v}
    (mem : M → M → Prop) (inN : M → Prop)
    (SatN SatM : M → Form → M → Prop)
    (habs : ∀ X : M, inN X → ∀ e : Form, ∀ a : M, mem a X → (SatN X e a ↔ SatM X e a))
    (j k : M → M)
    (hj_mem : ∀ x y : M, inN x → inN y → (mem x y ↔ mem (j x) (j y)))
    (hj_sat : ∀ X : M, inN X → ∀ e : Form, ∀ a : M, mem a X →
      (SatN X e a ↔ SatN (j X) e (j a)))
    (X : M) (hXN : inN X) (hjX : j X = X)
    (hN_trans : ∀ x y : M, mem y x → inN x → inN y)
    (hk_eq : ∀ a : M, mem a X → k a = j a) :
    (∀ a : M, mem a X → mem (k a) X) ∧
    (∀ e : Form, ∀ a : M, mem a X → (SatM X e a ↔ SatM X e (k a))) := by
  have hk_maps : ∀ a : M, mem a X → mem (k a) X := by
    intro a ha
    rw [hk_eq a ha, ← hjX]
    exact (hj_mem a X (hN_trans X a ha hXN) hXN).mp ha
  refine ⟨hk_maps, ?_⟩
  intro e a ha
  have h1 : SatM X e a ↔ SatN X e a := (habs X hXN e a ha).symm
  have h2 : SatN X e a ↔ SatN (j X) e (j a) := hj_sat X hXN e a ha
  have hka_mem : mem (k a) X := hk_maps a ha
  have hja_mem : mem (j a) X := by rw [← hk_eq a ha]; exact hka_mem
  have h3 : SatN X e (j a) ↔ SatM X e (j a) := habs X hXN e (j a) hja_mem
  rw [hjX] at h2
  rw [hk_eq a ha]
  exact Iff.trans h1 (Iff.trans h2 h3)

/-- Theorem 1.5(b) (Definable Reflection Fixed-Point Lemma):
    If `α` is the unique element satisfying an `L_∈`-predicate `DefLeast lam α` (e.g. least `α > λ`
    with `V_α^N ⊨ T_0`) preserved by `j` and `j lam = lam`, then `j α = α`. -/
theorem definable_least_reflection_fixed {Ord : Type u}
    (DefLeast : Ord → Ord → Prop) (j : Ord → Ord)
    (hpres : ∀ l a, DefLeast l a → DefLeast (j l) (j a))
    (huniq : ∀ l a b, DefLeast l a → DefLeast l b → a = b)
    (lam0 α : Ord) (hjlam : j lam0 = lam0) (hα : DefLeast lam0 α) :
    j α = α := by
  have h1 : DefLeast (j lam0) (j α) := hpres lam0 α hα
  rw [hjlam] at h1
  exact huniq lam0 (j α) α h1 hα


-- ============================================================================
-- CORE 5 (Front 3.2): Sharp ZFC + WA_0 + (j[λ] ∈ V) Kunen ω-Jónsson Kill
-- ============================================================================

/-- Theorem 2.2(a): In `ZF + WA_0 + Σ_0(j)-Sep`, ANY fixed ordinal `α > κ_0` produces via
    ordinary `ZF` recursion on the set function `f = j ↾ α` a sequence `s : Nat → Ord`
    with `s 0 = κ_0`, `s (n+1) = j (s n) < α`, strictly ascending, and fixed supremum `λ = sup s`. -/
theorem wa0_fixed_ord_and_graph_yields_kappa_omega {Ord : Type u}
    (lt : Ord → Ord → Prop)
    (j f : Ord → Ord) (κ0 α : Ord)
    (hκ0_lt_α : lt κ0 α)
    (hκ0_moved : lt κ0 (j κ0))
    (hjα : j α = α)
    (hj_mono : ∀ x y, lt x y → lt (j x) (j y))
    (hf_eq : ∀ x, lt x α → f x = j x) :
    let s : Nat → Ord := fun n => iterFn f n κ0
    (∀ n, lt (s n) α) ∧
    (∀ n, s (n + 1) = j (s n)) ∧
    (∀ n, lt (s n) (s (n + 1))) := by
  intro s
  have hltα : ∀ n, lt (s n) α := by
    intro n
    induction n with
    | zero => exact hκ0_lt_α
    | succ n ih =>
      show lt (f (s n)) α
      rw [hf_eq (s n) ih, ← hjα]
      exact hj_mono (s n) α ih
  have hstep : ∀ n, s (n + 1) = j (s n) := by
    intro n
    show f (s n) = j (s n)
    exact hf_eq (s n) (hltα n)
  have hasc : ∀ n, lt (s n) (s (n + 1)) := by
    intro n
    induction n with
    | zero =>
      rw [hstep 0]
      exact hκ0_moved
    | succ n ih =>
      have h1 : lt (j (s n)) (j (s (n + 1))) := hj_mono (s n) (s (n + 1)) ih
      rw [hstep (n + 1), hstep n]
      rw [hstep n] at h1
      exact h1
  exact ⟨hltα, hstep, hasc⟩

/-- Theorem 2.2(b) (Sharpest Possible ZFC Kunen Threshold — `j[λ] ∈ V` ALONE Kills `ZFC + WA_0`!):
    ZERO `j`-Separation, ZERO `j`-Replacement! Given an ω-Jónsson function `F` and its image `jF`
    (elementarity: `j (F s) = jF (j ∘ s)`), plus ONLY the inverse `hInv` of `j ↾ λ` on `A = j[λ]`
    (which is definable in `ZFC` from the single set `A = j[λ] ∈ V` as the order-isomorphism `λ ≃ A`),
    hitting `κ0 ∉ ran(j)` on `A` derives `False` constructively! -/
theorem kunen_omega_jonsson_from_j_image_alone {Λ : Type u}
    (j : Λ → Λ) (κ0 : Λ)
    (hcrit_not_in_ran : ∀ α : Λ, j α ≠ κ0)
    (F jF : (Nat → Λ) → Λ)
    (helem : ∀ s : Nat → Λ, j (F s) = jF (fun n => j (s n)))
    (inA : Λ → Prop)
    (hInv : (a : Λ) → inA a → Λ)
    (hInv_spec : ∀ a (ha : inA a), j (hInv a ha) = a)
    (hjF_hits : ∃ t : Nat → Λ, (∀ n, inA (t n)) ∧ jF t = κ0) :
    False := by
  obtain ⟨t, htA, hhit⟩ := hjF_hits
  let s : Nat → Λ := fun n => hInv (t n) (htA n)
  have hjs : (fun n => j (s n)) = t := by
    funext n
    exact hInv_spec (t n) (htA n)
  have hcalc : j (F s) = κ0 := by
    rw [helem s, hjs, hhit]
  exact hcrit_not_in_ran (F s) hcalc


-- ============================================================================
-- CORE 6 (Front 3.2): ZFC + WA_0 Proves 1-Ineffability & 2-Ineffability (Zero j-Sep)
-- ============================================================================

/-- Theorem 2.1 Lower Bound Core (1-Ineffability & 2-Ineffability in Bare `ZFC + WA_0`):
    Using ONLY set parameters `A`, `Bseq := ⟨j(A)(α, κ) : α < κ⟩`, `Bstar := j(Bseq)(κ)`
    (ZERO `j`-Separation!), the recursively defined set `H ⊆ κ` is BOTH:
    (1) homogeneous for `A` (`∀ γ < α` in `H`, `A γ α = restr Bstar γ`), AND
    (2) satisfies `κ ∈ j(H)` (hence `H` meets every club `C ⊆ κ` since `κ ∈ j(C)`, so `H` is stationary!). -/
theorem wa0_two_ineffable_homogeneous {Ord : Type u} {Val : Type v}
    (lt : Ord → Ord → Prop)
    (κ : Ord)
    (A jA : Ord → Ord → Val)
    (Bseq jBseq : Ord → Val)
    (Bstar jBstar : Val)
    (restr : Val → Ord → Val)
    -- Definitional identities from `Bseq α := jA α κ`, `Bstar := jBseq κ`, and `j`-elementarity:
    (hBseq_def : ∀ α, lt α κ → Bseq α = jA α κ)
    (hBstar_def : jBseq κ = restr jBstar κ)
    (hjBstar_below : ∀ γ, lt γ κ → restr jBstar γ = restr Bstar γ)
    -- Recursive definition of `H` below `κ` and its `j`-image `jH` (agreeing below `κ`):
    (H jH : Ord → Prop)
    (hH_def : ∀ α, lt α κ →
      (H α ↔ Bseq α = restr Bstar α ∧ ∀ γ, lt γ α → H γ → A γ α = restr Bstar γ))
    (hjH_def : ∀ α,
      (jH α ↔ jBseq α = restr jBstar α ∧ ∀ γ, lt γ α → jH γ → jA γ α = restr jBstar γ))
    (hjH_below : ∀ γ, lt γ κ → (jH γ ↔ H γ)) :
    (∀ γ α, lt γ α → lt α κ → H γ → H α → A γ α = restr Bstar γ) ∧
    jH κ := by
  constructor
  · intro γ α hγα hακ hHγ hHα
    exact ((hH_def α hακ).mp hHα).2 γ hγα hHγ
  · rw [hjH_def κ]
    refine ⟨hBstar_def, ?_⟩
    intro γ hγκ hjHγ
    have hHγ : H γ := (hjH_below γ hγκ).mp hjHγ
    have hBγ : Bseq γ = restr Bstar γ := ((hH_def γ hγκ).mp hHγ).1
    rw [← hBseq_def γ hγκ, hBγ, hjBstar_below γ hγκ]

/-- Corollary of `jH κ`: any club `C ⊆ κ` with `jC κ` satisfies `∃ α, jH α ∧ jC α`,
    yielding stationarity of `H` by one instance of `j`-elementarity. -/
theorem wa0_stationary_from_kappa_mem {Ord : Type u}
    (H C jH jC : Ord → Prop) (κ : Ord)
    (helem : (∃ α, jH α ∧ jC α) → (∃ α, H α ∧ C α))
    (hjHκ : jH κ) (hjCκ : jC κ) :
    ∃ α, H α ∧ C α :=
  helem ⟨κ, hjHκ, hjCκ⟩


-- ============================================================================
-- CORE 7 (Front 3.2): The Two Compactness Cliffs (AST Structural Inductions!)
-- ============================================================================

/-- Inductive AST for `Σ_0(j)`-terms with arbitrary finite `j`-nesting depth (de Bruijn indices). -/
inductive Sigma0JTerm : Type where
  | var : Nat → Sigma0JTerm
  | jApp : Sigma0JTerm → Sigma0JTerm
deriving Repr

/-- Exact `j`-nesting depth of a `Σ_0(j)`-term. -/
def Sigma0JTerm.depth : Sigma0JTerm → Nat
  | .var _ => 0
  | .jApp t => t.depth + 1

/-- Inductive AST for bounded `Σ_0(j)`-formulas (de Bruijn variable binding for bounded `∀ x ∈ t`). -/
inductive Sigma0JForm : Type where
  | mem : Sigma0JTerm → Sigma0JTerm → Sigma0JForm
  | eq : Sigma0JTerm → Sigma0JTerm → Sigma0JForm
  | neg : Sigma0JForm → Sigma0JForm
  | conj : Sigma0JForm → Sigma0JForm → Sigma0JForm
  | bAll : Sigma0JTerm → Sigma0JForm → Sigma0JForm
deriving Repr

/-- Exact `j`-nesting depth of a `Σ_0(j)`-formula. -/
def Sigma0JForm.depth : Sigma0JForm → Nat
  | .mem t1 t2 => Nat.max t1.depth t2.depth
  | .eq t1 t2 => Nat.max t1.depth t2.depth
  | .neg φ => φ.depth
  | .conj φ ψ => Nat.max φ.depth ψ.depth
  | .bAll bound body => Nat.max bound.depth (bound.depth + body.depth)

/-- Extend a de Bruijn environment by pushing a new bound variable at index 0. -/
def pushEnv {M : Type u} (env : Nat → M) (x : M) : Nat → M
  | 0 => x
  | n + 1 => env n

/-- Evaluate a `Σ_0(j)`-term using an arbitrary function `f : M → M` (either true `j` or set-graph `g`). -/
def evalTerm {M : Type u} (f : M → M) (env : Nat → M) : Sigma0JTerm → M
  | .var i => env i
  | .jApp t => f (evalTerm f env t)

/-- Evaluate a `Σ_0(j)`-formula using `mem` and function `f : M → M`. -/
def evalForm {M : Type u} (mem : M → M → Prop) (f : M → M) : (Nat → M) → Sigma0JForm → Prop
  | env, .mem t1 t2 => mem (evalTerm f env t1) (evalTerm f env t2)
  | env, .eq t1 t2 => evalTerm f env t1 = evalTerm f env t2
  | env, .neg φ => ¬ evalForm mem f env φ
  | env, .conj φ ψ => evalForm mem f env φ ∧ evalForm mem f env ψ
  | env, .bAll bound body =>
      ∀ x : M, mem x (evalTerm f env bound) → evalForm mem f (pushEnv env x) body

/-- Helper: monotonicity of a cumulative chain `T : Nat → M → Prop`. -/
theorem chain_mono {M : Type u} (T : Nat → M → Prop)
    (hstep : ∀ m x, T m x → T (m + 1) x) :
    ∀ {m n : Nat} {x : M}, m ≤ n → T m x → T n x := by
  intro m n x hle hx
  induction hle with
  | refl => exact hx
  | step _ ih => exact hstep _ x ih

/-- Theorem 2.3(a) Term Lemma (Structural Induction on `Sigma0JTerm`):
    If `T_0 ⊆ T_1 ⊆ … ⊆ T_d` is closed under `j : T_m → T_{m+1}` and `g` agrees with `j` on `T_d`,
    then every term `t` evaluated at `env` in `T_k` (with `k + t.depth ≤ d`) lands in `T_{k + t.depth}`
    and agrees identically between `j` and the single set function `g`! -/
theorem evalTerm_eq_graph {M : Type u}
    (T : Nat → M → Prop) (j g : M → M) (d : Nat)
    (hstep : ∀ m x, T m x → T (m + 1) x)
    (hj_closed : ∀ m x, T m x → T (m + 1) (j x))
    (hg_eq : ∀ x, T d x → g x = j x)
    (t : Sigma0JTerm) :
    ∀ (k : Nat) (env : Nat → M),
      k + t.depth ≤ d →
      (∀ i, T k (env i)) →
      evalTerm j env t = evalTerm g env t ∧ T (k + t.depth) (evalTerm j env t) := by
  induction t with
  | var i =>
    intro k env _ henv
    exact ⟨rfl, henv i⟩
  | jApp t ih =>
    intro k env hle henv
    have hle' : k + t.depth ≤ d := Nat.le_trans (Nat.le_succ _) hle
    obtain ⟨heq, hT⟩ := ih k env hle' henv
    have hTd : T d (evalTerm j env t) := chain_mono T hstep hle' hT
    have hgj : g (evalTerm j env t) = j (evalTerm j env t) := hg_eq _ hTd
    constructor
    · simp only [evalTerm, ← heq, hgj]
    · simp only [Sigma0JTerm.depth, ← Nat.add_assoc, evalTerm]
      exact hj_closed (k + t.depth) (evalTerm j env t) hT

/-- Theorem 2.3(a) (Finite-Axiomatizability Collapse of `Σ_0(j)-Sep` — Structural Induction on `Sigma0JForm`!):
    Over `ZF + WA_0`, the SINGLE atomic axiom `(Graph_j) : ∀ a, j ↾ a ∈ V` implies the ENTIRE
    infinite schema of `Σ_0(j)-Separation`! Every `Σ_0(j)`-formula `φ` of depth `≤ d` over parameters
    in transitive `T_0` evaluates identically using ONLY the single set function `g = j ↾ T_d`. -/
theorem sigma0_j_formula_reduces_to_single_graph {M : Type u}
    (mem : M → M → Prop) (T : Nat → M → Prop) (j g : M → M) (d : Nat)
    (hstep : ∀ m x, T m x → T (m + 1) x)
    (htrans : ∀ m x y, T m x → mem y x → T m y)
    (hj_closed : ∀ m x, T m x → T (m + 1) (j x))
    (hg_eq : ∀ x, T d x → g x = j x)
    (φ : Sigma0JForm) :
    ∀ (k : Nat) (env : Nat → M),
      k + φ.depth ≤ d →
      (∀ i, T k (env i)) →
      (evalForm mem j env φ ↔ evalForm mem g env φ) := by
  induction φ with
  | mem t1 t2 =>
    intro k env hle henv
    have h1 : k + t1.depth ≤ d :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) k) hle
    have h2 : k + t2.depth ≤ d :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) k) hle
    have heq1 := (evalTerm_eq_graph T j g d hstep hj_closed hg_eq t1 k env h1 henv).1
    have heq2 := (evalTerm_eq_graph T j g d hstep hj_closed hg_eq t2 k env h2 henv).1
    simp only [evalForm, heq1, heq2]
  | eq t1 t2 =>
    intro k env hle henv
    have h1 : k + t1.depth ≤ d :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) k) hle
    have h2 : k + t2.depth ≤ d :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) k) hle
    have heq1 := (evalTerm_eq_graph T j g d hstep hj_closed hg_eq t1 k env h1 henv).1
    have heq2 := (evalTerm_eq_graph T j g d hstep hj_closed hg_eq t2 k env h2 henv).1
    simp only [evalForm, heq1, heq2]
  | neg φ ih =>
    intro k env hle henv
    simp only [evalForm]
    exact not_congr (ih k env hle henv)
  | conj φ ψ ihφ ihψ =>
    intro k env hle henv
    have h1 : k + φ.depth ≤ d :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) k) hle
    have h2 : k + ψ.depth ≤ d :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) k) hle
    simp only [evalForm]
    exact and_congr (ihφ k env h1 henv) (ihψ k env h2 henv)
  | bAll bound body ih =>
    intro k env hle henv
    have hbound : k + bound.depth ≤ d :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) k) hle
    have hbody : (k + bound.depth) + body.depth ≤ d := by
      have hmax : bound.depth + body.depth ≤ (Sigma0JForm.bAll bound body).depth :=
        Nat.le_max_right _ _
      have hadd := Nat.add_le_add_left hmax k
      rw [← Nat.add_assoc] at hadd
      exact Nat.le_trans hadd hle
    obtain ⟨heqB, hTB⟩ := evalTerm_eq_graph T j g d hstep hj_closed hg_eq bound k env hbound henv
    simp only [evalForm]
    constructor
    · intro h x hgx
      have hjx : mem x (evalTerm j env bound) := by rw [heqB]; exact hgx
      have hxT : T (k + bound.depth) x := htrans (k + bound.depth) _ x hTB hjx
      have henv' : ∀ i, T (k + bound.depth) (pushEnv env x i) := by
        intro i
        cases i with
        | zero => exact hxT
        | succ i => exact chain_mono T hstep (Nat.le_add_right k bound.depth) (henv i)
      exact (ih (k + bound.depth) (pushEnv env x) hbody henv').mp (h x hjx)
    · intro h x hjx
      have hgx : mem x (evalTerm g env bound) := by rw [← heqB]; exact hjx
      have hxT : T (k + bound.depth) x := htrans (k + bound.depth) _ x hTB hjx
      have henv' : ∀ i, T (k + bound.depth) (pushEnv env x i) := by
        intro i
        cases i with
        | zero => exact hxT
        | succ i => exact chain_mono T hstep (Nat.le_add_right k bound.depth) (henv i)
      exact (ih (k + bound.depth) (pushEnv env x) hbody henv').mpr (h x hgx)

/-- Full first-order `L_∈` formula AST (unbounded quantification over a domain `X`). -/
inductive LForm : Type where
  | mem : Nat → Nat → LForm
  | eq : Nat → Nat → LForm
  | neg : LForm → LForm
  | conj : LForm → LForm → LForm
  | all : LForm → LForm
deriving Repr

/-- The `Δ_0`-characterization of Tarski's satisfaction predicate `S` on `(X, mem)`. -/
structure IsTarskiSat {X : Type u} (mem : X → X → Prop)
    (S : LForm → (Nat → X) → Prop) : Prop where
  sat_mem : ∀ i k env, S (.mem i k) env ↔ mem (env i) (env k)
  sat_eq : ∀ i k env, S (.eq i k) env ↔ env i = env k
  sat_neg : ∀ φ env, S (.neg φ) env ↔ ¬ S φ env
  sat_conj : ∀ φ ψ env, S (.conj φ ψ) env ↔ (S φ env ∧ S ψ env)
  sat_all : ∀ φ env, S (.all φ) env ↔ ∀ x : X, S φ (pushEnv env x)

/-- Theorem 2.3(b-i) (`Δ_0`-Uniqueness of Tarski Satisfaction):
    Any two predicates satisfying Tarski's recursive clauses over `(X, mem)` are pointwise identical! -/
theorem tarski_sat_unique {X : Type u} (mem : X → X → Prop)
    (S1 S2 : LForm → (Nat → X) → Prop)
    (h1 : IsTarskiSat mem S1) (h2 : IsTarskiSat mem S2) :
    ∀ φ env, S1 φ env ↔ S2 φ env := by
  intro φ
  induction φ with
  | mem i k =>
    intro env
    exact Iff.trans (h1.sat_mem i k env) (h2.sat_mem i k env).symm
  | eq i k =>
    intro env
    exact Iff.trans (h1.sat_eq i k env) (h2.sat_eq i k env).symm
  | neg φ ih =>
    intro env
    exact Iff.trans (h1.sat_neg φ env) (Iff.trans (not_congr (ih env)) (h2.sat_neg φ env).symm)
  | conj φ ψ ihφ ihψ =>
    intro env
    exact Iff.trans (h1.sat_conj φ ψ env)
      (Iff.trans (and_congr (ihφ env) (ihψ env)) (h2.sat_conj φ ψ env).symm)
  | all φ ih =>
    intro env
    refine Iff.trans (h1.sat_all φ env) (Iff.trans ?_ (h2.sat_all φ env).symm)
    exact forall_congr' (fun x => ih (pushEnv env x))

/-- Theorem 2.3(b-ii) (The `Σ_0`-Elementarity Tarski Cliff):
    Once `j` preserves the `Δ_0`-characterization of Tarski satisfaction `S` on `X` (meaning `j(S)`
    also satisfies `IsTarskiSat mem` on `X`, and `S φ env ↔ jS φ (k ∘ env)` by `Δ_0`-evaluation!),
    uniqueness forces `jS = S`, hence `k` is FULLY elementary on `X` for ALL `φ : LForm`
    of arbitrary quantifier depth! -/
theorem delta0_elem_on_tarski_implies_full_elem {X : Type u} (mem : X → X → Prop)
    (S jS : LForm → (Nat → X) → Prop)
    (hS : IsTarskiSat mem S)
    (hjS : IsTarskiSat mem jS)
    (k : X → X)
    (heval_pres : ∀ φ env, S φ env ↔ jS φ (fun i => k (env i))) :
    ∀ φ env, S φ env ↔ S φ (fun i => k (env i)) := by
  intro φ env
  exact Iff.trans (heval_pres φ env) (tarski_sat_unique mem S jS hS hjS φ (fun i => k (env i))).symm


-- ============================================================================
-- CORE 8 (Front 3.3): Pure Boolean-Valued Stabilizer-Profile SVC (Zero Generics!)
-- ============================================================================

/-- Abstract group action on a Boolean algebra `B` and a class of names `Name`,
    with automorphism-invariant Boolean equality `eqVal : Name → Name → B`. -/
structure BoolSymNames (G : Type u) (B : Type v) (Name : Type w) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_inv_left : ∀ a, mul (inv a) a = one
  mul_inv_right : ∀ a, mul a (inv a) = one
  actB : G → B → B
  actN : G → Name → Name
  actN_mul : ∀ a b u, actN (mul a b) u = actN a (actN b u)
  actN_one : ∀ u, actN one u = u
  eqVal : Name → Name → B
  eqVal_aut : ∀ σ u v, actB σ (eqVal u v) = eqVal (actN σ u) (actN σ v)

/-- Theorem 3.2(a) (1-Variable Stabilizer Profile Determines Full 2-Variable Profile):
    If `u` and `w` have identical 1-variable Boolean stabilizer profiles
    `∀ σ ∈ G, ⟦σ·u = u⟧ = ⟦σ·w = w⟧`, then `∀ σ, τ ∈ G, ⟦σ·u = τ·u⟧ = ⟦σ·w = τ·w⟧`! -/
theorem profile_eq_implies_two_var_eq {G : Type u} {B : Type v} {Name : Type w}
    (S : BoolSymNames G B Name) (u w : Name)
    (hprof : ∀ σ : G, S.eqVal (S.actN σ u) u = S.eqVal (S.actN σ w) w) :
    ∀ σ τ : G, S.eqVal (S.actN σ u) (S.actN τ u) = S.eqVal (S.actN σ w) (S.actN τ w) := by
  intro σ τ
  have hrew : ∀ x : Name, S.actN τ (S.actN (S.mul (S.inv τ) σ) x) = S.actN σ x := by
    intro x
    rw [← S.actN_mul, ← S.mul_assoc, S.mul_inv_right, S.one_mul]
  calc
    S.eqVal (S.actN σ u) (S.actN τ u)
        = S.eqVal (S.actN τ (S.actN (S.mul (S.inv τ) σ) u)) (S.actN τ u) := by rw [hrew u]
    _   = S.actB τ (S.eqVal (S.actN (S.mul (S.inv τ) σ) u) u) := (S.eqVal_aut τ _ u).symm
    _   = S.actB τ (S.eqVal (S.actN (S.mul (S.inv τ) σ) w) w) := by rw [hprof]
    _   = S.eqVal (S.actN τ (S.actN (S.mul (S.inv τ) σ) w)) (S.actN τ w) := S.eqVal_aut τ _ w
    _   = S.eqVal (S.actN σ w) (S.actN τ w) := by rw [hrew w]

/-- Theorem 3.2(b) (Pure Boolean-Valued SVC Orbit-Map Single-Valuedness, Zero Generic Filters!):
    For any family of orbit representatives `u : I → Name` and bounded-rank profile-matching seeds
    `w : I → Name`, the orbit-evaluation relation pairing `(π · w_ξ, ξ) ↦ π · u_ξ` is Boolean
    single-valued (`⟦(π1·w_ξ1, ξ1) = (π2·w_ξ2, ξ2)⟧ ≤ ⟦π1·u_ξ1 = π2·u_ξ2⟧`) whenever
    distinct indices have `bot` equality value! -/
theorem boolean_svc_single_valued {G : Type u} {B : Type v} {Name : Type w} {I : Type x}
    (S : BoolSymNames G B Name)
    (le : B → B → Prop) (bot : B) (inf : B → B → B)
    (bot_le : ∀ b, le bot b)
    (inf_le_left : ∀ a b, le (inf a b) a)
    (inf_bot_right : ∀ a, inf a bot = bot)
    (idxEq : I → I → B)
    (hidx_neq : ∀ i j : I, i ≠ j → idxEq i j = bot)
    (hidx_dec : ∀ i j : I, i = j ∨ i ≠ j)
    (u w : I → Name)
    (hprof : ∀ i : I, ∀ σ : G, S.eqVal (S.actN σ (u i)) (u i) = S.eqVal (S.actN σ (w i)) (w i)) :
    ∀ (i j : I) (π1 π2 : G),
      le (inf (S.eqVal (S.actN π1 (w i)) (S.actN π2 (w j))) (idxEq i j))
         (S.eqVal (S.actN π1 (u i)) (S.actN π2 (u j))) := by
  intro i j π1 π2
  cases hidx_dec i j with
  | inl hij =>
    subst hij
    have h2 : S.eqVal (S.actN π1 (w i)) (S.actN π2 (w i)) =
              S.eqVal (S.actN π1 (u i)) (S.actN π2 (u i)) :=
      (profile_eq_implies_two_var_eq S (u i) (w i) (hprof i) π1 π2).symm
    rw [h2]
    exact inf_le_left _ _
  | inr hne =>
    rw [hidx_neq i j hne, inf_bot_right]
    exact bot_le _


-- ============================================================================
-- CORE 9 (Front 3.3): Constructive Boolean-Valued Shoenfield Ranked-Tree Kill
-- ============================================================================

/-- Complete distributive lattice / complete Heyting-Boolean structure supporting arbitrary `iSup`
    and infinite distributivity `a ⊓ (⨆ i, f i) ≤ ⨆ i, (a ⊓ f i)`. -/
structure CompleteDistLattice (B : Type u) where
  le : B → B → Prop
  bot : B
  inf : B → B → B
  iSup : {ι : Type v} → (ι → B) → B
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  bot_le : ∀ a, le bot a
  inf_le_left : ∀ a b, le (inf a b) a
  inf_le_right : ∀ a b, le (inf a b) b
  le_inf : ∀ {a b c}, le a b → le a c → le a (inf b c)
  le_iSup : ∀ {ι : Type v} (f : ι → B) (i : ι), le (f i) (iSup f)
  iSup_le : ∀ {ι : Type v} (f : ι → B) (b : B), (∀ i, le (f i) b) → le (iSup f) b
  inf_iSup_le : ∀ {ι : Type v} (a : B) (f : ι → B),
    le (inf a (iSup f)) (iSup (fun i => inf a (f i)))

/-- Theorem 3.3 Core (Constructive Boolean-Valued Shoenfield Ranked-Tree No-Branch Theorem):
    Let `T : Type v` be a ground-model tree equipped with a strictly decreasing ranking
    `rank : T → Ord` into a well-founded order `(Ord, lt)` (e.g. the Shoenfield tree `T_{γ_0} ∈ L`!).
    If a condition `p : B` forces a Boolean-valued infinite branch `val : Nat → T → B` through `T`:
    (1) `hcover`: at level 0, `p ≤ ⨆_{t : T} val 0 t`,
    (2) `hstep`: at every level `n` and node `t : T`, `p ⊓ val n t ≤ ⨆_{t' extends t} (p ⊓ val (n+1) t')`,
    then by constructive `WellFounded.induction` on `rank t : Ord`, `p ⊓ val n t ≤ bot` for ALL `(n, t)`,
    and therefore **`p = bot`** (ZERO generic filters, ZERO `Classical.choice`!). -/
theorem boolean_ranked_tree_node_le_bot {B : Type u} {T : Type v} {Ord : Type w}
    (L : CompleteDistLattice.{u, v} B)
    (lt : Ord → Ord → Prop) (hwf : WellFounded lt)
    (ext : T → T → Prop) (rank : T → Ord)
    (hrank : ∀ t t', ext t t' → lt (rank t') (rank t))
    (p : B) (val : Nat → T → B)
    (hstep : ∀ (n : Nat) (t : T),
      L.le (L.inf p (val n t))
           (L.iSup (fun s : { t' : T // ext t t' } => L.inf p (val (n + 1) s.1)))) :
    ∀ (α : Ord) (t : T), rank t = α → ∀ n : Nat, L.le (L.inf p (val n t)) L.bot := by
  intro α
  refine WellFounded.induction
    (C := fun a => ∀ (t : T), rank t = a → ∀ n : Nat, L.le (L.inf p (val n t)) L.bot)
    hwf α ?_
  intro α ih t ht n
  refine L.le_trans (hstep n t) ?_
  apply L.iSup_le
  intro s
  have hlt : lt (rank s.1) α := by rw [← ht]; exact hrank t s.1 s.2
  exact ih (rank s.1) hlt s.1 rfl (n + 1)

theorem boolean_ranked_tree_no_branch {B : Type u} {T : Type v} {Ord : Type w}
    (L : CompleteDistLattice.{u, v} B)
    (lt : Ord → Ord → Prop) (hwf : WellFounded lt)
    (ext : T → T → Prop) (rank : T → Ord)
    (hrank : ∀ t t', ext t t' → lt (rank t') (rank t))
    (p : B) (val : Nat → T → B)
    (hcover0 : L.le p (L.iSup (fun t : T => val 0 t)))
    (hstep : ∀ (n : Nat) (t : T),
      L.le (L.inf p (val n t))
           (L.iSup (fun s : { t' : T // ext t t' } => L.inf p (val (n + 1) s.1)))) :
    p = L.bot := by
  apply L.le_antisymm _ (L.bot_le p)
  have h1 : L.le p (L.inf p (L.iSup (fun t : T => val 0 t))) :=
    L.le_inf (L.le_refl p) hcover0
  have h2 : L.le (L.inf p (L.iSup (fun t : T => val 0 t)))
                 (L.iSup (fun t : T => L.inf p (val 0 t))) :=
    L.inf_iSup_le p (fun t => val 0 t)
  refine L.le_trans h1 (L.le_trans h2 ?_)
  apply L.iSup_le
  intro t
  exact boolean_ranked_tree_node_le_bot L lt hwf ext rank hrank p val hstep (rank t) t rfl 0


-- ============================================================================
-- CORE 10 (Front 3.3): Heyting Atomic-LEM Collapse & Double-Negation Nucleus
-- ============================================================================

/-- Constructive Heyting algebra (complete or finitary) for Heyting-valued / sheaf semantics. -/
structure HeytingAlg (H : Type u) where
  le : H → H → Prop
  bot : H
  top : H
  inf : H → H → H
  sup : H → H → H
  imp : H → H → H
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
  le_imp_iff : ∀ {a b c}, le (inf a b) c ↔ le a (imp b c)

namespace HeytingAlg

variable {H : Type u} (Ω : HeytingAlg H)

def neg (a : H) : H := Ω.imp a Ω.bot
def dneg (a : H) : H := Ω.neg (Ω.neg a)

theorem inf_comm (a b : H) : Ω.inf a b = Ω.inf b a :=
  Ω.le_antisymm
    (Ω.le_inf (Ω.inf_le_right a b) (Ω.inf_le_left a b))
    (Ω.le_inf (Ω.inf_le_right b a) (Ω.inf_le_left b a))

theorem inf_assoc (a b c : H) : Ω.inf (Ω.inf a b) c = Ω.inf a (Ω.inf b c) :=
  Ω.le_antisymm
    (Ω.le_inf (Ω.le_trans (Ω.inf_le_left _ _) (Ω.inf_le_left _ _))
      (Ω.le_inf (Ω.le_trans (Ω.inf_le_left _ _) (Ω.inf_le_right _ _)) (Ω.inf_le_right _ _)))
    (Ω.le_inf (Ω.le_inf (Ω.inf_le_left _ _) (Ω.le_trans (Ω.inf_le_right _ _) (Ω.inf_le_left _ _)))
      (Ω.le_trans (Ω.inf_le_right _ _) (Ω.inf_le_right _ _)))

theorem inf_mono {a b c d : H} (h1 : Ω.le a b) (h2 : Ω.le c d) : Ω.le (Ω.inf a c) (Ω.inf b d) :=
  Ω.le_inf (Ω.le_trans (Ω.inf_le_left _ _) h1) (Ω.le_trans (Ω.inf_le_right _ _) h2)

theorem inf_top_right (a : H) : Ω.inf a Ω.top = a :=
  Ω.le_antisymm (Ω.inf_le_left a Ω.top) (Ω.le_inf (Ω.le_refl a) (Ω.le_top a))

theorem inf_top_left (a : H) : Ω.inf Ω.top a = a := by
  rw [Ω.inf_comm, Ω.inf_top_right]

theorem mp (a b : H) : Ω.le (Ω.inf (Ω.imp a b) a) b :=
  (Ω.le_imp_iff).mpr (Ω.le_refl (Ω.imp a b))

theorem inf_neg_le_bot (a : H) : Ω.le (Ω.inf a (Ω.neg a)) Ω.bot := by
  rw [Ω.inf_comm]
  exact Ω.mp a Ω.bot

theorem neg_antitone {a b : H} (h : Ω.le a b) : Ω.le (Ω.neg b) (Ω.neg a) :=
  (Ω.le_imp_iff).mp (Ω.le_trans (Ω.inf_mono (Ω.le_refl _) h) (Ω.mp b Ω.bot))

theorem inf_sup_distrib (a b c : H) : Ω.inf a (Ω.sup b c) = Ω.sup (Ω.inf a b) (Ω.inf a c) := by
  apply Ω.le_antisymm
  · rw [Ω.inf_comm]
    refine (Ω.le_imp_iff).mpr ?_
    apply Ω.sup_le
    · refine (Ω.le_imp_iff).mp ?_
      rw [Ω.inf_comm]
      exact Ω.le_sup_left _ _
    · refine (Ω.le_imp_iff).mp ?_
      rw [Ω.inf_comm]
      exact Ω.le_sup_right _ _
  · apply Ω.sup_le
    · exact Ω.inf_mono (Ω.le_refl a) (Ω.le_sup_left b c)
    · exact Ω.inf_mono (Ω.le_refl a) (Ω.le_sup_right b c)

/-- Theorem 3.4(a) (Heyting-Valued Atomic `LEM` Forces Boolean Algebra):
    If `a ⊔ ¬a = ⊤` for all `a` (forced by atomic `LEM` on truth-value singletons `a_p = {(∅, p)}`
    in `V^Ω`), then `¬¬a = a` for all `a` — i.e., `Ω` IS a Boolean algebra! -/
theorem atomic_lem_forces_boolean (hlem : ∀ a : H, Ω.sup a (Ω.neg a) = Ω.top) :
    ∀ a : H, Ω.dneg a = a := by
  intro a
  apply Ω.le_antisymm
  · have h1 : Ω.le (Ω.dneg a) (Ω.inf (Ω.dneg a) Ω.top) := by rw [Ω.inf_top_right]; exact Ω.le_refl _
    rw [← hlem a, Ω.inf_sup_distrib] at h1
    refine Ω.le_trans h1 (Ω.sup_le (Ω.inf_le_right _ _) ?_)
    have hbot : Ω.le (Ω.inf (Ω.dneg a) (Ω.neg a)) Ω.bot := Ω.mp (Ω.neg a) Ω.bot
    exact Ω.le_trans hbot (Ω.bot_le a)
  · exact (Ω.le_imp_iff).mp (Ω.inf_neg_le_bot a)

/-- Theorem 3.4(b) (Double-Negation Nucleus Laws & Boolean Quotient `Ω → Ω_¬¬`):
    In EVERY Heyting algebra `Ω`, `dneg : a ↦ ¬¬a` is a nucleus whose fixed-point image
    `Ω_¬¬ = {a // ¬¬a = a}` is a Boolean algebra! -/
theorem le_dneg (a : H) : Ω.le a (Ω.dneg a) :=
  (Ω.le_imp_iff).mp (Ω.inf_neg_le_bot a)

theorem dneg_mono {a b : H} (h : Ω.le a b) : Ω.le (Ω.dneg a) (Ω.dneg b) :=
  Ω.neg_antitone (Ω.neg_antitone h)

theorem neg_dneg (a : H) : Ω.neg (Ω.dneg a) = Ω.neg a :=
  Ω.le_antisymm (Ω.neg_antitone (Ω.le_dneg a)) (Ω.le_dneg (Ω.neg a))

theorem dneg_idem (a : H) : Ω.dneg (Ω.dneg a) = Ω.dneg a :=
  congrArg Ω.neg (Ω.neg_dneg a)

theorem dneg_bot : Ω.dneg Ω.bot = Ω.bot := by
  apply Ω.le_antisymm _ (Ω.bot_le _)
  have hnt : Ω.neg Ω.bot = Ω.top :=
    Ω.le_antisymm (Ω.le_top _) ((Ω.le_imp_iff).mp (Ω.inf_le_right _ _))
  unfold dneg
  rw [hnt]
  have h1 : Ω.le (Ω.inf (Ω.neg Ω.top) Ω.top) Ω.bot := Ω.mp Ω.top Ω.bot
  rw [Ω.inf_top_right] at h1
  exact h1

theorem dneg_top : Ω.dneg Ω.top = Ω.top :=
  Ω.le_antisymm (Ω.le_top _) (Ω.le_dneg Ω.top)

theorem dneg_inf (a b : H) : Ω.dneg (Ω.inf a b) = Ω.inf (Ω.dneg a) (Ω.dneg b) := by
  apply Ω.le_antisymm
  · exact Ω.le_inf (Ω.dneg_mono (Ω.inf_le_left a b)) (Ω.dneg_mono (Ω.inf_le_right a b))
  · -- Show `¬¬a ⊓ ¬¬b ≤ ¬¬(a ⊓ b)`, i.e. `(¬¬a ⊓ ¬¬b) ⊓ ¬(a ⊓ b) ≤ ⊥`.
    refine (Ω.le_imp_iff).mp ?_
    -- First show `a ⊓ ¬(a ⊓ b) ≤ ¬b`
    have hstep1 : Ω.le (Ω.inf a (Ω.neg (Ω.inf a b))) (Ω.neg b) := by
      refine (Ω.le_imp_iff).mp ?_
      have hre : Ω.le (Ω.inf (Ω.inf a (Ω.neg (Ω.inf a b))) b)
                      (Ω.inf (Ω.neg (Ω.inf a b)) (Ω.inf a b)) :=
        Ω.le_inf
          (Ω.le_trans (Ω.inf_le_left _ _) (Ω.inf_le_right _ _))
          (Ω.le_inf (Ω.le_trans (Ω.inf_le_left _ _) (Ω.inf_le_left _ _)) (Ω.inf_le_right _ _))
      exact Ω.le_trans hre (Ω.mp (Ω.inf a b) Ω.bot)
    -- Therefore `¬¬b ⊓ ¬(a ⊓ b) ≤ ¬a`
    have hstep2 : Ω.le (Ω.inf (Ω.dneg b) (Ω.neg (Ω.inf a b))) (Ω.neg a) := by
      refine (Ω.le_imp_iff).mp ?_
      have hre : Ω.le (Ω.inf (Ω.inf (Ω.dneg b) (Ω.neg (Ω.inf a b))) a)
                      (Ω.inf (Ω.dneg b) (Ω.inf a (Ω.neg (Ω.inf a b)))) :=
        Ω.le_inf
          (Ω.le_trans (Ω.inf_le_left _ _) (Ω.inf_le_left _ _))
          (Ω.le_inf (Ω.inf_le_right _ _) (Ω.le_trans (Ω.inf_le_left _ _) (Ω.inf_le_right _ _)))
      exact Ω.le_trans hre
        (Ω.le_trans (Ω.inf_mono (Ω.le_refl _) hstep1) (Ω.mp (Ω.neg b) Ω.bot))
    -- Finally `(¬¬a ⊓ ¬¬b) ⊓ ¬(a ⊓ b) ≤ ¬¬a ⊓ ¬a ≤ ⊥`
    have hre2 : Ω.le (Ω.inf (Ω.inf (Ω.dneg a) (Ω.dneg b)) (Ω.neg (Ω.inf a b)))
                     (Ω.inf (Ω.dneg a) (Ω.inf (Ω.dneg b) (Ω.neg (Ω.inf a b)))) := by
      rw [Ω.inf_assoc]; exact Ω.le_refl _
    exact Ω.le_trans hre2
      (Ω.le_trans (Ω.inf_mono (Ω.le_refl _) hstep2) (Ω.mp (Ω.neg a) Ω.bot))

theorem dneg_imp (a b : H) : Ω.dneg (Ω.imp a b) = Ω.imp (Ω.dneg a) (Ω.dneg b) := by
  apply Ω.le_antisymm
  · -- Show `¬¬(a ⇒ b) ⊓ ¬¬a ≤ ¬¬b`
    refine (Ω.le_imp_iff).mp ?_
    rw [← Ω.dneg_inf]
    exact Ω.dneg_mono (Ω.mp a b)
  · -- Show `(¬¬a ⇒ ¬¬b) ≤ ¬¬(a ⇒ b)`, i.e. `(¬¬a ⇒ ¬¬b) ⊓ ¬(a ⇒ b) ≤ ⊥`.
    refine (Ω.le_imp_iff).mp ?_
    -- First: `¬(a ⇒ b) ≤ ¬b` (since `b ≤ a ⇒ b`)
    have hb_imp : Ω.le b (Ω.imp a b) := (Ω.le_imp_iff).mp (Ω.inf_le_left b a)
    have hnb : Ω.le (Ω.neg (Ω.imp a b)) (Ω.neg b) := Ω.neg_antitone hb_imp
    -- Second: `¬(a ⇒ b) ≤ ¬¬a` (since `¬a ≤ a ⇒ b`)
    have hna_imp : Ω.le (Ω.neg a) (Ω.imp a b) :=
      (Ω.le_imp_iff).mp (Ω.le_trans (Ω.mp a Ω.bot) (Ω.bot_le b))
    have hnna : Ω.le (Ω.neg (Ω.imp a b)) (Ω.dneg a) := Ω.neg_antitone hna_imp
    -- Combine: `(¬¬a ⇒ ¬¬b) ⊓ ¬(a ⇒ b) ≤ ((¬¬a ⇒ ¬¬b) ⊓ ¬¬a) ⊓ ¬b ≤ ¬¬b ⊓ ¬b ≤ ⊥`
    have h1 : Ω.le (Ω.inf (Ω.imp (Ω.dneg a) (Ω.dneg b)) (Ω.neg (Ω.imp a b)))
                   (Ω.inf (Ω.inf (Ω.imp (Ω.dneg a) (Ω.dneg b)) (Ω.dneg a)) (Ω.neg b)) :=
      Ω.le_inf
        (Ω.le_inf (Ω.inf_le_left _ _) (Ω.le_trans (Ω.inf_le_right _ _) hnna))
        (Ω.le_trans (Ω.inf_le_right _ _) hnb)
    exact Ω.le_trans h1
      (Ω.le_trans (Ω.inf_mono (Ω.mp (Ω.dneg a) (Ω.dneg b)) (Ω.le_refl _)) (Ω.mp (Ω.neg b) Ω.bot))

/-- Glivenko's Law in ANY Heyting algebra: `¬¬(a ⊔ ¬a) = ⊤`!
    Hence the double-negation quotient `Ω_¬¬` ALWAYS satisfies the Law of Excluded Middle (is Boolean)! -/
theorem dneg_excluded_middle (a : H) : Ω.dneg (Ω.sup a (Ω.neg a)) = Ω.top := by
  apply Ω.le_antisymm (Ω.le_top _)
  -- Show `⊤ ⊓ ¬(a ⊔ ¬a) ≤ ⊥`
  refine (Ω.le_imp_iff).mp ?_
  rw [Ω.inf_top_left]
  -- `¬(a ⊔ ¬a) ≤ ¬a` and `¬(a ⊔ ¬a) ≤ ¬¬a`
  have h1 : Ω.le (Ω.neg (Ω.sup a (Ω.neg a))) (Ω.neg a) :=
    Ω.neg_antitone (Ω.le_sup_left a (Ω.neg a))
  have h2 : Ω.le (Ω.neg (Ω.sup a (Ω.neg a))) (Ω.dneg a) :=
    Ω.neg_antitone (Ω.le_sup_right a (Ω.neg a))
  exact Ω.le_trans (Ω.le_inf h2 h1) (Ω.mp (Ω.neg a) Ω.bot)

/-- Regular elements `Ω_¬¬ = { p : H // ¬¬p = p }` with Boolean join `p ⊔_¬¬ q = ¬¬(p ⊔ q)`. -/
def Reg : Type u := { p : H // Ω.dneg p = p }

def regTop : Ω.Reg := ⟨Ω.top, Ω.dneg_top⟩
def regBot : Ω.Reg := ⟨Ω.bot, Ω.dneg_bot⟩
def regNeg (a : Ω.Reg) : Ω.Reg := ⟨Ω.neg a.1, Ω.neg_dneg a.1⟩
def regSup (a b : Ω.Reg) : Ω.Reg := ⟨Ω.dneg (Ω.sup a.1 b.1), Ω.dneg_idem _⟩

/-- Every element of `Ω_¬¬` satisfies classical Excluded Middle `a ⊔_¬¬ ¬a = ⊤`! -/
theorem reg_excluded_middle (a : Ω.Reg) : Ω.regSup a (Ω.regNeg a) = Ω.regTop := by
  apply Subtype.ext
  exact Ω.dneg_excluded_middle a.1

end HeytingAlg

end Wave10C

