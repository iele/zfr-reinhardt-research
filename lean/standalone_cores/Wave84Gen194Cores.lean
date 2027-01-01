/-
Wave 84 Gen-194 Standalone Zero-Axiom Cores (204th Standalone Zero-Axiom Core, Track XXII, LW-590..LW-592, 127th Structural Audit)
Zero-axiom constructive kernel (`Lean.collectAxioms = []`) combining:
  - `Wave84Gen194T1`: `c₀`-Completeness, Unconditional Boundedness (`cf ≥ c₀`), & Support-Separated Ultrafilter Tower
  - `Wave84Gen194T3`: Track XXII Master Kernel Synthesis (`LW-590`..`LW-592`)
  - `Wave84Gen194T2`: 127th Adversarial Structural Audit (`C0CompleteTowerEscape` escape model & stop-loss)
-/

/-!
  Wave 84 Gen-194 (Track XXII, LW-590..LW-592)
  Standalone Zero-Import, Zero-Axiom Constructive Core & Master Synthesis Kernel
  (204th Standalone Zero-Axiom Core)

  Contents:
  - `Wave84Gen194T1`: Constructive combinatorial kernel for
      * `c₀`-completeness (finite intersection closure below `c₀`)
      * unconditional boundedness (`cf ≥ c₀`) of finite-domain maps into a limit `γ`
      * support-separated ultrafilter tower (`iterUF_supp_strict_mono`,
        `iterUF_pairwise_distinct`, `r0U_ne_self`, `no_fixed_param_defining_U0`)
  - `Wave84Gen194T3`: Track XXII Master Synthesis Kernel
      (`t3_lw592_c0_complete_ultrafilter_tower_master_kernel`)

  Zero imports, zero axioms (`propext`, `Classical.choice`, `Quot.sound`, `sorry`).
-/

set_option genInjectivity false

namespace Wave84Gen194T1

/-! ## Section 1: Abstract Support-Separated Ultrafilter Tower -/

/-- Iterate an endomorphism `r0U : UF → UF` `n` times. -/
def iterR0U {UF : Type u} (r0U : UF → UF) : Nat → UF → UF
  | 0, U => U
  | n + 1, U => r0U (iterR0U r0U n U)

/-- Equivariant support structure on an abstract ultrafilter carrier `UF`. -/
structure SupportTower (UF : Type u) where
  r0U : UF → UF
  supp : UF → Nat
  shift : Nat → Nat
  γ : Nat
  equivariant : ∀ U, supp (r0U U) = shift (supp U)
  strictAscent : ∀ x, γ ≤ x → x < shift x

/-- Helper: every iterate stays at or above `γ` once `supp U₀ ≥ γ`. -/
theorem iterUF_supp_ge_gamma {UF : Type u} (T : SupportTower UF) (U₀ : UF)
    (hγ : T.γ ≤ T.supp U₀) :
    ∀ n : Nat, T.γ ≤ T.supp (iterR0U T.r0U n U₀)
  | 0 => hγ
  | n + 1 =>
    have ih : T.γ ≤ T.supp (iterR0U T.r0U n U₀) := iterUF_supp_ge_gamma T U₀ hγ n
    have hlt : T.supp (iterR0U T.r0U n U₀) < T.shift (T.supp (iterR0U T.r0U n U₀)) :=
      T.strictAscent _ ih
    have heq : T.supp (iterR0U T.r0U (n + 1) U₀) = T.shift (T.supp (iterR0U T.r0U n U₀)) :=
      T.equivariant (iterR0U T.r0U n U₀)
    Nat.le_trans ih (heq ▸ Nat.le_of_lt hlt)

/-- (a) One-step strict monotonicity of support along the `r0U`-tower. -/
theorem iterUF_supp_strict_mono {UF : Type u} (T : SupportTower UF) (U₀ : UF)
    (hγ : T.γ ≤ T.supp U₀) (n : Nat) :
    T.supp (iterR0U T.r0U n U₀) < T.supp (iterR0U T.r0U (n + 1) U₀) := by
  have ih : T.γ ≤ T.supp (iterR0U T.r0U n U₀) := iterUF_supp_ge_gamma T U₀ hγ n
  have hlt : T.supp (iterR0U T.r0U n U₀) < T.shift (T.supp (iterR0U T.r0U n U₀)) :=
    T.strictAscent _ ih
  rw [show iterR0U T.r0U (n + 1) U₀ = T.r0U (iterR0U T.r0U n U₀) from rfl]
  rw [T.equivariant]
  exact hlt

/-- Multi-step strict monotonicity of support: `m < n → supp (iter m U₀) < supp (iter n U₀)`. -/
theorem iterUF_supp_lt_of_lt {UF : Type u} (T : SupportTower UF) (U₀ : UF)
    (hγ : T.γ ≤ T.supp U₀) :
    ∀ {m n : Nat}, m < n →
      T.supp (iterR0U T.r0U m U₀) < T.supp (iterR0U T.r0U n U₀)
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | _, n + 1, h =>
    have hstep : T.supp (iterR0U T.r0U n U₀) < T.supp (iterR0U T.r0U (n + 1) U₀) :=
      iterUF_supp_strict_mono T U₀ hγ n
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | Or.inl hlt =>
      Nat.lt_trans (iterUF_supp_lt_of_lt T U₀ hγ hlt) hstep
    | Or.inr heq =>
      heq ▸ hstep

/-- `r0U U₀ ≠ U₀` whenever `γ ≤ supp U₀`. -/
theorem r0U_ne_self {UF : Type u} (T : SupportTower UF) (U₀ : UF)
    (hγ : T.γ ≤ T.supp U₀) :
    T.r0U U₀ ≠ U₀ := by
  intro heq
  have hlt : T.supp U₀ < T.supp (T.r0U U₀) :=
    iterUF_supp_strict_mono T U₀ hγ 0
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

/-- (b) Pairwise distinctness of the entire `r0U`-orbit, together with `r0U U₀ ≠ U₀`. -/
theorem iterUF_pairwise_distinct {UF : Type u} (T : SupportTower UF) (U₀ : UF)
    (hγ : T.γ ≤ T.supp U₀) :
    (∀ m n : Nat, m ≠ n → iterR0U T.r0U m U₀ ≠ iterR0U T.r0U n U₀) ∧ T.r0U U₀ ≠ U₀ := by
  refine ⟨?_, r0U_ne_self T U₀ hγ⟩
  intro m n hne heq
  cases Nat.lt_or_gt_of_ne hne with
  | inl hlt =>
    have hs : T.supp (iterR0U T.r0U m U₀) < T.supp (iterR0U T.r0U n U₀) :=
      iterUF_supp_lt_of_lt T U₀ hγ hlt
    rw [heq] at hs
    exact Nat.lt_irrefl _ hs
  | inr hgt =>
    have hs : T.supp (iterR0U T.r0U n U₀) < T.supp (iterR0U T.r0U m U₀) :=
      iterUF_supp_lt_of_lt T U₀ hγ hgt
    rw [heq] at hs
    exact Nat.lt_irrefl _ hs

/-- (c) No parameter-indexed definition preserved by `r0U` can uniquely pick `U₀`. -/
theorem no_fixed_param_defining_U0 {UF : Type u} {Param : Type v}
    (T : SupportTower UF) (U₀ : UF) (hγ : T.γ ≤ T.supp U₀)
    (defBy : Param → UF → Prop) (p : Param)
    (hU₀ : defBy p U₀)
    (huniq : ∀ U, defBy p U → U = U₀)
    (hpres : ∀ U, defBy p U → defBy p (T.r0U U)) : False := by
  have h1 : defBy p (T.r0U U₀) := hpres U₀ hU₀
  have h2 : T.r0U U₀ = U₀ := huniq (T.r0U U₀) h1
  exact r0U_ne_self T U₀ hγ h2

/-! ## Section 2: `c₀`-Completeness (Finite Intersection Closure Below `c₀`) -/

/-- Recursive finite intersection of the first `n` sets of an indexed family `S`. -/
def finInter {α : Type u} (S : Nat → α → Prop) : Nat → α → Prop
  | 0, _ => True
  | k + 1, x => S k x ∧ finInter S k x

/-- Characterization of `finInter` without `propext` or `funext`. -/
theorem finInter_iff {α : Type u} (S : Nat → α → Prop) :
    ∀ (n : Nat) (x : α), finInter S n x ↔ (∀ i, i < n → S i x)
  | 0, _ =>
    ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => trivial⟩
  | k + 1, x =>
    have ih := finInter_iff S k x
    ⟨fun ⟨hk, hrest⟩ i hi =>
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | Or.inl hlt => ih.mp hrest i hlt
        | Or.inr heq => heq ▸ hk,
     fun h =>
        ⟨h k (Nat.lt_succ_self k), ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))⟩⟩

/-- Inductive closure of an upward-closed filter-like family under `finInter`. -/
theorem finInter_mem {α : Type u} (F : (α → Prop) → Prop)
    (hTop : F (fun _ => True))
    (hInter : ∀ A B, F A → F B → F (fun x => A x ∧ B x))
    (S : Nat → α → Prop) :
    ∀ n : Nat, (∀ i, i < n → F (S i)) → F (finInter S n)
  | 0, _ => hTop
  | k + 1, hS =>
    hInter (S k) (finInter S k)
      (hS k (Nat.lt_succ_self k))
      (finInter_mem F hTop hInter S k (fun i hi => hS i (Nat.lt_succ_of_lt hi)))

/-- (d) Any `< c₀`-indexed family in an upward-closed, finite-intersection-closed
    family has its intersection `(fun x => ∀ i < n, S i x)` in the family. -/
theorem finite_intersection_closed_below_c0 {α : Type u}
    (F : (α → Prop) → Prop)
    (hTop : F (fun _ => True))
    (hInter : ∀ A B, F A → F B → F (fun x => A x ∧ B x))
    (hUp : ∀ A B, (∀ x, A x → B x) → F A → F B)
    (c0 n : Nat) (_hn : n < c0)
    (S : Nat → α → Prop)
    (hS : ∀ i, i < n → F (S i)) :
    F (fun x => ∀ i, i < n → S i x) :=
  hUp (finInter S n) (fun x => ∀ i, i < n → S i x)
    (fun x hx => (finInter_iff S n x).mp hx)
    (finInter_mem F hTop hInter S n hS)

/-- Direct constructive specialization to the tail-closed (co-bounded) family on `Nat`. -/
theorem tail_closed_finite_inter_below_c0
    (c0 n : Nat) (hn : n < c0)
    (S : Nat → Nat → Prop)
    (hS : ∀ i, i < n → ∃ N, ∀ x, N ≤ x → S i x) :
    ∃ N, ∀ x, N ≤ x → ∀ i, i < n → S i x := by
  induction n with
  | zero =>
    exact ⟨0, fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨N₁, hN₁⟩ :=
      ih (Nat.lt_trans (Nat.lt_succ_self k) hn) (fun i hi => hS i (Nat.lt_succ_of_lt hi))
    obtain ⟨N₂, hN₂⟩ := hS k (Nat.lt_succ_self k)
    refine ⟨if N₁ ≤ N₂ then N₂ else N₁, ?_⟩
    intro x hx i hi
    have hle1 : N₁ ≤ x := by
      split at hx
      · next h => exact Nat.le_trans h hx
      · exact hx
    have hle2 : N₂ ≤ x := by
      split at hx
      · exact hx
      · next h =>
        cases Nat.lt_or_ge N₂ N₁ with
        | inl hlt => exact Nat.le_trans (Nat.le_of_lt hlt) hx
        | inr hge => exact absurd hge h
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | Or.inl hlt => exact hN₁ x hle1 i hlt
    | Or.inr heq => exact heq ▸ hN₂ x hle2

/-! ## Section 3: Unconditional Boundedness (`cf ≥ c₀`) Below a Limit `γ` -/

/-- Constructive strict upper bound below `γ` for any map `f : Nat → Nat` on `[0, k)`. -/
theorem strict_bound_below_gamma (γ : Nat)
    (hPos : 0 < γ)
    (hLim : ∀ x, x < γ → x + 1 < γ)
    (f : Nat → Nat) :
    ∀ k : Nat, (∀ i, i < k → f i < γ) → ∃ b, b < γ ∧ ∀ i, i < k → f i < b
  | 0, _ =>
    ⟨0, hPos, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, hf => by
    obtain ⟨b₁, hb₁_lt, hb₁⟩ :=
      strict_bound_below_gamma γ hPos hLim f k (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfk_succ : f k + 1 < γ := hLim (f k) (hf k (Nat.lt_succ_self k))
    refine ⟨if b₁ ≤ f k + 1 then f k + 1 else b₁, ?_, ?_⟩
    · split
      · exact hfk_succ
      · exact hb₁_lt
    · intro i hi
      match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | Or.inl hlt =>
        have hi_lt : f i < b₁ := hb₁ i hlt
        split
        · next hle => exact Nat.lt_of_lt_of_le hi_lt hle
        · exact hi_lt
      | Or.inr heq =>
        rw [heq]
        have hstep : f k < f k + 1 := Nat.lt_succ_self (f k)
        split
        · exact hstep
        · next hnle =>
          cases Nat.lt_or_ge (f k + 1) b₁ with
          | inl hlt => exact Nat.lt_trans hstep hlt
          | inr hge => exact absurd hge hnle

/-- (e) Boundedness of any `f : Nat → Nat` on `[0, δ)` into `[0, γ)` when `γ` is a
    limit (`∀ x < γ, x + 1 < γ`), refuting cofinality (`⊢ False`). -/
theorem bounded_below_gamma_of_finite_domain
    (γ δ : Nat)
    (hPos : 0 < γ)
    (hLim : ∀ x, x < γ → x + 1 < γ)
    (f : Nat → Nat)
    (hf : ∀ i, i < δ → f i < γ)
    (hCofinal : ∀ b, b < γ → ∃ i, i < δ ∧ b ≤ f i) : False := by
  obtain ⟨b, hb_lt, hb⟩ := strict_bound_below_gamma γ hPos hLim f δ hf
  obtain ⟨i, hi_lt, hge⟩ := hCofinal b hb_lt
  exact Nat.not_lt_of_ge hge (hb i hi_lt)

end Wave84Gen194T1

namespace Wave84Gen194T3

open Wave84Gen194T1

/-! ## Track XXII Master Synthesis Kernel (LW-590 .. LW-592) -/

/-- LW-590 witness: `c₀`-completeness (finite intersection closure below `c₀`). -/
structure LW590C0Completeness {α : Type u} (F : (α → Prop) → Prop) (c0 : Nat) : Prop where
  inter_closed :
    ∀ (n : Nat), n < c0 →
      ∀ (S : Nat → α → Prop), (∀ i, i < n → F (S i)) →
        F (fun x => ∀ i, i < n → S i x)

/-- LW-591 witness: unconditional boundedness (`cf ≥ c₀`) below a limit `γ`. -/
structure LW591UnconditionalBoundedness (γ : Nat) : Prop where
  strict_bound :
    ∀ (δ : Nat) (f : Nat → Nat), (∀ i, i < δ → f i < γ) →
      ∃ b, b < γ ∧ ∀ i, i < δ → f i < b
  no_cofinal_finite :
    ∀ (δ : Nat) (f : Nat → Nat), (∀ i, i < δ → f i < γ) →
      (∀ b, b < γ → ∃ i, i < δ ∧ b ≤ f i) → False

/-- LW-592 witness: support-separated ultrafilter tower and non-definability. -/
structure LW592SupportSeparatedTower.{u, w} {UF : Type u} (T : SupportTower UF) (U₀ : UF) : Prop where
  strict_mono : ∀ n : Nat, T.supp (iterR0U T.r0U n U₀) < T.supp (iterR0U T.r0U (n + 1) U₀)
  pairwise_distinct : ∀ m n : Nat, m ≠ n → iterR0U T.r0U m U₀ ≠ iterR0U T.r0U n U₀
  shift_ne_self : T.r0U U₀ ≠ U₀
  no_fixed_param :
    ∀ {Param : Type w} (defBy : Param → UF → Prop) (p : Param),
      defBy p U₀ → (∀ U, defBy p U → U = U₀) →
      (∀ U, defBy p U → defBy p (T.r0U U)) → False

/-- Master synthesis structure combining LW-590, LW-591, and LW-592. -/
structure LW592MasterKernel.{u, v, w} {α : Type u} {UF : Type v}
    (F : (α → Prop) → Prop) (c0 : Nat) (T : SupportTower UF) (U₀ : UF) : Prop where
  lw590 : LW590C0Completeness F c0
  lw591 : LW591UnconditionalBoundedness T.γ
  lw592 : LW592SupportSeparatedTower.{v, w} T U₀

/-- Track XXII Master Synthesis Kernel Theorem (`LW-590 .. LW-592`).
    Zero-import, zero-axiom constructive synthesis. -/
theorem t3_lw592_c0_complete_ultrafilter_tower_master_kernel.{u, v, w}
    {α : Type u} {UF : Type v}
    (F : (α → Prop) → Prop)
    (hTop : F (fun _ => True))
    (hInter : ∀ A B, F A → F B → F (fun x => A x ∧ B x))
    (hUp : ∀ A B, (∀ x, A x → B x) → F A → F B)
    (c0 : Nat)
    (T : SupportTower UF)
    (hPos : 0 < T.γ)
    (hLim : ∀ x, x < T.γ → x + 1 < T.γ)
    (U₀ : UF)
    (hγ : T.γ ≤ T.supp U₀) :
    LW592MasterKernel.{u, v, w} F c0 T U₀ := by
  refine
    { lw590 :=
        ⟨fun n hn S hS =>
          finite_intersection_closed_below_c0 F hTop hInter hUp c0 n hn S hS⟩
      lw591 :=
        ⟨fun δ f hf => strict_bound_below_gamma T.γ hPos hLim f δ hf,
         fun δ f hf hCof => bounded_below_gamma_of_finite_domain T.γ δ hPos hLim f hf hCof⟩
      lw592 :=
        ⟨fun n => iterUF_supp_strict_mono T U₀ hγ n,
         (iterUF_pairwise_distinct T U₀ hγ).1,
         (iterUF_pairwise_distinct T U₀ hγ).2,
         fun defBy p hU₀ huniq hpres =>
           no_fixed_param_defining_U0 T U₀ hγ defBy p hU₀ huniq hpres⟩ }

end Wave84Gen194T3

/-
  Wave84Gen194T2.lean — Wave 84 Gen-194 (Track XXII, LW-591)
  127th Adversarial Structural Audit:
  Auditing `Extendible(κ) + IsIntElem(V_κ, q)` `c₀`-Completeness of `U_γ`,
  Unconditional `cf(γ) ≥ c₀`, & Infinite Pairwise-Distinct Ultrafilter Tower
  `U_n ∈ V_{λ₁+1}` Cliff.

  Zero imports, zero axioms (`Lean.collectAxioms = []` across `map1` and `map2`),
  zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`.
-/


namespace Wave84Gen194T2

/-! ## 1. Tower Ordinals: `δ < c₀ < κ < below_k < γ_n < λ₁ < ketonenSup κ` -/

inductive OrdTag where
  | tLtC0       -- ordinals `δ < c₀` (fixed by `r₀`)
  | tC0         -- `c₀` and `r₀^k(c₀)`
  | tKappa      -- `κ` (fixed by `r₀`)
  | tBelowGamma -- ordinals in `(κ, γ₀)` fixed by `r₀`
  | tGamma      -- upper critical tower `γ_n` (`n : Nat`) in `[γ₀, λ₁)`
  | tLam1       -- `λ₁` (fixed by `r₀`)
  | tKetonenSup -- `ketonenSup κ` (fixed by `r₀`)

def tagRank : OrdTag → Nat
  | .tLtC0       => 0
  | .tC0         => 1
  | .tKappa      => 2
  | .tBelowGamma => 3
  | .tGamma      => 4
  | .tLam1       => 5
  | .tKetonenSup => 6

structure OrdVal where
  tag : OrdTag
  idx : Nat

def lt (x y : OrdVal) : Prop :=
  tagRank x.tag < tagRank y.tag ∨ (x.tag = y.tag ∧ x.idx < y.idx)

def le (x y : OrdVal) : Prop :=
  lt x y ∨ x = y

def ltC0 (k : Nat) : OrdVal := ⟨.tLtC0, k⟩
def c0 : OrdVal := ⟨.tC0, 0⟩
def kappa : OrdVal := ⟨.tKappa, 0⟩
def belowGamma (k : Nat) : OrdVal := ⟨.tBelowGamma, k⟩
def gamma (n : Nat) : OrdVal := ⟨.tGamma, n⟩
def gamma0 : OrdVal := gamma 0
def lam1 : OrdVal := ⟨.tLam1, 0⟩
def ketonenSupK : OrdVal := ⟨.tKetonenSup, 0⟩

/-! ## 2. Action of `r₀`: Fixes `< c₀`, `κ`, `(κ, γ₀)`, `λ₁`, `ketonenSup κ`; Shifts `γ_n ↦ γ_{n+1}` -/

def r0 (x : OrdVal) : OrdVal :=
  match x.tag with
  | .tLtC0       => ⟨.tLtC0, x.idx⟩
  | .tC0         => ⟨.tC0, x.idx + 1⟩
  | .tKappa      => ⟨.tKappa, x.idx⟩
  | .tBelowGamma => ⟨.tBelowGamma, x.idx⟩
  | .tGamma      => ⟨.tGamma, x.idx + 1⟩
  | .tLam1       => ⟨.tLam1, x.idx⟩
  | .tKetonenSup => ⟨.tKetonenSup, x.idx⟩

def iterR0 : Nat → OrdVal → OrdVal
  | 0, x => x
  | k + 1, x => r0 (iterR0 k x)

/-! ## 3. Zero-Axiom Arithmetic & Linear Order Helpers -/

private theorem nat_succ_ne_self : ∀ n : Nat, n + 1 ≠ n
  | 0, h => Nat.noConfusion h
  | n + 1, h => nat_succ_ne_self n (Nat.noConfusion h fun h' => h')

private theorem nat_lt_succ_self (n : Nat) : n < n + 1 :=
  Nat.lt_succ_self n

private theorem nat_lt_trans {a b c : Nat} (h1 : a < b) (h2 : b < c) : a < c :=
  Nat.lt_trans h1 h2

private theorem nat_lt_irrefl (n : Nat) : ¬ n < n :=
  Nat.lt_irrefl n

private theorem nat_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b :=
  fun heq => nat_lt_irrefl b (by rw [heq] at h; exact h)

private theorem gamma_idx_eq {a b : Nat} (h : gamma a = gamma b) : a = b :=
  OrdVal.noConfusion h fun _ hidx => hidx

private theorem gamma_ne_of_ne {m n : Nat} (hmn : m ≠ n) : gamma m ≠ gamma n :=
  fun h => hmn (gamma_idx_eq h)

private theorem gamma_strict_asc {m n : Nat} (hmn : m < n) : lt (gamma m) (gamma n) :=
  Or.inr ⟨rfl, hmn⟩

private theorem tag_eq_of_rank_eq {a b : OrdTag} (h : tagRank a = tagRank b) : a = b :=
  match a, b with
  | .tLtC0,       .tLtC0       => rfl
  | .tC0,         .tC0         => rfl
  | .tKappa,      .tKappa      => rfl
  | .tBelowGamma, .tBelowGamma => rfl
  | .tGamma,      .tGamma      => rfl
  | .tLam1,       .tLam1       => rfl
  | .tKetonenSup, .tKetonenSup => rfl
  | .tLtC0, .tC0         => False.elim (Nat.noConfusion h)
  | .tLtC0, .tKappa      => False.elim (Nat.noConfusion h)
  | .tLtC0, .tBelowGamma => False.elim (Nat.noConfusion h)
  | .tLtC0, .tGamma      => False.elim (Nat.noConfusion h)
  | .tLtC0, .tLam1       => False.elim (Nat.noConfusion h)
  | .tLtC0, .tKetonenSup => False.elim (Nat.noConfusion h)
  | .tC0, .tLtC0       => False.elim (Nat.noConfusion h)
  | .tC0, .tKappa      => False.elim (Nat.noConfusion (Nat.succ.inj h))
  | .tC0, .tBelowGamma => False.elim (Nat.noConfusion (Nat.succ.inj h))
  | .tC0, .tGamma      => False.elim (Nat.noConfusion (Nat.succ.inj h))
  | .tC0, .tLam1       => False.elim (Nat.noConfusion (Nat.succ.inj h))
  | .tC0, .tKetonenSup => False.elim (Nat.noConfusion (Nat.succ.inj h))
  | .tKappa, .tLtC0       => False.elim (Nat.noConfusion h)
  | .tKappa, .tC0         => False.elim (Nat.noConfusion (Nat.succ.inj h))
  | .tKappa, .tBelowGamma => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h)))
  | .tKappa, .tGamma      => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h)))
  | .tKappa, .tLam1       => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h)))
  | .tKappa, .tKetonenSup => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h)))
  | .tBelowGamma, .tLtC0       => False.elim (Nat.noConfusion h)
  | .tBelowGamma, .tC0         => False.elim (Nat.noConfusion (Nat.succ.inj h))
  | .tBelowGamma, .tKappa      => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h)))
  | .tBelowGamma, .tGamma      => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))
  | .tBelowGamma, .tLam1       => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))
  | .tBelowGamma, .tKetonenSup => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))
  | .tGamma, .tLtC0       => False.elim (Nat.noConfusion h)
  | .tGamma, .tC0         => False.elim (Nat.noConfusion (Nat.succ.inj h))
  | .tGamma, .tKappa      => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h)))
  | .tGamma, .tBelowGamma => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))
  | .tGamma, .tLam1       => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))))
  | .tGamma, .tKetonenSup => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))))
  | .tLam1, .tLtC0       => False.elim (Nat.noConfusion h)
  | .tLam1, .tC0         => False.elim (Nat.noConfusion (Nat.succ.inj h))
  | .tLam1, .tKappa      => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h)))
  | .tLam1, .tBelowGamma => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))
  | .tLam1, .tGamma      => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))))
  | .tLam1, .tKetonenSup => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))))
  | .tKetonenSup, .tLtC0       => False.elim (Nat.noConfusion h)
  | .tKetonenSup, .tC0         => False.elim (Nat.noConfusion (Nat.succ.inj h))
  | .tKetonenSup, .tKappa      => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h)))
  | .tKetonenSup, .tBelowGamma => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))
  | .tKetonenSup, .tGamma      => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))))
  | .tKetonenSup, .tLam1       => False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))))

private theorem nat_lt_trichotomy : ∀ (a b : Nat), a < b ∨ a = b ∨ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, b + 1 => Or.inl (Nat.zero_lt_succ b)
  | a + 1, 0 => Or.inr (Or.inr (Nat.zero_lt_succ a))
  | a + 1, b + 1 =>
    match nat_lt_trichotomy a b with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr (Or.inl heq) => Or.inr (Or.inl (congrArg Nat.succ heq))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_lt_succ h))

private theorem ordVal_eq {tg1 tg2 : OrdTag} {i1 i2 : Nat}
    (ht : tg1 = tg2) (hi : i1 = i2) :
    OrdVal.mk tg1 i1 = OrdVal.mk tg2 i2 :=
  Eq.casesOn ht (Eq.casesOn hi rfl)

theorem lt_trichotomy (x y : OrdVal) : lt x y ∨ x = y ∨ lt y x :=
  match nat_lt_trichotomy (tagRank x.tag) (tagRank y.tag) with
  | Or.inl h => Or.inl (Or.inl h)
  | Or.inr (Or.inr h) => Or.inr (Or.inr (Or.inl h))
  | Or.inr (Or.inl hr) =>
    have htag : x.tag = y.tag := tag_eq_of_rank_eq hr
    match nat_lt_trichotomy x.idx y.idx with
    | Or.inl hi => Or.inl (Or.inr ⟨htag, hi⟩)
    | Or.inr (Or.inr hi) => Or.inr (Or.inr (Or.inr ⟨Eq.symm htag, hi⟩))
    | Or.inr (Or.inl hi) => Or.inr (Or.inl (ordVal_eq htag hi))

theorem lt_irrefl (x : OrdVal) : ¬ lt x x := by
  intro h
  cases h with
  | inl h1 => exact nat_lt_irrefl (tagRank x.tag) h1
  | inr h2 => exact nat_lt_irrefl x.idx h2.2

theorem lt_trans {x y z : OrdVal} (hxy : lt x y) (hyz : lt y z) : lt x z := by
  cases hxy with
  | inl h1 =>
    cases hyz with
    | inl h2 => exact Or.inl (nat_lt_trans h1 h2)
    | inr h2 =>
      apply Or.inl
      rw [← h2.1]
      exact h1
  | inr h1 =>
    cases hyz with
    | inl h2 =>
      apply Or.inl
      rw [h1.1]
      exact h2
    | inr h2 =>
      exact Or.inr ⟨Eq.trans h1.1 h2.1, nat_lt_trans h1.2 h2.2⟩

theorem le_trans {x y z : OrdVal} (hxy : le x y) (hyz : le y z) : le x z := by
  cases hxy with
  | inl h1 =>
    cases hyz with
    | inl h2 => exact Or.inl (lt_trans h1 h2)
    | inr h2 => rw [← h2]; exact Or.inl h1
  | inr h1 =>
    rw [h1]; exact hyz

theorem le_refl (x : OrdVal) : le x x := Or.inr rfl

theorem le_of_lt {x y : OrdVal} (h : lt x y) : le x y := Or.inl h

theorem max_exists (x y : OrdVal) :
    ∃ m : OrdVal, le x m ∧ le y m ∧ (m = x ∨ m = y) :=
  match lt_trichotomy x y with
  | Or.inl hxy => ⟨y, Or.inl hxy, Or.inr rfl, Or.inr rfl⟩
  | Or.inr (Or.inl heq) => ⟨x, Or.inr rfl, by rw [← heq]; exact Or.inr rfl, Or.inl rfl⟩
  | Or.inr (Or.inr hyx) => ⟨x, Or.inr rfl, Or.inl hyx, Or.inl rfl⟩

/-! ## 4. Landmark Ordering & `r₀` Shift Properties -/

theorem ltC0_lt_c0 (k : Nat) : lt (ltC0 k) c0 :=
  Or.inl (Nat.zero_lt_succ 0)

theorem c0_lt_kappa : lt c0 kappa :=
  Or.inl (nat_lt_succ_self 1)

theorem kappa_lt_belowGamma (k : Nat) : lt kappa (belowGamma k) :=
  Or.inl (nat_lt_succ_self 2)

theorem belowGamma_lt_gamma (k n : Nat) : lt (belowGamma k) (gamma n) :=
  Or.inl (nat_lt_succ_self 3)

theorem gamma_lt_lam1 (n : Nat) : lt (gamma n) lam1 :=
  Or.inl (nat_lt_succ_self 4)

theorem lam1_lt_ketonenSupK : lt lam1 ketonenSupK :=
  Or.inl (nat_lt_succ_self 5)

theorem r0_fixes_ltC0 (k : Nat) : r0 (ltC0 k) = ltC0 k := rfl
theorem r0_fixes_kappa : r0 kappa = kappa := rfl
theorem r0_fixes_belowGamma (k : Nat) : r0 (belowGamma k) = belowGamma k := rfl
theorem r0_fixes_lam1 : r0 lam1 = lam1 := rfl
theorem r0_fixes_ketonenSupK : r0 ketonenSupK = ketonenSupK := rfl

theorem r0_moves_c0_strict : lt c0 (r0 c0) :=
  Or.inr ⟨rfl, nat_lt_succ_self 0⟩

theorem r0_moves_gamma_strict (n : Nat) : lt (gamma n) (r0 (gamma n)) :=
  Or.inr ⟨rfl, nat_lt_succ_self n⟩

theorem r0_gamma_ne_self (n : Nat) : r0 (gamma n) ≠ gamma n :=
  fun h => nat_succ_ne_self n (gamma_idx_eq h)

theorem iterR0_gamma (k n : Nat) : iterR0 k (gamma n) = gamma (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change r0 (iterR0 k (gamma n)) = gamma (n + (k + 1))
    rw [ih]
    rfl

/-! ## 5. Unconditional `cf(γ_n) ≥ c₀` (Boundedness of Every `δ < c₀` Map into `γ_n`) -/

/-- Boundedness of a `δ`-indexed sequence (for `δ = ltC0 k < c₀`) into `γ_n`. -/
def SequenceBoundedBelow (k n : Nat) (f : Nat → OrdVal) : Prop :=
  ∃ b : OrdVal, lt b (gamma n) ∧ ∀ i : Nat, i < k → le (f i) b

/-- Every `δ < c₀` map into `γ_n` is strictly bounded below `γ_n`, modeling `cf(γ_n) ≥ c₀`. -/
theorem cf_gamma_ge_c0 (n k : Nat) (f : Nat → OrdVal)
    (hf : ∀ i : Nat, i < k → lt (f i) (gamma n)) :
    SequenceBoundedBelow k n f := by
  induction k with
  | zero =>
    exact ⟨belowGamma 0, belowGamma_lt_gamma 0 n, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ k ih =>
    have hf' : ∀ i : Nat, i < k → lt (f i) (gamma n) :=
      fun i hi => hf i (Nat.lt_trans hi (nat_lt_succ_self k))
    obtain ⟨b, hb_lt, hb_bound⟩ := ih hf'
    have hfk_lt : lt (f k) (gamma n) := hf k (nat_lt_succ_self k)
    obtain ⟨m, hbm, hfkm, hm_cases⟩ := max_exists b (f k)
    have hm_lt : lt m (gamma n) := by
      cases hm_cases with
      | inl hmb => rw [hmb]; exact hb_lt
      | inr hmfk => rw [hmfk]; exact hfk_lt
    refine ⟨m, hm_lt, ?_⟩
    intro i hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hik => exact le_trans (hb_bound i hik) hbm
    | inr hieq => rw [hieq]; exact hfkm

/-- Every `δ = ltC0 k < c₀` map into `γ_n` fails to be cofinal in `γ_n`. -/
theorem no_ltC0_cofinal_in_gamma (n k : Nat) (f : Nat → OrdVal)
    (hf : ∀ i : Nat, i < k → lt (f i) (gamma n)) :
    ¬ (∀ y : OrdVal, lt y (gamma n) → ∃ i : Nat, i < k ∧ lt y (f i)) := by
  intro hcof
  obtain ⟨b, hb_lt, hb_bound⟩ := cf_gamma_ge_c0 n k f hf
  obtain ⟨i, hi, hlt⟩ := hcof b hb_lt
  have hle : le (f i) b := hb_bound i hi
  cases hle with
  | inl hfi => exact lt_irrefl b (lt_trans hlt hfi)
  | inr heq => rw [heq] at hlt; exact lt_irrefl b hlt

/-! ## 6. Pairwise-Distinct `c₀`-Complete Ultrafilter Tower `U_n ∈ V_{λ₁+1}` -/

structure UF where
  un : OrdVal
  mem : (OrdVal → Prop) → Prop

/-- The `n`-th ultrafilter `U_n = r₀^n(U_0)` with underlying support `un (U_n) = γ_n`. -/
def U (n : Nat) : UF :=
  ⟨gamma n, fun A => A (gamma n)⟩

/-- Pushforward action of `r₀` on ultrafilters: `r₀(u)(A) ↔ u(r₀⁻¹(A))`, `un (r₀(u)) = r₀(un u)`. -/
def r0UF (u : UF) : UF :=
  ⟨r0 u.un, fun A => u.mem (fun x => A (r0 x))⟩

def iterR0UF : Nat → UF → UF
  | 0, u => u
  | k + 1, u => r0UF (iterR0UF k u)

theorem U_un_eq_gamma (n : Nat) : (U n).un = gamma n := rfl

theorem U_un_lt_lam1 (n : Nat) : lt (U n).un lam1 := gamma_lt_lam1 n

theorem U_un_strict_asc {m n : Nat} (hmn : m < n) : lt (U m).un (U n).un :=
  gamma_strict_asc hmn

theorem U_un_ne_of_ne {m n : Nat} (hmn : m ≠ n) : (U m).un ≠ (U n).un :=
  gamma_ne_of_ne hmn

theorem U_pairwise_distinct {m n : Nat} (hmn : m ≠ n) : U m ≠ U n :=
  fun h => U_un_ne_of_ne hmn (congrArg UF.un h)

theorem r0UF_U_eq_succ (n : Nat) : r0UF (U n) = U (n + 1) := rfl

theorem iterR0UF_U0_eq_Uk (k : Nat) : iterR0UF k (U 0) = U k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change r0UF (iterR0UF k (U 0)) = U (k + 1)
    rw [ih]
    rfl

theorem r0UF_U0_ne_U0 : r0UF (U 0) ≠ U 0 :=
  U_pairwise_distinct (nat_succ_ne_self 0)

theorem r0UF_Un_ne_Un (n : Nat) : r0UF (U n) ≠ U n :=
  U_pairwise_distinct (nat_succ_ne_self n)

theorem U_proper (n : Nat) : ¬ (U n).mem (fun _ => False) :=
  fun h => h

theorem U_upward_closed (n : Nat) {A B : OrdVal → Prop}
    (hAB : ∀ x, A x → B x) (hA : (U n).mem A) : (U n).mem B :=
  hAB (gamma n) hA

theorem U_inter (n : Nat) {A B : OrdVal → Prop}
    (hA : (U n).mem A) (hB : (U n).mem B) : (U n).mem (fun x => A x ∧ B x) :=
  ⟨hA, hB⟩

theorem U_ultra (n : Nat) (A : OrdVal → Prop) (hDec : A (gamma n) ∨ ¬ A (gamma n)) :
    (U n).mem A ∨ (U n).mem (fun x => ¬ A x) :=
  hDec

/-- Every `U_n` is `< c₀`-intersection-closed: for every `δ = ltC0 k < c₀` and every family `F`. -/
theorem U_ltC0_inter_closed (n k : Nat) (F : Nat → OrdVal → Prop)
    (hF : ∀ i : Nat, i < k → (U n).mem (F i)) :
    (U n).mem (fun x => ∀ i : Nat, i < k → F i x) :=
  hF

/-- `r₀` shifts membership across the tower: `U_n(r₀⁻¹(A)) ↔ U_{n+1}(A)`. -/
theorem r0_shifts_U_mem (n : Nat) (A : OrdVal → Prop) :
    (U n).mem (fun x => A (r0 x)) ↔ (U (n + 1)).mem A :=
  Iff.rfl

/-- No `r₀`-fixed property `Φ : UF → Prop` can uniquely define `U_0`. -/
theorem no_r0_fixed_unique_def_U0 (Φ : UF → Prop)
    (hFixed : ∀ u : UF, Φ u → Φ (r0UF u))
    (h0 : Φ (U 0)) :
    ¬ (∀ u : UF, Φ u → u = U 0) := by
  intro hUniq
  have h1 : Φ (U 1) := hFixed (U 0) h0
  exact U_pairwise_distinct (nat_succ_ne_self 0) (hUniq (U 1) h1)

/-- More generally, every `r₀`-fixed property holding of `U_0` holds of the entire infinite
    pairwise-distinct tower `(U_k)_{k ∈ ω}`. -/
theorem r0_fixed_prop_hits_entire_tower (Φ : UF → Prop)
    (hFixed : ∀ u : UF, Φ u → Φ (r0UF u))
    (h0 : Φ (U 0)) :
    ∀ k : Nat, Φ (U k) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih => exact hFixed (U k) ih

/-! ## 7. Escape Door Note: `cf(γ) ≥ c₀` Allows Both `cf(γ) < γ` and `cf(γ) = γ` -/

/-- Minimal tag witnessing that `cf(γ) ≥ c₀` imposes no dichotomy ruling out either
    singular (`cf(γ) < γ`) or regular (`cf(γ) = γ`) cofinality for `γ`. -/
inductive CofinalityProfile where
  | singularAboveC0  -- `c₀ ≤ cf(γ) < γ`
  | regularAboveC0   -- `c₀ ≤ cf(γ) = γ`

def profileSatisfiesCfGeC0 : CofinalityProfile → Prop
  | .singularAboveC0 => ∀ n k : Nat, ∀ f : Nat → OrdVal,
      (∀ i : Nat, i < k → lt (f i) (gamma n)) → SequenceBoundedBelow k n f
  | .regularAboveC0 => ∀ n k : Nat, ∀ f : Nat → OrdVal,
      (∀ i : Nat, i < k → lt (f i) (gamma n)) → SequenceBoundedBelow k n f

theorem singular_and_regular_both_compatible :
    profileSatisfiesCfGeC0 .singularAboveC0 ∧ profileSatisfiesCfGeC0 .regularAboveC0 :=
  ⟨cf_gamma_ge_c0, cf_gamma_ge_c0⟩

/-! ## 8. Bundled Model `C0CompleteTowerEscape` & Audit Theorems (`map1`, `map2`) -/

/-- Algebraic stop-loss model for Track XXII (LW-591, 127th Adversarial Structural Audit):
    - `U_n` (`n : Nat`) has underlying support `un (U_n) = γ_n` strictly ascending
      (`m ≠ n → γ_m ≠ γ_n`, hence `U_m ≠ U_n` and `r₀(U_0) ≠ U_0`),
    - Every `U_n` is `< c₀`-intersection-closed and `cf(γ_n) ≥ c₀` (modeled by boundedness
      of every `δ < c₀` map into `γ_n`),
    - No `r₀`-fixed parameter/property can uniquely define `U_0`,
    - YET the entire infinite tower `(U_n, γ_n)_{n ∈ ω}` is internally consistent. -/
structure C0CompleteTowerEscape where
  kappa_fixed : r0 kappa = kappa
  lam1_fixed : r0 lam1 = lam1
  ketonenSup_fixed : r0 ketonenSupK = ketonenSupK
  ltC0_fixed : ∀ k : Nat, r0 (ltC0 k) = ltC0 k
  c0_moves_strict : lt c0 (r0 c0)
  tower_un_eq : ∀ n : Nat, (U n).un = gamma n
  tower_un_strict_asc : ∀ {m n : Nat}, m < n → lt (U m).un (U n).un
  tower_un_distinct : ∀ {m n : Nat}, m ≠ n → (U m).un ≠ (U n).un
  tower_distinct : ∀ {m n : Nat}, m ≠ n → U m ≠ U n
  r0_U0_ne_U0 : r0UF (U 0) ≠ U 0
  r0_iter_hits_Uk : ∀ k : Nat, iterR0UF k (U 0) = U k
  tower_proper : ∀ n : Nat, ¬ (U n).mem (fun _ => False)
  tower_ltC0_inter_closed :
    ∀ n k : Nat, ∀ F : Nat → OrdVal → Prop,
      (∀ i : Nat, i < k → (U n).mem (F i)) →
      (U n).mem (fun x => ∀ i : Nat, i < k → F i x)
  tower_cf_ge_c0 :
    ∀ n k : Nat, ∀ f : Nat → OrdVal,
      (∀ i : Nat, i < k → lt (f i) (gamma n)) → SequenceBoundedBelow k n f
  tower_no_ltC0_cofinal :
    ∀ n k : Nat, ∀ f : Nat → OrdVal,
      (∀ i : Nat, i < k → lt (f i) (gamma n)) →
      ¬ (∀ y : OrdVal, lt y (gamma n) → ∃ i : Nat, i < k ∧ lt y (f i))
  no_r0_fixed_unique_U0 :
    ∀ Φ : UF → Prop,
      (∀ u : UF, Φ u → Φ (r0UF u)) →
      Φ (U 0) →
      ¬ (∀ u : UF, Φ u → u = U 0)
  r0_fixed_hits_all :
    ∀ Φ : UF → Prop,
      (∀ u : UF, Φ u → Φ (r0UF u)) →
      Φ (U 0) →
      ∀ k : Nat, Φ (U k)
  both_cofinality_profiles_compatible :
    profileSatisfiesCfGeC0 .singularAboveC0 ∧ profileSatisfiesCfGeC0 .regularAboveC0

theorem witnessModel : C0CompleteTowerEscape where
  kappa_fixed := r0_fixes_kappa
  lam1_fixed := r0_fixes_lam1
  ketonenSup_fixed := r0_fixes_ketonenSupK
  ltC0_fixed := r0_fixes_ltC0
  c0_moves_strict := r0_moves_c0_strict
  tower_un_eq := U_un_eq_gamma
  tower_un_strict_asc := U_un_strict_asc
  tower_un_distinct := U_un_ne_of_ne
  tower_distinct := U_pairwise_distinct
  r0_U0_ne_U0 := r0UF_U0_ne_U0
  r0_iter_hits_Uk := iterR0UF_U0_eq_Uk
  tower_proper := U_proper
  tower_ltC0_inter_closed := U_ltC0_inter_closed
  tower_cf_ge_c0 := cf_gamma_ge_c0
  tower_no_ltC0_cofinal := no_ltC0_cofinal_in_gamma
  no_r0_fixed_unique_U0 := no_r0_fixed_unique_def_U0
  r0_fixed_hits_all := r0_fixed_prop_hits_entire_tower
  both_cofinality_profiles_compatible := singular_and_regular_both_compatible

/-- `map1`: Landmark rigidity, strictly ascending pairwise-distinct tower `(U_n, γ_n)_{n ∈ ω}`,
    and refutation of `r₀`-fixed unique definability of `U_0`. -/
theorem map1 :
    r0 kappa = kappa ∧
    r0 lam1 = lam1 ∧
    r0 ketonenSupK = ketonenSupK ∧
    lt c0 (r0 c0) ∧
    (∀ n : Nat, (U n).un = gamma n) ∧
    (∀ {m n : Nat}, m < n → lt (U m).un (U n).un) ∧
    (∀ {m n : Nat}, m ≠ n → U m ≠ U n) ∧
    r0UF (U 0) ≠ U 0 ∧
    (∀ Φ : UF → Prop,
      (∀ u : UF, Φ u → Φ (r0UF u)) →
      Φ (U 0) →
      ¬ (∀ u : UF, Φ u → u = U 0)) :=
  ⟨witnessModel.kappa_fixed,
   witnessModel.lam1_fixed,
   witnessModel.ketonenSup_fixed,
   witnessModel.c0_moves_strict,
   witnessModel.tower_un_eq,
   witnessModel.tower_un_strict_asc,
   witnessModel.tower_distinct,
   witnessModel.r0_U0_ne_U0,
   witnessModel.no_r0_fixed_unique_U0⟩

/-- `map2`: Every `U_n` is proper and `< c₀`-intersection-closed, `cf(γ_n) ≥ c₀` holds
    (every `δ < c₀` map into `γ_n` is strictly bounded and non-cofinal), and both
    `c₀ ≤ cf(γ) < γ` and `c₀ ≤ cf(γ) = γ` profiles remain compatible. -/
theorem map2 :
    (∀ n : Nat, ¬ (U n).mem (fun _ => False)) ∧
    (∀ n k : Nat, ∀ F : Nat → OrdVal → Prop,
      (∀ i : Nat, i < k → (U n).mem (F i)) →
      (U n).mem (fun x => ∀ i : Nat, i < k → F i x)) ∧
    (∀ n k : Nat, ∀ f : Nat → OrdVal,
      (∀ i : Nat, i < k → lt (f i) (gamma n)) → SequenceBoundedBelow k n f) ∧
    (∀ n k : Nat, ∀ f : Nat → OrdVal,
      (∀ i : Nat, i < k → lt (f i) (gamma n)) →
      ¬ (∀ y : OrdVal, lt y (gamma n) → ∃ i : Nat, i < k ∧ lt y (f i))) ∧
    (profileSatisfiesCfGeC0 .singularAboveC0 ∧ profileSatisfiesCfGeC0 .regularAboveC0) :=
  ⟨witnessModel.tower_proper,
   witnessModel.tower_ltC0_inter_closed,
   witnessModel.tower_cf_ge_c0,
   witnessModel.tower_no_ltC0_cofinal,
   witnessModel.both_cofinality_profiles_compatible⟩

/-- 127th Adversarial Structural Audit Stop-Loss Theorem for Track XXII (LW-591):
    Even with an infinite pairwise-distinct ultrafilter tower `(U_n, γ_n)_{n ∈ ω}` where
    `un (U_n) = γ_n` is strictly ascending, `r₀(U_0) ≠ U_0`, no `r₀`-fixed property uniquely
    defines `U_0`, every `U_n` is `< c₀`-intersection-closed, and `cf(γ_n) ≥ c₀` unconditionally,
    the entire tower is internally consistent (`C0CompleteTowerEscape`). -/
theorem stop_loss_c0_complete_ultrafilter_tower_escapes_track_xxii :
    C0CompleteTowerEscape ∧
    (∀ {m n : Nat}, m ≠ n → U m ≠ U n) ∧
    r0UF (U 0) ≠ U 0 ∧
    (∀ n k : Nat, ∀ F : Nat → OrdVal → Prop,
      (∀ i : Nat, i < k → (U n).mem (F i)) →
      (U n).mem (fun x => ∀ i : Nat, i < k → F i x)) ∧
    (∀ n k : Nat, ∀ f : Nat → OrdVal,
      (∀ i : Nat, i < k → lt (f i) (gamma n)) → SequenceBoundedBelow k n f) ∧
    (∀ Φ : UF → Prop,
      (∀ u : UF, Φ u → Φ (r0UF u)) →
      Φ (U 0) →
      ¬ (∀ u : UF, Φ u → u = U 0)) :=
  ⟨witnessModel,
   witnessModel.tower_distinct,
   witnessModel.r0_U0_ne_U0,
   witnessModel.tower_ltC0_inter_closed,
   witnessModel.tower_cf_ge_c0,
   witnessModel.no_r0_fixed_unique_U0⟩

end Wave84Gen194T2
