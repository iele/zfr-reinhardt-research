import OneExtendibleLexSeedEmptyIntersection

/-!
# Arbitrary-Formula `ElemEmb` Orbit Homomorphism, Zero-Choice Dedekind-Infinitude of Genuine 1-Extendible Embeddings (`ω^V ↪ ℰ_{elem}(κ, H₀)`), & Lexicographic Jump-Shell Continuum Injection (`P(ω^V) ↪ P(internalOneExtPool κ H₀)`) (`Wave 54 Gen-164`, `v2.59.0-gen164`, Historic `LW-500`..`LW-502`, 97th Structural Audit)

**22nd `extendible_cliff/` End-to-End First-Order `ZF` Module (`258th` Total Lean 4 Module — Historic `LW-500` 500th Live Structural Lemma Milestone, Campaign 2 Phase 4 Unsealed Frontier).**

Builds directly on `OneExtendibleLexSeedEmptyIntersection.lean` (`Gen-163`, `LW-497`..`LW-499`) with
**zero** Choice (`AC`), **zero** `DC_ω`, **zero** `TR(κ)` subset parameter, and **zero** conditional
`_of_...` shortcut hypotheses:

1. **Arbitrary-Formula First-Order `ElemEmb` Preservation Engine (`AddVars`, `ForallVarsBounded`, `PreservesFormula`, `PresFormulaMapM`, `factorFormulaFin`, `selfLiftFixed_preserves_formula_emb`):**
   - Factors every metatheoretic first-order formula `ψ : Formula ι` over an **arbitrary** index type
     `{ι : Type}` (with zero `DecidableEq` or nonemptiness assumptions on `ι`) constructively into a
     finite free-variable list `(L : List ι) × Formula (Fin L.length)` (`factorFormulaFin`), and maps
     every `Formula (Fin k)` into `Formula (AddVars k Empty)`.
   - Defines the `M`-independent bounded tuple-transfer predicate `PreservesFormula k φ M₀ N₀ p`
     (`UP.preservesFormula` & `preservesFormula_df`) and proves via `up3_step_iter_holds` that for
     **every** `k : Nat`, `φ : Formula (AddVars k Empty)`, and `n ∈ omega V`,
     `selfLiftFixed κ q n` satisfies `PresFormulaMapM k φ (vRank (succ κ)) (vRank κ) (selfLiftFixed κ q n)`.

2. **Unconditional Seed-Shift Covariance & Zero-Choice Dedekind-Infinitude of Genuine Full Metatheoretic 1-Extendible Embeddings (`twoTargetOneExtendible_i3_full_elemEmb_orbit_dedekind_infinite`):**
   - Under `TwoTargetOneExtendible κ` (`H₀ ∈ H₁`) and **one** `q : V_κ ≺ V_κ` with `crit(q) = c ∈ κ`,
     constructs `N ∈ ω^V`, `q_N := selfLiftFixed κ q N`, and `s := app p₁ q_N` such that:
     - `s` maps `internalOneExtPool κ H₀` into itself and satisfies **seed-shift covariance**
       `∀ p ∈ internalOneExtPool κ H₀, ∀ i ∈ ω^V, app (oneExtSeed κ (app s p)) i = app s (app (oneExtSeed κ p) i)`;
     - Along the internal `ω^V`-orbit `orb := iterOrdSeq s p₀`, **every** point `app orb m` (`m ∈ ω^V`,
       including nonstandard `m`) is a **genuine full metatheoretic elementary embedding**
       `ElemEmb (vRank (succ κ)) (vRank (succ H₀)) (app orb m)` with `CriticalAt (app orb m) κ`;
     - `orb` is **strictly aperiodic** (`m ∈ n → app orb m ≠ app orb n`) and **strictly injective**
       (`app orb m = app orb n → m = n`), proving **Zero-Choice Dedekind-Infinitude**
       `ω^V ↪ ℰ_{elem}(κ, H₀) ⊆ internalOneExtPool κ H₀` of genuine 1-extendible embeddings to the
       **same fixed target `H₀`** (while 97th Audit `LW-501` proves why `b_i^∞ = sup_m s^m(b_i(p₀)) < H₀`
       cannot assemble into a limit witness `p_∞ : V_{κ+1} ≺ V_{H₀+1}` and why `FirstOrderTR0 κ` is
       indispensable);
     - At every step `m ∈ ω^V`, at least one seed coordinate strictly climbs:
       `∃ i ∈ ω^V, app (oneExtSeed κ (app orb m)) i ∈ app (oneExtSeed κ (app orb (succ m))) i`.

3. **Pure-`ZF` Jump Stages, Disjoint Nonempty Shells, Continuum Injection `P(ω^V) ↪ P(internalOneExtPool κ H₀)`, & Choiceless Surjection `internalOneExtPool κ H₀ ↠ ω^V` (`twoTargetOneExtendible_i3_lexShell_continuum_injection_and_omega_surjection`):**
   - From `twoTargetOneExtendible_i3_lexWitnessPool_inter_empty`, defines strictly increasing jump
     stages `lexJumpStage κ H₀ : ω^V → ω^V`, pairwise disjoint nonempty shells `lexShell κ H₀ k`,
     a 0-definable (from `κ, H₀`) strict continuum injection `pow (omega V) ↪ pow (internalOneExtPool κ H₀)`,
     and a choiceless surjection `internalOneExtPool κ H₀ ↠ omega V`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleAperiodicOrbitAndDedekindInfinitude
variable {V : Type} [ZF V]

private theorem isVM_tr164 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem ex_mem_of_ne_empty164 {a : V} (h : a ≠ ∅) : ∃ x, x ∈ a := by
  apply Classical.byContradiction
  intro hno
  apply h
  exact ext fun x =>
    ⟨fun hx => (hno ⟨x, hx⟩).elim, fun hx => (not_mem_empty x hx).elim⟩

private theorem not_mem_self_164 (x : V) : x ∉ x := by
  intro hx
  let s := sep (succ x) (fun y => y = x)
  have hxs : x ∈ s := (mem_sep (by definable)).mpr ⟨mem_succ.mpr (.inr rfl), rfl⟩
  obtain ⟨y, hy, hmin⟩ := foundation (neEmpty_of_mem hxs)
  have hyx : y = x := ((mem_sep (by definable)).mp hy).2
  rw [hyx] at hmin
  exact hmin x hx hxs

/-! ## Section 1: Arbitrary-Formula Factoring (`Formula ι → Formula (AddVars k Empty)`)
    & Bounded First-Order `ElemEmb` Homomorphism Along `selfLiftFixed` -/

/-- Iterated `Option` variable-extension type: `AddVars 0 α = α`, `AddVars (k + 1) α = AddVars k (Option α)`. -/
abbrev AddVars : Nat → Type → Type
  | 0, α => α
  | k + 1, α => AddVars k (Option α)

/-- Map `Fin k ⊕ α` into `AddVars k α`. -/
def finSumToAddVars : (k : Nat) → {α : Type} → (Fin k ⊕ α) → AddVars k α
  | 0, _, .inl i => Fin.elim0 i
  | 0, _, .inr a => a
  | k + 1, _, .inl ⟨0, _⟩ => finSumToAddVars k (.inr none)
  | k + 1, _, .inl ⟨j + 1, hj⟩ =>
      finSumToAddVars k (.inl ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
  | k + 1, _, .inr a => finSumToAddVars k (.inr (some a))

/-- Evaluate an `AddVars k α` variable against `(w : Fin k → V)` and `(g : α → V)`. -/
def addVarsEval : (k : Nat) → {α : Type} → (Fin k → V) → (α → V) → AddVars k α → V
  | 0, _, _, g => g
  | k + 1, _, w, g =>
      addVarsEval k (fun j => w j.succ) (extendEnv g (w ⟨0, Nat.zero_lt_succ _⟩))

omit [ZF V] in
theorem addVarsEval_finSumToAddVars :
    ∀ (k : Nat) {α : Type} (w : Fin k → V) (g : α → V) (s : Fin k ⊕ α),
      addVarsEval k w g (finSumToAddVars k s) =
        match s with
        | .inl i => w i
        | .inr a => g a
  | 0, _, _, _, .inl i => Fin.elim0 i
  | 0, _, _, _, .inr _ => rfl
  | k + 1, _, w, g, .inl ⟨0, _⟩ => by
      dsimp only [finSumToAddVars, addVarsEval]
      rw [addVarsEval_finSumToAddVars k]
      rfl
  | k + 1, _, w, g, .inl ⟨j + 1, hj⟩ => by
      dsimp only [finSumToAddVars, addVarsEval]
      rw [addVarsEval_finSumToAddVars k]
      rfl
  | k + 1, _, w, g, .inr a => by
      dsimp only [finSumToAddVars, addVarsEval]
      rw [addVarsEval_finSumToAddVars k]
      rfl

/-- Filter out `none` entries from `L : List (Option ι)` while building the variable-remapping
    `Fin L.length → Option (Fin L'.length)` with zero `DecidableEq` assumptions. -/
def dropOptionVars {ι : Type} :
    (L : List (Option ι)) → (L' : List ι) × (Fin L.length → Option (Fin L'.length))
  | [] => ⟨[], fun i => Fin.elim0 i⟩
  | none :: tl =>
      let res := dropOptionVars tl
      ⟨res.1, fun
        | ⟨0, _⟩ => none
        | ⟨j + 1, hj⟩ => res.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩⟩
  | some x :: tl =>
      let res := dropOptionVars tl
      ⟨x :: res.1, fun
        | ⟨0, _⟩ => some ⟨0, Nat.zero_lt_succ _⟩
        | ⟨j + 1, hj⟩ => (res.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩).map Fin.succ⟩

omit [ZF V] in
theorem dropOptionVars_spec {ι : Type} :
    ∀ (L : List (Option ι)) (v : ι → V) (z : V) (t : Fin L.length),
      extendEnv (fun k => v ((dropOptionVars L).1.get k)) z ((dropOptionVars L).2 t) =
        extendEnv v z (L.get t)
  | [], _, _, t => Fin.elim0 t
  | none :: tl, v, z, ⟨0, _⟩ => rfl
  | none :: tl, v, z, ⟨j + 1, hj⟩ =>
      dropOptionVars_spec tl v z ⟨j, Nat.lt_of_succ_lt_succ hj⟩
  | some _ :: _, _, _, ⟨0, _⟩ => rfl
  | some _ :: tl, v, z, ⟨j + 1, hj⟩ => by
      dsimp only [dropOptionVars]
      have ih := dropOptionVars_spec tl v z ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      cases hfj : (dropOptionVars tl).2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩ with
      | none =>
          rw [hfj] at ih
          exact ih
      | some k =>
          rw [hfj] at ih
          exact ih

private def listInLeft {α : Type} :
    (La Lb : List α) → Fin La.length → Fin (La ++ Lb).length
  | [], _, i => Fin.elim0 i
  | _ :: _, _, ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
  | _ :: tl, Lb, ⟨j + 1, hj⟩ =>
      let r := listInLeft tl Lb ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩

private def listInRight {α : Type} :
    (La Lb : List α) → Fin Lb.length → Fin (La ++ Lb).length
  | [], _, j => j
  | _ :: tl, Lb, j =>
      let r := listInRight tl Lb j
      ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩

omit [ZF V] in
private theorem get_append_listInLeft {α : Type} :
    ∀ (La Lb : List α) (i : Fin La.length),
      (La ++ Lb).get (listInLeft La Lb i) = La.get i
  | [], _, i => Fin.elim0 i
  | _ :: _, _, ⟨0, _⟩ => rfl
  | _ :: tl, Lb, ⟨j + 1, hj⟩ =>
      get_append_listInLeft tl Lb ⟨j, Nat.lt_of_succ_lt_succ hj⟩

omit [ZF V] in
private theorem get_append_listInRight {α : Type} :
    ∀ (La Lb : List α) (j : Fin Lb.length),
      (La ++ Lb).get (listInRight La Lb j) = Lb.get j
  | [], _, _ => rfl
  | _ :: tl, Lb, j => get_append_listInRight tl Lb j

/-- Factor **any** formula `ψ : Formula ι` over an arbitrary metatheoretic type `ι : Type` into
    `(L : List ι) × Formula (Fin L.length)` with identical satisfaction semantics. -/
def factorFormulaFin : {ι : Type} → Formula ι → (L : List ι) × Formula (Fin L.length)
  | _, .eq i j =>
      ⟨[i, j], .eq ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩⟩
  | _, .mem i j =>
      ⟨[i, j], .mem ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩⟩
  | _, .neg a =>
      let ⟨L, θ⟩ := factorFormulaFin a
      ⟨L, .neg θ⟩
  | _, .and a b =>
      let ⟨La, θa⟩ := factorFormulaFin a
      let ⟨Lb, θb⟩ := factorFormulaFin b
      ⟨La ++ Lb, .and (θa.mapVar (listInLeft La Lb)) (θb.mapVar (listInRight La Lb))⟩
  | _, .all a =>
      let ⟨La, θa⟩ := factorFormulaFin a
      let ⟨L', g⟩ := dropOptionVars La
      ⟨L', .all (θa.mapVar g)⟩

theorem factorFormulaFin_sat :
    ∀ {ι : Type} (ψ : Formula ι) (X : V) (v : ι → V),
      ψ.sat X v ↔ (factorFormulaFin ψ).2.sat X (fun i => v ((factorFormulaFin ψ).1.get i))
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .neg a, X, v => not_congr (factorFormulaFin_sat a X v)
  | _, .and a b, X, v => by
      simp only [factorFormulaFin, Formula.sat, Formula.sat_mapVar]
      have ha : (fun x => v (((factorFormulaFin a).1 ++ (factorFormulaFin b).1).get
          (listInLeft (factorFormulaFin a).1 (factorFormulaFin b).1 x))) =
          (fun x => v ((factorFormulaFin a).1.get x)) := by
        funext x; rw [get_append_listInLeft]
      have hb : (fun x => v (((factorFormulaFin a).1 ++ (factorFormulaFin b).1).get
          (listInRight (factorFormulaFin a).1 (factorFormulaFin b).1 x))) =
          (fun x => v ((factorFormulaFin b).1.get x)) := by
        funext x; rw [get_append_listInRight]
      rw [ha, hb]
      exact and_congr (factorFormulaFin_sat a X v) (factorFormulaFin_sat b X v)
  | _, .all a, X, v => by
      simp only [factorFormulaFin, Formula.sat, Formula.sat_mapVar]
      refine forall_congr' fun z => imp_congr_right fun _ => ?_
      have henv : (fun t => extendEnv (fun k => v ((dropOptionVars (factorFormulaFin a).1).1.get k)) z
          ((dropOptionVars (factorFormulaFin a).1).2 t)) =
          (fun t => extendEnv v z ((factorFormulaFin a).1.get t)) := by
        funext t; exact dropOptionVars_spec (factorFormulaFin a).1 v z t
      rw [henv]
      exact factorFormulaFin_sat a X (extendEnv v z)

/-- `M`-independent bounded `k`-variable quantification over pairs `(x ∈ M₀, fx ∈ N₀)` in `p`. -/
def ForallVarsBounded : (k : Nat) → {α : Type} → (M₀ N₀ p : V) →
    (vL vR : α → V) →
    ((AddVars k α → V) → (AddVars k α → V) → Prop) → Prop
  | 0, _, _, _, _, vL, vR, K => K vL vR
  | k + 1, _, M₀, N₀, p, vL, vR, K =>
      ∀ x, x ∈ M₀ → ∀ fx, fx ∈ N₀ → op x fx ∈ p →
        ForallVarsBounded k M₀ N₀ p (extendEnv vL x) (extendEnv vR fx) K

theorem UP.forallVarsBounded :
    ∀ (k : Nat) {α : Type} (φ : Formula (AddVars k α))
      {Γ : Ctx V} {M₀ N₀ p : V → Γ.I → V}
      {vL vR : α → V → Γ.I → V},
      UT IsVModel Γ M₀ → UT IsVModel Γ N₀ → UT IsVModel Γ p →
      (∀ a : α, UT IsVModel Γ (vL a)) →
      (∀ a : α, UT IsVModel Γ (vR a)) →
      UP IsVModel Γ (fun M i =>
        ForallVarsBounded k (M₀ M i) (N₀ M i) (p M i)
          (fun a => vL a M i) (fun a => vR a M i)
          (fun uL uR => φ.sat (M₀ M i) uL ↔ φ.sat (N₀ M i) uR))
  | 0, _, φ, _, M₀, N₀, _, vL, vR, dM₀, dN₀, _, dvL, dvR =>
      .iff (UP.formulaSat isVM_tr164 φ M₀ dM₀ vL dvL)
           (UP.formulaSat isVM_tr164 φ N₀ dN₀ vR dvR)
  | k + 1, α, φ, Γ, _, _, _, vL, vR, dM₀, dN₀, dp, dvL, dvR => by
      let dvL' : ∀ o : Option α, UT IsVModel Γ.more.more
          (fun M j => extendEnv (fun a => vL a M j.1.1) j.1.2 o)
        | none => UT.last.old
        | some a => (dvL a).old.old
      let dvR' : ∀ o : Option α, UT IsVModel Γ.more.more
          (fun M j => extendEnv (fun a => vR a M j.1.1) j.2 o)
        | none => .last
        | some a => (dvR a).old.old
      exact UP.ball isVM_tr164 dM₀
        (UP.ball isVM_tr164 dN₀.old
          (.imp (UP.opMem isVM_tr164 UT.last.old .last dp.old.old)
            (UP.forallVarsBounded k φ dM₀.old.old dN₀.old.old dp.old.old dvL' dvR')))

theorem forallVarsBounded_df :
    ∀ (k : Nat) {α : Type} (φ : Formula (AddVars k α))
      {Γ : Ctx V} {M₀ N₀ p : Γ.I → V}
      {vL vR : α → Γ.I → V},
      DT Γ M₀ → DT Γ N₀ → DT Γ p →
      (∀ a : α, DT Γ (vL a)) →
      (∀ a : α, DT Γ (vR a)) →
      DP Γ (fun i =>
        ForallVarsBounded k (M₀ i) (N₀ i) (p i)
          (fun a => vL a i) (fun a => vR a i)
          (fun uL uR => φ.sat (M₀ i) uL ↔ φ.sat (N₀ i) uR))
  | 0, _, φ, _, M₀, N₀, _, vL, vR, dM₀, dN₀, _, dvL, dvR =>
      .iff (Formula.sat_df φ M₀ dM₀ vL dvL)
           (Formula.sat_df φ N₀ dN₀ vR dvR)
  | k + 1, α, φ, Γ, _, _, _, vL, vR, dM₀, dN₀, dp, dvL, dvR => by
      let dvL' : ∀ o : Option α, DT Γ.more.more
          (fun j => extendEnv (fun a => vL a j.1.1) j.1.2 o)
        | none => DT.last.old
        | some a => (dvL a).old.old
      let dvR' : ∀ o : Option α, DT Γ.more.more
          (fun j => extendEnv (fun a => vR a j.1.1) j.2 o)
        | none => DT.last
        | some a => (dvR a).old.old
      exact .all (.imp (.mem DT.last dM₀.old)
        (.all (.imp (.mem DT.last dN₀.old.old)
          (.imp (.mem (op_df DT.last.old DT.last) dp.old.old)
            (forallVarsBounded_df k φ dM₀.old.old dN₀.old.old dp.old.old dvL' dvR')))))

theorem forallVarsBounded_apply :
    ∀ (k : Nat) {α : Type} {M₀ N₀ p : V}
      {vL vR : α → V} {K : (AddVars k α → V) → (AddVars k α → V) → Prop}
      (_h : ForallVarsBounded k M₀ N₀ p vL vR K)
      (w : Fin k → V) (_hwM₀ : ∀ i : Fin k, w i ∈ M₀)
      (_hwN₀ : ∀ i : Fin k, app p (w i) ∈ N₀)
      (_hwOp : ∀ i : Fin k, op (w i) (app p (w i)) ∈ p),
      K (addVarsEval k w vL) (addVarsEval k (fun i => app p (w i)) vR)
  | 0, _, _, _, _, _, _, _, h, _, _, _, _ => h
  | k + 1, _, _, _, _, _, _, _, h, w, hwM₀, hwN₀, hwOp =>
      forallVarsBounded_apply k
        (h (w ⟨0, Nat.zero_lt_succ _⟩) (hwM₀ ⟨0, Nat.zero_lt_succ _⟩)
           (app _ (w ⟨0, Nat.zero_lt_succ _⟩)) (hwN₀ ⟨0, Nat.zero_lt_succ _⟩)
           (hwOp ⟨0, Nat.zero_lt_succ _⟩))
        (fun j => w j.succ) (fun j => hwM₀ j.succ)
        (fun j => hwN₀ j.succ) (fun j => hwOp j.succ)

theorem forallVarsBounded_of_fun :
    ∀ (k : Nat) {α : Type} {M₀ N₀ p : V} (_hp : IsFun p M₀ N₀)
      (φ : Formula (AddVars k α))
      (_hElem : ∀ u : AddVars k α → V, (∀ z, u z ∈ M₀) →
        (φ.sat M₀ u ↔ φ.sat N₀ (fun z => app p (u z))))
      (vL vR : α → V)
      (_hvL : ∀ a : α, vL a ∈ M₀)
      (_hvR : ∀ a : α, vR a = app p (vL a)),
      ForallVarsBounded k M₀ N₀ p vL vR (fun uL uR => φ.sat M₀ uL ↔ φ.sat N₀ uR)
  | 0, _, _, _, _, _, φ, hElem, vL, vR, hvL, hvR => by
      have heq : vR = (fun a => app _ (vL a)) := funext hvR
      rw [heq]
      exact hElem vL hvL
  | k + 1, _, _, _, p, hp, φ, hElem, vL, vR, hvL, hvR => by
      intro x hx fx _ hfx
      have hfx_eq : fx = app p x := (hp.op_mem.mp hfx).2
      exact forallVarsBounded_of_fun k hp φ hElem (extendEnv vL x) (extendEnv vR fx)
        (fun o => match o with | none => hx | some a => hvL a)
        (fun o => match o with | none => hfx_eq | some a => hvR a)

/-- First-order `M`-independent statement that `p` preserves `φ`-satisfaction from `M₀` to `N₀`. -/
def PreservesFormula (k : Nat) (φ : Formula (AddVars k Empty)) (M₀ N₀ p : V) : Prop :=
  ForallVarsBounded k M₀ N₀ p Empty.elim Empty.elim
    (fun uL uR => φ.sat M₀ uL ↔ φ.sat N₀ uR)

theorem UP.preservesFormula (k : Nat) (φ : Formula (AddVars k Empty))
    {Γ : Ctx V} {M₀ N₀ p : V → Γ.I → V}
    (dM₀ : UT IsVModel Γ M₀) (dN₀ : UT IsVModel Γ N₀) (dp : UT IsVModel Γ p) :
    UP IsVModel Γ (fun M i => PreservesFormula k φ (M₀ M i) (N₀ M i) (p M i)) :=
  UP.forallVarsBounded k φ dM₀ dN₀ dp (fun a => Empty.elim a) (fun a => Empty.elim a)

theorem preservesFormula_df (k : Nat) (φ : Formula (AddVars k Empty))
    {Γ : Ctx V} {M₀ N₀ p : Γ.I → V}
    (dM₀ : DT Γ M₀) (dN₀ : DT Γ N₀) (dp : DT Γ p) :
    DP Γ (fun i => PreservesFormula k φ (M₀ i) (N₀ i) (p i)) :=
  forallVarsBounded_df k φ dM₀ dN₀ dp (fun a => Empty.elim a) (fun a => Empty.elim a)

/-- `f` maps triples `(M₀, N₀, p) ∈ V₀³` satisfying `PreservesFormula k φ` to triples satisfying
    `PreservesFormula k φ`. -/
def PresFormulaMapM (k : Nat) (φ : Formula (AddVars k Empty)) (M V₀ f : V) : Prop :=
  ∀ M₀, M₀ ∈ V₀ → ∀ N₀, N₀ ∈ V₀ → ∀ p, p ∈ V₀ →
    PreservesFormula k φ M₀ N₀ p →
    ∀ fM₀, fM₀ ∈ M → op M₀ fM₀ ∈ f →
    ∀ fN₀, fN₀ ∈ M → op N₀ fN₀ ∈ f →
    ∀ fp, fp ∈ M → op p fp ∈ f →
      PreservesFormula k φ fM₀ fN₀ fp

theorem UP.presFormulaMapM (k : Nat) (φ : Formula (AddVars k Empty))
    {Γ : Ctx V} {V₀ f : V → Γ.I → V}
    (dV : UT IsVModel Γ V₀) (df : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => PresFormulaMapM k φ M (V₀ M i) (f M i)) :=
  UP.ball isVM_tr164 dV
    (UP.ball isVM_tr164 dV.old
      (UP.ball isVM_tr164 dV.old.old
        (.imp (UP.preservesFormula k φ UT.last.old.old UT.last.old .last)
          (.all (.imp (UP.opMem isVM_tr164 UT.last.old.old.old .last df.old.old.old.old)
            (.all (.imp (UP.opMem isVM_tr164 UT.last.old.old.old .last df.old.old.old.old.old)
              (.all (.imp (UP.opMem isVM_tr164 UT.last.old.old.old .last df.old.old.old.old.old.old)
                (UP.preservesFormula k φ UT.last.old.old UT.last.old .last))))))))))

/-- **Arbitrary-Arity Formula Homomorphism Along `selfLiftFixed`:**
    For every `k : Nat`, `φ : Formula (AddVars k Empty)`, and `n ∈ omega V`,
    `selfLiftFixed κ q n` satisfies `PresFormulaMapM k φ (vRank (succ κ)) (vRank κ) (selfLiftFixed κ q n)`. -/
theorem selfLiftFixed_preserves_formula_emb {κ q : V}
    (k : Nat) (φ : Formula (AddVars k Empty))
    (cκ : ClosedRank κ)
    (hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ)
    (eq : Elementary (vRank κ) q) :
    ∀ n, n ∈ omega V →
      PresFormulaMapM k φ (vRank (succ κ)) (vRank κ) (selfLiftFixed κ q n) := by
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  have dq : T₁ (app q) := by definable
  obtain ⟨hendo, _⟩ := fixedCutIterTower_endo_and_mono cκ eq
  have heval_all := selfLiftFixed_isFun_and_eval cκ hωReg eq
  let CutPresM : V → V → V → V → Prop := fun M _ Vη w =>
    PresFormulaMapM k φ M Vη w
  have dCutPresM : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => CutPresM M idx.1.1.2 idx.1.2 idx.2) :=
    UP.presFormulaMapM k φ UT.last.old .last
  have hCut : ∀ η, η ∈ qFixedCuts κ q → Ord η → η ∈ κ →
      ∀ n, n ∈ omega V → CutPresM (vRank κ) η (vRank η) (app (fixedCutIterTower q η) n) := by
    intro η hηC _ hηκ
    have hqη : app q η = η := (mem_qFixedCuts.mp hηC).2
    have hvη_fix : app q (vRank η) = vRank η := (hendo η hηC).1
    have hηM : η ∈ vRank κ := ord_mem_vRank cκ.ord hηκ
    have hvηM : vRank η ∈ vRank κ := vRank_mem_vRank cκ.ord hηκ
    have ha_η : ∀ m, m ∈ omega V → app (iterOrdSeq q η) m = η := by
      have d1 : D₁ (fun m => app (iterOrdSeq q η) m = η) := by unfold iterOrdSeq; definable
      refine omega_induction _ d1 (by unfold iterOrdSeq; exact omegaRec_zero dq) ?_
      intro m hm ihm; unfold iterOrdSeq at ihm ⊢; rw [omegaRec_succ dq hm, ihm, hqη]
    have hb_vη : ∀ m, m ∈ omega V → app (iterOrdSeq q (vRank η)) m = vRank η := by
      have d1 : D₁ (fun m => app (iterOrdSeq q (vRank η)) m = vRank η) := by
        unfold iterOrdSeq; definable
      refine omega_induction _ d1 (by unfold iterOrdSeq; exact omegaRec_zero dq) ?_
      intro m hm ihm; unfold iterOrdSeq at ihm ⊢; rw [omegaRec_succ dq hm, ihm, hvη_fix]
    have hu0 : IsFun (graph (vRank η) (app q)) (vRank η) (vRank η) := by
      have h0 := ((hendo η hηC).2 ∅ empty_mem_omega).1
      unfold fixedCutIterTower iterOrdSeq at h0; rwa [omegaRec_zero dq] at h0
    have hu0_eq : ∀ {u wu : V}, u ∈ vRank η → op u wu ∈ graph (vRank η) (app q) → wu = app q u :=
      fun {u _} hu h => (hu0.op_mem.mp h).2.trans (app_graph dq hu)
    have hsub : ∀ {u : V}, u ∈ vRank η → u ∈ vRank κ :=
      fun {u} hu => vRank_mono_mem cκ.ord hηκ u hu
    have hbase : CutPresM (vRank κ) η (vRank η) (graph (vRank η) (app q)) := by
      intro M₀ hM₀ N₀ hN₀ p hp hpres fM₀ _ hfM₀ fN₀ _ hfN₀ fp _ hfp
      rw [hu0_eq hM₀ hfM₀, hu0_eq hN₀ hfN₀, hu0_eq hp hfp]
      exact (UP.emb3 (UP.preservesFormula k φ UT.last.old.old UT.last.old .last)
        hM hM ee (hsub hM₀) (hsub hN₀) (hsub hp)).mp hpres
    exact fun n hn => by
      have h := up3_step_iter_holds cκ eq dCutPresM
        (fun m hm => by rw [ha_η m hm]; exact hηM)
        (fun m hm => by rw [hb_vη m hm]; exact hvηM)
        (fun m hm => ((hendo η hηC).2 m hm).2)
        hbase n hn
      rwa [ha_η n hn, hb_vη n hn] at h
  intro n hn M₀ hM₀ N₀ hN₀ p hp hpres fM₀ _ hfM₀ fN₀ _ hfN₀ fp _ hfp
  obtain ⟨hqn_fun, heval_n⟩ := heval_all n hn
  obtain ⟨ξ₁, hξ₁, hs₁⟩ := (mem_vRank_iff cκ.ord).mp hM₀
  obtain ⟨ξ₂, hξ₂, hs₂⟩ := (mem_vRank_iff cκ.ord).mp hN₀
  obtain ⟨ξ₃, hξ₃, hs₃⟩ := (mem_vRank_iff cκ.ord).mp hp
  obtain ⟨_, h12, h1_12, h2_12⟩ := ord_bin_in_of_mem cκ.ord hξ₁ hξ₂
  obtain ⟨oξ, hξκ, h12_ξ, h3_ξ⟩ := ord_bin_in_of_mem cκ.ord h12 hξ₃
  let ξ := bin (bin ξ₁ ξ₂) ξ₃
  have hsξκ : succ ξ ∈ κ := cκ.limit ξ hξκ
  obtain ⟨oη, hηκ, hsξη, _, _, hqη⟩ := limitOrbitCeiling_props cκ hωReg eq hsξκ
  let η := limitOrbitCeiling q (succ ξ)
  have hηC : η ∈ qFixedCuts κ q := mem_qFixedCuts.mpr ⟨hηκ, hqη⟩
  have hto_η : ∀ {u ξu : V}, ξu ∈ κ → ξu ⊆ ξ → u ⊆ vRank ξu → u ∈ vRank η := by
    intro u ξu hξu hsub_u hu_sub
    have hu1 : u ∈ vRank (succ ξu) := (mem_vRank_succ_iff (cκ.ord.mem hξu)).mpr hu_sub
    have hs_le : succ ξu ⊆ succ ξ := fun z hz => by
      rcases mem_succ.mp hz with hlt | rfl
      · exact mem_succ.mpr (.inl (hsub_u z hlt))
      · rcases ((cκ.ord.mem hξu).subset_iff oξ).mp hsub_u with hlt' | rfl
        · exact mem_succ.mpr (.inl hlt')
        · exact self_mem_succ _
    have hu2 : u ∈ vRank (succ ξ) := by
      rcases ((cκ.ord.mem (cκ.limit ξu hξu)).subset_iff oξ.succ).mp hs_le with hlt | heq
      · exact vRank_mono_mem oξ.succ hlt u hu1
      · rwa [← heq]
    exact vRank_mono_mem oη hsξη u hu2
  have hM₀η : M₀ ∈ vRank η := hto_η hξ₁ (fun z hz => h12_ξ z (h1_12 z hz)) hs₁
  have hN₀η : N₀ ∈ vRank η := hto_η hξ₂ (fun z hz => h12_ξ z (h2_12 z hz)) hs₂
  have hpη : p ∈ vRank η := hto_η hξ₃ h3_ξ hs₃
  have hwn := ((hendo η hηC).2 n hn).1
  have hfM₀_eq : fM₀ = app (app (fixedCutIterTower q η) n) M₀ :=
    (hqn_fun.op_mem.mp hfM₀).2.trans (heval_n η hηC M₀ hM₀η)
  have hfN₀_eq : fN₀ = app (app (fixedCutIterTower q η) n) N₀ :=
    (hqn_fun.op_mem.mp hfN₀).2.trans (heval_n η hηC N₀ hN₀η)
  have hfp_eq : fp = app (app (fixedCutIterTower q η) n) p :=
    (hqn_fun.op_mem.mp hfp).2.trans (heval_n η hηC p hpη)
  exact hCut η hηC oη hηκ n hn M₀ hM₀η N₀ hN₀η p hpη hpres
    fM₀ ((hqn_fun.op_mem.mp hfM₀).2 ▸ hqn_fun.app hM₀) (hwn.op_mem.mpr ⟨hM₀η, hfM₀_eq⟩)
    fN₀ ((hqn_fun.op_mem.mp hfN₀).2 ▸ hqn_fun.app hN₀) (hwn.op_mem.mpr ⟨hN₀η, hfN₀_eq⟩)
    fp ((hqn_fun.op_mem.mp hfp).2 ▸ hqn_fun.app hp) (hwn.op_mem.mpr ⟨hpη, hfp_eq⟩)

/-- Every `ElemEmb M₀ N₀ p` satisfies `PreservesFormula k φ M₀ N₀ p` for all `k` and `φ`,
    and conversely if `IsFun p M₀ N₀` and `PreservesFormula k φ M₀ N₀ p` holds for all `k` and `φ`,
    then `ElemEmb M₀ N₀ p` holds across **every** metatheoretic index type `{ι : Type}`! -/
theorem elemEmb_iff_isFun_and_preservesFormula {M₀ N₀ p : V} :
    ElemEmb M₀ N₀ p ↔
      IsFun p M₀ N₀ ∧ ∀ (k : Nat) (φ : Formula (AddVars k Empty)), PreservesFormula k φ M₀ N₀ p := by
  constructor
  · rintro ⟨hp, helem⟩
    refine ⟨hp, fun k φ => ?_⟩
    exact forallVarsBounded_of_fun k hp φ (fun u hu => helem φ u hu)
      Empty.elim Empty.elim (fun a => Empty.elim a) (fun a => Empty.elim a)
  · rintro ⟨hp, hpres⟩
    refine ⟨hp, fun {ι} ψ v hv => ?_⟩
    let F := factorFormulaFin ψ
    let L := F.1
    let θ := F.2
    let φ : Formula (AddVars L.length Empty) :=
      θ.mapVar (fun i => finSumToAddVars L.length (.inl i))
    have hsatL : ψ.sat M₀ v ↔ θ.sat M₀ (fun i => v (L.get i)) := factorFormulaFin_sat ψ M₀ v
    have hsatR : ψ.sat N₀ (fun a => app p (v a)) ↔
        θ.sat N₀ (fun i => app p (v (L.get i))) :=
      factorFormulaFin_sat ψ N₀ (fun a => app p (v a))
    let w : Fin L.length → V := fun i => v (L.get i)
    have hwM₀ : ∀ i, w i ∈ M₀ := fun i => hv (L.get i)
    have hwN₀ : ∀ i, app p (w i) ∈ N₀ := fun i => hp.app (hwM₀ i)
    have hwOp : ∀ i, op (w i) (app p (w i)) ∈ p := fun i => hp.op_mem.mpr ⟨hwM₀ i, rfl⟩
    have happ := forallVarsBounded_apply L.length (hpres L.length φ) w hwM₀ hwN₀ hwOp
    simp only [φ, Formula.sat_mapVar] at happ
    have hev1 : (fun i => addVarsEval L.length w Empty.elim (finSumToAddVars L.length (.inl i))) = w := by
      funext i; exact addVarsEval_finSumToAddVars L.length w Empty.elim (.inl i)
    have hev2 : (fun i => addVarsEval L.length (fun j => app p (w j)) Empty.elim
        (finSumToAddVars L.length (.inl i))) = (fun i => app p (w i)) := by
      funext i; exact addVarsEval_finSumToAddVars L.length (fun j => app p (w j)) Empty.elim (.inl i)
    rw [hev1, hev2] at happ
    exact hsatL.trans (happ.trans hsatR.symm)

/-! ## Section 2: Unconditional Seed-Shift Covariance & Zero-Choice Dedekind-Infinitude
    of Genuine Full Metatheoretic 1-Extendible Embeddings (`ω^V ↪ ℰ_{elem}(κ, H₀)`) -/

/-- **Main Pure-`ZF` Theorem 1 (`twoTargetOneExtendible_i3_full_elemEmb_orbit_dedekind_infinite`):**
    100% Unconditional under `TwoTargetOneExtendible κ` (`H₀ ∈ H₁`) + `Elementary (vRank κ) q` +
    `CriticalAt q c` + `c ∈ κ` (**zero** `AC`, **zero** `DC_ω`, **zero** `TR(κ)` subset parameter!):
    There exists a single finite `N ∈ ω^V` such that for `q_N := selfLiftFixed κ q N`,
    `s := app p₁ q_N`, and `orb := iterOrdSeq s p₀`:
    1. `s` maps `internalOneExtPool κ H₀` into itself and satisfies **seed-shift covariance**
       `∀ p ∈ internalOneExtPool κ H₀, ∀ i ∈ ω^V, app (oneExtSeed κ (app s p)) i = app s (app (oneExtSeed κ p) i)`;
    2. `IsFun orb (omega V) (internalOneExtPool κ H₀)`;
    3. **Full Metatheoretic `ElemEmb` Orbit Preservation:** for **every** `m ∈ omega V`
       (including nonstandard `m`), **`ElemEmb (vRank (succ κ)) (vRank (succ H₀)) (app orb m) ∧ CriticalAt (app orb m) κ`**;
    4. **Strict Aperiodicity:** `∀ m ∈ omega V, ∀ n ∈ omega V, m ∈ n → app orb m ≠ app orb n`;
    5. **Zero-Choice Dedekind-Infinitude (`ω^V ↪ ℰ_{elem}(κ, H₀)`):**
       `∀ m ∈ omega V, ∀ n ∈ omega V, app orb m = app orb n → m = n`;
    6. **Mandatory Strict Seed Climb at Every Step:**
       `∀ m ∈ omega V, ∃ i ∈ omega V, app (oneExtSeed κ (app orb m)) i ∈ app (oneExtSeed κ (app orb (succ m))) i`. -/
theorem twoTargetOneExtendible_i3_full_elemEmb_orbit_dedekind_infinite
    {κ H₀ p₀ H₁ p₁ q c : V}
    (oκ : Ord κ) (oH₀ : Ord H₀) (oH₁ : Ord H₁) (hH₀H₁ : H₀ ∈ H₁)
    (ep₀ : ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀) (cp₀ : CriticalAt p₀ κ)
    (ep₁ : ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁) (cp₁ : CriticalAt p₁ κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ N, N ∈ omega V ∧
      let qN := selfLiftFixed κ q N
      let s := app p₁ qN
      let orb := iterOrdSeq s p₀
      IsFun s (vRank H₁) (vRank H₁) ∧
      app s (internalOneExtPool κ H₀) = internalOneExtPool κ H₀ ∧
      (∀ p, p ∈ internalOneExtPool κ H₀ → app s p ∈ internalOneExtPool κ H₀) ∧
      (∀ p, p ∈ internalOneExtPool κ H₀ → ∀ i, i ∈ omega V →
        app (oneExtSeed κ (app s p)) i = app s (app (oneExtSeed κ p) i)) ∧
      IsFun orb (omega V) (internalOneExtPool κ H₀) ∧
      (∀ m, m ∈ omega V →
        ElemEmb (vRank (succ κ)) (vRank (succ H₀)) (app orb m) ∧
        CriticalAt (app orb m) κ) ∧
      (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app orb m ≠ app orb n) ∧
      (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app orb m = app orb n → m = n) ∧
      (∀ m, m ∈ omega V → ∃ i, i ∈ omega V ∧
        app (oneExtSeed κ (app orb m)) i ∈ app (oneExtSeed κ (app orb (succ m))) i) := by
  obtain ⟨_, hκH₀, _, cκ, cH₀⟩ := OneExtendible.props oκ oH₀ ep₀ cp₀
  obtain ⟨hp₁κ, hκH₁, _, _, cH₁⟩ := OneExtendible.props oκ oH₁ ep₁ cp₁
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH₁ ep₁ cp₁ cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH₁ ep₁ cp₁ cκ.omega_mem hg).2.2⟩
  have hsκ_H₁ : succ κ ∈ H₁ := cH₁.limit κ hκH₁
  have hsH₀_H₁ : succ H₀ ∈ H₁ := cH₁.limit H₀ hH₀H₁
  have hs2H₀_H₁ : succ (succ H₀) ∈ H₁ := cH₁.limit (succ H₀) hsH₀_H₁
  obtain ⟨M₁, hM₁ω, hM₁⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH₁ ep₁ cp₁ eq κ hκH₁
  obtain ⟨M₂, hM₂ω, hM₂⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH₁ ep₁ cp₁ eq (succ κ) hsκ_H₁
  obtain ⟨M₃, hM₃ω, hM₃⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH₁ ep₁ cp₁ eq H₀ hH₀H₁
  obtain ⟨M₄, hM₄ω, hM₄⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH₁ ep₁ cp₁ eq (succ H₀) hsH₀_H₁
  obtain ⟨M₅, hM₅ω, hM₅⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH₁ ep₁ cp₁ eq (succ (succ H₀)) hs2H₀_H₁
  obtain ⟨_, h12ω, h1_12, h2_12⟩ := ord_bin_in_of_mem ord_omega hM₁ω hM₂ω
  obtain ⟨_, h34ω, h3_34, h4_34⟩ := ord_bin_in_of_mem ord_omega hM₃ω hM₄ω
  obtain ⟨_, h1234ω, h12_1234, h34_1234⟩ := ord_bin_in_of_mem ord_omega h12ω h34ω
  obtain ⟨_, hNω, h1234_N, h5_N⟩ := ord_bin_in_of_mem ord_omega h1234ω hM₅ω
  let N := bin (bin (bin M₁ M₂) (bin M₃ M₄)) M₅
  let qN := selfLiftFixed κ q N
  let s := app p₁ qN
  have hs_κ : app s κ = κ := hM₁ N hNω (fun z hz => h1234_N z (h12_1234 z (h1_12 z hz)))
  have hs_sκ : app s (succ κ) = succ κ := hM₂ N hNω (fun z hz => h1234_N z (h12_1234 z (h2_12 z hz)))
  have hs_H₀ : app s H₀ = H₀ := hM₃ N hNω (fun z hz => h1234_N z (h34_1234 z (h3_34 z hz)))
  have hs_sH₀ : app s (succ H₀) = succ H₀ := hM₄ N hNω (fun z hz => h1234_N z (h34_1234 z (h4_34 z hz)))
  have hs_s2H₀ : app s (succ (succ H₀)) = succ (succ H₀) := hM₅ N hNω h5_N
  obtain ⟨_, hcrit_in, hgood_all⟩ := selfLiftFixed_smallRowGood_and_crit cκ hωReg eq cqc hcκ
  obtain ⟨hqN_fun, hqN_good, hqN_crit, hcn_rs⟩ := hgood_all N hNω
  have hqN_cκ : app (iterOrdSeq q c) N ∈ κ := oκ.mem_trans hcrit_in hcn_rs
  obtain ⟨hs_fun, _, hTraceH₁, _, hs_lift⟩ :=
    pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa oκ oH₁ ep₁ cp₁ eq cqc hcκ hNω hs_κ
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH₁ : IsVModel (vRank (succ H₁)) := Or.inr ⟨H₁, cH₁, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hH₁M : H₁ ∈ vRank (succ H₁) := ord_mem_vRank oH₁.succ (self_mem_succ H₁)
  have hvκM : vRank κ ∈ vRank (succ κ) := vRank_mem_vRank_succ oκ
  have hqN_M : qN ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hqN_fun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hx (hqN_fun.app hx)
  have hp_vκ : app p₁ (vRank κ) = vRank H₁ := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hMκ hMH₁ ep₁ hκM hvκM).mp
      ((isVRankM_iff hMκ oκ hκM hvκM).mpr rfl)
    rw [hp₁κ] at h1
    exact (isVRankM_iff hMH₁ oH₁ hH₁M (ep₁.1.app hvκM)).mp h1
  have hsrκM : smallRecord κ ∈ vRank (succ κ) := smallRecord_mem_vRank_succ cκ
  have hsrH₁M : smallRecord H₁ ∈ vRank (succ H₁) := smallRecord_mem_vRank_succ cH₁
  have hp_sr : app p₁ (smallRecord κ) = smallRecord H₁ := by
    have h1 := (UP.emb2 (UP.isSmallRecordM UT.last.old .last) hMκ hMH₁ ep₁ hκM hsrκM).mp
      ((isSmallRecordM_iff hMκ oκ hκM hsrκM hsrκM).mpr rfl)
    rw [hp₁κ] at h1
    exact (isSmallRecordM_iff hMH₁ oH₁ hH₁M (ep₁.1.app hsrκM) hsrH₁M).mp h1
  have hsGood : SmallRowGood H₁ (smallRecord H₁) s := by
    have h1 := (UP.emb3 (UP.smallRowGoodM UT.last.old.old UT.last.old .last)
      hMκ hMH₁ ep₁ hκM hsrκM hqN_M).mp
      ((smallRowGoodM_iff hMκ oκ hκM hsrκM hqN_M).mpr hqN_good)
    rw [hp₁κ, hp_sr] at h1
    exact (smallRowGoodM_iff hMH₁ oH₁ hH₁M hsrH₁M (ep₁.1.app hqN_M)).mp h1
  have hVRankH₁ : VRankMapM (vRank (succ H₁)) H₁ (vRank H₁) s := by
    have h1 := (UP.emb3 (p := fun M a b c => VRankMapM M a b c)
      (UP.vRankMapM UT.last.old.old UT.last.old .last) hMκ hMH₁ ep₁ hκM hvκM hqN_M).mp
      (selfLiftFixed_structural_hom cκ hωReg eq N hNω).1
    rwa [hp₁κ, hp_vκ] at h1
  have hBasicH₁ : BasicHomMapM (vRank (succ H₁)) (vRank H₁) s := by
    have h1 := (UP.emb2 (p := fun M a b => BasicHomMapM M a b)
      (UP.basicHomMapM UT.last.old .last) hMκ hMH₁ ep₁ hvκM hqN_M).mp
      (selfLiftFixed_structural_hom cκ hωReg eq N hNω).2.1
    rwa [hp_vκ] at h1
  have hPoolHomH₁ : InternalPoolMapM (vRank (succ H₁)) (vRank H₁) s := by
    have h1 := (UP.emb2 (p := fun M a b => InternalPoolMapM M a b)
      (UP.internalPoolMapM UT.last.old .last) hMκ hMH₁ ep₁ hvκM hqN_M).mp
      (selfLiftFixed_lexPool_and_step_hom cκ hωReg eq N hNω).1
    rwa [hp_vκ] at h1
  have hsub_MH₁ : ∀ {u : V}, u ∈ vRank H₁ → u ∈ vRank (succ H₁) :=
    fun {u} hu => vRank_mono_mem oH₁.succ (self_mem_succ H₁) u hu
  -- Fixity of `vRank (succ κ)`, `vRank (succ H₀)`, `vRank (succ (succ H₀))` under `s`:
  have hs_vRank_of_fix : ∀ {β : V}, Ord β → β ∈ H₁ → app s β = β →
      app s (vRank β) = vRank β := by
    intro β oβ hβH₁ hfixβ
    have hβ_H₁ : β ∈ vRank H₁ := ord_mem_vRank oH₁ hβH₁
    have hVβ_H₁ : vRank β ∈ vRank H₁ := vRank_mem_vRank oH₁ hβH₁
    have hOut := hVRankH₁ β hβH₁ (vRank β) hVβ_H₁
      ((isVRankM_iff hMH₁ oβ (hsub_MH₁ hβ_H₁) (hsub_MH₁ hVβ_H₁)).mpr rfl)
      β (hsub_MH₁ hβ_H₁) (hs_fun.op_mem.mpr ⟨hβ_H₁, hfixβ.symm⟩)
      (app s (vRank β)) (hsub_MH₁ (hs_fun.app hVβ_H₁)) (hs_fun.op_mem.mpr ⟨hVβ_H₁, rfl⟩)
    exact (isVRankM_iff hMH₁ oβ (hsub_MH₁ hβ_H₁) (hsub_MH₁ (hs_fun.app hVβ_H₁))).mp hOut.2
  have hs_Vsκ : app s (vRank (succ κ)) = vRank (succ κ) := hs_vRank_of_fix oκ.succ hsκ_H₁ hs_sκ
  have hs_VsH₀ : app s (vRank (succ H₀)) = vRank (succ H₀) := hs_vRank_of_fix oH₀.succ hsH₀_H₁ hs_sH₀
  have hs_V2H₀ : app s (vRank (succ (succ H₀))) = vRank (succ (succ H₀)) :=
    hs_vRank_of_fix oH₀.succ.succ hs2H₀_H₁ hs_s2H₀
  -- 1. Pool fixity & closure under `s`:
  have hκ_H₁ : κ ∈ vRank H₁ := ord_mem_vRank oH₁ hκH₁
  have hH₀_H₁ : H₀ ∈ vRank H₁ := ord_mem_vRank oH₁ hH₀H₁
  have hκB₁ : InBase (vRank (succ H₁)) κ := ⟨H₁, cH₁, .inr rfl, hκ_H₁⟩
  have hH₀B₁ : InBase (vRank (succ H₁)) H₀ := ⟨H₁, cH₁, .inr rfl, hH₀_H₁⟩
  have hW₀_H₁ : internalOneExtPool κ H₀ ∈ vRank H₁ :=
    internalOneExtPool_mem_vRank_of_in oκ oH₀ oH₁ cH₁ hκH₀ hH₀H₁
  have hs_W₀ : app s (internalOneExtPool κ H₀) = internalOneExtPool κ H₀ := by
    have hIn : IsInternalPoolM (vRank (succ H₁)) κ H₀ (internalOneExtPool κ H₀) :=
      (isInternalPoolM_iff hMH₁ hκB₁ hH₀B₁ (hsub_MH₁ hW₀_H₁)).mpr ⟨oκ, oH₀, cκ, cH₀, hκH₀, rfl⟩
    have hOut := hPoolHomH₁ κ hκ_H₁ H₀ hH₀_H₁ (internalOneExtPool κ H₀) hW₀_H₁ hIn
      κ (hsub_MH₁ hκ_H₁) (hs_fun.op_mem.mpr ⟨hκ_H₁, hs_κ.symm⟩)
      H₀ (hsub_MH₁ hH₀_H₁) (hs_fun.op_mem.mpr ⟨hH₀_H₁, hs_H₀.symm⟩)
      (app s (internalOneExtPool κ H₀)) (hsub_MH₁ (hs_fun.app hW₀_H₁))
      (hs_fun.op_mem.mpr ⟨hW₀_H₁, rfl⟩)
    exact ((isInternalPoolM_iff hMH₁ hκB₁ hH₀B₁ (hsub_MH₁ (hs_fun.app hW₀_H₁))).mp hOut).2.2.2.2.2
  have hs_pool : ∀ p, p ∈ internalOneExtPool κ H₀ → app s p ∈ internalOneExtPool κ H₀ := by
    intro p hp
    have hp_H₁ : p ∈ vRank H₁ := (trans_vRank oH₁) _ hW₀_H₁ p hp
    exact (hBasicH₁.2.2 p hp_H₁ (internalOneExtPool κ H₀) hW₀_H₁
      (app s p) (hsub_MH₁ (hs_fun.app hp_H₁)) (hs_fun.op_mem.mpr ⟨hp_H₁, rfl⟩)
      (internalOneExtPool κ H₀) (hsub_MH₁ hW₀_H₁) (hs_fun.op_mem.mpr ⟨hW₀_H₁, hs_W₀.symm⟩)).mp hp
  -- 2. Seed-shift covariance `app (oneExtSeed κ (app s p)) i = app s (app (oneExtSeed κ p) i)`:
  obtain ⟨hsTests, _⟩ := hsGood.2.2 cH₁ κ hκH₁ hs_κ
  obtain ⟨hsKW, _⟩ := hsTests cκ.thin
  have hDom_κ : ∀ W, W ⊆ κ → W ∈ vRank (succ κ) :=
    fun W hW => (mem_vRank_succ_iff oκ).mpr fun u hu => ord_mem_vRank oκ (hW u hu)
  let V₂ := vRank (succ (succ H₀))
  have hV₂_H₁ : V₂ ∈ vRank H₁ := vRank_mem_vRank oH₁ hs2H₀_H₁
  have hCod_V₂ : vRank (succ H₀) ⊆ V₂ :=
    fun u hu => vRank_mono_mem oH₀.succ.succ (self_mem_succ (succ H₀)) u hu
  have hsk_le : succ κ ⊆ H₀ := fun z hz => by
    rcases mem_succ.mp hz with hlt | rfl
    · exact oH₀.mem_trans hκH₀ hlt
    · exact hκH₀
  have hsk_sH₀ : succ κ ∈ succ H₀ := mem_succ.mpr ((oκ.succ.subset_iff oH₀).mp hsk_le)
  have hPow_V₂ : ∀ W, W ⊆ κ → W ∈ V₂ :=
    fun W hW => hCod_V₂ _ (vRank_mono_mem oH₀.succ hsk_sH₀ W (hDom_κ W hW))
  have hs_trace_cov : ∀ p, p ∈ internalOneExtPool κ H₀ → ∀ y, y ∈ H₀ →
      app s (trace p κ y) = trace (app s p) κ (app s y) := by
    intro p hp y hy
    have hsp : app s p ∈ internalOneExtPool κ H₀ := hs_pool p hp
    have hw : InternalOneExtWitness κ H₀ p := (mem_internalOneExtPool.mp hp).2
    have hw_sp : InternalOneExtWitness κ H₀ (app s p) := (mem_internalOneExtPool.mp hsp).2
    have hpFun : IsFun p (vRank (succ κ)) (vRank (succ H₀)) := mem_funcs.mp hw.2.2.2.2.2.1
    have hspFun : IsFun (app s p) (vRank (succ κ)) (vRank (succ H₀)) := mem_funcs.mp hw_sp.2.2.2.2.2.1
    have hp_H₁ : p ∈ vRank H₁ := (trans_vRank oH₁) _ hW₀_H₁ p hp
    have hy_H₁ : y ∈ vRank H₁ := ord_mem_vRank oH₁ (oH₁.mem_trans hH₀H₁ hy)
    let D := trace p κ y
    have hD_H₁ : D ∈ vRank H₁ :=
      vRank_mono_mem oH₁ (cH₁.limit _ hsκ_H₁) D
        ((mem_vRank_succ_iff oκ.succ).mpr fun W hW => hDom_κ W (mem_trace.mp hW).1)
    have hTrD : IsTraceIn V₂ p κ y D :=
      (isTraceIn_iff hPow_V₂ hpFun hDom_κ hCod_V₂).mpr rfl
    have hTr_sD : IsTraceIn V₂ (app s p) κ (app s y) (app s D) :=
      hTraceH₁ V₂ hV₂_H₁ p hp_H₁ κ hκ_H₁ y hy_H₁ D hD_H₁ hTrD
        V₂ (hsub_MH₁ hV₂_H₁) (hs_fun.op_mem.mpr ⟨hV₂_H₁, hs_V2H₀.symm⟩)
        (app s p) (hsub_MH₁ (hs_fun.app hp_H₁)) (hs_fun.op_mem.mpr ⟨hp_H₁, rfl⟩)
        κ (hsub_MH₁ hκ_H₁) (hs_fun.op_mem.mpr ⟨hκ_H₁, hs_κ.symm⟩)
        (app s y) (hsub_MH₁ (hs_fun.app hy_H₁)) (hs_fun.op_mem.mpr ⟨hy_H₁, rfl⟩)
        (app s D) (hsub_MH₁ (hs_fun.app hD_H₁)) (hs_fun.op_mem.mpr ⟨hD_H₁, rfl⟩)
    exact (isTraceIn_iff hPow_V₂ hspFun hDom_κ hCod_V₂).mp hTr_sD
  have hs_cov : ∀ p, p ∈ internalOneExtPool κ H₀ → ∀ i, i ∈ omega V →
      app (oneExtSeed κ (app s p)) i = app s (app (oneExtSeed κ p) i) := by
    intro p hp
    have hsp : app s p ∈ internalOneExtPool κ H₀ := hs_pool p hp
    have hw := (mem_internalOneExtPool.mp hp).2
    have hw_sp := (mem_internalOneExtPool.mp hsp).2
    obtain ⟨hb0, hb_inH₀, hs_app, hb_step, hs_each, _⟩ := internalOneExtWitness_seed_and_series_props hw
    obtain ⟨hb0_sp, _, hs_app_sp, hb_step_sp, _, _⟩ := internalOneExtWitness_seed_and_series_props hw_sp
    have dCov : D₁ (fun i => app (oneExtSeed κ (app s p)) i = app s (app (oneExtSeed κ p) i)) := by
      unfold s qN selfLiftFixed qFixedCuts fixedCutIterTower iterOrdSeq oneExtSeed; definable
    refine omega_induction _ dCov ?_ ?_
    · rw [hb0_sp, hb0, hs_κ]
    · intro i hi ih
      have hbi_H₀ : app (oneExtSeed κ p) i ∈ H₀ := hb_inH₀ i hi
      have hDi_kw : app (oneExtSeries κ p) i ∈ KW κ κ := hs_each i hi
      have hkr_comm := (hsKW (app (oneExtSeries κ p) i) hDi_kw).2.2
      rw [hb_step_sp i hi, hs_app_sp i hi, ih, ← hs_trace_cov p hp _ hbi_H₀,
          ← hs_app i hi, ← hkr_comm, ← hb_step i hi]
  -- 3. Move-avoidance (`hs_pass`) for any `s`-fixed `D ∈ KW κ κ`:
  have hs_pass : ∀ D, D ∈ KW κ κ → app s D = D → movedSet qN κ ∉ D := by
    intro D hD_kw hs_D
    have huD : Ultra κ D := ultra_of_mem_KW hD_kw
    have hD_sub : D ⊆ pow κ := mem_pow.mp (KW_sub κ κ D hD_kw)
    have hD_H₁ : D ∈ vRank H₁ :=
      vRank_mono_mem oH₁ (cH₁.limit _ hsκ_H₁) D
        ((mem_vRank_succ_iff oκ.succ).mpr fun W hW => hDom_κ W (mem_pow.mp (hD_sub W hW)))
    have hpresZ : ∀ Z, Z ⊆ κ → (Z ∈ D ↔ liftFun κ qN Z ∈ D) := by
      intro Z hZ
      have hZ_H₁ : Z ∈ vRank H₁ := vRank_mono_mem oH₁ hsκ_H₁ Z (hDom_κ Z hZ)
      have h1 := hBasicH₁.2.2 Z hZ_H₁ D hD_H₁
        (app s Z) (hsub_MH₁ (hs_fun.app hZ_H₁)) (hs_fun.op_mem.mpr ⟨hZ_H₁, rfl⟩)
        D (hsub_MH₁ hD_H₁) (hs_fun.op_mem.mpr ⟨hD_H₁, hs_D.symm⟩)
      rwa [hs_lift Z hZ] at h1
    let A := flipSet κ qN
    let B := liftFun κ qN A
    have hA_sub : A ⊆ κ := flipSet_sub κ qN
    obtain ⟨hB_sub, hsym_eq⟩ := flipSet_symDiff_eq_movedSet_selfLiftFixed cκ hωReg eq cqc hcκ hNω
    have hsym_sub : symDiff A B ⊆ κ := fun z hz => by
      rcases mem_bin.mp hz with h1 | h2
      · exact hA_sub z (mem_diff.mp h1).1
      · exact hB_sub z (mem_diff.mp h2).1
    intro hmv_in_D
    rw [← hsym_eq] at hmv_in_D
    by_cases hAD : A ∈ D
    · have hBD : B ∈ D := (hpresZ A hA_sub).mp hAD
      have hcapD : cap A B ∈ D := (huD.cap_iff hA_sub hB_sub).mpr ⟨hAD, hBD⟩
      have hdisj : cap (symDiff A B) (cap A B) = ∅ := ext fun z =>
        ⟨fun hz => by
          obtain ⟨hsym, hcap⟩ := mem_cap.mp hz
          obtain ⟨hzA, hzB⟩ := mem_cap.mp hcap
          rcases mem_bin.mp hsym with h1 | h2
          · exact ((mem_diff.mp h1).2 hzB).elim
          · exact ((mem_diff.mp h2).2 hzA).elim,
         fun hz => (not_mem_empty z hz).elim⟩
      have hcap_sub : cap A B ⊆ κ := fun z hz => hA_sub z (mem_cap.mp hz).1
      have hempD : (∅ : V) ∈ D := hdisj ▸ (huD.cap_iff hsym_sub hcap_sub).mpr ⟨hmv_in_D, hcapD⟩
      exact empty_not_mem_ultra huD hempD
    · have hBD : B ∉ D := fun h => hAD ((hpresZ A hA_sub).mpr h)
      have hdAD : diff κ A ∈ D := (huD.diff_iff hA_sub).mpr hAD
      have hdBD : diff κ B ∈ D := (huD.diff_iff hB_sub).mpr hBD
      have hdA_sub : diff κ A ⊆ κ := fun _ hz => (mem_diff.mp hz).1
      have hdB_sub : diff κ B ⊆ κ := fun _ hz => (mem_diff.mp hz).1
      have hcapD : cap (diff κ A) (diff κ B) ∈ D := (huD.cap_iff hdA_sub hdB_sub).mpr ⟨hdAD, hdBD⟩
      have hdisj : cap (symDiff A B) (cap (diff κ A) (diff κ B)) = ∅ := ext fun z =>
        ⟨fun hz => by
          obtain ⟨hsym, hcap⟩ := mem_cap.mp hz
          obtain ⟨hzdA, hzdB⟩ := mem_cap.mp hcap
          rcases mem_bin.mp hsym with h1 | h2
          · exact ((mem_diff.mp hzdA).2 (mem_diff.mp h1).1).elim
          · exact ((mem_diff.mp hzdB).2 (mem_diff.mp h2).1).elim,
         fun hz => (not_mem_empty z hz).elim⟩
      have hcap_sub : cap (diff κ A) (diff κ B) ⊆ κ := fun z hz => hdA_sub z (mem_cap.mp hz).1
      have hempD : (∅ : V) ∈ D := hdisj ▸ (huD.cap_iff hsym_sub hcap_sub).mpr ⟨hmv_in_D, hcapD⟩
      exact empty_not_mem_ultra huD hempD
  -- 4. Orbit `orb := iterOrdSeq s p₀` in `internalOneExtPool κ H₀` & full metatheoretic `ElemEmb` at every `m ∈ ω^V`:
  let orb := iterOrdSeq s p₀
  have hp₀_pool : p₀ ∈ internalOneExtPool κ H₀ :=
    (elemEmb_imp_internalOneExtWitness oκ oH₀ ep₀ cp₀).2
  have ds : T₁ (app s) := by definable
  have horb_in : ∀ m, m ∈ omega V → app orb m ∈ internalOneExtPool κ H₀ :=
    omegaRec_closed ds hp₀_pool hs_pool
  have horb_fun : IsFun orb (omega V) (internalOneExtPool κ H₀) :=
    omegaRec_fun ds hp₀_pool hs_pool
  have hVsκ_H₁ : vRank (succ κ) ∈ vRank H₁ := vRank_mem_vRank oH₁ hsκ_H₁
  have hVsH₀_H₁ : vRank (succ H₀) ∈ vRank H₁ := vRank_mem_vRank oH₁ hsH₀_H₁
  have horb_pres : ∀ (k : Nat) (φ : Formula (AddVars k Empty)),
      ∀ m, m ∈ omega V →
        PreservesFormula k φ (vRank (succ κ)) (vRank (succ H₀)) (app orb m) := by
    intro k φ
    have hPresH₁ : PresFormulaMapM k φ (vRank (succ H₁)) (vRank H₁) s := by
      have h1 := (UP.emb2 (p := fun M a b => PresFormulaMapM k φ M a b)
        (UP.presFormulaMapM k φ UT.last.old .last) hMκ hMH₁ ep₁ hvκM hqN_M).mp
        (selfLiftFixed_preserves_formula_emb k φ cκ hωReg eq N hNω)
      rwa [hp_vκ] at h1
    have dInd : D₁ (fun m =>
        PreservesFormula k φ (vRank (succ κ)) (vRank (succ H₀)) (app orb m)) := by
      intro Γ x dx
      have dDom : DT Γ (fun _ => vRank (succ κ)) := by definable
      have dCod : DT Γ (fun _ => vRank (succ H₀)) := by definable
      have dPm : DT Γ (fun i => app orb (x i)) := by
        unfold orb iterOrdSeq s qN selfLiftFixed qFixedCuts fixedCutIterTower; definable
      exact preservesFormula_df k φ dDom dCod dPm
    refine omega_induction _ dInd ?_ ?_
    · have h0 : app orb ∅ = p₀ := omegaRec_zero ds
      rw [h0]
      exact (elemEmb_iff_isFun_and_preservesFormula.mp ep₀).2 k φ
    · intro m hm ih
      have hstep : app orb (succ m) = app s (app orb m) := omegaRec_succ ds hm
      rw [hstep]
      have hpm_H₁ : app orb m ∈ vRank H₁ := (trans_vRank oH₁) _ hW₀_H₁ _ (horb_in m hm)
      exact hPresH₁ (vRank (succ κ)) hVsκ_H₁ (vRank (succ H₀)) hVsH₀_H₁ (app orb m) hpm_H₁ ih
        (vRank (succ κ)) (hsub_MH₁ hVsκ_H₁) (hs_fun.op_mem.mpr ⟨hVsκ_H₁, hs_Vsκ.symm⟩)
        (vRank (succ H₀)) (hsub_MH₁ hVsH₀_H₁) (hs_fun.op_mem.mpr ⟨hVsH₀_H₁, hs_VsH₀.symm⟩)
        (app s (app orb m)) (hsub_MH₁ (hs_fun.app hpm_H₁)) (hs_fun.op_mem.mpr ⟨hpm_H₁, rfl⟩)
  have horb_elem : ∀ m, m ∈ omega V →
      ElemEmb (vRank (succ κ)) (vRank (succ H₀)) (app orb m) ∧ CriticalAt (app orb m) κ := by
    intro m hm
    have hwm : InternalOneExtWitness κ H₀ (app orb m) := (mem_internalOneExtPool.mp (horb_in m hm)).2
    have hpm_fun : IsFun (app orb m) (vRank (succ κ)) (vRank (succ H₀)) :=
      mem_funcs.mp hwm.2.2.2.2.2.1
    have hpm_elem : ElemEmb (vRank (succ κ)) (vRank (succ H₀)) (app orb m) :=
      elemEmb_iff_isFun_and_preservesFormula.mpr ⟨hpm_fun, fun k φ => horb_pres k φ m hm⟩
    have hpm_crit : CriticalAt (app orb m) κ := by
      refine ⟨oκ, ?_, fun α hα => hwm.2.2.2.2.2.2.2.1 α (ord_mem_vRank oκ hα)⟩
      rw [hwm.2.2.2.2.2.2.1]
      exact fun h => not_mem_self_164 κ (h ▸ hκH₀)
    exact ⟨hpm_elem, hpm_crit⟩
  -- 5. Monotone seed-squeezing aperiodicity, Dedekind-infinitude, & mandatory strict seed climb:
  have hseed_mono_step : ∀ m, m ∈ omega V → ∀ i, i ∈ omega V →
      app (oneExtSeed κ (app orb m)) i ⊆ app (oneExtSeed κ (app orb (succ m))) i := by
    intro m hm i hi
    have hpm : app orb m ∈ internalOneExtPool κ H₀ := horb_in m hm
    have hwm := (mem_internalOneExtPool.mp hpm).2
    have hbiH₀ : app (oneExtSeed κ (app orb m)) i ∈ H₀ :=
      (internalOneExtWitness_seed_and_series_props hwm).2.1 i hi
    have hbiH₁ : app (oneExtSeed κ (app orb m)) i ∈ H₁ := oH₁.mem_trans hH₀H₁ hbiH₀
    have hstep : app orb (succ m) = app s (app orb m) := omegaRec_succ ds hm
    rw [hstep, hs_cov _ hpm i hi]
    rcases (hsGood.2.1 _ hbiH₁).2 with heq | hlt
    · rw [← heq]; exact fun _ h => h
    · exact fun z hz => (oH₁.mem (hsGood.2.1 _ hbiH₁).1).mem_trans hlt hz
  have hseed_mono : ∀ a, a ∈ omega V → ∀ b, b ∈ omega V → a ⊆ b → ∀ i, i ∈ omega V →
      app (oneExtSeed κ (app orb a)) i ⊆ app (oneExtSeed κ (app orb b)) i := by
    intro a ha
    apply omega_induction (fun b => a ⊆ b → ∀ i, i ∈ omega V →
      app (oneExtSeed κ (app orb a)) i ⊆ app (oneExtSeed κ (app orb b)) i)
      (by unfold orb iterOrdSeq oneExtSeed; definable)
    · intro hsub i _
      have ha0 : a = ∅ := ext fun x =>
        ⟨fun hx => (not_mem_empty x (hsub x hx)).elim, fun hx => (not_mem_empty x hx).elim⟩
      rw [ha0]; exact fun _ h => h
    · intro b hb ih hsub i hi
      rcases (ord_of_mem_omega ha).trichotomy (ord_of_mem_omega hb) with hab | rfl | hba
      · exact fun z hz => hseed_mono_step b hb i hi z
          (ih (fun w hw => (ord_of_mem_omega hb).mem_trans hab hw) i hi z hz)
      · exact hseed_mono_step a ha i hi
      · have ha_eq : a = succ b := ext fun z =>
          ⟨fun hz => hsub z hz, fun hz => by
            rcases mem_succ.mp hz with hzb | rfl
            · exact (ord_of_mem_omega ha).mem_trans hba hzb
            · exact hba⟩
        rw [ha_eq]; exact fun _ h => h
  have hno_all_seeds_fixed : ∀ m, m ∈ omega V →
      ¬ (∀ i, i ∈ omega V → app s (app (oneExtSeed κ (app orb m)) i) =
          app (oneExtSeed κ (app orb m)) i) := by
    intro m hm hfix_seed
    have hwm := (mem_internalOneExtPool.mp (horb_in m hm)).2
    obtain ⟨_, _, _, hb_step, hs_each, _⟩ := internalOneExtWitness_seed_and_series_props hwm
    have hpass : Pass κ (oneExtSeries κ (app orb m)) qN := by
      intro i hi
      have hui := hs_each i hi
      obtain ⟨hml, hsDkw, hkrEq⟩ := hsKW _ hui
      have hkr_fix : app (kRank κ κ) (app s (app (oneExtSeries κ (app orb m)) i)) =
          app (kRank κ κ) (app (oneExtSeries κ (app orb m)) i) := by
        rw [← hkrEq, ← hb_step i hi]
        exact hfix_seed (succ i) (succ_mem_omega hi)
      have hfix_u := fixed_of_rank_eq oκ (cκ.thin.kwf oκ) hml hui hsDkw hkr_fix
      exact hs_pass _ hui hfix_u
    have hmv_ne : smallRowMoves κ (smallRecord κ) (oneExtSeries κ (app orb m)) ≠ ∅ :=
      neEmpty_of_mem (mem_smallRowMoves.mpr
        ⟨hqN_cκ, qN, mem_funcs.mpr hqN_fun, hqN_good, hpass, hqN_crit.2.1⟩)
    exact hmv_ne (internalOneExtWitness_smallRowMoves_empty hwm)
  have haper : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app orb m ≠ app orb n := by
    intro m hm n hn hmn heq
    have hpm := horb_in m hm
    have hsm_le_n : succ m ⊆ n := by
      intro z hz
      rcases mem_succ.mp hz with hzm | rfl
      · exact (ord_of_mem_omega hn).mem_trans hmn hzm
      · exact hmn
    refine hno_all_seeds_fixed m hm fun i hi => ?_
    have h1 := hseed_mono_step m hm i hi
    have h2 := hseed_mono (succ m) (succ_mem_omega hm) n hn hsm_le_n i hi
    rw [← heq] at h2
    have hstep : app orb (succ m) = app s (app orb m) := omegaRec_succ ds hm
    rw [hstep, hs_cov _ hpm i hi] at h1 h2
    exact ext fun z => ⟨fun hz => h2 z hz, fun hz => h1 z hz⟩
  have hinj : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → app orb m = app orb n → m = n := by
    intro m hm n hn heq
    rcases (ord_of_mem_omega hm).trichotomy (ord_of_mem_omega hn) with hlt | h | hgt
    · exact (haper m hm n hn hlt heq).elim
    · exact h
    · exact (haper n hn m hm hgt heq.symm).elim
  have hclimb : ∀ m, m ∈ omega V → ∃ i, i ∈ omega V ∧
      app (oneExtSeed κ (app orb m)) i ∈ app (oneExtSeed κ (app orb (succ m))) i := by
    intro m hm
    apply Classical.byContradiction
    intro hno
    refine hno_all_seeds_fixed m hm fun i hi => ?_
    have hpm := horb_in m hm
    have hsp := horb_in (succ m) (succ_mem_omega hm)
    have hwm := (mem_internalOneExtPool.mp hpm).2
    have hwsp := (mem_internalOneExtPool.mp hsp).2
    have ho1 : Ord (app (oneExtSeed κ (app orb m)) i) :=
      oH₀.mem ((internalOneExtWitness_seed_and_series_props hwm).2.1 i hi)
    have ho2 : Ord (app (oneExtSeed κ (app orb (succ m))) i) :=
      oH₀.mem ((internalOneExtWitness_seed_and_series_props hwsp).2.1 i hi)
    have hsub := hseed_mono_step m hm i hi
    rcases (ho1.subset_iff ho2).mp hsub with hlt | heq
    · exact (hno ⟨i, hi, hlt⟩).elim
    · have hstep : app orb (succ m) = app s (app orb m) := omegaRec_succ ds hm
      rw [hstep, hs_cov _ hpm i hi] at heq
      exact heq.symm
  exact ⟨N, hNω, hs_fun, hs_W₀, hs_pool, hs_cov, horb_fun, horb_elem, haper, hinj, hclimb⟩

/-! ## Section 3: Pure-`ZF` Jump Stages, Disjoint Nonempty Shells,
    Continuum Injection `P(ω^V) ↪ P(internalOneExtPool κ H₀)`, & Surjection onto `ω^V` -/

/-- Set of strictly larger stages `m' ∈ ω^V` where `lexWitnessPool κ H₀` strictly shrinks below `m`. -/
def lexJumpSet (κ H₀ m : V) : V :=
  sep (omega V) (fun m' => m ∈ m' ∧ diff (lexWitnessPool κ H₀ m) (lexWitnessPool κ H₀ m') ≠ ∅)

theorem lexJumpSet_df {Γ : Ctx V} {κ H₀ m : Γ.I → V}
    (dκ : DT Γ κ) (dH₀ : DT Γ H₀) (dm : DT Γ m) :
    DT Γ (fun i => lexJumpSet (κ i) (H₀ i) (m i)) := by
  unfold lexJumpSet
  have dP : DP Γ.more (fun i =>
      m i.1 ∈ i.2 ∧
      diff (lexWitnessPool (κ i.1) (H₀ i.1) (m i.1))
           (lexWitnessPool (κ i.1) (H₀ i.1) i.2) ≠ ∅) := by
    unfold lexWitnessPool lexTree; definable
  exact sep_df (by definable) dP

/-- Strictly increasing jump-stage sequence `m_0 = ∅`, `m_{k+1} = min {m' > m_k : W_{m_k} \ W_{m'} ≠ ∅}`. -/
def lexJumpStage (κ H₀ : V) : V :=
  omegaRec ∅ (fun m => first (lexJumpSet κ H₀ m))

/-- Disjoint nonempty witness shells `B_k := W_{m_k} \ W_{m_{k+1}}`. -/
def lexShell (κ H₀ k : V) : V :=
  diff (lexWitnessPool κ H₀ (app (lexJumpStage κ H₀) k))
       (lexWitnessPool κ H₀ (app (lexJumpStage κ H₀) (succ k)))

/-- Continuum union map `X ⊆ ω^V ↦ ⋃_{k ∈ X} B_k`. -/
def lexShellUnion (κ H₀ X : V) : V :=
  un (repl X (lexShell κ H₀))

/-- Total choiceless index map `internalOneExtPool κ H₀ → ω^V`: returns the unique shell index `k`
    if `p ∈ B_k`, else `∅`. -/
def lexShellIndex (κ H₀ p : V) : V :=
  ifSet (sep (omega V) (fun k => p ∈ lexShell κ H₀ k) ≠ ∅)
        (first (sep (omega V) (fun k => p ∈ lexShell κ H₀ k)))
        ∅

theorem lexShellIndex_df (κ H₀ : V) : T₁ (lexShellIndex κ H₀) := by
  intro Γ x dx
  have dS : DT Γ (fun i => sep (omega V) (fun k => x i ∈ lexShell κ H₀ k)) := by
    have dP : DP Γ.more (fun i => x i.1 ∈ lexShell κ H₀ i.2) := by
      unfold lexShell lexJumpStage lexJumpSet lexWitnessPool lexTree; definable
    exact sep_df (by definable) dP
  have dne : DP Γ (fun i => sep (omega V) (fun k => x i ∈ lexShell κ H₀ k) ≠ ∅) := by
    definable
  exact ifSet_df dne (first_df dS) (by definable)

theorem lexJumpStage_zero (κ H₀ : V) :
    app (lexJumpStage κ H₀) ∅ = ∅ :=
  omegaRec_zero (f := fun m => first (lexJumpSet κ H₀ m)) (by unfold lexJumpSet lexWitnessPool lexTree; definable)

theorem lexJumpStage_succ {κ H₀ k : V} (hk : k ∈ omega V) :
    app (lexJumpStage κ H₀) (succ k) = first (lexJumpSet κ H₀ (app (lexJumpStage κ H₀) k)) :=
  omegaRec_succ (f := fun m => first (lexJumpSet κ H₀ m)) (by unfold lexJumpSet lexWitnessPool lexTree; definable) hk

theorem mem_lexJumpSet {κ H₀ m m' : V} :
    m' ∈ lexJumpSet κ H₀ m ↔
      m' ∈ omega V ∧ m ∈ m' ∧ diff (lexWitnessPool κ H₀ m) (lexWitnessPool κ H₀ m') ≠ ∅ :=
  mem_sep (by unfold lexWitnessPool lexTree; definable)

/-- Monotonicity of `lexWitnessPool` along `ω^V`: `a ⊆ b → W_b ⊆ W_a`. -/
theorem lexWitnessPool_antitone {κ H₀ : V} :
    ∀ a, a ∈ omega V → ∀ b, b ∈ omega V → a ⊆ b →
      lexWitnessPool κ H₀ b ⊆ lexWitnessPool κ H₀ a := by
  intro a ha
  apply omega_induction (fun b => a ⊆ b → lexWitnessPool κ H₀ b ⊆ lexWitnessPool κ H₀ a)
    (by unfold lexWitnessPool lexTree; definable)
  · intro hsub
    have ha0 : a = ∅ := ext fun x =>
      ⟨fun hx => (not_mem_empty x (hsub x hx)).elim, fun hx => (not_mem_empty x hx).elim⟩
    rw [ha0]; exact fun _ h => h
  · intro b hb ih hsub x hx
    rcases (ord_of_mem_omega ha).trichotomy (ord_of_mem_omega hb) with hab | rfl | hba
    · exact ih (fun z hz => (ord_of_mem_omega hb).mem_trans hab hz) x (lexWitnessPool_sub_succ hb x hx)
    · exact lexWitnessPool_sub_succ hb x hx
    · have ha_eq : a = succ b := ext fun z =>
        ⟨fun hz => hsub z hz, fun hz => by
          rcases mem_succ.mp hz with hzb | rfl
          · exact (ord_of_mem_omega ha).mem_trans hba hzb
          · exact hba⟩
      rw [ha_eq]; exact hx

/-- Non-stabilization of `lexWitnessPool` implies every `lexJumpSet κ H₀ m` is nonempty. -/
theorem lexJumpSet_nonempty_of_no_stab {κ H₀ m : V}
    (hno_stab : ∀ n, n ∈ omega V → ¬ ∀ m', m' ∈ omega V → n ∈ m' →
      lexWitnessPool κ H₀ n ⊆ lexWitnessPool κ H₀ m')
    (hm : m ∈ omega V) :
    lexJumpSet κ H₀ m ≠ ∅ := by
  apply Classical.byContradiction
  intro hemp
  apply hno_stab m hm
  intro m' hm' hmm' p hp
  apply Classical.byContradiction
  intro hnot
  have hdiff_ne : diff (lexWitnessPool κ H₀ m) (lexWitnessPool κ H₀ m') ≠ ∅ :=
    neEmpty_of_mem (mem_diff.mpr ⟨hp, hnot⟩)
  have hmem : m' ∈ lexJumpSet κ H₀ m := mem_lexJumpSet.mpr ⟨hm', hmm', hdiff_ne⟩
  exact hemp (neEmpty_of_mem hmem)

/-- **Main Pure-`ZF` Theorem 2 (`twoTargetOneExtendible_i3_lexShell_continuum_injection_and_omega_surjection`):**
    100% Unconditional under `TwoTargetOneExtendible κ` + `FirstOrderTR0 κ` (zero `AC`, zero `DC_ω`)!
    Constructs from `(κ, H₀)` alone:
    1. Strictly increasing jump stages `lexJumpStage κ H₀ : ω^V → ω^V` (`m_0 = ∅`, `m_k ∈ m_{k+1}`),
    2. Nonempty, pairwise disjoint shells `lexShell κ H₀ k ⊆ internalOneExtPool κ H₀`,
    3. A **definable strict injection** `F : pow (omega V) ↪ pow (internalOneExtPool κ H₀)`
       (`F(X) = ⋃_{k ∈ X} lexShell κ H₀ k`), AND
    4. A **definable choiceless surjection** `G : internalOneExtPool κ H₀ ↠ omega V`! -/
theorem twoTargetOneExtendible_i3_lexShell_continuum_injection_and_omega_surjection
    {κ H₀ p₀ H₁ p₁ q c : V}
    (oκ : Ord κ) (oH₀ : Ord H₀) (oH₁ : Ord H₁) (hH₀H₁ : H₀ ∈ H₁)
    (ep₀ : ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀) (cp₀ : CriticalAt p₀ κ)
    (ep₁ : ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁) (cp₁ : CriticalAt p₁ κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    let J := lexJumpStage κ H₀
    let F := graph (pow (omega V)) (lexShellUnion κ H₀)
    let G := graph (internalOneExtPool κ H₀) (lexShellIndex κ H₀)
    IsFun J (omega V) (omega V) ∧
    app J ∅ = ∅ ∧
    (∀ k, k ∈ omega V → app J k ∈ app J (succ k)) ∧
    (∀ k, k ∈ omega V → lexShell κ H₀ k ≠ ∅) ∧
    (∀ k, k ∈ omega V → lexShell κ H₀ k ⊆ internalOneExtPool κ H₀) ∧
    (∀ k₁, k₁ ∈ omega V → ∀ k₂, k₂ ∈ omega V → k₁ ≠ k₂ →
      cap (lexShell κ H₀ k₁) (lexShell κ H₀ k₂) = ∅) ∧
    IsFun F (pow (omega V)) (pow (internalOneExtPool κ H₀)) ∧
    (∀ X, X ∈ pow (omega V) → ∀ Y, Y ∈ pow (omega V) → app F X = app F Y → X = Y) ∧
    Onto G (internalOneExtPool κ H₀) (omega V) := by
  have ⟨_, _, _, hno_stab⟩ :=
    twoTargetOneExtendible_i3_lexWitnessPool_inter_empty
      oκ oH₀ oH₁ hH₀H₁ ep₀ cp₀ ep₁ cp₁ eq cqc hcκ
  have hJ_in : ∀ k, k ∈ omega V → app (lexJumpStage κ H₀) k ∈ omega V := by
    apply omega_induction (fun k => app (lexJumpStage κ H₀) k ∈ omega V)
      (by unfold lexJumpStage lexJumpSet lexWitnessPool lexTree; definable)
    · rw [lexJumpStage_zero]; exact empty_mem_omega
    · intro k hk ih
      rw [lexJumpStage_succ hk]
      have hne := lexJumpSet_nonempty_of_no_stab hno_stab ih
      exact (mem_lexJumpSet.mp (first_mem ord_omega (fun _ h => (mem_lexJumpSet.mp h).1) hne)).1
  have hJ_fun : IsFun (lexJumpStage κ H₀) (omega V) (omega V) := by
    unfold lexJumpStage
    exact omegaRec_fun (by unfold lexJumpSet lexWitnessPool lexTree; definable) empty_mem_omega
      (fun m hm =>
        have hne := lexJumpSet_nonempty_of_no_stab hno_stab hm
        (mem_lexJumpSet.mp (first_mem ord_omega (fun _ h => (mem_lexJumpSet.mp h).1) hne)).1)
  have hJ_step : ∀ k, k ∈ omega V →
      app (lexJumpStage κ H₀) k ∈ app (lexJumpStage κ H₀) (succ k) ∧
      lexShell κ H₀ k ≠ ∅ := by
    intro k hk
    have ih := hJ_in k hk
    have hne := lexJumpSet_nonempty_of_no_stab hno_stab ih
    have hm := mem_lexJumpSet.mp (first_mem ord_omega (fun _ h => (mem_lexJumpSet.mp h).1) hne)
    rw [lexShell, lexJumpStage_succ hk]
    exact ⟨hm.2.1, hm.2.2⟩
  have hJ_mono : ∀ a, a ∈ omega V → ∀ b, b ∈ omega V → a ∈ b →
      app (lexJumpStage κ H₀) a ∈ app (lexJumpStage κ H₀) b := by
    intro a ha
    apply omega_induction (fun b => a ∈ b → app (lexJumpStage κ H₀) a ∈ app (lexJumpStage κ H₀) b)
      (by unfold lexJumpStage lexJumpSet lexWitnessPool lexTree; definable)
    · intro h; exact (not_mem_empty a h).elim
    · intro b hb ih hab
      rcases mem_succ.mp hab with hlt | rfl
      · exact (ord_of_mem_omega (hJ_in (succ b) (succ_mem_omega hb))).mem_trans
          (hJ_step b hb).1 (ih hlt)
      · exact (hJ_step a ha).1
  have hSh_sub : ∀ k, k ∈ omega V → lexShell κ H₀ k ⊆ internalOneExtPool κ H₀ := by
    intro k hk p hp
    exact lexWitnessPool_sub_zero _ (hJ_in k hk) p (mem_diff.mp hp).1
  have hsucc_sub : ∀ a, a ∈ omega V → ∀ b, b ∈ omega V → a ∈ b → succ a ⊆ b := by
    intro a ha b hb hab z hz
    rcases mem_succ.mp hz with hza | rfl
    · exact (ord_of_mem_omega hb).mem_trans hab hza
    · exact hab
  have hSh_disj : ∀ k₁, k₁ ∈ omega V → ∀ k₂, k₂ ∈ omega V → k₁ ≠ k₂ →
      cap (lexShell κ H₀ k₁) (lexShell κ H₀ k₂) = ∅ := by
    intro k₁ hk₁ k₂ hk₂ hne
    refine ext fun p => ⟨fun hp => ?_, fun hp => (not_mem_empty p hp).elim⟩
    obtain ⟨hp₁, hp₂⟩ := mem_cap.mp hp
    rcases (ord_of_mem_omega hk₁).trichotomy (ord_of_mem_omega hk₂) with hlt | heq | hgt
    · have hle : app (lexJumpStage κ H₀) (succ k₁) ⊆ app (lexJumpStage κ H₀) k₂ := by
        intro z hz
        rcases (ord_of_mem_omega (succ_mem_omega hk₁)).trichotomy (ord_of_mem_omega hk₂) with h1 | h1 | h1
        · exact (ord_of_mem_omega (hJ_in k₂ hk₂)).mem_trans (hJ_mono _ (succ_mem_omega hk₁) k₂ hk₂ h1) hz
        · exact (congrArg (app (lexJumpStage κ H₀)) h1) ▸ hz
        · exact (not_mem_self_164 k₂ (hsucc_sub k₁ hk₁ k₂ hk₂ hlt k₂ h1)).elim
      have hsub := lexWitnessPool_antitone (κ := κ) (H₀ := H₀) _ (hJ_in (succ k₁) (succ_mem_omega hk₁)) _ (hJ_in k₂ hk₂) hle
      exact ((mem_diff.mp hp₁).2 (hsub p (mem_diff.mp hp₂).1)).elim
    · exact (hne heq).elim
    · have hle : app (lexJumpStage κ H₀) (succ k₂) ⊆ app (lexJumpStage κ H₀) k₁ := by
        intro z hz
        rcases (ord_of_mem_omega (succ_mem_omega hk₂)).trichotomy (ord_of_mem_omega hk₁) with h1 | h1 | h1
        · exact (ord_of_mem_omega (hJ_in k₁ hk₁)).mem_trans (hJ_mono _ (succ_mem_omega hk₂) k₁ hk₁ h1) hz
        · exact (congrArg (app (lexJumpStage κ H₀)) h1) ▸ hz
        · exact (not_mem_self_164 k₁ (hsucc_sub k₂ hk₂ k₁ hk₁ hgt k₁ h1)).elim
      have hsub := lexWitnessPool_antitone (κ := κ) (H₀ := H₀) _ (hJ_in (succ k₂) (succ_mem_omega hk₂)) _ (hJ_in k₁ hk₁) hle
      exact ((mem_diff.mp hp₂).2 (hsub p (mem_diff.mp hp₁).1)).elim
  have dU : T₁ (lexShellUnion κ H₀) := by
    unfold lexShellUnion lexShell lexJumpStage lexJumpSet lexWitnessPool lexTree; definable
  have hF_fun : IsFun (graph (pow (omega V)) (lexShellUnion κ H₀)) (pow (omega V)) (pow (internalOneExtPool κ H₀)) := by
    refine isFun_graph dU fun X hX => mem_pow.mpr fun p hp => ?_
    obtain ⟨B, hB, hpB⟩ := mem_un.mp hp
    obtain ⟨k, hkX, rfl⟩ := (mem_repl (by unfold lexShell lexJumpStage lexJumpSet lexWitnessPool lexTree; definable)).mp hB
    exact hSh_sub k (mem_pow.mp hX k hkX) p hpB
  have hF_inj : ∀ X, X ∈ pow (omega V) → ∀ Y, Y ∈ pow (omega V) →
      app (graph (pow (omega V)) (lexShellUnion κ H₀)) X =
      app (graph (pow (omega V)) (lexShellUnion κ H₀)) Y → X = Y := by
    intro X hX Y hY heq
    rw [app_graph dU hX, app_graph dU hY] at heq
    refine ext fun k => ⟨fun hkX => ?_, fun hkY => ?_⟩
    · have hkω : k ∈ omega V := mem_pow.mp hX k hkX
      obtain ⟨p, hpk⟩ := ex_mem_of_ne_empty164 (hJ_step k hkω).2
      have hpU : p ∈ lexShellUnion κ H₀ X :=
        mem_un.mpr ⟨lexShell κ H₀ k, (mem_repl (by unfold lexShell lexJumpStage lexJumpSet lexWitnessPool lexTree; definable)).mpr ⟨k, hkX, rfl⟩, hpk⟩
      rw [heq] at hpU
      obtain ⟨B, hB, hpB⟩ := mem_un.mp hpU
      obtain ⟨k', hk'Y, rfl⟩ := (mem_repl (by unfold lexShell lexJumpStage lexJumpSet lexWitnessPool lexTree; definable)).mp hB
      have hk'ω : k' ∈ omega V := mem_pow.mp hY k' hk'Y
      by_cases hkk : k = k'
      · exact hkk ▸ hk'Y
      · exact (not_mem_empty p (hSh_disj k hkω k' hk'ω hkk ▸ mem_cap.mpr ⟨hpk, hpB⟩)).elim
    · have hkω : k ∈ omega V := mem_pow.mp hY k hkY
      obtain ⟨p, hpk⟩ := ex_mem_of_ne_empty164 (hJ_step k hkω).2
      have hpU : p ∈ lexShellUnion κ H₀ Y :=
        mem_un.mpr ⟨lexShell κ H₀ k, (mem_repl (by unfold lexShell lexJumpStage lexJumpSet lexWitnessPool lexTree; definable)).mpr ⟨k, hkY, rfl⟩, hpk⟩
      rw [← heq] at hpU
      obtain ⟨B, hB, hpB⟩ := mem_un.mp hpU
      obtain ⟨k', hk'X, rfl⟩ := (mem_repl (by unfold lexShell lexJumpStage lexJumpSet lexWitnessPool lexTree; definable)).mp hB
      have hk'ω : k' ∈ omega V := mem_pow.mp hX k' hk'X
      by_cases hkk : k = k'
      · exact hkk ▸ hk'X
      · exact (not_mem_empty p (hSh_disj k hkω k' hk'ω hkk ▸ mem_cap.mpr ⟨hpk, hpB⟩)).elim
  have dIdx : T₁ (lexShellIndex κ H₀) := lexShellIndex_df κ H₀
  have hG_onto : Onto (graph (internalOneExtPool κ H₀) (lexShellIndex κ H₀)) (internalOneExtPool κ H₀) (omega V) := by
    refine ⟨isFun_graph dIdx fun p _ => ?_, fun k hk => ?_⟩
    · unfold lexShellIndex
      let S := sep (omega V) (fun k => p ∈ lexShell κ H₀ k)
      by_cases hne : S ≠ ∅
      · rw [ifSet_pos hne]
        exact ((mem_sep (by unfold lexShell lexJumpStage lexJumpSet lexWitnessPool lexTree; definable)).mp
          (first_mem ord_omega (fun _ h => ((mem_sep (by unfold lexShell lexJumpStage lexJumpSet lexWitnessPool lexTree; definable)).mp h).1) hne)).1
      · rw [ifSet_neg hne]; exact empty_mem_omega
    · obtain ⟨p, hpk⟩ := ex_mem_of_ne_empty164 (hJ_step k hk).2
      have hp_pool : p ∈ internalOneExtPool κ H₀ := hSh_sub k hk p hpk
      refine ⟨p, hp_pool, ?_⟩
      rw [app_graph dIdx hp_pool]
      unfold lexShellIndex
      let S := sep (omega V) (fun j => p ∈ lexShell κ H₀ j)
      have hkS : k ∈ S := (mem_sep (by unfold lexShell lexJumpStage lexJumpSet lexWitnessPool lexTree; definable)).mpr ⟨hk, hpk⟩
      have hne : S ≠ ∅ := neEmpty_of_mem hkS
      rw [ifSet_pos hne]
      have hfm := (mem_sep (by unfold lexShell lexJumpStage lexJumpSet lexWitnessPool lexTree; definable)).mp
        (first_mem ord_omega (fun _ h => ((mem_sep (by unfold lexShell lexJumpStage lexJumpSet lexWitnessPool lexTree; definable)).mp h).1) hne)
      by_cases heq : first S = k
      · exact heq
      · exact (not_mem_empty p (hSh_disj (first S) hfm.1 k hk heq ▸ mem_cap.mpr ⟨hfm.2, hpk⟩)).elim
  exact ⟨hJ_fun, lexJumpStage_zero κ H₀, fun k hk => (hJ_step k hk).1,
    fun k hk => (hJ_step k hk).2, hSh_sub, hSh_disj, hF_fun, hF_inj, hG_onto⟩

end OneExtendibleAperiodicOrbitAndDedekindInfinitude
end

/-! ## Section 4: End-to-End First-Order `ModelsZFAxioms` Lifts -/

theorem ModelsZFAxioms.twoTargetOneExtendible_i3_full_elemEmb_orbit_dedekind_infinite
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ {κ H₀ p₀ H₁ p₁ q c : V},
      Ord κ → Ord H₀ → Ord H₁ → H₀ ∈ H₁ →
      ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀ → CriticalAt p₀ κ →
      ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁ → CriticalAt p₁ κ →
      Elementary (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ N, N ∈ omega V ∧
        let qN := selfLiftFixed κ q N
        let s := app p₁ qN
        let orb := iterOrdSeq s p₀
        IsFun s (vRank H₁) (vRank H₁) ∧
        app s (internalOneExtPool κ H₀) = internalOneExtPool κ H₀ ∧
        (∀ p, p ∈ internalOneExtPool κ H₀ → app s p ∈ internalOneExtPool κ H₀) ∧
        (∀ p, p ∈ internalOneExtPool κ H₀ → ∀ i, i ∈ omega V →
          app (oneExtSeed κ (app s p)) i = app s (app (oneExtSeed κ p) i)) ∧
        IsFun orb (omega V) (internalOneExtPool κ H₀) ∧
        (∀ m', m' ∈ omega V →
          ElemEmb (vRank (succ κ)) (vRank (succ H₀)) (app orb m') ∧
          CriticalAt (app orb m') κ) ∧
        (∀ m', m' ∈ omega V → ∀ n', n' ∈ omega V → m' ∈ n' → app orb m' ≠ app orb n') ∧
        (∀ m', m' ∈ omega V → ∀ n', n' ∈ omega V → app orb m' = app orb n' → m' = n') ∧
        (∀ m', m' ∈ omega V → ∃ i, i ∈ omega V ∧
          app (oneExtSeed κ (app orb m')) i ∈ app (oneExtSeed κ (app orb (succ m'))) i) := by
  letI := m.modelsZF.interface
  intro κ H₀ p₀ H₁ p₁ q c oκ oH₀ oH₁ hH₀H₁ ep₀ cp₀ ep₁ cp₁ eq cqc hcκ
  exact _root_.Bk.twoTargetOneExtendible_i3_full_elemEmb_orbit_dedekind_infinite
    oκ oH₀ oH₁ hH₀H₁ ep₀ cp₀ ep₁ cp₁ eq cqc hcκ

theorem ModelsZFAxioms.twoTargetOneExtendible_i3_lexShell_continuum_injection_and_omega_surjection
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ {κ H₀ p₀ H₁ p₁ q c : V},
      Ord κ → Ord H₀ → Ord H₁ → H₀ ∈ H₁ →
      ElemEmb (vRank (succ κ)) (vRank (succ H₀)) p₀ → CriticalAt p₀ κ →
      ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁ → CriticalAt p₁ κ →
      Elementary (vRank κ) q → CriticalAt q c → c ∈ κ →
      let J := lexJumpStage κ H₀
      let F := graph (pow (omega V)) (lexShellUnion κ H₀)
      let G := graph (internalOneExtPool κ H₀) (lexShellIndex κ H₀)
      IsFun J (omega V) (omega V) ∧
      app J ∅ = ∅ ∧
      (∀ k, k ∈ omega V → app J k ∈ app J (succ k)) ∧
      (∀ k, k ∈ omega V → lexShell κ H₀ k ≠ ∅) ∧
      (∀ k, k ∈ omega V → lexShell κ H₀ k ⊆ internalOneExtPool κ H₀) ∧
      (∀ k₁, k₁ ∈ omega V → ∀ k₂, k₂ ∈ omega V → k₁ ≠ k₂ →
        cap (lexShell κ H₀ k₁) (lexShell κ H₀ k₂) = ∅) ∧
      IsFun F (pow (omega V)) (pow (internalOneExtPool κ H₀)) ∧
      (∀ X, X ∈ pow (omega V) → ∀ Y, Y ∈ pow (omega V) → app F X = app F Y → X = Y) ∧
      Onto G (internalOneExtPool κ H₀) (omega V) := by
  letI := m.modelsZF.interface
  intro κ H₀ p₀ H₁ p₁ q c oκ oH₀ oH₁ hH₀H₁ ep₀ cp₀ ep₁ cp₁ eq cqc hcκ
  exact _root_.Bk.twoTargetOneExtendible_i3_lexShell_continuum_injection_and_omega_surjection
    oκ oH₀ oH₁ hH₀H₁ ep₀ cp₀ ep₁ cp₁ eq cqc hcκ

end Bk
