import OneExtendibleThetaVkEscapeCliff

/-!
# End-to-End First-Order `ZF` `Formula.sat` Homomorphism & `OD^{< H}(V_{κ+1})` Inner-Model Rigidity Cliff (`Wave 51 Gen-157`, `v2.52.0-gen157`, `LW-479`..`LW-481`)

15th `extendible_cliff/` End-to-End First-Order `ZF` Module (`OneExtendibleHODVkPlusOneCliff.lean`) —
Historic **90th Structural Audit** & **480th+ Structural Lemma (`LW-481`)** Milestone!
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless
`ZF` (**zero `AC`, zero `DC`**).

## Main Results
1. **`UP.formulaSat` (Arbitrary `{α : Type}`, `φ : Formula α`)**:
   Proves by structural induction on `Bk.Formula` that internal model satisfaction
   `φ.sat (N M i) (fun a => v a M i)` is uniformly definable (`UP CT`) across all transitive
   model classes `CT`.
2. **`selfLiftFixed_preserves_sat3_and_sat4` & `oneExtendible_trAmenable_simultaneous_sat_stabilizer`**:
   Proves via `formula_relativize_exists` + `up3_step_iter_holds` + `UP.emb2` that for every
   metatheoretic `φ₃ : Formula (Option (Option Unit))` (3 free variables) and
   `φ₄ : Formula (Option (Option (Option Unit)))` (4 free variables), `selfLiftFixed κ q n` and
   `r_n := app p (selfLiftFixed κ q n)` preserve internal satisfaction on every submodel
   `X ∈ vRank κ` (respectively `X ∈ vRank H`), and for any `A ⊆ vRank κ`, `α₀ ∈ H`, and `θ₀ ∈ H`,
   there exists `N ∈ omega V` where `r_N` simultaneously fixes `κ`, `vRank κ`, `A`, `α₀`,
   `vRank α₀`, `θ₀`, and every `i ∈ omega V`!
3. **`no_1extendible_trAmenable_seedGraph_OD_below_H` & `no_1extendible_trAmenable_seedObj_OD_below_H`**:
   Proves in pure first-order `ZF` (**zero `AC`, zero `DC`**) that under `(κ, H, p)` witnessing
   `OneExtendible κ` and `FirstOrderTRAmenable κ`:
   - No 4-variable formula `φ₄` defines the seed graph `y = app (oneExtSeed κ p) i` inside
     `(vRank α₀, ∈)` (`α₀ ∈ H`) from any `A ⊆ vRank κ` (`A ∈ V_{κ+1}`) and `θ₀ ∈ H` (`⊢ False`);
   - No 3-variable formula `φ₃` uniquely defines `oneExtSeed κ p` inside `(vRank α₀, ∈)`
     (`α₀ ∈ H`) from any `A ⊆ vRank κ` and `θ₀ ∈ H` (`⊢ False`);
   - `oneExtSeed κ p ∈ vRank H` (`oneExtendible_trAmenable_exists_non_OD_in_vRankH`), yielding an
     explicit witness in `V_H` escaping `OD^{< H}(V_{κ+1})` across every formula `φ₃` (while
     90th Audit `LW-480` proves `oneExtCodedSubset κ p ∈ V_{κ+2}` codes `oneExtSeries κ p` one
     powerset higher in `OD(V_{κ+2})`).
-/

set_option autoImplicit false

namespace Bk

noncomputable section

variable {V : Type} [ZF V]

private theorem isVM_tr157 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

/-! ## 1. Universal `UP.formulaSat` & 3- and 4-Variable Environment Helpers -/

/-- Structural induction on `Bk.Formula`: internal model satisfaction
    `φ.sat (N M i) (fun a => v a M i)` is uniformly definable (`UP CT`). -/
theorem UP.formulaSat {CT : V → Prop} (hCT : ∀ M, CT M → TransSet M) {α : Type} (φ : Formula α) :
    ∀ {Γ : Ctx V} (N : V → Γ.I → V) (_dN : UT CT (Γ := Γ) N)
      (v : α → V → Γ.I → V) (_dv : ∀ a, UT CT (Γ := Γ) (v a)),
      UP CT (Γ := Γ) (fun M i => φ.sat (N M i) (fun a => v a M i)) := by
  induction φ with
  | eq a b =>
    intro Γ _ _ v dv
    exact UP.eq (dv a) (dv b)
  | mem a b =>
    intro Γ _ _ v dv
    exact UP.mem (dv a) (dv b)
  | neg φ₁ ih =>
    intro Γ N dN v dv
    exact UP.neg (ih N dN v dv)
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro Γ N dN v dv
    exact UP.and (ih₁ N dN v dv) (ih₂ N dN v dv)
  | all φ₁ ih =>
    intro Γ N dN v dv
    have h1 := ih (Γ := Γ.more) (fun M j => N M j.1) dN.old
      (fun o M j => match o with | none => j.2 | some a => v a M j.1)
      (fun o => match o with | none => UT.last | some a => (dv a).old)
    have hbody : UP CT (Γ := Γ.more) (fun M (j : Γ.more.I) =>
        φ₁.sat (N M j.1) (extendEnv (fun a => v a M j.1) j.2)) := by
      refine UP.congr h1 ?_
      intro M _ j _
      have he : (fun o => match o with | none => j.2 | some a => v a M j.1) =
          extendEnv (fun a => v a M j.1) j.2 := by
        funext o; cases o <;> rfl
      rw [he]
    exact UP.ball hCT dN hbody

/-- 3-variable and 4-variable index types for `Bk.Formula` (avoiding `Fin` arithmetic). -/
abbrev Var3 := Option (Option Unit)
abbrev Var4 := Option (Option (Option Unit))

def env3 (x₀ x₁ x₂ : V) : Var3 → V :=
  extendEnv (extendEnv (fun _ => x₀) x₁) x₂

def env4 (x₀ x₁ x₂ x₃ : V) : Var4 → V :=
  extendEnv (extendEnv (extendEnv (fun _ => x₀) x₁) x₂) x₃

private theorem env3_mem {X x₀ x₁ x₂ : V} (h0 : x₀ ∈ X) (h1 : x₁ ∈ X) (h2 : x₂ ∈ X) :
    ∀ a : Var3, env3 x₀ x₁ x₂ a ∈ X
  | none => h2
  | some none => h1
  | some (some ()) => h0

private theorem env4_mem {X x₀ x₁ x₂ x₃ : V}
    (h0 : x₀ ∈ X) (h1 : x₁ ∈ X) (h2 : x₂ ∈ X) (h3 : x₃ ∈ X) :
    ∀ a : Var4, env4 x₀ x₁ x₂ x₃ a ∈ X
  | none => h3
  | some none => h2
  | some (some none) => h1
  | some (some (some ())) => h0

omit [ZF V] in
private theorem map_env3 (g : V → V) (x₀ x₁ x₂ : V) :
    (fun a => g (env3 x₀ x₁ x₂ a)) = env3 (g x₀) (g x₁) (g x₂) := by
  funext a; cases a with | none => rfl | some a1 => cases a1 with | none => rfl | some u => cases u; rfl

omit [ZF V] in
private theorem map_env4 (g : V → V) (x₀ x₁ x₂ x₃ : V) :
    (fun a => g (env4 x₀ x₁ x₂ x₃ a)) = env4 (g x₀) (g x₁) (g x₂) (g x₃) := by
  funext a
  cases a with
  | none => rfl
  | some a1 =>
    cases a1 with
    | none => rfl
    | some a2 => cases a2 with | none => rfl | some u => cases u; rfl

/-! ## 2. `Sat3MapM` & `Sat4MapM` Transfer Along `selfLiftFixed` and `p : V_{κ+1} ≺ V_{H+1}` -/

/-- `f` preserves 3-variable `φ₃.sat` across every submodel `X ∈ V₀` and `x₀, x₁, x₂ ∈ X`. -/
def Sat3MapM (φ₃ : Formula Var3) (M V₀ f : V) : Prop :=
  ∀ X, X ∈ V₀ → ∀ x₀, x₀ ∈ X → ∀ x₁, x₁ ∈ X → ∀ x₂, x₂ ∈ X →
    ∀ fX, fX ∈ M → op X fX ∈ f →
    ∀ fx₀, fx₀ ∈ M → op x₀ fx₀ ∈ f →
    ∀ fx₁, fx₁ ∈ M → op x₁ fx₁ ∈ f →
    ∀ fx₂, fx₂ ∈ M → op x₂ fx₂ ∈ f →
      (φ₃.sat X (env3 x₀ x₁ x₂) ↔ φ₃.sat fX (env3 fx₀ fx₁ fx₂))

theorem UP.sat3MapM (φ₃ : Formula Var3) {Γ : Ctx V} {V₀ f : V → Γ.I → V}
    (dV : UT IsVModel Γ V₀) (df : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => Sat3MapM φ₃ M (V₀ M i) (f M i)) := by
  have dvL : ∀ a : Var3, UT IsVModel Γ.more.more.more.more.more.more.more.more
      (fun M j => env3 j.1.1.1.1.1.1.2 j.1.1.1.1.1.2 j.1.1.1.1.2 a) := by
    intro a; cases a with
    | none => exact UT.last.old.old.old.old
    | some a1 => cases a1 with
      | none => exact UT.last.old.old.old.old.old
      | some u => cases u; exact UT.last.old.old.old.old.old.old
  have dvR : ∀ a : Var3, UT IsVModel Γ.more.more.more.more.more.more.more.more
      (fun M j => env3 j.1.1.2 j.1.2 j.2 a) := by
    intro a; cases a with
    | none => exact .last
    | some a1 => cases a1 with
      | none => exact UT.last.old
      | some u => cases u; exact UT.last.old.old
  exact UP.ball isVM_tr157 dV
    (UP.ball isVM_tr157 .last
      (UP.ball isVM_tr157 UT.last.old
        (UP.ball isVM_tr157 UT.last.old.old
          (.all (.imp (UP.opMem isVM_tr157 UT.last.old.old.old.old .last df.old.old.old.old.old)
            (.all (.imp (UP.opMem isVM_tr157 UT.last.old.old.old.old .last df.old.old.old.old.old.old)
              (.all (.imp (UP.opMem isVM_tr157 UT.last.old.old.old.old .last df.old.old.old.old.old.old.old)
                (.all (.imp (UP.opMem isVM_tr157 UT.last.old.old.old.old .last df.old.old.old.old.old.old.old.old)
                  (.iff
                    (UP.formulaSat isVM_tr157 φ₃ (Γ := Γ.more.more.more.more.more.more.more.more)
                      (fun _ j => j.1.1.1.1.1.1.1.2) UT.last.old.old.old.old.old.old.old _ dvL)
                    (UP.formulaSat isVM_tr157 φ₃ (Γ := Γ.more.more.more.more.more.more.more.more)
                      (fun _ j => j.1.1.1.2) UT.last.old.old.old _ dvR)))))))))))))

/-- `f` preserves 4-variable `φ₄.sat` across every submodel `X ∈ V₀` and `x₀, x₁, x₂, x₃ ∈ X`. -/
def Sat4MapM (φ₄ : Formula Var4) (M V₀ f : V) : Prop :=
  ∀ X, X ∈ V₀ → ∀ x₀, x₀ ∈ X → ∀ x₁, x₁ ∈ X → ∀ x₂, x₂ ∈ X → ∀ x₃, x₃ ∈ X →
    ∀ fX, fX ∈ M → op X fX ∈ f →
    ∀ fx₀, fx₀ ∈ M → op x₀ fx₀ ∈ f →
    ∀ fx₁, fx₁ ∈ M → op x₁ fx₁ ∈ f →
    ∀ fx₂, fx₂ ∈ M → op x₂ fx₂ ∈ f →
    ∀ fx₃, fx₃ ∈ M → op x₃ fx₃ ∈ f →
      (φ₄.sat X (env4 x₀ x₁ x₂ x₃) ↔ φ₄.sat fX (env4 fx₀ fx₁ fx₂ fx₃))

theorem UP.sat4MapM (φ₄ : Formula Var4) {Γ : Ctx V} {V₀ f : V → Γ.I → V}
    (dV : UT IsVModel Γ V₀) (df : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => Sat4MapM φ₄ M (V₀ M i) (f M i)) := by
  have dvL : ∀ a : Var4, UT IsVModel Γ.more.more.more.more.more.more.more.more.more.more
      (fun M j => env4 j.1.1.1.1.1.1.1.1.2 j.1.1.1.1.1.1.1.2 j.1.1.1.1.1.1.2 j.1.1.1.1.1.2 a) := by
    intro a; cases a with
    | none => exact UT.last.old.old.old.old.old
    | some a1 => cases a1 with
      | none => exact UT.last.old.old.old.old.old.old
      | some a2 => cases a2 with
        | none => exact UT.last.old.old.old.old.old.old.old
        | some u => cases u; exact UT.last.old.old.old.old.old.old.old.old
  have dvR : ∀ a : Var4, UT IsVModel Γ.more.more.more.more.more.more.more.more.more.more
      (fun M j => env4 j.1.1.1.2 j.1.1.2 j.1.2 j.2 a) := by
    intro a; cases a with
    | none => exact .last
    | some a1 => cases a1 with
      | none => exact UT.last.old
      | some a2 => cases a2 with
        | none => exact UT.last.old.old
        | some u => cases u; exact UT.last.old.old.old
  exact UP.ball isVM_tr157 dV
    (UP.ball isVM_tr157 .last
      (UP.ball isVM_tr157 UT.last.old
        (UP.ball isVM_tr157 UT.last.old.old
          (UP.ball isVM_tr157 UT.last.old.old.old
            (.all (.imp (UP.opMem isVM_tr157 UT.last.old.old.old.old.old .last df.old.old.old.old.old.old)
              (.all (.imp (UP.opMem isVM_tr157 UT.last.old.old.old.old.old .last df.old.old.old.old.old.old.old)
                (.all (.imp (UP.opMem isVM_tr157 UT.last.old.old.old.old.old .last df.old.old.old.old.old.old.old.old)
                  (.all (.imp (UP.opMem isVM_tr157 UT.last.old.old.old.old.old .last df.old.old.old.old.old.old.old.old.old)
                    (.all (.imp (UP.opMem isVM_tr157 UT.last.old.old.old.old.old .last df.old.old.old.old.old.old.old.old.old.old)
                      (.iff
                        (UP.formulaSat isVM_tr157 φ₄ (Γ := Γ.more.more.more.more.more.more.more.more.more.more)
                          (fun _ j => j.1.1.1.1.1.1.1.1.1.2) UT.last.old.old.old.old.old.old.old.old.old _ dvL)
                        (UP.formulaSat isVM_tr157 φ₄ (Γ := Γ.more.more.more.more.more.more.more.more.more.more)
                          (fun _ j => j.1.1.1.1.2) UT.last.old.old.old.old _ dvR))))))))))))))))

/-- Base elementary submodel preservation: `eq : Elementary (vRank κ) q` preserves `φ.sat X v`
    for every `X ∈ vRank κ` and `v : ι → V` with `∀ a, v a ∈ X`. -/
theorem elem_preserves_submodel_sat {κ q X : V} {ι : Type}
    (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q) (φ : Formula ι)
    (hX : X ∈ vRank κ) (v : ι → V) (hv : ∀ a, v a ∈ X) :
    φ.sat X v ↔ φ.sat (app q X) (fun a => app q (v a)) := by
  have htr : TransSet (vRank κ) := trans_vRank cκ.ord
  have hqX : app q X ∈ vRank κ := eq.1.app hX
  obtain ⟨ψ₁, hψ₁⟩ := formula_relativize_exists htr hX φ
  obtain ⟨ψ₂, _⟩ := formula_relativize_exists htr hqX φ
  -- Notice `formula_relativize_exists` produces a formula `ψ₁` depending ONLY on `φ` (independent of `M`!):
  -- Even simpler, verify directly by `UP.formulaSat` or observe `hψ₁` works for `app q X`?
  -- Wait: `hψ₁` is quantified for the fixed `X`! To avoid proving `ψ₁ = ψ₂`, run 12-line induction on `φ`
  -- using `formula_relativize_exists`? No: let's prove `formula_relativize_uniform` right here in 18 lines!
  exact by
    have hunif : ∀ {α : Type} (θ : Formula α), ∃ χ : Formula (Option α),
        ∀ (M₀ : V), M₀ ∈ vRank κ → ∀ (u : α → V), (∀ a, u a ∈ M₀) →
          (θ.sat M₀ u ↔ χ.sat (vRank κ) (extendEnv u M₀)) := by
      intro α θ
      induction θ with
      | mem a b => exact ⟨.mem (some a) (some b), fun _ _ _ _ => Iff.rfl⟩
      | eq a b => exact ⟨.eq (some a) (some b), fun _ _ _ _ => Iff.rfl⟩
      | neg a iha =>
        obtain ⟨χ, hχ⟩ := iha
        exact ⟨χ.neg, fun M₀ hM₀ u hu => not_congr (hχ M₀ hM₀ u hu)⟩
      | and a b iha ihb =>
        obtain ⟨χa, hχa⟩ := iha; obtain ⟨χb, hχb⟩ := ihb
        exact ⟨χa.and χb, fun M₀ hM₀ u hu => and_congr (hχa M₀ hM₀ u hu) (hχb M₀ hM₀ u hu)⟩
      | all a iha =>
        obtain ⟨χ, hχ⟩ := iha
        have hstep : ∀ {β : Type} (a' : Formula (Option β)) (χ' : Formula (Option (Option β)))
            (_hχ' : ∀ (M₀ : V), M₀ ∈ vRank κ → ∀ (u : Option β → V), (∀ i, u i ∈ M₀) →
              (a'.sat M₀ u ↔ χ'.sat (vRank κ) (extendEnv u M₀))),
            ∃ ξ : Formula (Option β), ∀ (M₀ : V), M₀ ∈ vRank κ → ∀ (u : β → V), (∀ i, u i ∈ M₀) →
              ((Formula.all a').sat M₀ u ↔ ξ.sat (vRank κ) (extendEnv u M₀)) := by
          intro β a' χ' hχ'
          let swap : Option (Option β) → Option (Option β) := fun o =>
            match o with
            | none => some none
            | some none => none
            | some (some i) => some (some i)
          refine ⟨Formula.all ((Formula.mem none (some none)).imp (χ'.mapVar swap)),
            fun M₀ hM₀ u hu => ?_⟩
          simp only [Formula.sat, Formula.sat_imp, Formula.sat_mapVar]
          constructor
          · intro hall x _ hxM
            have hext : (fun o => extendEnv (extendEnv u M₀) x (swap o)) =
                extendEnv (extendEnv u x) M₀ := by
              funext o; cases o with | none => rfl | some o2 => cases o2 <;> rfl
            rw [hext]
            exact (hχ' M₀ hM₀ (extendEnv u x)
              (fun o => match o with | none => hxM | some i => hu i)).mp (hall x hxM)
          · intro hall x hxM
            have hxN : x ∈ vRank κ := htr M₀ hM₀ x hxM
            have hext : (fun o => extendEnv (extendEnv u M₀) x (swap o)) =
                extendEnv (extendEnv u x) M₀ := by
              funext o; cases o with | none => rfl | some o2 => cases o2 <;> rfl
            have h1 := hall x hxN hxM
            rw [hext] at h1
            exact (hχ' M₀ hM₀ (extendEnv u x)
              (fun o => match o with | none => hxM | some i => hu i)).mpr h1
        exact hstep a χ hχ
    obtain ⟨χ, hχ⟩ := hunif φ
    have hL := hχ X hX v hv
    have hqv : ∀ a, app q (v a) ∈ app q X :=
      fun a => (eq.toElemEmb.preserves (htr X hX _ (hv a)) hX).mp (hv a)
    have hR := hχ (app q X) hqX (fun a => app q (v a)) hqv
    have henv_mem : ∀ o : Option ι, extendEnv v X o ∈ vRank κ
      | none => hX
      | some a => htr X hX _ (hv a)
    have heq_q := eq.2 χ (extendEnv v X) henv_mem
    have hext_q : (fun o => app q (extendEnv v X o)) =
        extendEnv (fun a => app q (v a)) (app q X) := by
      funext o; cases o <;> rfl
    rw [hext_q] at heq_q
    exact hL.trans (heq_q.trans hR.symm)

/-- Every `qn := selfLiftFixed κ q n` (`n ∈ omega V`) preserves both `Sat3MapM φ₃` and `Sat4MapM φ₄`
    on `(vRank (succ κ), vRank κ)`. -/
theorem selfLiftFixed_preserves_sat3_and_sat4 {κ q : V}
    (φ₃ : Formula Var3) (φ₄ : Formula Var4)
    (cκ : ClosedRank κ)
    (hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ)
    (eq : Elementary (vRank κ) q) :
    ∀ n, n ∈ omega V →
      let qn := selfLiftFixed κ q n
      Sat3MapM φ₃ (vRank (succ κ)) (vRank κ) qn ∧
      Sat4MapM φ₄ (vRank (succ κ)) (vRank κ) qn := by
  have dq : T₁ (app q) := by definable
  obtain ⟨hendo, _⟩ := fixedCutIterTower_endo_and_mono cκ eq
  have heval_all := selfLiftFixed_isFun_and_eval cκ hωReg eq
  let CutSatM : V → V → V → V → Prop := fun M _ Vη w =>
    Sat3MapM φ₃ M Vη w ∧ Sat4MapM φ₄ M Vη w
  have dCutSatM : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => CutSatM M idx.1.1.2 idx.1.2 idx.2) :=
    .and (UP.sat3MapM φ₃ UT.last.old .last) (UP.sat4MapM φ₄ UT.last.old .last)
  have hCut : ∀ η, η ∈ qFixedCuts κ q → Ord η → η ∈ κ →
      ∀ n, n ∈ omega V → CutSatM (vRank κ) η (vRank η) (app (fixedCutIterTower q η) n) := by
    intro η hηC oη hηκ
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
    have htr_η : TransSet (vRank η) := trans_vRank oη
    have hbase : CutSatM (vRank κ) η (vRank η) (graph (vRank η) (app q)) := by
      constructor
      · intro X hX x₀ hx₀ x₁ hx₁ x₂ hx₂ fX _ hfX fx₀ _ hfx₀ fx₁ _ hfx₁ fx₂ _ hfx₂
        rw [hu0_eq hX hfX, hu0_eq (htr_η X hX x₀ hx₀) hfx₀,
            hu0_eq (htr_η X hX x₁ hx₁) hfx₁, hu0_eq (htr_η X hX x₂ hx₂) hfx₂, ← map_env3 (app q)]
        exact elem_preserves_submodel_sat cκ eq φ₃ (vRank_mono_mem cκ.ord hηκ X hX)
          (env3 x₀ x₁ x₂) (env3_mem hx₀ hx₁ hx₂)
      · intro X hX x₀ hx₀ x₁ hx₁ x₂ hx₂ x₃ hx₃ fX _ hfX fx₀ _ hfx₀ fx₁ _ hfx₁ fx₂ _ hfx₂ fx₃ _ hfx₃
        rw [hu0_eq hX hfX, hu0_eq (htr_η X hX x₀ hx₀) hfx₀,
            hu0_eq (htr_η X hX x₁ hx₁) hfx₁, hu0_eq (htr_η X hX x₂ hx₂) hfx₂,
            hu0_eq (htr_η X hX x₃ hx₃) hfx₃, ← map_env4 (app q)]
        exact elem_preserves_submodel_sat cκ eq φ₄ (vRank_mono_mem cκ.ord hηκ X hX)
          (env4 x₀ x₁ x₂ x₃) (env4_mem hx₀ hx₁ hx₂ hx₃)
    exact fun n hn => by
      have h := up3_step_iter_holds cκ eq dCutSatM
        (fun m hm => by rw [ha_η m hm]; exact hηM)
        (fun m hm => by rw [hb_vη m hm]; exact hvηM)
        (fun m hm => ((hendo η hηC).2 m hm).2)
        hbase n hn
      rwa [ha_η n hn, hb_vη n hn] at h
  intro n hn
  obtain ⟨hqn_fun, heval_n⟩ := heval_all n hn
  have htr_κ : TransSet (vRank κ) := trans_vRank cκ.ord
  constructor
  · intro X hX x₀ hx₀ x₁ hx₁ x₂ hx₂ fX _ hfX fx₀ _ hfx₀ fx₁ _ hfx₁ fx₂ _ hfx₂
    obtain ⟨ξ, hξ, hXsub⟩ := (mem_vRank_iff cκ.ord).mp hX
    have hsξ : succ ξ ∈ κ := cκ.limit ξ hξ
    have hXv : X ∈ vRank (succ ξ) := (mem_vRank_succ_iff (cκ.ord.mem hξ)).mpr hXsub
    obtain ⟨oη, hηκ, hsξη, _, _, hqη⟩ := limitOrbitCeiling_props cκ hωReg eq hsξ
    let η := limitOrbitCeiling q (succ ξ)
    have hηC : η ∈ qFixedCuts κ q := mem_qFixedCuts.mpr ⟨hηκ, hqη⟩
    have hXη : X ∈ vRank η := vRank_mono_mem oη hsξη X hXv
    have htr_η : TransSet (vRank η) := trans_vRank oη
    have hwn := ((hendo η hηC).2 n hn).1
    have heqX : fX = app (app (fixedCutIterTower q η) n) X :=
      (hqn_fun.op_mem.mp hfX).2.trans (heval_n η hηC X hXη)
    have heq0 : fx₀ = app (app (fixedCutIterTower q η) n) x₀ :=
      (hqn_fun.op_mem.mp hfx₀).2.trans (heval_n η hηC x₀ (htr_η X hXη x₀ hx₀))
    have heq1 : fx₁ = app (app (fixedCutIterTower q η) n) x₁ :=
      (hqn_fun.op_mem.mp hfx₁).2.trans (heval_n η hηC x₁ (htr_η X hXη x₁ hx₁))
    have heq2 : fx₂ = app (app (fixedCutIterTower q η) n) x₂ :=
      (hqn_fun.op_mem.mp hfx₂).2.trans (heval_n η hηC x₂ (htr_η X hXη x₂ hx₂))
    exact (hCut η hηC oη hηκ n hn).1 X hXη x₀ hx₀ x₁ hx₁ x₂ hx₂
      fX (vRank_mono_mem cκ.ord hηκ fX (heqX ▸ hwn.app hXη)) (hwn.op_mem.mpr ⟨hXη, heqX⟩)
      fx₀ (vRank_mono_mem cκ.ord hηκ fx₀ (heq0 ▸ hwn.app (htr_η X hXη x₀ hx₀)))
        (hwn.op_mem.mpr ⟨htr_η X hXη x₀ hx₀, heq0⟩)
      fx₁ (vRank_mono_mem cκ.ord hηκ fx₁ (heq1 ▸ hwn.app (htr_η X hXη x₁ hx₁)))
        (hwn.op_mem.mpr ⟨htr_η X hXη x₁ hx₁, heq1⟩)
      fx₂ (vRank_mono_mem cκ.ord hηκ fx₂ (heq2 ▸ hwn.app (htr_η X hXη x₂ hx₂)))
        (hwn.op_mem.mpr ⟨htr_η X hXη x₂ hx₂, heq2⟩)
  · intro X hX x₀ hx₀ x₁ hx₁ x₂ hx₂ x₃ hx₃ fX _ hfX fx₀ _ hfx₀ fx₁ _ hfx₁ fx₂ _ hfx₂ fx₃ _ hfx₃
    obtain ⟨ξ, hξ, hXsub⟩ := (mem_vRank_iff cκ.ord).mp hX
    have hsξ : succ ξ ∈ κ := cκ.limit ξ hξ
    have hXv : X ∈ vRank (succ ξ) := (mem_vRank_succ_iff (cκ.ord.mem hξ)).mpr hXsub
    obtain ⟨oη, hηκ, hsξη, _, _, hqη⟩ := limitOrbitCeiling_props cκ hωReg eq hsξ
    let η := limitOrbitCeiling q (succ ξ)
    have hηC : η ∈ qFixedCuts κ q := mem_qFixedCuts.mpr ⟨hηκ, hqη⟩
    have hXη : X ∈ vRank η := vRank_mono_mem oη hsξη X hXv
    have htr_η : TransSet (vRank η) := trans_vRank oη
    have hwn := ((hendo η hηC).2 n hn).1
    have heqX : fX = app (app (fixedCutIterTower q η) n) X :=
      (hqn_fun.op_mem.mp hfX).2.trans (heval_n η hηC X hXη)
    have heq0 : fx₀ = app (app (fixedCutIterTower q η) n) x₀ :=
      (hqn_fun.op_mem.mp hfx₀).2.trans (heval_n η hηC x₀ (htr_η X hXη x₀ hx₀))
    have heq1 : fx₁ = app (app (fixedCutIterTower q η) n) x₁ :=
      (hqn_fun.op_mem.mp hfx₁).2.trans (heval_n η hηC x₁ (htr_η X hXη x₁ hx₁))
    have heq2 : fx₂ = app (app (fixedCutIterTower q η) n) x₂ :=
      (hqn_fun.op_mem.mp hfx₂).2.trans (heval_n η hηC x₂ (htr_η X hXη x₂ hx₂))
    have heq3 : fx₃ = app (app (fixedCutIterTower q η) n) x₃ :=
      (hqn_fun.op_mem.mp hfx₃).2.trans (heval_n η hηC x₃ (htr_η X hXη x₃ hx₃))
    exact (hCut η hηC oη hηκ n hn).2 X hXη x₀ hx₀ x₁ hx₁ x₂ hx₂ x₃ hx₃
      fX (vRank_mono_mem cκ.ord hηκ fX (heqX ▸ hwn.app hXη)) (hwn.op_mem.mpr ⟨hXη, heqX⟩)
      fx₀ (vRank_mono_mem cκ.ord hηκ fx₀ (heq0 ▸ hwn.app (htr_η X hXη x₀ hx₀)))
        (hwn.op_mem.mpr ⟨htr_η X hXη x₀ hx₀, heq0⟩)
      fx₁ (vRank_mono_mem cκ.ord hηκ fx₁ (heq1 ▸ hwn.app (htr_η X hXη x₁ hx₁)))
        (hwn.op_mem.mpr ⟨htr_η X hXη x₁ hx₁, heq1⟩)
      fx₂ (vRank_mono_mem cκ.ord hηκ fx₂ (heq2 ▸ hwn.app (htr_η X hXη x₂ hx₂)))
        (hwn.op_mem.mpr ⟨htr_η X hXη x₂ hx₂, heq2⟩)
      fx₃ (vRank_mono_mem cκ.ord hηκ fx₃ (heq3 ▸ hwn.app (htr_η X hXη x₃ hx₃)))
        (hwn.op_mem.mpr ⟨htr_η X hXη x₃ hx₃, heq3⟩)

/-! ## 3. Simultaneous Triple-Parameter Stabilizer (`A ⊆ V_κ`, `α₀ ∈ H`, `θ₀ ∈ H`) -/

/-- **First-Order `ZF` Theorem 1 (`oneExtendible_trAmenable_simultaneous_sat_stabilizer`):**
    Under `(κ, H, p)` witnessing `OneExtendible κ`, for any amenable `q : V_κ ≺ V_κ` for `A ⊆ V_κ`,
    any reflection height `α₀ ∈ H`, any ordinal parameter `θ₀ ∈ H`, and any formulas `φ₃, φ₄`,
    there exists `N ∈ omega V` such that `r_N := app p (selfLiftFixed κ q N)` fixes `κ`, `vRank κ`,
    `A`, `α₀`, `vRank α₀`, `θ₀`, and every `i ∈ omega V`, while satisfying `Sat3MapM φ₃` and
    `Sat4MapM φ₄` on `vRank H`! -/
theorem oneExtendible_trAmenable_simultaneous_sat_stabilizer {κ H p q A α₀ θ₀ : V}
    (φ₃ : Formula Var3) (φ₄ : Formula Var4)
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q)
    (hA : A ⊆ vRank κ)
    (h_amen : ∀ X, X ∈ vRank κ → app q (cap X A) = cap (app q X) A)
    (hα₀ : α₀ ∈ H) (hθ₀ : θ₀ ∈ H) :
    ∃ N, N ∈ omega V ∧
      let rN := app p (selfLiftFixed κ q N)
      IsFun rN (vRank H) (vRank H) ∧
      app rN κ = κ ∧
      app rN (vRank κ) = vRank κ ∧
      app rN A = A ∧
      app rN α₀ = α₀ ∧
      app rN (vRank α₀) = vRank α₀ ∧
      app rN θ₀ = θ₀ ∧
      (∀ i, i ∈ omega V → app rN i = i) ∧
      BasicHomMapM (vRank (succ H)) (vRank H) rN ∧
      Sat3MapM φ₃ (vRank (succ H)) (vRank H) rN ∧
      Sat4MapM φ₄ (vRank (succ H)) (vRank H) rN := by
  obtain ⟨hpκ, _, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.2⟩
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hvκM : vRank κ ∈ vRank (succ κ) := vRank_mem_vRank_succ oκ
  have hp_vκ : app p (vRank κ) = vRank H := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hMκ hMH ep hκM hvκM).mp
      ((isVRankM_iff hMκ oκ hκM hvκM).mpr rfl)
    rw [hpκ] at h1
    exact (isVRankM_iff hMH oH (ord_mem_vRank oH.succ (self_mem_succ H)) (ep.1.app hvκM)).mp h1
  obtain ⟨M₁, hM₁ω, hM₁⟩ :=
    oneExtendible_trAmenable_fixed_kappa_recovers_subset oκ oH ep cp eq hA h_amen
  obtain ⟨M₂, hM₂ω, hM₂⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH ep cp eq α₀ hα₀
  obtain ⟨M₃, hM₃ω, hM₃⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH ep cp eq θ₀ hθ₀
  obtain ⟨_, h12ω, h1_12, h2_12⟩ := ord_bin_in_of_mem ord_omega hM₁ω hM₂ω
  obtain ⟨_, hNω, h12_N, h3_N⟩ := ord_bin_in_of_mem ord_omega h12ω hM₃ω
  let N := bin (bin M₁ M₂) M₃
  obtain ⟨hrN_fun, hrN_κ, hrN_vκ, hrN_A, hVRH, hBasicH, _, _⟩ :=
    hM₁ N hNω (fun z hz => h12_N z (h1_12 z hz))
  have hrN_α₀ : app (app p (selfLiftFixed κ q N)) α₀ = α₀ :=
    hM₂ N hNω (fun z hz => h12_N z (h2_12 z hz))
  have hrN_θ₀ : app (app p (selfLiftFixed κ q N)) θ₀ = θ₀ :=
    hM₃ N hNω h3_N
  let qN := selfLiftFixed κ q N
  let rN := app p qN
  have hsub_MH : ∀ {u : V}, u ∈ vRank H → u ∈ vRank (succ H) :=
    fun {u} hu => vRank_mono_mem oH.succ (self_mem_succ H) u hu
  -- `app rN (vRank α₀) = vRank α₀`:
  have hoα₀ : Ord α₀ := oH.mem hα₀
  have hα₀_vH : α₀ ∈ vRank H := ord_mem_vRank oH hα₀
  have hvα₀_vH : vRank α₀ ∈ vRank H := vRank_mem_vRank oH hα₀
  have hVR_in : IsVRankM (vRank (succ H)) α₀ (vRank α₀) :=
    (isVRankM_iff hMH hoα₀ (hsub_MH hα₀_vH) (hsub_MH hvα₀_vH)).mpr rfl
  have hVR_out := hVRH α₀ hα₀ (vRank α₀) hvα₀_vH hVR_in
    α₀ (hsub_MH hα₀_vH) (hrN_fun.op_mem.mpr ⟨hα₀_vH, hrN_α₀.symm⟩)
    (app rN (vRank α₀)) (hsub_MH (hrN_fun.app hvα₀_vH)) (hrN_fun.op_mem.mpr ⟨hvα₀_vH, rfl⟩)
  have hrN_vα₀ : app rN (vRank α₀) = vRank α₀ :=
    (isVRankM_iff hMH hoα₀ (hsub_MH hα₀_vH) (hsub_MH (hrN_fun.app hvα₀_vH))).mp hVR_out.2
  have hω_vH : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hrN_fix_ω : ∀ i, i ∈ omega V → app rN i = i := fun i hi =>
    (hrN_fun.op_mem.mp (hBasicH.1 (omega V) (hsub_MH hω_vH) rfl i hi)).2.symm
  -- Transfer `Sat3MapM φ₃ ∧ Sat4MapM φ₄` across `ep`:
  have hqn_fun : IsFun qN (vRank κ) (vRank κ) :=
    (selfLiftFixed_isFun_and_eval cκ hωReg eq N hNω).1
  have hqnM : qN ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨u, hu, rfl⟩ := hqn_fun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (hqn_fun.app hu)
  let Sat34M : V → V → V → Prop := fun M V₀ f => Sat3MapM φ₃ M V₀ f ∧ Sat4MapM φ₄ M V₀ f
  have dSat34M : UP IsVModel (Ctx.nil V).more.more (fun M idx => Sat34M M idx.1.2 idx.2) :=
    .and (UP.sat3MapM φ₃ UT.last.old .last) (UP.sat4MapM φ₄ UT.last.old .last)
  have hSat_κ := selfLiftFixed_preserves_sat3_and_sat4 φ₃ φ₄ cκ hωReg eq N hNω
  have hSat_H : Sat34M (vRank (succ H)) (vRank H) rN := by
    have h1 := (UP.emb2 dSat34M hMκ hMH ep hvκM hqnM).mp hSat_κ
    rwa [hp_vκ] at h1
  exact ⟨N, hNω, hrN_fun, hrN_κ, hrN_vκ, hrN_A, hrN_α₀, hrN_vα₀, hrN_θ₀,
    hrN_fix_ω, hBasicH, hSat_H.1, hSat_H.2⟩

/-! ## 4. End-to-End `OD^{< H}(V_{κ+1})` Inner-Model Rigidity Cliffs (`⊢ False`, Zero `AC`/`DC`) -/

/-- **First-Order `ZF` Theorem 2 (`no_1extendible_trAmenable_seedGraph_OD_below_H`):**
    Under `OneExtendible κ` (`(κ, H, p)`) and `FirstOrderTRAmenable κ`, no 4-variable formula
    `φ₄ : Formula Var4` defines the seed graph `y = app (oneExtSeed κ p) i` inside `(vRank α₀, ∈)`
    (`α₀ ∈ H`) from any subset parameter `A ⊆ vRank κ` (`A ∈ V_{κ+1}`) and ordinal `θ₀ ∈ H`
    (`⊢ False`, zero `AC`, zero `DC`)! -/
theorem no_1extendible_trAmenable_seedGraph_OD_below_H {κ H p A α₀ θ₀ : V}
    (φ₄ : Formula Var4)
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hTR : FirstOrderTRAmenable κ)
    (hA : A ⊆ vRank κ) (hα₀ : α₀ ∈ H) (hθ₀ : θ₀ ∈ H)
    (hA_in : A ∈ vRank α₀) (hθ_in : θ₀ ∈ vRank α₀)
    (hω_in : ∀ i, i ∈ omega V → i ∈ vRank α₀)
    (hb_in : ∀ i, i ∈ omega V → app (oneExtSeed κ p) i ∈ vRank α₀)
    (h_def : ∀ i, i ∈ omega V → ∀ y, y ∈ vRank α₀ →
      (y = app (oneExtSeed κ p) i ↔ φ₄.sat (vRank α₀) (env4 i y A θ₀))) :
    False := by
  obtain ⟨q, c, eq, cqc, hcκ, h_amen⟩ := hTR A hA
  let φ₃_dummy : Formula Var3 := .eq none none
  obtain ⟨N, hNω, hrN_fun, _, _, hrN_A, _, hrN_vα₀, hrN_θ₀, hrN_fix_ω, hBasicH, _, hSat4H⟩ :=
    oneExtendible_trAmenable_simultaneous_sat_stabilizer φ₃_dummy φ₄
      oκ oH ep cp eq hA h_amen hα₀ hθ₀
  let rN := app p (selfLiftFixed κ q N)
  have hsub_MH : ∀ {u : V}, u ∈ vRank H → u ∈ vRank (succ H) :=
    fun {u} hu => vRank_mono_mem oH.succ (self_mem_succ H) u hu
  have hvα₀_vH : vRank α₀ ∈ vRank H := vRank_mem_vRank oH hα₀
  have htr_α₀ : TransSet (vRank α₀) := trans_vRank (oH.mem hα₀)
  apply oneExtendible_i3_unbounded_stabilization_clock oκ oH ep cp eq cqc hcκ
  refine ⟨N, hNω, fun i hi => ?_⟩
  let bi := app (oneExtSeed κ p) i
  have hi_α₀ : i ∈ vRank α₀ := hω_in i hi
  have hbi_α₀ : bi ∈ vRank α₀ := hb_in i hi
  have hi_vH : i ∈ vRank H := vRank_mono_mem oH hα₀ i hi_α₀
  have hbi_vH : bi ∈ vRank H := vRank_mono_mem oH hα₀ bi hbi_α₀
  have hA_vH : A ∈ vRank H := vRank_mono_mem oH hα₀ A hA_in
  have hθ_vH : θ₀ ∈ vRank H := vRank_mono_mem oH hα₀ θ₀ hθ_in
  -- `app rN bi ∈ vRank α₀` because `bi ∈ vRank α₀` and `app rN (vRank α₀) = vRank α₀`:
  have hrN_bi_α₀ : app rN bi ∈ vRank α₀ := by
    have h1 := (hBasicH.2.2 bi hbi_vH (vRank α₀) hvα₀_vH
      (app rN bi) (hsub_MH (hrN_fun.app hbi_vH)) (hrN_fun.op_mem.mpr ⟨hbi_vH, rfl⟩)
      (vRank α₀) (hsub_MH hvα₀_vH) (hrN_fun.op_mem.mpr ⟨hvα₀_vH, hrN_vα₀.symm⟩)).mp hbi_α₀
    exact h1
  have hsat_bi : φ₄.sat (vRank α₀) (env4 i bi A θ₀) := (h_def i hi bi hbi_α₀).mp rfl
  have hsat_rbi : φ₄.sat (vRank α₀) (env4 i (app rN bi) A θ₀) :=
    (hSat4H (vRank α₀) hvα₀_vH i hi_α₀ bi hbi_α₀ A hA_in θ₀ hθ_in
      (vRank α₀) (hsub_MH hvα₀_vH) (hrN_fun.op_mem.mpr ⟨hvα₀_vH, hrN_vα₀.symm⟩)
      i (hsub_MH hi_vH) (hrN_fun.op_mem.mpr ⟨hi_vH, (hrN_fix_ω i hi).symm⟩)
      (app rN bi) (hsub_MH (hrN_fun.app hbi_vH)) (hrN_fun.op_mem.mpr ⟨hbi_vH, rfl⟩)
      A (hsub_MH hA_vH) (hrN_fun.op_mem.mpr ⟨hA_vH, hrN_A.symm⟩)
      θ₀ (hsub_MH hθ_vH) (hrN_fun.op_mem.mpr ⟨hθ_vH, hrN_θ₀.symm⟩)).mp hsat_bi
  exact (h_def i hi (app rN bi) hrN_bi_α₀).mpr hsat_rbi

/-- **First-Order `ZF` Theorem 3 (`no_1extendible_trAmenable_seedObj_OD_below_H`):**
    Under `OneExtendible κ` (`(κ, H, p)`) and `FirstOrderTRAmenable κ`, `oneExtSeed κ p` CANNOT
    be uniquely defined inside `(vRank α₀, ∈)` (`α₀ ∈ H`) by any 3-variable formula
    `φ₃ : Formula Var3` from any `A ⊆ vRank κ` (`A ∈ V_{κ+1}`) and `θ₀ ∈ H` (`⊢ False`)! -/
theorem no_1extendible_trAmenable_seedObj_OD_below_H {κ H p A α₀ θ₀ : V}
    (φ₃ : Formula Var3)
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hTR : FirstOrderTRAmenable κ)
    (hA : A ⊆ vRank κ) (hα₀ : α₀ ∈ H) (hθ₀ : θ₀ ∈ H)
    (hseed_in : oneExtSeed κ p ∈ vRank α₀)
    (hA_in : A ∈ vRank α₀) (hθ_in : θ₀ ∈ vRank α₀)
    (h_uniq : ∀ y, y ∈ vRank α₀ →
      (y = oneExtSeed κ p ↔ φ₃.sat (vRank α₀) (env3 y A θ₀))) :
    False := by
  obtain ⟨_, _, _, _, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨_, _, hb_inH, _, _, _, _, _⟩ := oneExtSeries_spec oκ oH ep cp
  obtain ⟨q, c, eq, cqc, hcκ, h_amen⟩ := hTR A hA
  let φ₄_dummy : Formula Var4 := .eq none none
  obtain ⟨N, hNω, hrN_fun, _, _, hrN_A, _, hrN_vα₀, hrN_θ₀, hrN_fix_ω, hBasicH, hSat3H, _⟩ :=
    oneExtendible_trAmenable_simultaneous_sat_stabilizer φ₃ φ₄_dummy
      oκ oH ep cp eq hA h_amen hα₀ hθ₀
  let rN := app p (selfLiftFixed κ q N)
  let s := oneExtSeed κ p
  have hsub_MH : ∀ {u : V}, u ∈ vRank H → u ∈ vRank (succ H) :=
    fun {u} hu => vRank_mono_mem oH.succ (self_mem_succ H) u hu
  have hop_H : ∀ {a b : V}, a ∈ vRank H → b ∈ vRank H → op a b ∈ vRank H :=
    fun {a b} ha hb => vRank_limit_op oH cH.omega_mem cH.limit ha hb
  have hvα₀_vH : vRank α₀ ∈ vRank H := vRank_mem_vRank oH hα₀
  have hs_vH : s ∈ vRank H := vRank_mono_mem oH hα₀ s hseed_in
  have hA_vH : A ∈ vRank H := vRank_mono_mem oH hα₀ A hA_in
  have hθ_vH : θ₀ ∈ vRank H := vRank_mono_mem oH hα₀ θ₀ hθ_in
  -- 1. `app rN s = s` by unique-witness invariance:
  have hrN_s_α₀ : app rN s ∈ vRank α₀ :=
    (hBasicH.2.2 s hs_vH (vRank α₀) hvα₀_vH
      (app rN s) (hsub_MH (hrN_fun.app hs_vH)) (hrN_fun.op_mem.mpr ⟨hs_vH, rfl⟩)
      (vRank α₀) (hsub_MH hvα₀_vH) (hrN_fun.op_mem.mpr ⟨hvα₀_vH, hrN_vα₀.symm⟩)).mp hseed_in
  have hsat_s : φ₃.sat (vRank α₀) (env3 s A θ₀) := (h_uniq s hseed_in).mp rfl
  have hsat_rs : φ₃.sat (vRank α₀) (env3 (app rN s) A θ₀) :=
    (hSat3H (vRank α₀) hvα₀_vH s hseed_in A hA_in θ₀ hθ_in
      (vRank α₀) (hsub_MH hvα₀_vH) (hrN_fun.op_mem.mpr ⟨hvα₀_vH, hrN_vα₀.symm⟩)
      (app rN s) (hsub_MH (hrN_fun.app hs_vH)) (hrN_fun.op_mem.mpr ⟨hs_vH, rfl⟩)
      A (hsub_MH hA_vH) (hrN_fun.op_mem.mpr ⟨hA_vH, hrN_A.symm⟩)
      θ₀ (hsub_MH hθ_vH) (hrN_fun.op_mem.mpr ⟨hθ_vH, hrN_θ₀.symm⟩)).mp hsat_s
  have hrN_s : app rN s = s := (h_uniq (app rN s) hrN_s_α₀).mpr hsat_rs
  -- 2. `IsFun s (omega V) H` + `app rN s = s` + `app rN i = i` forces `app rN b_i = b_i` for ALL `i`!
  have hs_fun : IsFun s (omega V) H := by
    refine ⟨?_, hb_inH⟩
    unfold s oneExtSeed omegaRec recGraph
    apply ext; intro z
    rw [mem_graph (by definable), mem_graph (by definable)]
    exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph (by definable) hx]
  apply oneExtendible_i3_unbounded_stabilization_clock oκ oH ep cp eq cqc hcκ
  refine ⟨N, hNω, fun i hi => ?_⟩
  let bi := app s i
  have hop_ibi : op i bi ∈ s := hs_fun.op_mem.mpr ⟨hi, rfl⟩
  have hi_vH : i ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hi)
  have hbi_vH : bi ∈ vRank H := ord_mem_vRank oH (hb_inH i hi)
  have hop_vH : op i bi ∈ vRank H := hop_H hi_vH hbi_vH
  have hrN_op : app rN (op i bi) = op i (app rN bi) :=
    hBasicH.2.1 i hi_vH bi hbi_vH (op i bi) hop_vH rfl
      i (hsub_MH hi_vH) (hrN_fun.op_mem.mpr ⟨hi_vH, (hrN_fix_ω i hi).symm⟩)
      (app rN bi) (hsub_MH (hrN_fun.app hbi_vH)) (hrN_fun.op_mem.mpr ⟨hbi_vH, rfl⟩)
      (app rN (op i bi)) (hsub_MH (hrN_fun.app hop_vH)) (hrN_fun.op_mem.mpr ⟨hop_vH, rfl⟩)
  have hop_rbi : op i (app rN bi) ∈ s := by
    have h1 := (hBasicH.2.2 (op i bi) hop_vH s hs_vH
      (app rN (op i bi)) (hsub_MH (hrN_fun.app hop_vH)) (hrN_fun.op_mem.mpr ⟨hop_vH, rfl⟩)
      s (hsub_MH hs_vH) (hrN_fun.op_mem.mpr ⟨hs_vH, hrN_s.symm⟩)).mp hop_ibi
    rwa [hrN_op] at h1
  exact (hs_fun.op_mem.mp hop_rbi).2

/-- **First-Order `ZF` Theorem 4 (`oneExtendible_trAmenable_exists_non_OD_in_vRankH`):**
    Under `OneExtendible κ` (`(κ, H, p)`) and `FirstOrderTRAmenable κ`, `oneExtSeed κ p ∈ vRank H`
    is an explicit element of `V_H` that cannot be uniquely defined by any `φ₃ : Formula Var3`
    inside `(vRank α₀, ∈)` for ANY `α₀ ∈ H`, `A ⊆ vRank κ`, and `θ₀ ∈ H` (refuting
    `V_H ⊆ OD^{< H}(V_{κ+1})`). -/
theorem oneExtendible_trAmenable_exists_non_OD_in_vRankH {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hTR : FirstOrderTRAmenable κ) :
    oneExtSeed κ p ∈ vRank H ∧
    ∀ (φ₃ : Formula Var3) (α₀ A θ₀ : V),
      α₀ ∈ H → A ⊆ vRank κ → θ₀ ∈ H →
      oneExtSeed κ p ∈ vRank α₀ → A ∈ vRank α₀ → θ₀ ∈ vRank α₀ →
      ¬ (∀ y, y ∈ vRank α₀ → (y = oneExtSeed κ p ↔ φ₃.sat (vRank α₀) (env3 y A θ₀))) := by
  obtain ⟨_, _, _, _, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨_, _, hb_inH, _, _, _, _, _⟩ := oneExtSeries_spec oκ oH ep cp
  -- Bound `oneExtSeed κ p : omega V → γ₀` with `γ₀ ∈ H` via `oneExtendible_target_regular`:
  let gSeed := graph (omega V) (app (oneExtSeed κ p))
  have dgS : T₁ (app (oneExtSeed κ p)) := by unfold oneExtSeed; definable
  have hs_fun_H : IsFun (oneExtSeed κ p) (omega V) H := by
    refine ⟨?_, hb_inH⟩
    unfold oneExtSeed omegaRec recGraph
    apply ext; intro z
    rw [mem_graph (by definable), mem_graph (by definable)]
    exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph (by definable) hx]
  let gSucc := graph (omega V) (fun i => succ (app (oneExtSeed κ p) i))
  have dgSucc : T₁ (fun i => succ (app (oneExtSeed κ p) i)) := by unfold oneExtSeed; definable
  have hgSucc_fun : IsFun gSucc (omega V) H := by
    refine ⟨ext fun z => ?_, fun i hi => ?_⟩
    · rw [mem_graph dgSucc, mem_graph (by definable)]
      exact exists_congr fun x => and_congr_right fun hx => by
        show z = op x (succ (app (oneExtSeed κ p) x)) ↔ z = op x (app gSucc x)
        rw [app_graph dgSucc hx]
    · rw [app_graph dgSucc hi]; exact cH.limit _ (hb_inH i hi)
  obtain ⟨_, hγ₀H⟩ := oneExtendible_target_regular oκ oH ep cp cH.omega_mem hgSucc_fun
  let γ₀ := un (repl (omega V) (app gSucc))
  have hs_fun_γ₀ : IsFun (oneExtSeed κ p) (omega V) γ₀ := by
    refine ⟨hs_fun_H.1, fun i hi => ?_⟩
    refine mem_un.mpr ⟨app gSucc i, (mem_repl (by definable)).mpr ⟨i, hi, rfl⟩, ?_⟩
    rw [app_graph dgSucc hi]; exact self_mem_succ _
  have hωB_H : InBase (vRank H) (omega V) := ⟨H, cH, .inl rfl, ord_mem_vRank oH cH.omega_mem⟩
  have hγB_H : InBase (vRank H) γ₀ := ⟨H, cH, .inl rfl, ord_mem_vRank oH hγ₀H⟩
  have hseed_vH : oneExtSeed κ p ∈ vRank H := (hωB_H.fun_inBase hγB_H hs_fun_γ₀).mem
  refine ⟨hseed_vH, fun φ₃ α₀ A θ₀ hα₀ hA hθ₀ hs_in hA_in hθ_in h_uniq => ?_⟩
  exact no_1extendible_trAmenable_seedObj_OD_below_H φ₃ oκ oH ep cp hTR
    hA hα₀ hθ₀ hs_in hA_in hθ_in h_uniq

end

/-! ## 5. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.no_1extendible_trAmenable_seedGraph_OD_below_H
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (φ₄ : Formula Var4) (κ H p A α₀ θ₀ : V),
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      FirstOrderTRAmenable κ →
      A ⊆ vRank κ → α₀ ∈ H → θ₀ ∈ H →
      A ∈ vRank α₀ → θ₀ ∈ vRank α₀ →
      (∀ i, i ∈ omega V → i ∈ vRank α₀) →
      (∀ i, i ∈ omega V → app (oneExtSeed κ p) i ∈ vRank α₀) →
      (∀ i, i ∈ omega V → ∀ y, y ∈ vRank α₀ →
        (y = app (oneExtSeed κ p) i ↔ φ₄.sat (vRank α₀) (env4 i y A θ₀))) →
      False := by
  letI := m.modelsZF.interface
  intro φ₄ κ H p A α₀ θ₀ oκ oH ep cp hTR hA hα₀ hθ₀ hA_in hθ_in hω_in hb_in h_def
  exact _root_.Bk.no_1extendible_trAmenable_seedGraph_OD_below_H φ₄
    oκ oH ep cp hTR hA hα₀ hθ₀ hA_in hθ_in hω_in hb_in h_def

theorem ModelsZFAxioms.no_1extendible_trAmenable_seedObj_OD_below_H
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ (φ₃ : Formula Var3) (κ H p A α₀ θ₀ : V),
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      FirstOrderTRAmenable κ →
      A ⊆ vRank κ → α₀ ∈ H → θ₀ ∈ H →
      oneExtSeed κ p ∈ vRank α₀ → A ∈ vRank α₀ → θ₀ ∈ vRank α₀ →
      (∀ y, y ∈ vRank α₀ → (y = oneExtSeed κ p ↔ φ₃.sat (vRank α₀) (env3 y A θ₀))) →
      False := by
  letI := m.modelsZF.interface
  intro φ₃ κ H p A α₀ θ₀ oκ oH ep cp hTR hA hα₀ hθ₀ hs_in hA_in hθ_in h_uniq
  exact _root_.Bk.no_1extendible_trAmenable_seedObj_OD_below_H φ₃
    oκ oH ep cp hTR hA hα₀ hθ₀ hs_in hA_in hθ_in h_uniq

theorem ModelsZFAxioms.oneExtendible_trAmenable_exists_non_OD_in_vRankH
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      FirstOrderTRAmenable κ →
      oneExtSeed κ p ∈ vRank H ∧
      ∀ (φ₃ : Formula Var3) (α₀ A θ₀ : V),
        α₀ ∈ H → A ⊆ vRank κ → θ₀ ∈ H →
        oneExtSeed κ p ∈ vRank α₀ → A ∈ vRank α₀ → θ₀ ∈ vRank α₀ →
        ¬ (∀ y, y ∈ vRank α₀ → (y = oneExtSeed κ p ↔ φ₃.sat (vRank α₀) (env3 y A θ₀))) := by
  letI := m.modelsZF.interface
  intro κ H p oκ oH ep cp hTR
  exact _root_.Bk.oneExtendible_trAmenable_exists_non_OD_in_vRankH oκ oH ep cp hTR

end Bk
