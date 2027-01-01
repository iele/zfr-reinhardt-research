import OneExtendibleMinKetonenUACliff
import OneExtendibleAperiodicOrbitAndDedekindInfinitude

/-!
# Trace Shift, Twin Ultrafilter, and Definability Cliff (`Wave 62 Gen-172`, `LW-524`)

25th `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTraceShiftAndDefinabilityCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `TR`, zero `minRankTrace` assumption**):

1. **`selfLiftFixed_elementary`**: For any `ClosedRank κ`, `ω`-regularity of `κ`,
   `eq : Elementary (vRank κ) q`, and `N ∈ omega V`, `selfLiftFixed κ q N` is a full
   metatheoretic elementary embedding `Elementary (vRank κ) (selfLiftFixed κ q N)`.
2. **`pushed_trace_fixed_iff_movedSet_not_mem`**: For any 1-extendible witness `(κ, H, p)`
   and any `eq : Elementary (vRank κ) t` with `r := app p t` satisfying `app r κ = κ`,
   for `u := trace p κ κ`:
   - `app r u = u ↔ movedSet t κ ∉ app r u`
   - `app r u = u ↔ diff κ (movedSet t κ) ∈ app r u`.
3. **`IsSelfLiftPoolM`** (`UP IsVModel`-compiled) & **`isSelfLiftPoolM_iff`**:
   `V_H`-definable pool
   `C(κ) = { t ∈ V_{κ+1} : ∃ q ∈ V_{κ+1}, ∃ N ∈ ω^V, IsIntElem (vRank κ) q ∧ t = selfLiftFixed κ q N }`.
4. **`oneExtendible_intI3_forces_trace_shift_and_twin_ultrafilter`** (unconditional pure `ZF`):
   Given any 1-extendible witness `(κ, H, p)` and any `q, c` with `IsIntElem (vRank κ) q`,
   `CriticalAt q c`, `c ∈ κ`, there exist `t₀` and `x₀ ∈ κ` such that:
   - `Elementary (vRank κ) t₀`,
   - `app t₀ x₀ ≠ x₀`,
   - `r₀ := app p t₀` satisfies `app r₀ κ = κ` and `movedSet t₀ κ ∉ trace p κ κ`,
   - `app r₀ (trace p κ κ) ≠ trace p κ κ` (a distinct twin ultrafilter), and
   - `movedSet t₀ κ ∈ app r₀ (trace p κ κ)`.
5. **`no_1extendible_intI3_with_elemFixed_trace`** (`⊢ False`):
   No 1-extendible witness `(κ, H, p)` with `trace p κ κ` fixed by every
   `r : Elementary (vRank H) r` fixing `κ` can coexist with any `IsIntElem (vRank κ) q`
   having a critical point `c ∈ κ`.
6. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTraceShiftAndDefinabilityCliff

variable {V : Type} [ZF V]

private theorem isVM_tr172 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem first_spec172 {h a : V} (oh : Ord h) (sub : a ⊆ h) (hn : a ≠ ∅) :
    first a ∈ a ∧ ∀ y, y ∈ a → first a ⊆ y := by
  obtain ⟨z, hz, hmin⟩ := oh.minimal sub hn
  have eq : first a = z := by
    apply desc_eq (p := fun x => x ∈ a ∧ ∀ y, y ∈ a → x ⊆ y) ⟨hz, hmin⟩
    intro w hw
    exact ext fun u => ⟨hw.2 z hz u, hmin w hw.1 u⟩
  rw [eq]
  exact ⟨hz, hmin⟩

private theorem elem_app_eq_of_mem_vRank172 {κ H p q x : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (hx : x ∈ vRank κ) :
    app (app p q) x = app q x := by
  obtain ⟨_, _, hfixV, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hqM : q ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨u, hu, rfl⟩ := eq.1.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (eq.1.app hu)
  have hxM : x ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) x hx
  have hqxV : app q x ∈ vRank κ := eq.1.app hx
  have hqxM : app q x ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) _ hqxV
  have hop := (UP.emb3 (p := fun _ x y f => op x y ∈ f)
    (UP.opMem isVM_tr172 UT.last.old.old UT.last.old .last)
    hMκ hMH ep hxM hqxM hqM).mp (eq.1.op_mem.mpr ⟨hx, rfl⟩)
  rw [hfixV x hx, hfixV (app q x) hqxV] at hop
  have hr := oneExtendible_push_elementary oκ oH ep cp eq
  exact ((hr.1.op_mem.mp hop).2).symm

private theorem elem_ord_lt_of_ne172 {α r β : V}
    (cα : ClosedRank α) (er : Elementary (vRank α) r)
    (hβ : β ∈ α) (hne : app r β ≠ β) :
    β ∈ app r β := by
  rcases ((er.vRank_props cα).1 β hβ).2 with heq | hlt
  · exact (hne heq.symm).elim
  · exact hlt

private theorem ord_bin_mem172 {α β₁ β₂ : V} (oα : Ord α) (h₁ : β₁ ∈ α) (h₂ : β₂ ∈ α) :
    bin β₁ β₂ ∈ α ∧ β₁ ⊆ bin β₁ β₂ ∧ β₂ ⊆ bin β₁ β₂ := by
  have o1 : Ord β₁ := oα.mem h₁
  have o2 : Ord β₂ := oα.mem h₂
  rcases o1.trichotomy o2 with hlt | rfl | hgt
  · have heq : bin β₁ β₂ = β₂ := ext fun z => ⟨fun hz => (mem_bin.mp hz).elim
      (o2.mem_trans hlt) id, fun hz => mem_bin.mpr (.inr hz)⟩
    rw [heq]; exact ⟨h₂, fun z hz => o2.mem_trans hlt hz, fun _ hz => hz⟩
  · have heq : bin β₁ β₁ = β₁ := ext fun z => by rw [mem_bin, or_self]
    rw [heq]; exact ⟨h₁, fun _ hz => hz, fun _ hz => hz⟩
  · have heq : bin β₁ β₂ = β₁ := ext fun z => ⟨fun hz => (mem_bin.mp hz).elim id
      (o1.mem_trans hgt), fun hz => mem_bin.mpr (.inl hz)⟩
    rw [heq]; exact ⟨h₁, fun _ hz => hz, fun z hz => o1.mem_trans hgt hz⟩

private theorem op_mem_vRank_limit172 {α x y : V} (oα : Ord α)
    (hlim : ∀ β, β ∈ α → succ β ∈ α) (hx : x ∈ vRank α) (hy : y ∈ vRank α) :
    op x y ∈ vRank α := by
  obtain ⟨β₁, hβ₁, hx₁⟩ := (mem_vRank_iff oα).mp hx
  obtain ⟨β₂, hβ₂, hy₂⟩ := (mem_vRank_iff oα).mp hy
  obtain ⟨hβα, h1, h2⟩ := ord_bin_mem172 oα hβ₁ hβ₂
  let β := bin β₁ β₂
  have oβ : Ord β := oα.mem hβα
  have hxβ : x ∈ vRank (succ β) := by
    rw [vRank_succ oβ]; exact mem_pow.mpr fun z hz => vRank_mono_sub (oα.mem hβ₁) oβ h1 z (hx₁ z hz)
  have hyβ : y ∈ vRank (succ β) := by
    rw [vRank_succ oβ]; exact mem_pow.mpr fun z hz => vRank_mono_sub (oα.mem hβ₂) oβ h2 z (hy₂ z hz)
  have hup_mem : ∀ {γ a b : V}, Ord γ → a ∈ vRank γ → b ∈ vRank γ → up a b ∈ vRank (succ γ) := by
    intro γ a b oγ ha hb
    rw [vRank_succ oγ]
    exact mem_pow.mpr fun z hz => (mem_up.mp hz).elim (fun h => h ▸ ha) (fun h => h ▸ hb)
  have h1' : up x x ∈ vRank (succ (succ β)) := hup_mem oβ.succ hxβ hxβ
  have h2' : up x y ∈ vRank (succ (succ β)) := hup_mem oβ.succ hxβ hyβ
  have hop : op x y ∈ vRank (succ (succ (succ β))) := hup_mem oβ.succ.succ h1' h2'
  have hs3 : succ (succ (succ β)) ∈ α := hlim _ (hlim _ (hlim _ hβα))
  exact vRank_mono_mem oα hs3 _ hop

/-! ## Section 1: `selfLiftFixed_elementary` -/

/-- Compile `Formula.sat M (fun a => v a M i)` directly into `UP IsVModel`. -/
private theorem UP.formulaSat_self :
    ∀ {α : Type} (φ : Formula α) {Γ : Ctx V}
      (v : α → V → Γ.I → V)
      (_dv : ∀ a : α, UT IsVModel Γ (v a)),
      UP IsVModel Γ (fun M i => φ.sat M (fun a => v a M i))
  | _, .eq a b, _, v, dv => .eq (dv a) (dv b)
  | _, .mem a b, _, v, dv => .mem (dv a) (dv b)
  | _, .neg φ, _, v, dv => .neg (UP.formulaSat_self φ v dv)
  | _, .and φ ψ, _, v, dv =>
      .and (UP.formulaSat_self φ v dv) (UP.formulaSat_self ψ v dv)
  | _, .all φ, Γ, v, dv =>
      let v' : Option _ → V → Γ.more.I → V
        | none, _, j => j.2
        | some a, M, j => v a M j.1
      let dv' : ∀ o, UT IsVModel Γ.more (v' o)
        | none => .last
        | some a => (dv a).old
      have h : UP IsVModel Γ.more (fun M (j : Γ.I × V) =>
          φ.sat M (extendEnv (fun a => v a M j.1) j.2)) := by
        have h' := UP.formulaSat_self φ v' dv'
        have heq : (fun M (j : Γ.I × V) => φ.sat M (fun o => v' o M j)) =
            (fun M (j : Γ.I × V) => φ.sat M (extendEnv (fun a => v a M j.1) j.2)) := by
          funext M j; congr 1; funext o; cases o <;> rfl
        exact heq ▸ h'
      UP.all (p := fun M i x => φ.sat M (extendEnv (fun a => v a M i) x)) h

/-- Bounded `k`-variable quantification over pairs `(x ∈ V₀, fx ∈ M)` in `w`
    for self-elementarity in `M`. -/
private def SelfVarsBoundedM : (k : Nat) → {α : Type} → (M V₀ w : V) →
    (vL vR : α → V) →
    ((AddVars k α → V) → (AddVars k α → V) → Prop) → Prop
  | 0, _, _, _, _, vL, vR, K => K vL vR
  | k + 1, _, M, V₀, w, vL, vR, K =>
      ∀ x, x ∈ V₀ → ∀ fx, fx ∈ M → op x fx ∈ w →
        SelfVarsBoundedM k M V₀ w (extendEnv vL x) (extendEnv vR fx) K

/-- Renaming of free variables in a first-order `Formula`. -/
private def formulaRename : {α β : Type} → (α → β) → Formula α → Formula β
  | _, _, f, .eq a b => .eq (f a) (f b)
  | _, _, f, .mem a b => .mem (f a) (f b)
  | _, _, f, .neg φ => .neg (formulaRename f φ)
  | _, _, f, .and φ ψ => .and (formulaRename f φ) (formulaRename f ψ)
  | _, _, f, .all φ => .all (formulaRename (fun o => match o with
      | none => none
      | some a => some (f a)) φ)

private theorem formulaSat_rename :
    ∀ {α β : Type} (f : α → β) (φ : Formula α) (M : V) (v : β → V),
      (formulaRename f φ).sat M v ↔ φ.sat M (fun a => v (f a))
  | _, _, _, .eq _ _, _, _ => Iff.rfl
  | _, _, _, .mem _ _, _, _ => Iff.rfl
  | _, _, f, .neg φ, M, v => by
      simp only [formulaRename, Formula.sat]
      exact not_congr (formulaSat_rename f φ M v)
  | _, _, f, .and φ ψ, M, v => by
      simp only [formulaRename, Formula.sat]
      exact and_congr (formulaSat_rename f φ M v) (formulaSat_rename f ψ M v)
  | _, _, f, .all φ, M, v => by
      simp only [formulaRename, Formula.sat]
      refine forall_congr' fun x => imp_congr_right fun _ => ?_
      have h := formulaSat_rename
        (fun o => match o with | none => none | some a => some (f a))
        φ M (extendEnv v x)
      have heq : (fun o => extendEnv v x (match o with | none => none | some a => some (f a))) =
          extendEnv (fun a => v (f a)) x := by
        funext o; cases o <;> rfl
      rwa [heq] at h

private theorem UP.selfVarsBoundedM :
    ∀ (k : Nat) {α : Type} (φ : Formula (AddVars k α))
      {Γ : Ctx V} {V₀ w : V → Γ.I → V}
      {vL vR : α → V → Γ.I → V},
      UT IsVModel Γ V₀ → UT IsVModel Γ w →
      (∀ a : α, UT IsVModel Γ (vL a)) →
      (∀ a : α, UT IsVModel Γ (vR a)) →
      UP IsVModel Γ (fun M i =>
        SelfVarsBoundedM k M (V₀ M i) (w M i)
          (fun a => vL a M i) (fun a => vR a M i)
          (fun uL uR => φ.sat M uL ↔ φ.sat M uR))
  | 0, _, φ, _, _, _, vL, vR, _, _, dvL, dvR =>
      .iff (UP.formulaSat_self φ vL dvL) (UP.formulaSat_self φ vR dvR)
  | k + 1, α, φ, Γ, _, _, vL, vR, dV, dw, dvL, dvR => by
      let dvL' : ∀ o : Option α, UT IsVModel Γ.more.more
          (fun M (j : (Γ.I × V) × V) => extendEnv (fun a => vL a M j.1.1) j.1.2 o)
        | none => UT.last.old
        | some a => (dvL a).old.old
      let dvR' : ∀ o : Option α, UT IsVModel Γ.more.more
          (fun M (j : (Γ.I × V) × V) => extendEnv (fun a => vR a M j.1.1) j.2 o)
        | none => .last
        | some a => (dvR a).old.old
      exact UP.ball isVM_tr172 dV
        (.all (.imp (UP.opMem isVM_tr172 UT.last.old .last dw.old.old)
          (UP.selfVarsBoundedM k φ dV.old.old dw.old.old dvL' dvR')))

private theorem selfVarsBoundedM_apply :
    ∀ (k : Nat) {α : Type} {M V₀ w : V}
      {vL vR : α → V} {K : (AddVars k α → V) → (AddVars k α → V) → Prop}
      (_h : SelfVarsBoundedM k M V₀ w vL vR K)
      (u : Fin k → V) (_huV : ∀ i : Fin k, u i ∈ V₀)
      (_huM : ∀ i : Fin k, app w (u i) ∈ M)
      (_huOp : ∀ i : Fin k, op (u i) (app w (u i)) ∈ w),
      K (addVarsEval k u vL) (addVarsEval k (fun i => app w (u i)) vR)
  | 0, _, _, _, _, _, _, _, h, _, _, _, _ => h
  | k + 1, _, _, _, _, _, _, _, h, u, huV, huM, huOp =>
      selfVarsBoundedM_apply k
        (h (u ⟨0, Nat.zero_lt_succ _⟩) (huV ⟨0, Nat.zero_lt_succ _⟩)
           (app _ (u ⟨0, Nat.zero_lt_succ _⟩)) (huM ⟨0, Nat.zero_lt_succ _⟩)
           (huOp ⟨0, Nat.zero_lt_succ _⟩))
        (fun j => u j.succ) (fun j => huV j.succ)
        (fun j => huM j.succ) (fun j => huOp j.succ)

private theorem selfVarsBoundedM_of_elem :
    ∀ (k : Nat) {α : Type} {M V₀ q : V} (_hq : Elementary M q)
      (_hsub : V₀ ⊆ M) (φ : Formula (AddVars k α))
      (vL vR : α → V)
      (_hvL : ∀ a : α, vL a ∈ M)
      (_hvR : ∀ a : α, vR a = app q (vL a)),
      SelfVarsBoundedM k M V₀ (graph V₀ (app q)) vL vR
        (fun uL uR => φ.sat M uL ↔ φ.sat M uR)
  | 0, _, _, _, _, hq, _, φ, vL, vR, hvL, hvR => by
      have heq : vR = (fun a => app _ (vL a)) := funext hvR
      rw [heq]
      exact hq.2 φ vL hvL
  | k + 1, _, M, V₀, q, hq, hsub, φ, vL, vR, hvL, hvR => by
      intro x hx fx _ hfx
      have dq : T₁ (app q) := by definable
      have hgr : IsFun (graph V₀ (app q)) V₀ M :=
        isFun_graph (f := app q) dq (fun u hu => hq.1.app (hsub u hu))
      have hfx_eq : fx = app q x :=
        (hgr.op_mem.mp hfx).2.trans (app_graph dq hx)
      exact selfVarsBoundedM_of_elem k hq hsub φ (extendEnv vL x) (extendEnv vR fx)
        (fun o => match o with | none => hsub x hx | some a => hvL a)
        (fun o => match o with | none => hfx_eq | some a => hvR a)

/-- **Theorem 1 (`selfLiftFixed_elementary`)**:
    For every `ClosedRank κ`, `ω`-regularity of `κ`, `eq : Elementary (vRank κ) q`,
    and `N ∈ omega V`, `selfLiftFixed κ q N` is a full metatheoretic elementary embedding
    `Elementary (vRank κ) (selfLiftFixed κ q N)`. -/
theorem selfLiftFixed_elementary {κ q N : V}
    (cκ : ClosedRank κ)
    (hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ)
    (eq : Elementary (vRank κ) q) (hN : N ∈ omega V) :
    Elementary (vRank κ) (selfLiftFixed κ q N) := by
  have dq : T₁ (app q) := by definable
  obtain ⟨hendo, _⟩ := fixedCutIterTower_endo_and_mono cκ eq
  have heval_all := selfLiftFixed_isFun_and_eval cκ hωReg eq
  obtain ⟨hqN_fun, heval_N⟩ := heval_all N hN
  refine ⟨hqN_fun, fun {ι} φ u hu => ?_⟩
  let L := (factorFormulaFin φ).1
  let ψ := (factorFormulaFin φ).2
  let k := L.length
  let w : Fin k → V := fun i => u (L.get i)
  have hw_vκ : ∀ i : Fin k, w i ∈ vRank κ := fun i => hu (L.get i)
  have hfin_bound : ∀ (m : Nat) (f : Fin m → V), (∀ i : Fin m, f i ∈ vRank κ) →
      ∃ ξ, ξ ∈ κ ∧ ∀ i : Fin m, f i ∈ vRank ξ := by
    intro m
    induction m with
    | zero =>
        intro _ _
        exact ⟨∅, cκ.ord.mem_trans cκ.omega_mem empty_mem_omega, fun i => i.elim0⟩
    | succ m ih =>
        intro f hf
        obtain ⟨ξ₁, hξ₁κ, h1⟩ := ih (fun j => f j.succ) (fun j => hf j.succ)
        obtain ⟨ξ₂, hξ₂κ, hs₂⟩ := (mem_vRank_iff cκ.ord).mp (hf ⟨0, Nat.zero_lt_succ _⟩)
        obtain ⟨oξ, hξκ, h1_ξ, h2_ξ⟩ := ord_bin_in_of_mem cκ.ord hξ₁κ hξ₂κ
        have hsξκ : succ (bin ξ₁ ξ₂) ∈ κ := cκ.limit (bin ξ₁ ξ₂) hξκ
        refine ⟨succ (bin ξ₁ ξ₂), hsξκ, fun i => ?_⟩
        refine Fin.cases ?_ ?_ i
        · have hf0 : f ⟨0, Nat.zero_lt_succ _⟩ ∈ vRank (succ ξ₂) :=
            (mem_vRank_succ_iff (cκ.ord.mem hξ₂κ)).mpr hs₂
          have hsub : succ ξ₂ ⊆ succ (bin ξ₁ ξ₂) := fun z hz => by
            rcases mem_succ.mp hz with hlt | rfl
            · exact mem_succ.mpr (.inl (h2_ξ z hlt))
            · rcases ((cκ.ord.mem hξ₂κ).subset_iff oξ).mp h2_ξ with hlt' | heq
              · exact mem_succ.mpr (.inl hlt')
              · exact mem_succ.mpr (.inr heq)
          rcases ((cκ.ord.mem (cκ.limit ξ₂ hξ₂κ)).subset_iff oξ.succ).mp hsub with hlt | heq
          · exact vRank_mono_mem oξ.succ hlt _ hf0
          · rwa [← heq]
        · intro j
          have hlt : ξ₁ ∈ succ (bin ξ₁ ξ₂) := by
            rcases ((cκ.ord.mem hξ₁κ).subset_iff oξ).mp h1_ξ with hlt' | heq
            · exact mem_succ.mpr (.inl hlt')
            · exact mem_succ.mpr (.inr heq)
          exact vRank_mono_mem oξ.succ hlt _ (h1 j)
  obtain ⟨ξ, hξκ, hwξ⟩ := hfin_bound k w hw_vκ
  obtain ⟨oη, hηκ, hξη, _, _, hqη⟩ := limitOrbitCeiling_props cκ hωReg eq (cκ.limit ξ hξκ)
  let η := limitOrbitCeiling q (succ ξ)
  have hξη_lt : ξ ∈ η := (cκ.ord.mem hηκ).mem_trans hξη (self_mem_succ ξ)
  have hηC : η ∈ qFixedCuts κ q := mem_qFixedCuts.mpr ⟨hηκ, hqη⟩
  have hwη : ∀ i : Fin k, w i ∈ vRank η := fun i => vRank_mono_mem oη hξη_lt _ (hwξ i)
  let ψ' : Formula (AddVars k Empty) := formulaRename (fun i => finSumToAddVars k (Sum.inl i)) ψ
  let SelfCutM : V → V → V → V → Prop := fun M _ Vη v =>
    SelfVarsBoundedM k M Vη v Empty.elim Empty.elim
      (fun uL uR => ψ'.sat M uL ↔ ψ'.sat M uR)
  have dSelfCutM : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => SelfCutM M idx.1.1.2 idx.1.2 idx.2) :=
    UP.selfVarsBoundedM k ψ' UT.last.old .last (fun a => Empty.elim a) (fun a => Empty.elim a)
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
  have hbase : SelfCutM (vRank κ) η (vRank η) (graph (vRank η) (app q)) :=
    selfVarsBoundedM_of_elem k eq (fun z hz => vRank_mono_mem cκ.ord hηκ z hz)
      ψ' Empty.elim Empty.elim (fun a => Empty.elim a) (fun a => Empty.elim a)
  have hN_pres : SelfCutM (vRank κ) η (vRank η) (app (fixedCutIterTower q η) N) := by
    have h := up3_step_iter_holds cκ eq dSelfCutM
      (fun m hm => by rw [ha_η m hm]; exact hηM)
      (fun m hm => by rw [hb_vη m hm]; exact hvηM)
      (fun m hm => ((hendo η hηC).2 m hm).2)
      hbase N hN
    rwa [ha_η N hN, hb_vη N hN] at h
  have hwn := ((hendo η hηC).2 N hN).1
  have hrel : ψ'.sat (vRank κ) (addVarsEval k w Empty.elim) ↔
      ψ'.sat (vRank κ) (addVarsEval k (fun i => app (app (fixedCutIterTower q η) N) (w i)) Empty.elim) :=
    selfVarsBoundedM_apply k hN_pres w hwη
      (fun i => vRank_mono_mem cκ.ord hηκ _ (hwn.app (hwη i)))
      (fun i => hwn.op_mem.mpr ⟨hwη i, rfl⟩)
  have hrename_iff : ∀ g : Fin k → V,
      ψ'.sat (vRank κ) (addVarsEval k g Empty.elim) ↔ ψ.sat (vRank κ) g := by
    intro g
    have h1 := formulaSat_rename (fun i => finSumToAddVars k (Sum.inl i)) ψ (vRank κ)
      (addVarsEval k g Empty.elim)
    have hcomp : (fun i => addVarsEval k g Empty.elim (finSumToAddVars k (Sum.inl i))) = g := by
      funext i
      rw [addVarsEval_finSumToAddVars]
    rw [hcomp] at h1
    exact h1
  have hw_eq : (fun i => app (app (fixedCutIterTower q η) N) (w i)) =
      (fun i => app (selfLiftFixed κ q N) (w i)) := by
    funext i; exact (heval_N η hηC (w i) (hwη i)).symm
  rw [hw_eq] at hrel
  have hψ_iff : ψ.sat (vRank κ) w ↔ ψ.sat (vRank κ) (fun i => app (selfLiftFixed κ q N) (w i)) :=
    (hrename_iff w).symm.trans (hrel.trans (hrename_iff _))
  exact (factorFormulaFin_sat φ (vRank κ) u).trans
    (hψ_iff.trans (factorFormulaFin_sat φ (vRank κ) (fun i => app (selfLiftFixed κ q N) (u i))).symm)

/-! ## Section 2: Exact Trace Fixed-Point Equivalence -/

/-- **Theorem 2 (`pushed_trace_fixed_iff_movedSet_not_mem`)**:
    For any 1-extendible witness `(κ, H, p)` and any `et : Elementary (vRank κ) t`
    such that `r := app p t` fixes `κ` (`app r κ = κ`), letting `u := trace p κ κ`:
    1. `app r u = u ↔ movedSet t κ ∉ app r u`, and
    2. `app r u = u ↔ diff κ (movedSet t κ) ∈ app r u`. -/
theorem pushed_trace_fixed_iff_movedSet_not_mem {κ H p t : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (et : Elementary (vRank κ) t) (hfixκ : app (app p t) κ = κ) :
    let r := app p t
    let u := trace p κ κ
    (app r u = u ↔ movedSet t κ ∉ app r u) ∧
    (app r u = u ↔ diff κ (movedSet t κ) ∈ app r u) := by
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have er : Elementary (vRank H) (app p t) := oneExtendible_push_elementary oκ oH ep cp et
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hu : Ultra κ (trace p κ κ) := ultra_of_mem_KW (oneExtendible_trace_mem_KW oκ oH ep cp hκH)
  have huM : trace p κ κ ∈ vRank H :=
    vRank_mono_mem oH (cH.limit (succ κ) (cH.limit κ hκH)) _ (by
      refine (mem_vRank_succ_iff oκ.succ).mpr fun W hW => ?_
      exact (mem_vRank_succ_iff oκ).mpr fun ξ hξ => ord_mem_vRank oκ ((hu.sub_of_mem hW) ξ hξ))
  have hru_ultra : Ultra κ (app (app p t) (trace p κ κ)) := by
    have h1 := (UP.emb2 (UP.ultraM isVM_tr172 UT.last.old .last)
      hMH hMH er.toElemEmb hκM huM).mp ((ultraM_iff hMH hκM).mpr hu)
    rw [hfixκ] at h1
    exact (ultraM_iff hMH hκM).mp h1
  have hnot_mv_u : movedSet t κ ∉ trace p κ κ := by
    intro hmv
    have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
    have hMHs : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
    have hκMs : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
    have hHMs : H ∈ vRank (succ H) := ord_mem_vRank oH.succ (self_mem_succ H)
    have htM : t ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨w, hw, rfl⟩ := et.1.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit hw (et.1.app hw)
    have hmvM : movedSet t κ ∈ vRank (succ κ) :=
      (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (movedSet_sub t κ z hz)
    have hp_mv : app p (movedSet t κ) = movedSet (app p t) H := by
      have h1 := (UP.emb3 (UP.isMovedSetM UT.last.old.old UT.last.old .last)
        hMκ hMHs ep htM hκMs hmvM).mp
        ((isMovedSetM_iff hMκ htM hκMs hmvM et.1 (fun _ h => ord_mem_vRank oκ h)).mpr rfl)
      rw [hpκ] at h1
      exact (isMovedSetM_iff hMHs (ep.1.app htM) hHMs (ep.1.app hmvM) er.1
        (fun _ h => ord_mem_vRank oH h)).mp h1
    have hκ_mv : κ ∈ movedSet (app p t) H := by
      rw [← hp_mv]
      exact (mem_trace.mp hmv).2
    have hlt : κ ∈ app (app p t) κ := (mem_movedSet.mp hκ_mv).2
    rw [hfixκ] at hlt
    exact mem_not_self κ hlt
  let D := diff κ (movedSet t κ)
  have hD_sub : D ⊆ κ := fun _ h => (mem_diff.mp h).1
  have hD_u : D ∈ trace p κ κ := (hu.diff_iff (movedSet_sub t κ)).mpr hnot_mv_u
  have hmem_iff : ∀ {a b : V}, a ∈ vRank H → b ∈ vRank H →
      (a ∈ b ↔ app (app p t) a ∈ app (app p t) b) := fun {a b} ha hb =>
    er.2 (.mem false true) (fun i => if i then b else a) (fun i => by cases i <;> assumption)
  have hmain : app (app p t) (trace p κ κ) = trace p κ κ ↔
      movedSet t κ ∉ app (app p t) (trace p κ κ) := by
    constructor
    · intro hfix; rw [hfix]; exact hnot_mv_u
    · intro hnot_mv_ru
      have hD_ru : D ∈ app (app p t) (trace p κ κ) :=
        (hru_ultra.diff_iff (movedSet_sub t κ)).mpr hnot_mv_ru
      have hsub_u : trace p κ κ ⊆ app (app p t) (trace p κ κ) := by
        intro W hW
        have hWD_sub : cap W D ⊆ κ := fun ξ hξ => hD_sub ξ (mem_cap.mp hξ).2
        have hWD_u : cap W D ∈ trace p κ κ :=
          (hu.cap_iff (hu.sub_of_mem hW) hD_sub).mpr ⟨hW, hD_u⟩
        have hWD_M : cap W D ∈ vRank H :=
          vRank_mono_mem oH (cH.limit κ hκH) _
            ((mem_vRank_succ_iff oκ).mpr fun ξ hξ => ord_mem_vRank oκ (hWD_sub ξ hξ))
        have hrWD_ru : app (app p t) (cap W D) ∈ app (app p t) (trace p κ κ) :=
          (hmem_iff hWD_M huM).mp hWD_u
        have hcap_ru : cap (app (app p t) (cap W D)) D ∈ app (app p t) (trace p κ κ) :=
          (hru_ultra.cap_iff (hru_ultra.sub_of_mem hrWD_ru) hD_sub).mpr ⟨hrWD_ru, hD_ru⟩
        have hcap_eq : cap (app (app p t) (cap W D)) D = cap W D := by
          refine ext fun ξ => ?_
          constructor
          · intro hξ
            obtain ⟨h1, h2⟩ := mem_cap.mp hξ
            have hξκ : ξ ∈ κ := hD_sub ξ h2
            have htξ : app t ξ = ξ := by
              apply Classical.byContradiction; intro hne
              exact (mem_diff.mp h2).2
                (mem_movedSet.mpr ⟨hξκ, elem_ord_lt_of_ne172 cκ et hξκ hne⟩)
            have hrξ : app (app p t) ξ = ξ :=
              (elem_app_eq_of_mem_vRank172 oκ oH ep cp et (ord_mem_vRank oκ hξκ)).trans htξ
            have hξM : ξ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hκH hξκ)
            exact (hmem_iff hξM hWD_M).mpr (by rwa [hrξ])
          · intro hξ
            obtain ⟨_, h2⟩ := mem_cap.mp hξ
            have hξκ : ξ ∈ κ := hD_sub ξ h2
            have htξ : app t ξ = ξ := by
              apply Classical.byContradiction; intro hne
              exact (mem_diff.mp h2).2
                (mem_movedSet.mpr ⟨hξκ, elem_ord_lt_of_ne172 cκ et hξκ hne⟩)
            have hrξ : app (app p t) ξ = ξ :=
              (elem_app_eq_of_mem_vRank172 oκ oH ep cp et (ord_mem_vRank oκ hξκ)).trans htξ
            have hξM : ξ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hκH hξκ)
            refine mem_cap.mpr ⟨?_, h2⟩
            rw [← hrξ]
            exact (hmem_iff hξM hWD_M).mp hξ
        rw [hcap_eq] at hcap_ru
        have hW_sub : W ⊆ κ := hu.sub_of_mem hW
        have hcap_W : cap (cap W D) W = cap W D :=
          ext fun ξ => ⟨fun h => (mem_cap.mp h).1, fun h => mem_cap.mpr ⟨h, (mem_cap.mp h).1⟩⟩
        have h1 := (hru_ultra.cap_iff hWD_sub hW_sub).mp (hcap_W.symm ▸ hcap_ru)
        exact h1.2
      refine ext fun W => ⟨fun hW => ?_, fun hW => hsub_u W hW⟩
      apply Classical.byContradiction; intro hnotW
      have hdiff_u : diff κ W ∈ trace p κ κ :=
        (hu.diff_iff (hru_ultra.sub_of_mem hW)).mpr hnotW
      exact (hru_ultra.diff_iff (hru_ultra.sub_of_mem hW)).mp (hsub_u _ hdiff_u) hW
  exact ⟨hmain, hmain.trans (hru_ultra.diff_iff (movedSet_sub t κ)).symm⟩

/-! ## Section 3: `UP IsVModel`-Compiled Self-Lift Pool `IsSelfLiftPoolM` -/

/-- `w` is the graph restriction `graph V₀ (app q)` inside a transitive model `M`. -/
def IsGraphRestrM (M V₀ q w : V) : Prop :=
  (∀ z, z ∈ w → ∃ a, a ∈ V₀ ∧ ∃ b, b ∈ M ∧ z = op a b ∧ op a b ∈ q) ∧
  (∀ a, a ∈ V₀ → ∃ b, b ∈ M ∧ op a b ∈ q ∧ op a b ∈ w)

theorem UP.isGraphRestrM {Γ : Ctx V} {V₀ q w : V → Γ.I → V}
    (dV : UT IsVModel Γ V₀) (dq : UT IsVModel Γ q) (dw : UT IsVModel Γ w) :
    UP IsVModel Γ (fun M i => IsGraphRestrM M (V₀ M i) (q M i) (w M i)) :=
  .and
    (UP.ball isVM_tr172 dw
      (UP.bex isVM_tr172 dV.old
        (.ex (.and (UP.isOp isVM_tr172 UT.last.old .last UT.last.old.old)
          (UP.opMem isVM_tr172 UT.last.old .last dq.old.old.old)))))
    (UP.ball isVM_tr172 dV
      (.ex (.and (UP.opMem isVM_tr172 UT.last.old .last dq.old.old)
                 (UP.opMem isVM_tr172 UT.last.old .last dw.old.old))))

/-- `g` is the `ω`-recursion tower `fixedCutIterTower q η` inside `M`. -/
def IsTowerRelM (M q om Vη g : V) : Prop :=
  (∀ z, z ∈ g → ∃ m, m ∈ om ∧ ∃ y, y ∈ M ∧ z = op m y) ∧
  (∀ m, m ∈ om → ∃ y, y ∈ M ∧ op m y ∈ g ∧ ∀ y', y' ∈ M → op m y' ∈ g → y' = y) ∧
  (∀ e, e ∈ M → e = ∅ → ∀ y₀, y₀ ∈ M → op e y₀ ∈ g → IsGraphRestrM M Vη q y₀) ∧
  (∀ m, m ∈ om → ∀ y, y ∈ M → op m y ∈ g →
    ∀ sm, sm ∈ M → sm = succ m → ∀ y', y' ∈ M → op sm y' ∈ g → op y y' ∈ q)

theorem UP.isTowerRelM {Γ : Ctx V} {q om Vη g : V → Γ.I → V}
    (dq : UT IsVModel Γ q) (dom : UT IsVModel Γ om)
    (dV : UT IsVModel Γ Vη) (dg : UT IsVModel Γ g) :
    UP IsVModel Γ (fun M i => IsTowerRelM M (q M i) (om M i) (Vη M i) (g M i)) :=
  .and
    (UP.ball isVM_tr172 dg
      (UP.bex isVM_tr172 dom.old
        (.ex (UP.isOp isVM_tr172 UT.last.old .last UT.last.old.old))))
    (.and
      (UP.ball isVM_tr172 dom
        (.ex (.and (UP.opMem isVM_tr172 UT.last.old .last dg.old.old)
          (.all (.imp (UP.opMem isVM_tr172 UT.last.old.old .last dg.old.old.old)
            (.eq .last UT.last.old))))))
      (.and
        (.all (.imp (UP.isEmpty isVM_tr172 .last)
          (.all (.imp (UP.opMem isVM_tr172 UT.last.old .last dg.old.old)
            (UP.isGraphRestrM dV.old.old dq.old.old .last)))))
        (UP.ball isVM_tr172 dom
          (.all (.imp (UP.opMem isVM_tr172 UT.last.old .last dg.old.old)
            (.all (.imp (UP.isSucc isVM_tr172 UT.last.old.old .last)
              (.all (.imp (UP.opMem isVM_tr172 UT.last.old .last dg.old.old.old.old)
                (UP.opMem isVM_tr172 UT.last.old.old .last dq.old.old.old.old))))))))))

/-- `w = app (fixedCutIterTower q η) N` inside `M`. -/
def IsTowerAtCutM (M q om N η w : V) : Prop :=
  ∃ Vη, Vη ∈ M ∧ IsVRankM M η Vη ∧
  ∃ g, g ∈ M ∧ IsTowerRelM M q om Vη g ∧ op N w ∈ g

theorem UP.isTowerAtCutM {Γ : Ctx V} {q om N η w : V → Γ.I → V}
    (dq : UT IsVModel Γ q) (dom : UT IsVModel Γ om)
    (dN : UT IsVModel Γ N) (dη : UT IsVModel Γ η) (dw : UT IsVModel Γ w) :
    UP IsVModel Γ (fun M i => IsTowerAtCutM M (q M i) (om M i) (N M i) (η M i) (w M i)) :=
  .ex (.and (UP.isVRankM dη.old .last)
    (.ex (.and (UP.isTowerRelM dq.old.old dom.old.old UT.last.old .last)
      (UP.opMem isVM_tr172 dN.old.old dw.old.old .last))))

private theorem fixedCutIterTower_isFun_omega {κ q η : V}
    (hg_step : ∀ n, n ∈ omega V → app (fixedCutIterTower q η) n ∈ vRank κ) :
    IsFun (fixedCutIterTower q η) (omega V) (vRank κ) := by
  have dq : T₁ (app q) := by definable
  have d : D₂ (fun u v : V => u ∈ v) := by definable
  have dval : T₁ (recVal (omega V) (fun u v => u ∈ v)
      (omegaStep (graph (vRank η) (app q)) (app q))) :=
    defRecVal _ d (defOmegaStep _ dq)
  change IsFun (recGraph (omega V) (fun u v => u ∈ v)
      (omegaStep (graph (vRank η) (app q)) (app q))) (omega V) (vRank κ)
  refine isFun_graph dval fun n hn => ?_
  rw [← app_recGraph d (defOmegaStep _ dq) hn]
  exact hg_step n hn

private theorem isTowerRelM_iff {κ H q η g : V}
    (cκ : ClosedRank κ) (cH : ClosedRank H) (hκH : κ ∈ H)
    (hq : IsFun q (vRank κ) (vRank κ)) (hηκ : η ∈ κ)
    (hg_step : ∀ n, n ∈ omega V → app (fixedCutIterTower q η) n ∈ vRank κ) :
    IsTowerRelM (vRank H) q (omega V) (vRank η) g ↔ g = fixedCutIterTower q η := by
  have dq : T₁ (app q) := by definable
  have hvη_sub : vRank η ⊆ vRank κ := fun z hz => vRank_mono_mem cκ.ord hηκ z hz
  have hsubκH : ∀ {u : V}, u ∈ vRank κ → u ∈ vRank H :=
    fun {u} hu => vRank_mono_mem cH.ord hκH u hu
  have hfun_tower : IsFun (fixedCutIterTower q η) (omega V) (vRank κ) :=
    fixedCutIterTower_isFun_omega hg_step
  constructor
  · rintro ⟨hmem, htot, hbase, hstep⟩
    have heq_on : ∀ m, m ∈ omega V → op m (app (fixedCutIterTower q η) m) ∈ g := by
      have dP : D₁ (fun m => op m (app (fixedCutIterTower q η) m) ∈ g) := by
        unfold fixedCutIterTower iterOrdSeq; definable
      refine omega_induction _ dP ?_ ?_
      · obtain ⟨y₀, hy₀M, hy₀g, _⟩ := htot ∅ empty_mem_omega
        have hgr := hbase ∅ (ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega))
          rfl y₀ hy₀M hy₀g
        have hy₀_eq : y₀ = graph (vRank η) (app q) := by
          refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
          · obtain ⟨a, ha, b, _, rfl, hab⟩ := hgr.1 z hz
            exact (mem_graph dq).mpr ⟨a, ha, by rw [← (hq.op_mem.mp hab).2]⟩
          · obtain ⟨a, ha, rfl⟩ := (mem_graph dq).mp hz
            obtain ⟨b, _, habq, haby⟩ := hgr.2 a ha
            rwa [← (hq.op_mem.mp habq).2]
        have htow0 : app (fixedCutIterTower q η) ∅ = graph (vRank η) (app q) := by
          unfold fixedCutIterTower iterOrdSeq; exact omegaRec_zero dq
        rwa [htow0, ← hy₀_eq]
      · intro m hm ihm
        obtain ⟨y', hy'M, hy'g, _⟩ := htot (succ m) (succ_mem_omega hm)
        have hsmM : succ m ∈ vRank H :=
          ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem (succ_mem_omega hm))
        have hymM : app (fixedCutIterTower q η) m ∈ vRank H := hsubκH (hg_step m hm)
        have hop_q := hstep m hm _ hymM ihm (succ m) hsmM rfl y' hy'M hy'g
        have htow_s : app (fixedCutIterTower q η) (succ m) =
            app q (app (fixedCutIterTower q η) m) := by
          unfold fixedCutIterTower iterOrdSeq; exact omegaRec_succ dq hm
        have hy'_eq : y' = app q (app (fixedCutIterTower q η) m) := (hq.op_mem.mp hop_q).2
        rwa [htow_s, ← hy'_eq]
    refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨m, hm, y, hyM, rfl⟩ := hmem z hz
      obtain ⟨w, _, _, huniq⟩ := htot m hm
      have h1 : y = w := huniq y hyM hz
      have h2 : app (fixedCutIterTower q η) m = w :=
        huniq _ (hsubκH (hg_step m hm)) (heq_on m hm)
      rw [h1.trans h2.symm]
      exact hfun_tower.op_mem.mpr ⟨hm, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := hfun_tower.mem.mp hz
      exact heq_on m hm
  · rintro rfl
    refine ⟨fun z hz => ?_, fun m hm => ?_, fun e _ he y₀ _ hy₀g => ?_,
            fun m hm y _ hyg sm _ hsm y' _ hy'g => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := hfun_tower.mem.mp hz
      exact ⟨m, hm, app (fixedCutIterTower q η) m, hsubκH (hg_step m hm), rfl⟩
    · exact ⟨app (fixedCutIterTower q η) m, hsubκH (hg_step m hm),
        hfun_tower.op_mem.mpr ⟨hm, rfl⟩,
        fun y' _ hy' => (hfun_tower.op_mem.mp hy').2⟩
    · subst he
      have hy₀_eq : y₀ = graph (vRank η) (app q) := by
        have h := (hfun_tower.op_mem.mp hy₀g).2
        unfold fixedCutIterTower iterOrdSeq at h
        rwa [omegaRec_zero dq] at h
      subst hy₀_eq
      refine ⟨fun z hz => ?_, fun a ha => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := (mem_graph dq).mp hz
        exact ⟨a, ha, app q a, hsubκH (hq.app (hvη_sub a ha)), rfl,
          hq.op_mem.mpr ⟨hvη_sub a ha, rfl⟩⟩
      · exact ⟨app q a, hsubκH (hq.app (hvη_sub a ha)),
          hq.op_mem.mpr ⟨hvη_sub a ha, rfl⟩, (mem_graph dq).mpr ⟨a, ha, rfl⟩⟩
    · subst hsm
      have hy_eq : y = app (fixedCutIterTower q η) m := (hfun_tower.op_mem.mp hyg).2
      have hy'_eq : y' = app (fixedCutIterTower q η) (succ m) := (hfun_tower.op_mem.mp hy'g).2
      have hsucc : app (fixedCutIterTower q η) (succ m) =
          app q (app (fixedCutIterTower q η) m) := by
        unfold fixedCutIterTower iterOrdSeq; exact omegaRec_succ dq hm
      rw [hy_eq, hy'_eq, hsucc]
      exact hq.op_mem.mpr ⟨hg_step m hm, rfl⟩

/-- **`UP IsVModel`-compiled self-lift pool predicate**:
    `t ∈ C(κ) := { selfLiftFixed κ q N : q ∈ V_{κ+1}, IsIntElem (vRank κ) q, N ∈ ω^V }`. -/
def IsSelfLiftPoolM (M κ t : V) : Prop :=
  ∃ Vκ, Vκ ∈ M ∧ IsVRankM M κ Vκ ∧
  ∃ q, q ∈ M ∧ IsIntElemRelM M Vκ q ∧
  ∃ om, om ∈ M ∧ om = omega V ∧
  ∃ N, N ∈ om ∧
  (∀ z, z ∈ t → ∃ η, η ∈ κ ∧ op η η ∈ q ∧ ∃ w, w ∈ M ∧ IsTowerAtCutM M q om N η w ∧ z ∈ w) ∧
  (∀ η, η ∈ κ → op η η ∈ q → ∃ w, w ∈ M ∧ IsTowerAtCutM M q om N η w ∧ w ⊆ t)

theorem UP.isSelfLiftPoolM {Γ : Ctx V} {κ t : V → Γ.I → V}
    (dκ : UT IsVModel Γ κ) (dt : UT IsVModel Γ t) :
    UP IsVModel Γ (fun M i => IsSelfLiftPoolM M (κ M i) (t M i)) :=
  .ex (.and (UP.isVRankM dκ.old .last)
    (.ex (.and (UP.isIntElemRelM UT.last.old .last)
      (.ex (.and (UP.isOmega isVM_tr172 .last)
        (UP.bex isVM_tr172 .last
          (.and
            (UP.ball isVM_tr172 dt.old.old.old.old
              (UP.bex isVM_tr172 dκ.old.old.old.old.old
                (.and (UP.opMem isVM_tr172 .last .last UT.last.old.old.old.old)
                  (.ex (.and (UP.isTowerAtCutM UT.last.old.old.old.old.old UT.last.old.old.old.old
                               UT.last.old.old.old UT.last.old .last)
                    (.mem UT.last.old.old .last))))))
            (UP.ball isVM_tr172 dκ.old.old.old.old
              (.imp (UP.opMem isVM_tr172 .last .last UT.last.old.old.old)
                (.ex (.and (UP.isTowerAtCutM UT.last.old.old.old.old UT.last.old.old.old
                             UT.last.old.old UT.last.old .last)
                  (UT.sub isVM_tr172 .last dt.old.old.old.old.old.old))))))))))))

theorem isSelfLiftPoolM_iff {κ H t : V}
    (cκ : ClosedRank κ) (cH : ClosedRank H) (hκH : κ ∈ H)
    (hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ) :
    IsSelfLiftPoolM (vRank H) κ t ↔
      ∃ q N, N ∈ omega V ∧ IsIntElem (vRank κ) q ∧ t = selfLiftFixed κ q N := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank H := ord_mem_vRank cH.ord hκH
  have h0κ : (∅ : V) ∈ vRank κ := ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem empty_mem_omega)
  have hsubκH : ∀ {u : V}, u ∈ vRank κ → u ∈ vRank H :=
    fun {u} hu => vRank_mono_mem cH.ord hκH u hu
  constructor
  · rintro ⟨Vκ, hVκM, hVκ, q, _, hqM, om, _, rfl, N, hN, hfwd, hbwd⟩
    have hVκ_eq : Vκ = vRank κ := (isVRankM_iff hMH cκ.ord hκM hVκM).mp hVκ
    subst hVκ_eq
    have hq : IsIntElem (vRank κ) q := (isIntElemRelM_iff cκ cH hκH).mp hqM
    have eq : Elementary (vRank κ) q := hq.toElementary h0κ
    obtain ⟨hendo, _⟩ := fixedCutIterTower_endo_and_mono cκ eq
    have htow_eq : ∀ η, η ∈ qFixedCuts κ q → ∀ w, w ∈ vRank H →
        IsTowerAtCutM (vRank H) q (omega V) N η w → w = app (fixedCutIterTower q η) N := by
      intro η hηC w _ ⟨Vη, hVηM, hVη, g, _, hgM, hNw⟩
      have hηκ : η ∈ κ := (mem_qFixedCuts.mp hηC).1
      have hVη_eq : Vη = vRank η :=
        (isVRankM_iff hMH (cκ.ord.mem hηκ) (ord_mem_vRank cH.ord (cH.ord.mem_trans hκH hηκ)) hVηM).mp hVη
      subst hVη_eq
      have hstep : ∀ n, n ∈ omega V → app (fixedCutIterTower q η) n ∈ vRank κ :=
        fun n hn => ((hendo η hηC).2 n hn).2
      have hg_eq : g = fixedCutIterTower q η :=
        (isTowerRelM_iff cκ cH hκH hq.1 hηκ hstep).mp hgM
      subst hg_eq
      exact ((fixedCutIterTower_isFun_omega hstep).op_mem.mp hNw).2
    have hdt : T₁ (fun η => app (fixedCutIterTower q η) N) := by
      unfold fixedCutIterTower iterOrdSeq; definable
    refine ⟨q, N, hN, hq, ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
    · obtain ⟨η, hηκ, hηfix, w, hwM, htw, hzw⟩ := hfwd z hz
      have hηC : η ∈ qFixedCuts κ q :=
        mem_qFixedCuts.mpr ⟨hηκ, (hq.1.op_mem.mp hηfix).2.symm⟩
      rw [htow_eq η hηC w hwM htw] at hzw
      unfold selfLiftFixed
      exact mem_un.mpr ⟨_, (mem_repl hdt).mpr ⟨η, hηC, rfl⟩, hzw⟩
    · unfold selfLiftFixed at hz
      obtain ⟨_, hmem_r, hzw⟩ := mem_un.mp hz
      obtain ⟨η, hηC, rfl⟩ := (mem_repl hdt).mp hmem_r
      obtain ⟨hηκ, hηfix⟩ := mem_qFixedCuts.mp hηC
      obtain ⟨w, hwM, htw, hsub⟩ :=
        hbwd η hηκ (hq.1.op_mem.mpr ⟨ord_mem_vRank cκ.ord hηκ, hηfix.symm⟩)
      rw [htow_eq η hηC w hwM htw] at hsub
      exact hsub z hzw
  · rintro ⟨q, N, hN, hq, rfl⟩
    have eq : Elementary (vRank κ) q := hq.toElementary h0κ
    obtain ⟨hendo, _⟩ := fixedCutIterTower_endo_and_mono cκ eq
    have hq_Vsκ : q ∈ vRank (succ κ) := (mem_vRank_succ_iff cκ.ord).mpr fun z hz => by
      obtain ⟨u, hu, rfl⟩ := hq.1.mem.mp hz
      exact vRank_limit_op cκ.ord cκ.omega_mem cκ.limit hu (hq.1.app hu)
    have hqH : q ∈ vRank H := vRank_mono_mem cH.ord (cH.limit κ hκH) q hq_Vsκ
    have hdt : T₁ (fun η => app (fixedCutIterTower q η) N) := by
      unfold fixedCutIterTower iterOrdSeq; definable
    have htow_memH : ∀ η, η ∈ qFixedCuts κ q → fixedCutIterTower q η ∈ vRank H := by
      intro η hηC
      have hstep : ∀ n, n ∈ omega V → app (fixedCutIterTower q η) n ∈ vRank κ :=
        fun n hn => ((hendo η hηC).2 n hn).2
      let rk : V → V := fun n => first (sep κ (fun α => app (fixedCutIterTower q η) n ∈ vRank α))
      have drk : T₁ rk := by
        dsimp only [rk]; unfold fixedCutIterTower iterOrdSeq; definable
      have hdp : ∀ n, D₁ (fun α => app (fixedCutIterTower q η) n ∈ vRank α) := fun _ => by
        unfold fixedCutIterTower iterOrdSeq; definable
      have hrk_props : ∀ n, n ∈ omega V →
          rk n ∈ κ ∧ app (fixedCutIterTower q η) n ∈ vRank (rk n) := by
        intro n hn
        obtain ⟨α, hακ, hsub⟩ := (mem_vRank_iff cκ.ord).mp (hstep n hn)
        have hne : sep κ (fun β => app (fixedCutIterTower q η) n ∈ vRank β) ≠ ∅ := by
          intro h0
          have hm : succ α ∈ sep κ (fun β => app (fixedCutIterTower q η) n ∈ vRank β) :=
            (mem_sep (hdp n)).mpr ⟨cκ.limit α hακ, (mem_vRank_succ_iff (cκ.ord.mem hακ)).mpr hsub⟩
          rw [h0] at hm; exact not_mem_empty _ hm
        exact (mem_sep (hdp n)).mp
          (first_spec172 cκ.ord (fun _ h => ((mem_sep (hdp n)).mp h).1) hne).1
      have hgr_fun : IsFun (graph (omega V) rk) (omega V) κ :=
        isFun_graph drk (fun n hn => (hrk_props n hn).1)
      obtain ⟨_, hLamκ⟩ := hωReg (graph (omega V) rk) hgr_fun
      let Lam := bin (omega V) (un (repl (omega V) (app (graph (omega V) rk))))
      have hLam_in : Lam ∈ κ :=
        (ord_bin_mem172 cκ.ord cκ.omega_mem hLamκ).1
      have oLam' : Ord Lam := cκ.ord.mem hLam_in
      have hω_sub_Lam : omega V ⊆ Lam := (ord_bin_mem172 cκ.ord cκ.omega_mem hLamκ).2.1
      have hr_sub_Lam : un (repl (omega V) (app (graph (omega V) rk))) ⊆ Lam :=
        (ord_bin_mem172 cκ.ord cκ.omega_mem hLamκ).2.2
      have hup_mem : ∀ {γ a b : V}, Ord γ → a ∈ vRank γ → b ∈ vRank γ → up a b ∈ vRank (succ γ) := by
        intro γ a b oγ ha hb
        rw [vRank_succ oγ]
        exact mem_pow.mpr fun z hz => (mem_up.mp hz).elim (fun h => h ▸ ha) (fun h => h ▸ hb)
      have hsub_Lam : fixedCutIterTower q η ⊆ vRank (succ (succ (succ (succ Lam)))) := by
        intro z hz
        obtain ⟨n, hn, rfl⟩ := (fixedCutIterTower_isFun_omega hstep).mem.mp hz
        have hrk_sub : rk n ⊆ Lam := fun u hu =>
          hr_sub_Lam u (mem_un.mpr ⟨rk n, (mem_repl (by definable)).mpr ⟨n, hn, (app_graph drk hn).symm⟩, hu⟩)
        have hval_Lam : app (fixedCutIterTower q η) n ∈ vRank (succ Lam) :=
          vRank_mono_mem oLam'.succ (self_mem_succ Lam) _
            (vRank_mono_sub (cκ.ord.mem (hrk_props n hn).1) oLam' hrk_sub _ (hrk_props n hn).2)
        have hn_Lam : n ∈ vRank (succ Lam) :=
          ord_mem_vRank oLam'.succ (mem_succ.mpr (.inl (hω_sub_Lam n hn)))
        have h1 : up n n ∈ vRank (succ (succ Lam)) := hup_mem oLam'.succ hn_Lam hn_Lam
        have h2 : up n (app (fixedCutIterTower q η) n) ∈ vRank (succ (succ Lam)) :=
          hup_mem oLam'.succ hn_Lam hval_Lam
        exact vRank_mono_mem oLam'.succ.succ.succ.succ (self_mem_succ _) _
          (hup_mem oLam'.succ.succ h1 h2)
      have hs4 : succ (succ (succ (succ Lam))) ∈ κ :=
        cκ.limit _ (cκ.limit _ (cκ.limit _ (cκ.limit _ hLam_in)))
      have hs5 : succ (succ (succ (succ (succ Lam)))) ∈ κ := cκ.limit _ hs4
      exact vRank_mono_mem cH.ord (cH.ord.mem_trans hκH hs5) _
        ((mem_vRank_succ_iff (cκ.ord.mem hs4)).mpr hsub_Lam)
    refine ⟨vRank κ, vRank_mem_vRank cH.ord hκH, (isVRankM_iff hMH cκ.ord hκM (vRank_mem_vRank cH.ord hκH)).mpr rfl,
      q, hqH, (isIntElemRelM_iff cκ cH hκH).mpr hq,
      omega V, ord_mem_vRank cH.ord cH.omega_mem, rfl,
      N, hN, ?_, ?_⟩
    · intro z hz
      unfold selfLiftFixed at hz
      obtain ⟨_, hmem_r, hzw⟩ := mem_un.mp hz
      obtain ⟨η, hηC, rfl⟩ := (mem_repl hdt).mp hmem_r
      obtain ⟨hηκ, hηfix⟩ := mem_qFixedCuts.mp hηC
      have hstep : ∀ n, n ∈ omega V → app (fixedCutIterTower q η) n ∈ vRank κ :=
        fun n hn => ((hendo η hηC).2 n hn).2
      refine ⟨η, hηκ, hq.1.op_mem.mpr ⟨ord_mem_vRank cκ.ord hηκ, hηfix.symm⟩,
        app (fixedCutIterTower q η) N, hsubκH (hstep N hN),
        ⟨vRank η, vRank_mem_vRank cH.ord (cH.ord.mem_trans hκH hηκ),
         (isVRankM_iff hMH (cκ.ord.mem hηκ) (ord_mem_vRank cH.ord (cH.ord.mem_trans hκH hηκ))
           (vRank_mem_vRank cH.ord (cH.ord.mem_trans hκH hηκ))).mpr rfl,
         fixedCutIterTower q η, htow_memH η hηC,
         (isTowerRelM_iff cκ cH hκH hq.1 hηκ hstep).mpr rfl,
         (fixedCutIterTower_isFun_omega hstep).op_mem.mpr ⟨hN, rfl⟩⟩, hzw⟩
    · intro η hηκ hηfix
      have hηC : η ∈ qFixedCuts κ q :=
        mem_qFixedCuts.mpr ⟨hηκ, (hq.1.op_mem.mp hηfix).2.symm⟩
      have hstep : ∀ n, n ∈ omega V → app (fixedCutIterTower q η) n ∈ vRank κ :=
        fun n hn => ((hendo η hηC).2 n hn).2
      refine ⟨app (fixedCutIterTower q η) N, hsubκH (hstep N hN),
        ⟨vRank η, vRank_mem_vRank cH.ord (cH.ord.mem_trans hκH hηκ),
         (isVRankM_iff hMH (cκ.ord.mem hηκ) (ord_mem_vRank cH.ord (cH.ord.mem_trans hκH hηκ))
           (vRank_mem_vRank cH.ord (cH.ord.mem_trans hκH hηκ))).mpr rfl,
         fixedCutIterTower q η, htow_memH η hηC,
         (isTowerRelM_iff cκ cH hκH hq.1 hηκ hstep).mpr rfl,
         (fixedCutIterTower_isFun_omega hstep).op_mem.mpr ⟨hN, rfl⟩⟩,
        fun z hz => by
          unfold selfLiftFixed
          exact mem_un.mpr ⟨_, (mem_repl hdt).mpr ⟨η, hηC, rfl⟩, hz⟩⟩

/-! ## Section 4: Unconditional Trace Shift & Twin Ultrafilter Theorem -/

/-- **Theorem 4 (`oneExtendible_intI3_forces_trace_shift_and_twin_ultrafilter`)**:
    Unconditional pure-`ZF` theorem (ZERO `minRankTrace`, ZERO `UA`, ZERO `AC`, ZERO `DC`):
    Given ANY 1-extendible witness `(κ, H, p)` and ANY internal `I_3` embedding
    `q` on `V_κ` (`IsIntElem (vRank κ) q`, `CriticalAt q c`, `c ∈ κ`), there exist
    `t₀` and `x₀ ∈ κ` such that:
    - `Elementary (vRank κ) t₀`,
    - `app t₀ x₀ ≠ x₀`,
    - `app (app p t₀) κ = κ` and `movedSet t₀ κ ∉ trace p κ κ`,
    - `app (app p t₀) (trace p κ κ) ≠ trace p κ κ` (a distinct twin ultrafilter!), and
    - `movedSet t₀ κ ∈ app (app p t₀) (trace p κ κ)`. -/
theorem oneExtendible_intI3_forces_trace_shift_and_twin_ultrafilter {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      movedSet t₀ κ ∉ trace p κ κ ∧
      app (app p t₀) (trace p κ κ) ≠ trace p κ κ ∧
      movedSet t₀ κ ∈ app (app p t₀) (trace p κ κ) := by
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.2⟩
  have h0κ : (∅ : V) ∈ vRank κ := ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem empty_mem_omega)
  have eq : Elementary (vRank κ) q := hq.toElementary h0κ
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  let u := trace p κ κ
  have hu : Ultra κ u := ultra_of_mem_KW (oneExtendible_trace_mem_KW oκ oH ep cp hκH)
  have huM : u ∈ vRank H :=
    vRank_mono_mem oH (cH.limit (succ κ) (cH.limit κ hκH)) _ (by
      refine (mem_vRank_succ_iff oκ.succ).mpr fun W hW => ?_
      exact (mem_vRank_succ_iff oκ).mpr fun ξ hξ => ord_mem_vRank oκ ((hu.sub_of_mem hW) ξ hξ))
  -- Define `X_u = { y ∈ κ : ∃ t ∈ C(κ), movedSet t κ ∉ u ∧ app t y ≠ y }`:
  let PMovU : V → V → V → V → Prop := fun M a u₀ y =>
    ∃ t, t ∈ M ∧ IsSelfLiftPoolM M a t ∧
    ∃ mv, mv ∈ M ∧ IsMovedSetM M t a mv ∧ mv ∉ u₀ ∧
    ∃ z, z ∈ M ∧ op y z ∈ t ∧ z ≠ y
  have dPMovU_gen : ∀ {Γ : Ctx V} {a u₀ y : V → Γ.I → V},
      UT IsVModel Γ a → UT IsVModel Γ u₀ → UT IsVModel Γ y →
      UP IsVModel Γ (fun M i => PMovU M (a M i) (u₀ M i) (y M i)) := fun da du dy =>
    .ex (.and (UP.isSelfLiftPoolM da.old .last)
      (.ex (.and (UP.isMovedSetM UT.last.old da.old.old .last)
        (.and (.neg (.mem .last du.old.old))
          (.ex (.and (UP.opMem isVM_tr172 dy.old.old.old .last UT.last.old.old)
                     (.neg (.eq .last dy.old.old.old))))))))
  let PLeastU : V → V → V → V → Prop := fun M a u₀ x =>
    x ∈ a ∧ PMovU M a u₀ x ∧ ∀ y, y ∈ x → ¬ PMovU M a u₀ y
  have dPLeastU : UP IsVModel (Ctx.nil V).more.more.more (fun M i => PLeastU M i.1.1.2 i.1.2 i.2) :=
    .and (.mem .last UT.last.old.old)
      (.and (dPMovU_gen UT.last.old.old UT.last.old .last)
        (UP.ball isVM_tr172 .last (.neg (dPMovU_gen UT.last.old.old.old UT.last.old.old .last))))
  -- Show `X_u` is nonempty using `selfLiftFixed κ q N` for large `N`:
  obtain ⟨M, hMω, hM_fixκ⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH ep cp eq κ hκH
  let tW := selfLiftFixed κ q M
  have htW_fixκ : app (app p tW) κ = κ := hM_fixκ M hMω (fun _ h => h)
  have etW : Elementary (vRank κ) tW := selfLiftFixed_elementary cκ hωReg eq hMω
  have htW_not_mv : movedSet tW κ ∉ u := by
    intro hmv
    have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
    have hMHs : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
    have hκMs : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
    have hHMs : H ∈ vRank (succ H) := ord_mem_vRank oH.succ (self_mem_succ H)
    have htWM : tW ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨w, hw, rfl⟩ := etW.1.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit hw (etW.1.app hw)
    have hmvM : movedSet tW κ ∈ vRank (succ κ) :=
      (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (movedSet_sub tW κ z hz)
    have erW : Elementary (vRank H) (app p tW) := oneExtendible_push_elementary oκ oH ep cp etW
    have hp_mv : app p (movedSet tW κ) = movedSet (app p tW) H := by
      have h1 := (UP.emb3 (UP.isMovedSetM UT.last.old.old UT.last.old .last)
        hMκ hMHs ep htWM hκMs hmvM).mp
        ((isMovedSetM_iff hMκ htWM hκMs hmvM etW.1 (fun _ h => ord_mem_vRank oκ h)).mpr rfl)
      rw [hpκ] at h1
      exact (isMovedSetM_iff hMHs (ep.1.app htWM) hHMs (ep.1.app hmvM) erW.1
        (fun _ h => ord_mem_vRank oH h)).mp h1
    have hκ_mv : κ ∈ movedSet (app p tW) H := by
      rw [← hp_mv]; exact (mem_trace.mp hmv).2
    have hlt : κ ∈ app (app p tW) κ := (mem_movedSet.mp hκ_mv).2
    rw [htW_fixκ] at hlt
    exact mem_not_self κ hlt
  obtain ⟨_, hcrit_in, hgood_all⟩ := selfLiftFixed_smallRowGood_and_crit cκ hωReg eq cqc hcκ
  obtain ⟨_, _, htW_crit, hcn_rs⟩ := hgood_all M hMω
  let cM := app (iterOrdSeq q c) M
  have hcM_κ : cM ∈ κ := oκ.mem_trans hcrit_in hcn_rs
  have hW_mem : PMovU (vRank H) κ u cM := by
    have htW_Vsκ : tW ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨w, hw, rfl⟩ := etW.1.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit hw (etW.1.app hw)
    have htWH : tW ∈ vRank H := vRank_mono_mem oH (cH.limit κ hκH) tW htW_Vsκ
    have hmvH : movedSet tW κ ∈ vRank H :=
      vRank_mono_mem oH (cH.limit κ hκH) _
        ((mem_vRank_succ_iff oκ).mpr fun w hw => ord_mem_vRank oκ (movedSet_sub tW κ w hw))
    have hcM_V : cM ∈ vRank κ := ord_mem_vRank oκ hcM_κ
    exact ⟨tW, htWH, (isSelfLiftPoolM_iff cκ cH hκH hωReg).mpr ⟨q, M, hMω, hq, rfl⟩,
      movedSet tW κ, hmvH,
      (isMovedSetM_iff hMH htWH hκM hmvH etW.1 (fun _ h => ord_mem_vRank oκ h)).mpr rfl,
      htW_not_mv,
      app tW cM, (trans_vRank oH) _ (vRank_mem_vRank oH hκH) _ (etW.1.app hcM_V),
      etW.1.op_mem.mpr ⟨hcM_V, rfl⟩, htW_crit.2.1⟩
  let X_u : V := sep κ (fun y => PMovU (vRank H) κ u y)
  have dXu : D₁ (fun y => PMovU (vRank H) κ u y) := by
    unfold PMovU IsSelfLiftPoolM IsIntElemRelM IsMovedSetM IsTowerAtCutM IsTowerRelM
      IsGraphRestrM IsVRankM IsSatRelM IsFmlSetM FmlClosedM IsEnvUpdM IsCompM IsFunM
      IsTag0M IsTag1M IsTag2M IsTag3M IsTag4M; definable
  have hXu_ne : X_u ≠ ∅ := by
    intro h0
    have hm : cM ∈ X_u := (mem_sep dXu).mpr ⟨hcM_κ, hW_mem⟩
    rw [h0] at hm; exact not_mem_empty _ hm
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := oκ.minimal (fun _ h => ((mem_sep dXu).mp h).1) hXu_ne
  obtain ⟨hx₀κ, t₀, ht₀H, ht₀_pool, mv₀, hmv₀H, hmv₀_rel, hnot_mv₀_u, z₀, _, hxz₀, hz₀ne⟩ :=
    (mem_sep dXu).mp hx₀_mem
  obtain ⟨q₀, N₀, hN₀ω, hq₀, rfl⟩ := (isSelfLiftPoolM_iff cκ cH hκH hωReg).mp ht₀_pool
  let t₀ := selfLiftFixed κ q₀ N₀
  have et₀ : Elementary (vRank κ) t₀ :=
    selfLiftFixed_elementary cκ hωReg (hq₀.toElementary h0κ) hN₀ω
  have hmv₀_eq : mv₀ = movedSet t₀ κ :=
    (isMovedSetM_iff hMH ht₀H hκM hmv₀H et₀.1 (fun _ h => ord_mem_vRank oκ h)).mp hmv₀_rel
  subst hmv₀_eq
  have hmov₀ : app t₀ x₀ ≠ x₀ := ((et₀.1.op_mem.mp hxz₀).2) ▸ hz₀ne
  -- Show `app (app p t₀) κ = κ`:
  have hfixκ : app (app p t₀) κ = κ := by
    apply Classical.byContradiction; intro hne
    have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
    have hMHs : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
    have hκMs : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
    have hHMs : H ∈ vRank (succ H) := ord_mem_vRank oH.succ (self_mem_succ H)
    have ht₀M : t₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨w, hw, rfl⟩ := et₀.1.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit hw (et₀.1.app hw)
    have hmvM : movedSet t₀ κ ∈ vRank (succ κ) :=
      (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (movedSet_sub t₀ κ z hz)
    have er₀ : Elementary (vRank H) (app p t₀) := oneExtendible_push_elementary oκ oH ep cp et₀
    have hp_mv : app p (movedSet t₀ κ) = movedSet (app p t₀) H := by
      have h1 := (UP.emb3 (UP.isMovedSetM UT.last.old.old UT.last.old .last)
        hMκ hMHs ep ht₀M hκMs hmvM).mp
        ((isMovedSetM_iff hMκ ht₀M hκMs hmvM et₀.1 (fun _ h => ord_mem_vRank oκ h)).mpr rfl)
      rw [hpκ] at h1
      exact (isMovedSetM_iff hMHs (ep.1.app ht₀M) hHMs (ep.1.app hmvM) er₀.1
        (fun _ h => ord_mem_vRank oH h)).mp h1
    apply hnot_mv₀_u
    refine mem_trace.mpr ⟨movedSet_sub t₀ κ, ?_⟩
    rw [hp_mv]
    exact mem_movedSet.mpr ⟨hκH, elem_ord_lt_of_ne172 cH er₀ hκH hne⟩
  have er₀ : Elementary (vRank H) (app p t₀) := oneExtendible_push_elementary oκ oH ep cp et₀
  -- Show `app (app p t₀) u ≠ u` by `UP.emb3` on `PLeastU`:
  have hshift : app (app p t₀) u ≠ u := by
    intro hfixu
    have hsrc : PLeastU (vRank H) κ u x₀ :=
      ⟨hx₀κ, ((mem_sep dXu).mp hx₀_mem).2, fun y hy hpy =>
        mem_not_self y (hx₀_min y ((mem_sep dXu).mpr ⟨oκ.mem_trans hx₀κ hy, hpy⟩) y hy)⟩
    have hx₀M : x₀ ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hκH hx₀κ)
    have himg : PLeastU (vRank H) κ u (app (app p t₀) x₀) := by
      have h := (UP.emb3 dPLeastU hMH hMH er₀.toElemEmb hκM huM hx₀M).mp hsrc
      rwa [hfixκ, hfixu] at h
    have hrx₀_eq : app (app p t₀) x₀ = x₀ := by
      have ox₀ : Ord x₀ := oκ.mem hx₀κ
      have orx₀ : Ord (app (app p t₀) x₀) := oκ.mem himg.1
      rcases ox₀.trichotomy orx₀ with hlt | heq | hgt
      · exact (himg.2.2 x₀ hlt hsrc.2.1).elim
      · exact heq.symm
      · exact (hsrc.2.2 _ hgt himg.2.1).elim
    have hagree : app (app p t₀) x₀ = app t₀ x₀ :=
      elem_app_eq_of_mem_vRank172 oκ oH ep cp et₀ (ord_mem_vRank oκ hx₀κ)
    exact hmov₀ (hagree.symm.trans hrx₀_eq)
  have hmv_in_ru : movedSet t₀ κ ∈ app (app p t₀) u := by
    apply Classical.byContradiction; intro hnot
    exact hshift ((pushed_trace_fixed_iff_movedSet_not_mem oκ oH ep cp et₀ hfixκ).1.mpr hnot)
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hnot_mv₀_u, hshift, hmv_in_ru⟩

/-! ## Section 5: Pure-`ZF` Definability Cliff (`⊢ False`) -/

/-- **Theorem 5 (`no_1extendible_intI3_with_elemFixed_trace`)**:
    No 1-extendible witness `(κ, H, p)` whose trace `trace p κ κ` is fixed by every
    `Elementary (vRank H) r` fixing `κ` (e.g. whenever `trace p κ κ` is uniquely definable
    in `(V_H, ∈, κ)`) can coexist with any `IsIntElem (vRank κ) q` having a critical point
    `c ∈ κ`. -/
theorem no_1extendible_intI3_with_elemFixed_trace {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hfixed : ∀ r, Elementary (vRank H) r → app r κ = κ →
      app r (trace p κ κ) = trace p κ κ) :
    False := by
  obtain ⟨t₀, _, et₀, _, _, hfixκ, _, hshift, _⟩ :=
    oneExtendible_intI3_forces_trace_shift_and_twin_ultrafilter oκ oH ep cp hq cqc hcκ
  exact hshift (hfixed (app p t₀) (oneExtendible_push_elementary oκ oH ep cp et₀) hfixκ)

/-! ## Section 6: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.selfLiftFixed_elementary
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q N : V, ClosedRank κ →
      (∀ g, IsFun g (omega V) κ →
        Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ) →
      Elementary (vRank κ) q → N ∈ omega V →
      Elementary (vRank κ) (selfLiftFixed κ q N) :=
  letI := m.modelsZF.interface
  fun _ _ _ cκ hωReg eq hN => Bk.selfLiftFixed_elementary cκ hωReg eq hN

theorem ModelsZFAxioms.pushed_trace_fixed_iff_movedSet_not_mem
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p t : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank κ) t → app (app p t) κ = κ →
      let r := app p t
      let u := trace p κ κ
      (app r u = u ↔ movedSet t κ ∉ app r u) ∧
      (app r u = u ↔ diff κ (movedSet t κ) ∈ app r u) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ oκ oH ep cp et hfixκ =>
    Bk.pushed_trace_fixed_iff_movedSet_not_mem oκ oH ep cp et hfixκ

theorem ModelsZFAxioms.oneExtendible_intI3_forces_trace_shift_and_twin_ultrafilter
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        movedSet t₀ κ ∉ trace p κ κ ∧
        app (app p t₀) (trace p κ κ) ≠ trace p κ κ ∧
        movedSet t₀ κ ∈ app (app p t₀) (trace p κ κ) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_forces_trace_shift_and_twin_ultrafilter oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_elemFixed_trace
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      (∀ r, Elementary (vRank H) r → app r κ = κ →
        app r (trace p κ κ) = trace p κ κ) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ hfixed =>
    Bk.no_1extendible_intI3_with_elemFixed_trace oκ oH ep cp hq cqc hcκ hfixed

end OneExtendibleTraceShiftAndDefinabilityCliff
end
end Bk
