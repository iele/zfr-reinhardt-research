import OneExtendibleKetonenThetaVkLowerBound

/-!
# End-to-End First-Order `ZF` Kunen `${}^\omega\lambda$-Jónsson Theorem (`I_1(λ) + WO(V_{λ+1}) ⊢ False`) & Theorem 3D Choice Cliff (`Wave 52 Gen-161`, `LW-491`..`LW-493`, 94th Audit)

19th `extendible_cliff/` End-to-End First-Order `ZF` Module (`252nd` Total Lean 4 Module)!

Closes **Theorem 3D (Choice Cliff)** of
`docs/topics/04_second_order_and_tr/one_extendible_totally_reinhardt_boundaries.md` (lines 68, 76, 93)
end-to-end across all first-order models `m : ModelsZFAxioms V` of `ZF`, while resolving both
findings of the 94th Structural Audit (`LW-492`):
1. **Direct `${}^\omega\lambda$-Jónsson Kunen / Bagaria–Koellner–Woodin Refutation from `WO(V_{λ+1})` Alone (`no_i1_rankSup_wellOrder_vRank_succ`)**:
   - Bypasses Ulam matrices, stationary sets, and club-filter `AC_λ` on `P(λ^+) ⊆ V_{λ+2}`
     (`Wave52Gen161T2.club_choice_rank_exceeds_vl1`).
   - For ANY ordinal `λ`, ANY `j : vRank (succ (succ λ)) ≺ vRank (succ (succ λ))` with
     `CriticalAt j κ₀` (`κ₀ ∈ λ`) and `λ = rankSup j κ₀`, and ANY `WellOrderable (vRank (succ λ))`
     (`WO(V_{λ+1})`), derives **`False`** via outer-iteration critical movers `Mover3` (`J_m`),
     shift-`+1` slice coding `pow λ × λ ↪ funcs (omega V) λ`, initial-cardinal transfinite recursion
     of length `θ = |funcs (omega V) λ|`, flat-pair `V_{λ+2}` graph coding
     `F_flat ∈ vRank (succ (succ λ))`, and pointwise-`ω` pullback `app j t = s`.
2. **Sharp `λ(q) < κ` Rank-into-Rank Choice Cliff & End-to-End Theorem 3D (`no_closedRank_elem_rankSup_lt_wellOrder_vRank_succ`, `no_1extendible_elem_vRank_wellOrder_vRank_succ_lambda`, `no_1extendible_firstOrderTR0_wellOrder_vRank`)**:
   - Whereas bare `∃ q : V_κ ≺ V_κ (crit < κ) + WO(V_κ)` without `λ(q) < κ` is consistent with
     `ZFC + I_3(κ)` (`λ(q) = κ`), `OneExtendible κ` proves `cf(κ) = κ > ω` in pure `ZF`,
     forcing `λ := rankSup q κ₀ ∈ κ` and `app q λ = λ` (`oneExtendible_rankSup_props`), restricting
     `q` to `j : V_{λ+2} ≺ V_{λ+2}`, and refuting **`WO(V_{λ+1})`** — and a fortiori **`WO(V_κ)`** —
     under `OneExtendible κ` + `FirstOrderTR0 κ` (`⊢ False`) across every model of `ZF`!
-/

set_option autoImplicit false

namespace Bk
noncomputable section

variable {V : Type} [ZF V]

/-- Sub-closed transitive sets `SubTransSet M`: `TransSet M ∧ ∀ x y, x ∈ M → y ⊆ x → y ∈ M`
    (holds for every successor rank segment `vRank (succ β)` as well as limit rank segments). -/
def SubTransSet (M : V) : Prop :=
  TransSet M ∧ ∀ x y, x ∈ M → y ⊆ x → y ∈ M

private theorem subTr_tr161 (M : V) (hM : SubTransSet M) : TransSet M := hM.1
private theorem subTr_sub161 (M : V) (hM : SubTransSet M) : ∀ x y, x ∈ M → y ⊆ x → y ∈ M := hM.2

private theorem subTransSet_vRank_succ {β : V} (oβ : Ord β) : SubTransSet (vRank (succ β)) :=
  ⟨trans_vRank oβ.succ, fun _ _ hx hyx =>
    (mem_vRank_succ_iff oβ).mpr fun z hz => ((mem_vRank_succ_iff oβ).mp hx) z (hyx z hz)⟩

/-- `WellOrderable X` in pure `ZF`: there exists an ordinal `θ₀` admitting a surjection onto `X`. -/
def WellOrderable (X : V) : Prop :=
  ∃ θ₀ W, Ord θ₀ ∧ Onto W θ₀ X

/-- Monotonicity of `WellOrderable` onto subsets (`Y ⊆ X → WellOrderable X → WellOrderable Y`). -/
theorem wellOrderable_mono {X Y : V} (hsub : Y ⊆ X) (hWO : WellOrderable X) :
    WellOrderable Y := by
  obtain ⟨θ₀, W, oθ₀, hW⟩ := hWO
  by_cases hYne : Y = ∅
  · subst hYne
    refine ⟨(∅ : V), (∅ : V), ord_empty, ?_⟩
    refine ⟨⟨?_, fun _ h => (not_mem_empty _ h).elim⟩, fun _ h => (not_mem_empty _ h).elim⟩
    apply ext; intro z
    rw [mem_graph (by definable)]
    exact ⟨fun h => (not_mem_empty z h).elim, fun ⟨_, h, _⟩ => (not_mem_empty _ h).elim⟩
  · obtain ⟨y₀, hy₀⟩ := exists_mem hYne
    let W' := graph θ₀ (fun ξ => ifSet (app W ξ ∈ Y) (app W ξ) y₀)
    have dW' : T₁ (fun ξ => ifSet (app W ξ ∈ Y) (app W ξ) y₀) := by definable
    refine ⟨θ₀, W', oθ₀, isFun_graph dW' fun ξ _ => ?_, fun y hy => ?_⟩
    · by_cases h : app W ξ ∈ Y
      · rw [ifSet_pos h]; exact h
      · rw [ifSet_neg h]; exact hy₀
    · obtain ⟨ξ, hξ, hWξ⟩ := hW.2 y (hsub y hy)
      refine ⟨ξ, hξ, ?_⟩
      rw [app_graph dW' hξ, hWξ, ifSet_pos hy]

/-! ## 1. Fixed-Domain Mover No-Surjection & Canonical Ordinal Collapse -/

/-- If `f : vL → vL` fixes `S` and every `x ∈ S`, strictly moves `κ`, fixes every `α ∈ κ`,
    preserves `op x y ∈ g`, and preserves `Onto g S κ` for `g ∈ vL`, then no `g ∈ vL`
    surjects `S` onto `κ`. -/
theorem no_onto_of_fixed_dom_mover {vL f S κ g : V}
    (hS_sub : S ⊆ vL) (hκ_sub : κ ⊆ vL)
    (hfS : app f S = S)
    (hfixS : ∀ x, x ∈ S → app f x = x)
    (hmoveκ : κ ∈ app f κ)
    (hfixκ : ∀ α, α ∈ κ → app f α = α)
    (hpres_onto : ∀ h, h ∈ vL → Onto h S κ → Onto (app f h) (app f S) (app f κ))
    (hpres_op : ∀ h x y, h ∈ vL → x ∈ vL → y ∈ vL →
      op x y ∈ h → op (app f x) (app f y) ∈ app f h)
    (hg_in : g ∈ vL) :
    ¬ Onto g S κ := by
  intro hg
  have hfg : Onto (app f g) S (app f κ) := by
    have h1 := hpres_onto g hg_in hg
    rwa [hfS] at h1
  obtain ⟨x, hxS, hfgx⟩ := hfg.2 κ hmoveκ
  let y := app g x
  have hyκ : y ∈ κ := hg.1.app hxS
  have hop : op x y ∈ g := hg.1.op_mem.mpr ⟨hxS, rfl⟩
  have hfop : op (app f x) (app f y) ∈ app f g :=
    hpres_op g x y hg_in (hS_sub x hxS) (hκ_sub y hyκ) hop
  rw [hfixS x hxS, hfixκ y hyκ] at hfop
  have hy_eq : y = app (app f g) x := (hfg.1.op_mem.mp hfop).2
  rw [hfgx] at hy_eq
  exact mem_not_self κ (hy_eq ▸ hyκ)

/-- Least index `ξ ∈ θ₀` such that `app W ξ = x`. -/
def leastIdx (W θ₀ x : V) : V :=
  first (sep θ₀ (fun ξ => app W ξ = x))

theorem leastIdx_mem_and_app {W θ₀ X x : V}
    (oθ : Ord θ₀) (hW : Onto W θ₀ X) (hx : x ∈ X) :
    leastIdx W θ₀ x ∈ θ₀ ∧ app W (leastIdx W θ₀ x) = x := by
  obtain ⟨ξ₀, hξ₀, hWξ₀⟩ := hW.2 x hx
  have hne : sep θ₀ (fun ξ => app W ξ = x) ≠ ∅ := by
    intro heq
    have hm : ξ₀ ∈ sep θ₀ (fun ξ => app W ξ = x) :=
      (mem_sep (by definable)).mpr ⟨hξ₀, hWξ₀⟩
    rw [heq] at hm
    exact not_mem_empty ξ₀ hm
  have hsub : sep θ₀ (fun ξ => app W ξ = x) ⊆ θ₀ :=
    fun _ hz => ((mem_sep (by definable)).mp hz).1
  exact (mem_sep (by definable)).mp (first_mem oθ hsub hne)

/-- Canonical collapse map `collapseRank W θ₀ S := rank S (x < y :↔ leastIdx W θ₀ x ∈ leastIdx W θ₀ y)`. -/
def collapseRank (W θ₀ S : V) : V :=
  rank S (fun x y => leastIdx W θ₀ x ∈ leastIdx W θ₀ y)

/-- Given `Onto W θ₀ X` (`Ord θ₀`) and `S ⊆ X`, `rk := collapseRank W θ₀ S` is a bijection onto
    an ordinal `γ ⊆ θ₀`, and `(∀ g, ¬ Onto g S κ) → γ ∈ κ` for any `Ord κ` with `∅ ∈ κ`. -/
theorem onto_ord_induces_collapse {W θ₀ X S : V}
    (oθ : Ord θ₀) (hW : Onto W θ₀ X) (hS : S ⊆ X) :
    let rk := collapseRank W θ₀ S
    let γ := repl S (app rk)
    Ord γ ∧ γ ⊆ θ₀ ∧ Onto rk S γ ∧
      (∀ x y, x ∈ S → y ∈ S → app rk x = app rk y → x = y) ∧
      (∀ κ, Ord κ → (∅ : V) ∈ κ → (∀ g, ¬ Onto g S κ) → γ ∈ κ) := by
  let wRel : V → V → Prop := fun x y => leastIdx W θ₀ x ∈ leastIdx W θ₀ y
  have dwRel : D₂ wRel := by unfold wRel leastIdx; definable
  have hwf : WFOn S wRel :=
    WFOn.of_measure S wRel (leastIdx W θ₀) (by unfold leastIdx; definable)
      (fun x hx => oθ.mem (leastIdx_mem_and_app oθ hW (hS x hx)).1)
      (fun _ _ _ _ hlt => hlt)
  let rk := collapseRank W θ₀ S
  let γ := repl S (app rk)
  have hord_rk : ∀ x, x ∈ S → Ord (app rk x) := fun x hx => hwf.rankOrd dwRel hx
  have hrk_le_idx : ∀ x, x ∈ S → app rk x ⊆ leastIdx W θ₀ x := by
    refine hwf.induction (fun x => app rk x ⊆ leastIdx W θ₀ x)
      (by unfold rk collapseRank leastIdx; definable) ?_
    intro x hx ih δ hδ
    obtain ⟨y, hy, hlt, rfl | hδy⟩ := (hwf.rank_mem_iff dwRel hx).mp hδ
    · have oix : Ord (leastIdx W θ₀ x) := oθ.mem (leastIdx_mem_and_app oθ hW (hS x hx)).1
      have oiy : Ord (leastIdx W θ₀ y) := oθ.mem (leastIdx_mem_and_app oθ hW (hS y hy)).1
      rcases ((hord_rk y hy).subset_iff oiy).mp (ih y hy hlt) with h1 | h2
      · exact oix.mem_trans hlt h1
      · exact h2 ▸ hlt
    · have oix : Ord (leastIdx W θ₀ x) := oθ.mem (leastIdx_mem_and_app oθ hW (hS x hx)).1
      exact oix.mem_trans hlt (ih y hy hlt δ hδy)
  have hγ_sub_θ : γ ⊆ θ₀ := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (mem_repl (by definable)).mp hz
    have hix : leastIdx W θ₀ x ∈ θ₀ := (leastIdx_mem_and_app oθ hW (hS x hx)).1
    rcases ((hord_rk x hx).subset_iff (oθ.mem hix)).mp (hrk_le_idx x hx) with h1 | h2
    · exact oθ.mem_trans hix h1
    · exact h2 ▸ hix
  have hγ_trans : TransSet γ := by
    intro z hz w hw
    obtain ⟨x, hx, rfl⟩ := (mem_repl (by definable)).mp hz
    obtain ⟨y, hy, hye⟩ := hwf.rank_below dwRel hx hw
    exact (mem_repl (by definable)).mpr ⟨y, hy, hye.symm⟩
  have oγ : Ord γ := ⟨hγ_trans, fun z hz => by
    obtain ⟨x, hx, rfl⟩ := (mem_repl (by definable)).mp hz
    exact (hord_rk x hx).1⟩
  have hrk_fun : IsFun rk S γ :=
    isFun_rank dwRel (fun x hx => (mem_repl (by definable)).mpr ⟨x, hx, rfl⟩)
  have hrk_onto : Onto rk S γ :=
    ⟨hrk_fun, fun β hβ => by
      obtain ⟨x, hx, hbx⟩ := (mem_repl (by definable)).mp hβ
      exact ⟨x, hx, hbx.symm⟩⟩
  have hrk_inj : ∀ x y, x ∈ S → y ∈ S → app rk x = app rk y → x = y := by
    intro x y hx hy heq
    have lx := leastIdx_mem_and_app oθ hW (hS x hx)
    have ly := leastIdx_mem_and_app oθ hW (hS y hy)
    rcases (oθ.mem lx.1).trichotomy (oθ.mem ly.1) with hlt | he | hgt
    · have := hwf.rank_lt dwRel hx hy hlt
      exact False.elim (mem_not_self _ (heq ▸ this))
    · rw [← lx.2, ← ly.2, he]
    · have := hwf.rank_lt dwRel hy hx hgt
      exact False.elim (mem_not_self _ (heq.symm ▸ this))
  refine ⟨oγ, hγ_sub_θ, hrk_onto, hrk_inj, ?_⟩
  intro κ oκ h0κ hno
  rcases oκ.trichotomy oγ with hlt | heq | hgt
  · have hsub : κ ⊆ γ := oγ.1 κ hlt
    let g := graph S (fun x => ifSet (app rk x ∈ κ) (app rk x) (∅ : V))
    have dg : T₁ (fun x => ifSet (app rk x ∈ κ) (app rk x) (∅ : V)) := by definable
    have hg_fun : IsFun g S κ := isFun_graph dg fun x _ => by
      by_cases hx : app rk x ∈ κ
      · rw [ifSet_pos hx]; exact hx
      · rw [ifSet_neg hx]; exact h0κ
    have hg_onto : Onto g S κ := ⟨hg_fun, fun α hα => by
      obtain ⟨x, hx, hrx⟩ := hrk_onto.2 α (hsub α hα)
      refine ⟨x, hx, ?_⟩
      rw [app_graph dg hx, hrx, ifSet_pos hα]⟩
    exact (hno g hg_onto).elim
  · exact (hno rk (heq ▸ hrk_onto)).elim
  · exact hgt

/-! ## 2. `UP SubTransSet` Predicates for `Mover3`, `IsFlatPairM`, & `JonssonFlatM` on `V_{λ+2}` -/

private theorem UP.emb5_st {p : V → V → V → V → V → V → Prop}
    (hp : UP SubTransSet (Ctx.nil V).more.more.more.more.more
      (fun M i => p M i.1.1.1.1.2 i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {M N e x₁ x₂ x₃ x₄ x₅ : V} (hM : SubTransSet M) (hN : SubTransSet N) (ee : ElemEmb M N e)
    (h1 : x₁ ∈ M) (h2 : x₂ ∈ M) (h3 : x₃ ∈ M) (h4 : x₄ ∈ M) (h5 : x₅ ∈ M) :
    p M x₁ x₂ x₃ x₄ x₅ ↔
      p N (app e x₁) (app e x₂) (app e x₃) (app e x₄) (app e x₅) := by
  let v5 : (Ctx.nil V).more.more.more.more.more.I → Fin 5 → V := fun i k =>
    match k with
    | ⟨0, _⟩ => i.1.1.1.1.2 | ⟨1, _⟩ => i.1.1.1.2 | ⟨2, _⟩ => i.1.1.2
    | ⟨3, _⟩ => i.1.2 | ⟨4, _⟩ => i.2
  have hn5 : NamesU (Γ := (Ctx.nil V).more.more.more.more.more) v5 := by
    constructor
    rintro _ (rfl | ⟨_, a1, rfl⟩)
    · exact ⟨⟨4, by omega⟩, fun _ => rfl⟩
    · rcases a1 with rfl | ⟨_, a2, rfl⟩
      · exact ⟨⟨3, by omega⟩, fun _ => rfl⟩
      · rcases a2 with rfl | ⟨_, a3, rfl⟩
        · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
        · rcases a3 with rfl | ⟨_, a4, rfl⟩
          · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
          · rcases a4 with rfl | ⟨_, a5, _⟩
            · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
            · exact a5.elim
  obtain ⟨φ, hφ⟩ := hp.compile hn5
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more.more.more)
      ((((((), x₁), x₂), x₃), x₄), x₅) :=
    (((((InM.nil M ()).more h1).more h2).more h3).more h4).more h5
  have hiN : InM N (Γ := (Ctx.nil V).more.more.more.more.more)
      ((((((), app e x₁), app e x₂), app e x₃), app e x₄), app e x₅) :=
    (((((InM.nil N ()).more (ee.1.app h1)).more (ee.1.app h2)).more
      (ee.1.app h3)).more (ee.1.app h4)).more (ee.1.app h5)
  have hvM : ∀ k, v5 ((((((), x₁), x₂), x₃), x₄), x₅) k ∈ M := fun k => match k with
    | ⟨0, _⟩ => h1 | ⟨1, _⟩ => h2 | ⟨2, _⟩ => h3 | ⟨3, _⟩ => h4 | ⟨4, _⟩ => h5
  have hs := ee.2 φ _ hvM
  have hf : (fun k => app e (v5 ((((((), x₁), x₂), x₃), x₄), x₅) k)) =
      v5 ((((((), app e x₁), app e x₂), app e x₃), app e x₄), app e x₅) := by
    funext k; match k with
      | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
  rw [hf] at hs
  exact (hφ M hM _ hiM).symm.trans (hs.trans (hφ N hN _ hiN))

/-- 3-tuple critical-mover + below-critical powerset-fixity bundle `(vL, f, c)` inside a
    `SubTransSet M` (used for `(vRank λ, J_m, κ_m)` inside `M = vRank (succ (succ λ))`). -/
def Mover3 (_M vL f c : V) : Prop :=
  Ord c ∧ c ∈ vL ∧
  IsFun f vL vL ∧
  (∃ fc, fc ∈ vL ∧ op c fc ∈ f ∧ c ∈ fc) ∧
  (∀ α, α ∈ c → op α α ∈ f) ∧
  (∀ α, α ∈ c → ∀ P, P ∈ vL → P = pow α → op P P ∈ f ∧ ∀ A, A ∈ P → op A A ∈ f) ∧
  (∀ S, S ∈ vL → ∀ γ, γ ∈ vL → ∀ g, g ∈ vL → Onto g S γ →
    ∀ fS, fS ∈ vL → op S fS ∈ f → ∀ fγ, fγ ∈ vL → op γ fγ ∈ f →
      ∀ fg, fg ∈ vL → op g fg ∈ f → Onto fg fS fγ) ∧
  (∀ g, g ∈ vL → ∀ x, x ∈ vL → ∀ y, y ∈ vL → op x y ∈ g →
    ∀ fg, fg ∈ vL → op g fg ∈ f → ∀ fx, fx ∈ vL → op x fx ∈ f →
      ∀ fy, fy ∈ vL → op y fy ∈ f → op fx fy ∈ fg)

theorem UP.mover3 {Γ : Ctx V} {vL f c : V → Γ.I → V}
    (dvL : UT SubTransSet Γ vL) (df : UT SubTransSet Γ f) (dc : UT SubTransSet Γ c) :
    UP SubTransSet Γ (fun M i => Mover3 M (vL M i) (f M i) (c M i)) :=
  .and (UP.ord subTr_tr161 dc)
    (.and (.mem dc dvL)
      (.and (UP.isFun subTr_tr161 df dvL dvL)
        (.and
          (UP.bex subTr_tr161 dvL
            (.and (UP.opMem subTr_tr161 dc.old .last df.old) (.mem dc.old .last)))
          (.and
            (UP.ball subTr_tr161 dc (UP.opMem subTr_tr161 .last .last df.old))
            (.and
              (UP.ball subTr_tr161 dc
                (UP.ball subTr_tr161 dvL.old
                  (.imp (UP.isPow subTr_tr161 subTr_sub161 UT.last.old .last)
                    (.and (UP.opMem subTr_tr161 .last .last df.old.old)
                      (UP.ball subTr_tr161 .last
                        (UP.opMem subTr_tr161 .last .last df.old.old.old))))))
              (.and
                (UP.ball subTr_tr161 dvL
                  (UP.ball subTr_tr161 dvL.old
                    (UP.ball subTr_tr161 dvL.old.old
                      (.imp (UP.isOnto subTr_tr161 .last UT.last.old.old UT.last.old)
                        (UP.ball subTr_tr161 dvL.old.old.old
                          (.imp (UP.opMem subTr_tr161 UT.last.old.old.old .last df.old.old.old.old)
                            (UP.ball subTr_tr161 dvL.old.old.old.old
                              (.imp (UP.opMem subTr_tr161 UT.last.old.old.old .last df.old.old.old.old.old)
                                (UP.ball subTr_tr161 dvL.old.old.old.old.old
                                  (.imp (UP.opMem subTr_tr161 UT.last.old.old.old .last df.old.old.old.old.old.old)
                                    (UP.isOnto subTr_tr161 .last UT.last.old.old UT.last.old)))))))))))
                (UP.ball subTr_tr161 dvL
                  (UP.ball subTr_tr161 dvL.old
                    (UP.ball subTr_tr161 dvL.old.old
                      (.imp (UP.opMem subTr_tr161 UT.last.old .last UT.last.old.old)
                        (UP.ball subTr_tr161 dvL.old.old.old
                          (.imp (UP.opMem subTr_tr161 UT.last.old.old.old .last df.old.old.old.old)
                            (UP.ball subTr_tr161 dvL.old.old.old.old
                              (.imp (UP.opMem subTr_tr161 UT.last.old.old.old .last df.old.old.old.old.old)
                                (UP.ball subTr_tr161 dvL.old.old.old.old.old
                                  (.imp (UP.opMem subTr_tr161 UT.last.old.old.old .last df.old.old.old.old.old.old)
                                    (UP.opMem subTr_tr161 UT.last.old .last UT.last.old.old)))))))))))))))))

/-- Bounded first-order characterization of `z = flatPair x y` inside a `SubTransSet M`
    given parameters `t0 = ∅` and `t1 = succ ∅`. -/
def IsFlatPairM (_M t0 t1 z x y : V) : Prop :=
  (∀ w, w ∈ z → (∃ u, u ∈ x ∧ w = op t0 u) ∨ (∃ v, v ∈ y ∧ w = op t1 v)) ∧
  (∀ u, u ∈ x → ∃ w, w ∈ z ∧ w = op t0 u) ∧
  (∀ v, v ∈ y → ∃ w, w ∈ z ∧ w = op t1 v)

theorem UP.isFlatPairM {Γ : Ctx V} {t0 t1 z x y : V → Γ.I → V}
    (dt0 : UT SubTransSet Γ t0) (dt1 : UT SubTransSet Γ t1)
    (dz : UT SubTransSet Γ z) (dx : UT SubTransSet Γ x) (dy : UT SubTransSet Γ y) :
    UP SubTransSet Γ (fun M i => IsFlatPairM M (t0 M i) (t1 M i) (z M i) (x M i) (y M i)) :=
  .and
    (UP.ball subTr_tr161 dz
      (.or (UP.bex subTr_tr161 dx.old (UP.isOp subTr_tr161 dt0.old.old .last UT.last.old))
           (UP.bex subTr_tr161 dy.old (UP.isOp subTr_tr161 dt1.old.old .last UT.last.old))))
    (.and
      (UP.ball subTr_tr161 dx
        (UP.bex subTr_tr161 dz.old (UP.isOp subTr_tr161 dt0.old.old UT.last.old .last)))
      (UP.ball subTr_tr161 dy
        (UP.bex subTr_tr161 dz.old (UP.isOp subTr_tr161 dt1.old.old UT.last.old .last))))

theorem isFlatPairM_iff {M z x y : V} :
    IsFlatPairM M (∅ : V) (succ (∅ : V)) z x y ↔ z = flatPair x y := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    apply ext; intro w
    rw [flatPair, mem_bin, mem_repl (by definable), mem_repl (by definable)]
    constructor
    · intro hw
      rcases h1 w hw with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
      · exact .inl ⟨u, hu, rfl⟩
      · exact .inr ⟨v, hv, rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
      · obtain ⟨w', hw', rfl⟩ := h2 u hu; exact hw'
      · obtain ⟨w', hw', rfl⟩ := h3 v hv; exact hw'
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rcases mem_bin.mp hw with h0 | h1
      · obtain ⟨u, hu, rfl⟩ := (mem_repl (by definable)).mp h0
        exact .inl ⟨u, hu, rfl⟩
      · obtain ⟨v, hv, rfl⟩ := (mem_repl (by definable)).mp h1
        exact .inr ⟨v, hv, rfl⟩
    · intro u hu
      exact ⟨op ∅ u, mem_bin.mpr (.inl ((mem_repl (by definable)).mpr ⟨u, hu, rfl⟩)), rfl⟩
    · intro v hv
      exact ⟨op (succ ∅) v,
        mem_bin.mpr (.inr ((mem_repl (by definable)).mpr ⟨v, hv, rfl⟩)), rfl⟩

/-- Bijection predicate `Onto b a c ∧ InjOn b a` definable over `SubTransSet`. -/
def IsBijM (b a c : V) : Prop :=
  Onto b a c ∧
  ∀ x₁, x₁ ∈ a → ∀ x₂, x₂ ∈ a → ∀ y, y ∈ c → op x₁ y ∈ b → op x₂ y ∈ b → x₁ = x₂

theorem UP.isBijM {Γ : Ctx V} {b a c : V → Γ.I → V}
    (db : UT SubTransSet Γ b) (da : UT SubTransSet Γ a) (dc : UT SubTransSet Γ c) :
    UP SubTransSet Γ (fun M i => IsBijM (b M i) (a M i) (c M i)) :=
  .and (UP.isOnto subTr_tr161 db da dc)
    (UP.ball subTr_tr161 da
      (UP.ball subTr_tr161 da.old
        (UP.ball subTr_tr161 dc.old.old
          (.imp (UP.opMem subTr_tr161 UT.last.old.old .last db.old.old.old)
            (.imp (UP.opMem subTr_tr161 UT.last.old .last db.old.old.old)
              (.eq UT.last.old.old UT.last.old))))))

/-- Bounded `${}^\omega\lambda$-Jónsson predicate on `(t0 = ∅, t1 = succ ∅, ω₀ = omega V, λ, F_flat)`
    inside `M = vRank (succ (succ λ))`. -/
def JonssonFlatM (M t0 t1 ω₀ lam Fflat : V) : Prop :=
  (∀ s, s ∈ M → ∀ γ₁, γ₁ ∈ lam → ∀ γ₂, γ₂ ∈ lam →
    ∀ z₁, z₁ ∈ M → IsFlatPairM M t0 t1 z₁ s γ₁ →
    ∀ z₂, z₂ ∈ M → IsFlatPairM M t0 t1 z₂ s γ₂ →
      z₁ ∈ Fflat → z₂ ∈ Fflat → γ₁ = γ₂) ∧
  (∀ A, A ∈ M → A ⊆ lam → (∃ b, b ∈ M ∧ IsBijM b lam A) →
    ∀ γ, γ ∈ lam →
      ∃ s, s ∈ M ∧ IsFun s ω₀ A ∧
        ∃ z, z ∈ M ∧ IsFlatPairM M t0 t1 z s γ ∧ z ∈ Fflat)

theorem UP.jonssonFlatM {Γ : Ctx V} {t0 t1 ω₀ lam Fflat : V → Γ.I → V}
    (dt0 : UT SubTransSet Γ t0) (dt1 : UT SubTransSet Γ t1)
    (dω : UT SubTransSet Γ ω₀) (dlam : UT SubTransSet Γ lam) (dF : UT SubTransSet Γ Fflat) :
    UP SubTransSet Γ (fun M i =>
      JonssonFlatM M (t0 M i) (t1 M i) (ω₀ M i) (lam M i) (Fflat M i)) :=
  .and
    (.all (UP.ball subTr_tr161 dlam.old (UP.ball subTr_tr161 dlam.old.old
      (.all (.imp (UP.isFlatPairM dt0.old.old.old.old dt1.old.old.old.old
                    .last UT.last.old.old.old UT.last.old.old)
        (.all (.imp (UP.isFlatPairM dt0.old.old.old.old.old dt1.old.old.old.old.old
                      .last UT.last.old.old.old.old UT.last.old.old)
          (.imp (.mem UT.last.old dF.old.old.old.old.old)
            (.imp (.mem .last dF.old.old.old.old.old)
              (.eq UT.last.old.old.old UT.last.old.old))))))))))
    (.all (.imp (UT.sub subTr_tr161 .last dlam.old)
      (.imp (.ex (UP.isBijM .last dlam.old.old UT.last.old))
        (UP.ball subTr_tr161 dlam.old
          (.ex (.and (UP.isFun subTr_tr161 .last dω.old.old.old UT.last.old.old)
            (.ex (.and (UP.isFlatPairM dt0.old.old.old.old dt1.old.old.old.old
                          .last UT.last.old UT.last.old.old)
              (.mem .last dF.old.old.old.old)))))))))

/-! ## 3. Direct `${}^\omega\lambda$-Jónsson Kunen Inconsistency from `WO(V_{λ+1})` (`no_i1_rankSup_wellOrder_vRank_succ`) -/

/-- **First-Order `ZF` Theorem 1 (`no_i1_rankSup_wellOrder_vRank_succ` — Kunen / Bagaria–Koellner–Woodin $I_1(\lambda) + \mathrm{WO}(V_{\lambda+1}) \vdash \mathrm{False}$):**
    For any ordinal `λ`, any `j : vRank (succ (succ λ)) ≺ vRank (succ (succ λ))` with
    `CriticalAt j κ₀` (`κ₀ ∈ λ`) and `λ = rankSup j κ₀`, and any `WellOrderable (vRank (succ λ))`
    (`WO(V_{λ+1})`), **`False`**! -/
theorem no_i1_rankSup_wellOrder_vRank_succ {lam j κ₀ : V}
    (olam : Ord lam)
    (ej : Elementary (vRank (succ (succ lam))) j)
    (cjc : CriticalAt j κ₀) (hκ₀_lam : κ₀ ∈ lam)
    (hlam_sup : lam = rankSup j κ₀)
    (hWO : WellOrderable (vRank (succ lam))) :
    False := by
  obtain ⟨θ₀, W, oθ₀, hW⟩ := hWO
  let M₂ := vRank (succ (succ lam))
  let M₁ := vRank (succ lam)
  let vL := vRank lam
  have hM₂_st : SubTransSet M₂ := subTransSet_vRank_succ olam.succ
  have hM₂_tr : TransSet M₂ := hM₂_st.1
  have hvL_tr : TransSet vL := trans_vRank olam
  have hsub_01 : ∀ {u : V}, u ∈ vL → u ∈ M₁ :=
    fun {u} hu => vRank_mono_mem olam.succ (self_mem_succ lam) u hu
  have hsub_12 : ∀ {u : V}, u ∈ M₁ → u ∈ M₂ :=
    fun {u} hu => vRank_mono_mem olam.succ.succ (self_mem_succ (succ lam)) u hu
  have hsub_02 : ∀ {u : V}, u ∈ vL → u ∈ M₂ := fun {u} hu => hsub_12 (hsub_01 hu)
  have ee : ElemEmb M₂ M₂ j := ej.toElemEmb
  -- 1. `j` fixes `M₁`, `vL`, `lam`, `∅`, `succ α`, `omega V`, and every `n ∈ omega V`:
  have hj_M₁ : app j M₁ = M₁ := elem_vRank_succ_fixes_vRank_ord olam.succ ej
  have hM₁_in_M₂ : M₁ ∈ M₂ := vRank_mem_vRank_succ olam.succ
  have ej₁ : Elementary M₁ (graph M₁ (app j)) :=
    elementary_restrict_submodel hM₂_tr hM₁_in_M₂ ej hj_M₁
  have hj_vL : app j vL = vL := by
    have h1 := elem_vRank_succ_fixes_vRank_ord olam ej₁
    rwa [app_graph (by definable) (vRank_mem_vRank_succ olam)] at h1
  have hlam_M₁ : lam ∈ M₁ := ord_mem_vRank olam.succ (self_mem_succ lam)
  have hlam_M₂ : lam ∈ M₂ := hsub_12 hlam_M₁
  have hvL_M₁ : vL ∈ M₁ := vRank_mem_vRank_succ olam
  have hvL_M₂ : vL ∈ M₂ := hsub_12 hvL_M₁
  have hj_lam : app j lam = lam := by
    have hκ₀_s1 : κ₀ ∈ succ lam := mem_succ.mpr (.inl hκ₀_lam)
    have hc1 : CriticalAt (graph M₁ (app j)) κ₀ := by
      refine ⟨cjc.1, ?_, fun α hα => ?_⟩
      · rw [app_graph (by definable) (ord_mem_vRank olam.succ hκ₀_s1)]; exact cjc.2.1
      · rw [app_graph (by definable)
          (ord_mem_vRank olam.succ (mem_succ.mpr (.inl (olam.mem_trans hκ₀_lam hα))))]
        exact cjc.2.2 α hα
    have h1 := (elem_vRank_succ_fixes_ord_and_crit_lt olam ej₁ hc1 hκ₀_s1).1
    rwa [app_graph (by definable) hlam_M₁] at h1
  have hj_empty : ∀ e, e ∈ M₂ → e = (∅ : V) → app j e = (∅ : V) := fun e he heq =>
    (UP.emb1 (p := fun _ z => z = (∅ : V)) (UP.isEmpty subTr_tr161 .last)
      hM₂_st hM₂_st ee he).mp heq
  have hj_succ : ∀ x, x ∈ M₂ → succ x ∈ M₂ → app j (succ x) = succ (app j x) :=
    fun x hx hsx =>
      (UP.emb2 (p := fun _ a b => b = succ a) (UP.isSucc subTr_tr161 UT.last.old .last)
        hM₂_st hM₂_st ee hx hsx).mp rfl
  have hj_ge_ord : ∀ β, β ∈ succ (succ lam) → β ⊆ app j β := by
    refine olam.succ.succ.induction (fun β => β ⊆ app j β) (by definable) ?_
    intro β hβ ih δ hδβ
    have hδ_in : δ ∈ succ (succ lam) := olam.succ.succ.mem_trans hβ hδβ
    have hβM : β ∈ M₂ := ord_mem_vRank olam.succ.succ hβ
    have hδM : δ ∈ M₂ := ord_mem_vRank olam.succ.succ hδ_in
    have hsub : δ ⊆ app j δ := ih δ hδβ
    have hlt : app j δ ∈ app j β := (ee.preserves hδM hβM).mp hδβ
    have ojβ : Ord (app j β) := (ee.ord_iff hM₂_tr hM₂_tr hβM).mp (olam.succ.succ.mem hβ)
    have ojδ : Ord (app j δ) := ojβ.mem hlt
    rcases ((olam.succ.succ.mem hδ_in).subset_iff ojδ).mp hsub with h1 | h2
    · exact ojβ.mem_trans hlt h1
    · exact h2.symm ▸ hlt
  have hj_nat_fix : ∀ n, n ∈ omega V → n ∈ succ lam → app j n = n := by
    refine omega_induction (fun n => n ∈ succ lam → app j n = n) (by definable) ?_ ?_
    · intro h0
      exact hj_empty (∅ : V)
        (ord_mem_vRank olam.succ.succ (olam.succ.succ.mem_trans (self_mem_succ _) h0)) rfl
    · intro n _ ihn hsn
      have hn_s : n ∈ succ lam := olam.succ.mem_trans hsn (self_mem_succ n)
      have hnM : n ∈ M₂ :=
        ord_mem_vRank olam.succ.succ (olam.succ.succ.mem_trans (self_mem_succ _) hn_s)
      have hsnM : succ n ∈ M₂ :=
        ord_mem_vRank olam.succ.succ (olam.succ.succ.mem_trans (self_mem_succ _) hsn)
      rw [hj_succ n hnM hsnM, ihn hn_s]
  have hω_ne_κ₀ : omega V ≠ κ₀ := by
    intro heq
    have hωM₂ : omega V ∈ M₂ := heq ▸ hsub_02 (ord_mem_vRank olam hκ₀_lam)
    have hjω : app j (omega V) = omega V :=
      (UP.emb1 (p := fun _ z => z = omega V) (UP.isOmega subTr_tr161 .last)
        hM₂_st hM₂_st ee hωM₂).mp rfl
    exact cjc.2.1 (heq ▸ hjω)
  have hω_sub_κ₀ : omega V ⊆ κ₀ := by
    rcases ord_omega.trichotomy cjc.1 with hlt | heq | hgt
    · exact cjc.1.mem_subset hlt
    · exact (hω_ne_κ₀ heq).elim
    · exact (cjc.2.1 (hj_nat_fix κ₀ hgt (mem_succ.mpr (.inl hκ₀_lam)))).elim
  have hω_in_κ₀ : omega V ∈ κ₀ := ord_omega.mem_of_subset_ne cjc.1 hω_sub_κ₀ hω_ne_κ₀
  have hω_lam : omega V ∈ lam := olam.mem_trans hκ₀_lam hω_in_κ₀
  have h0_κ₀ : (∅ : V) ∈ κ₀ := cjc.1.mem_trans hω_in_κ₀ empty_mem_omega
  have h0_lam : (∅ : V) ∈ lam := olam.mem_trans hκ₀_lam h0_κ₀
  have h1_lam : succ (∅ : V) ∈ lam :=
    olam.mem_trans hω_lam (succ_mem_omega empty_mem_omega)
  have hω_M₂ : omega V ∈ M₂ := hsub_02 (ord_mem_vRank olam hω_lam)
  have hj_ω : app j (omega V) = omega V :=
    (UP.emb1 (p := fun _ z => z = omega V) (UP.isOmega subTr_tr161 .last)
      hM₂_st hM₂_st ee hω_M₂).mp rfl
  have hj_fix_ω : ∀ n, n ∈ omega V → app j n = n := fun n hn =>
    hj_nat_fix n hn (mem_succ.mpr (.inl (olam.mem_trans hω_lam hn)))
  -- 2. Critical sequence `κseq := iterOrdSeq j κ₀` strictly climbs below `lam`:
  let κseq := iterOrdSeq j κ₀
  have dj : T₁ (app j) := by definable
  have dκseq_app : T₁ (app κseq) := by definable
  have hκseq_sub_lam : ∀ n, n ∈ omega V → app κseq n ⊆ lam := fun n hn z hz => by
    rw [hlam_sup]
    exact mem_un.mpr ⟨app κseq n, (mem_repl dκseq_app).mpr ⟨n, hn, rfl⟩, hz⟩
  have hκseq_ord_and_M₂ : ∀ n, n ∈ omega V → Ord (app κseq n) ∧ app κseq n ∈ M₂ := by
    refine omega_induction (fun n => Ord (app κseq n) ∧ app κseq n ∈ M₂)
      (by unfold κseq iterOrdSeq; definable) ?_ ?_
    · unfold κseq iterOrdSeq
      rw [omegaRec_zero dj]
      exact ⟨cjc.1, hsub_02 (ord_mem_vRank olam hκ₀_lam)⟩
    · intro n hn ⟨on_ord, hnM⟩
      have hsucc_eq : app κseq (succ n) = app j (app κseq n) := omegaRec_succ dj hn
      rw [hsucc_eq]
      exact ⟨(ee.ord_iff hM₂_tr hM₂_tr hnM).mp on_ord, ee.1.app hnM⟩
  have hκ₀_lt_jκ₀ : κ₀ ∈ app j κ₀ := by
    have hκ₀_ss : κ₀ ∈ succ (succ lam) :=
      olam.succ.succ.mem_trans (self_mem_succ (succ lam)) (mem_succ.mpr (.inl hκ₀_lam))
    have hsub := hj_ge_ord κ₀ hκ₀_ss
    have ojκ₀ : Ord (app j κ₀) :=
      (ee.ord_iff hM₂_tr hM₂_tr (hsub_02 (ord_mem_vRank olam hκ₀_lam))).mp cjc.1
    exact cjc.1.mem_of_subset_ne ojκ₀ hsub (Ne.symm cjc.2.1)
  have hκseq_step : ∀ n, n ∈ omega V → app κseq n ∈ app κseq (succ n) := by
    refine omega_induction (fun n => app κseq n ∈ app κseq (succ n))
      (by unfold κseq iterOrdSeq; definable) ?_ ?_
    · unfold κseq iterOrdSeq
      rw [omegaRec_zero dj, omegaRec_succ dj empty_mem_omega, omegaRec_zero dj]
      exact hκ₀_lt_jκ₀
    · intro n hn ihn
      have h1 : app κseq (succ n) = app j (app κseq n) := omegaRec_succ dj hn
      have h2 : app κseq (succ (succ n)) = app j (app κseq (succ n)) :=
        omegaRec_succ dj (succ_mem_omega hn)
      rw [h1, h2]
      exact (ee.preserves (hκseq_ord_and_M₂ n hn).2
        (hκseq_ord_and_M₂ (succ n) (succ_mem_omega hn)).2).mp ihn
  have hκseq_in_lam : ∀ n, n ∈ omega V → app κseq n ∈ lam := fun n hn =>
    hκseq_sub_lam (succ n) (succ_mem_omega hn) _ (hκseq_step n hn)
  have h0_in_κseq : ∀ n, n ∈ omega V → (∅ : V) ∈ app κseq n := by
    refine omega_induction (fun n => (∅ : V) ∈ app κseq n)
      (by unfold κseq iterOrdSeq; definable) ?_ ?_
    · unfold κseq iterOrdSeq; rw [omegaRec_zero dj]; exact h0_κ₀
    · intro n hn ihn
      exact (olam.mem (hκseq_in_lam (succ n) (succ_mem_omega hn))).mem_trans
        (hκseq_step n hn) ihn
  have hlim_lam : ∀ α, α ∈ lam → succ α ∈ lam := by
    intro α hα
    have hα_sup : α ∈ rankSup j κ₀ := hlam_sup ▸ hα
    obtain ⟨w, hw, hαw⟩ := mem_un.mp hα_sup
    obtain ⟨n, hn, rfl⟩ := (mem_repl dκseq_app).mp hw
    have on_ord : Ord (app κseq n) := olam.mem (hκseq_in_lam n hn)
    have hs_sub : succ α ⊆ app κseq n := fun z hz => by
      rcases mem_succ.mp hz with hlt | rfl
      · exact on_ord.mem_trans hαw hlt
      · exact hαw
    rcases ((olam.mem hα).succ.subset_iff on_ord).mp hs_sub with hlt | heq
    · exact olam.mem_trans (hκseq_in_lam n hn) hlt
    · exact heq.symm ▸ hκseq_in_lam n hn
  have hcl_lam := vRank_limit_closed olam hω_lam hlim_lam
  -- 3. Outer iteration `(J_m, κ_m)` & `Mover3` induction proving `|pow κ_n| < κ_{n+1}`:
  let j₀ := graph vL (app j)
  have hj₀_closed : ∀ x, x ∈ vL → app j x ∈ vL := fun x hx => by
    have h1 := (ee.preserves (hsub_02 hx) hvL_M₂).mp hx
    rwa [hj_vL] at h1
  have hj₀_fun : IsFun j₀ vL vL := isFun_graph dj hj₀_closed
  have hj₀_M₁ : j₀ ∈ M₁ := (mem_vRank_succ_iff olam).mpr fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hj₀_fun.mem.mp hz
    exact vRank_limit_op olam hω_lam hlim_lam hx (hj₀_fun.app hx)
  have hj₀_M₂ : j₀ ∈ M₂ := hsub_12 hj₀_M₁
  have hMover0 : Mover3 M₂ vL j₀ κ₀ := by
    have hκ₀_vL : κ₀ ∈ vL := ord_mem_vRank olam hκ₀_lam
    have hκ₁_vL : app j κ₀ ∈ vL := hj₀_closed κ₀ hκ₀_vL
    refine ⟨cjc.1, hκ₀_vL, hj₀_fun,
      ⟨app j κ₀, hκ₁_vL, hj₀_fun.op_mem.mpr ⟨hκ₀_vL, (app_graph dj hκ₀_vL).symm⟩, hκ₀_lt_jκ₀⟩,
      ?_, ?_, ?_, ?_⟩
    · intro α hα
      have hα_vL : α ∈ vL := ord_mem_vRank olam (olam.mem_trans hκ₀_lam hα)
      exact hj₀_fun.op_mem.mpr ⟨hα_vL, (cjc.2.2 α hα).symm.trans (app_graph dj hα_vL).symm⟩
    · intro α hα P hPvL hPeq
      have hα_vL : α ∈ vL := ord_mem_vRank olam (olam.mem_trans hκ₀_lam hα)
      have hjP : app j P = P := by
        have h1 := (UP.emb2 (p := fun _ a b => b = pow a)
          (UP.isPow subTr_tr161 subTr_sub161 UT.last.old .last)
          hM₂_st hM₂_st ee (hsub_02 hα_vL) (hsub_02 hPvL)).mp hPeq
        rw [cjc.2.2 α hα, ← hPeq] at h1
        exact h1
      refine ⟨hj₀_fun.op_mem.mpr ⟨hPvL, hjP.symm.trans (app_graph dj hPvL).symm⟩, ?_⟩
      intro A hAP
      have hA_vL : A ∈ vL := hvL_tr P hPvL A hAP
      have hA_sub : A ⊆ α := mem_pow.mp (hPeq ▸ hAP)
      have hjA_sub : app j A ⊆ α := by
        have h1 := (ee.sub_iff hM₂_tr hM₂_tr (hsub_02 hA_vL) (hsub_02 hα_vL)).mp hA_sub
        rwa [cjc.2.2 α hα] at h1
      have hjA : app j A = A := by
        apply ext; intro ξ
        by_cases hξα : ξ ∈ α
        · have hξM : ξ ∈ M₂ := hsub_02 (hvL_tr α hα_vL ξ hξα)
          have hiff := ee.preserves hξM (hsub_02 hA_vL)
          rw [cjc.2.2 ξ (cjc.1.mem_trans hα hξα)] at hiff
          exact hiff.symm
        · exact ⟨fun h => (hξα (hjA_sub ξ h)).elim, fun h => (hξα (hA_sub ξ h)).elim⟩
      exact hj₀_fun.op_mem.mpr ⟨hA_vL, hjA.symm.trans (app_graph dj hA_vL).symm⟩
    · intro S hS γ hγ g hg honto fS _ hfS fγ _ hfγ fg _ hfg
      have eS : fS = app j S := (hj₀_fun.op_mem.mp hfS).2.trans (app_graph dj hS)
      have eγ : fγ = app j γ := (hj₀_fun.op_mem.mp hfγ).2.trans (app_graph dj hγ)
      have eg : fg = app j g := (hj₀_fun.op_mem.mp hfg).2.trans (app_graph dj hg)
      rw [eS, eγ, eg]
      exact (UP.emb3 (p := fun _ u v w => Onto u v w)
        (UP.isOnto subTr_tr161 UT.last.old.old UT.last.old .last)
        hM₂_st hM₂_st ee (hsub_02 hg) (hsub_02 hS) (hsub_02 hγ)).mp honto
    · intro g hg x hx y hy hop fg _ hfg fx _ hfx fy _ hfy
      have eg : fg = app j g := (hj₀_fun.op_mem.mp hfg).2.trans (app_graph dj hg)
      have ex : fx = app j x := (hj₀_fun.op_mem.mp hfx).2.trans (app_graph dj hx)
      have ey : fy = app j y := (hj₀_fun.op_mem.mp hfy).2.trans (app_graph dj hy)
      rw [eg, ex, ey]
      exact (UP.emb3 (p := fun _ a b u => op a b ∈ u)
        (UP.opMem subTr_tr161 UT.last.old.old UT.last.old .last)
        hM₂_st hM₂_st ee (hsub_02 hx) (hsub_02 hy) (hsub_02 hg)).mp hop
  let Jseq := iterOrdSeq j j₀
  have hMover_all : ∀ m, m ∈ omega V →
      app Jseq m ∈ M₂ ∧ Mover3 M₂ vL (app Jseq m) (app κseq m) := by
    refine omega_induction
      (fun m => app Jseq m ∈ M₂ ∧ Mover3 M₂ vL (app Jseq m) (app κseq m))
      (by unfold Jseq κseq iterOrdSeq Mover3; definable) ?_ ?_
    · unfold Jseq κseq iterOrdSeq
      rw [omegaRec_zero dj, omegaRec_zero dj]
      exact ⟨hj₀_M₂, hMover0⟩
    · intro m hm ⟨hJm_M₂, hMm⟩
      have hJ_succ : app Jseq (succ m) = app j (app Jseq m) := omegaRec_succ dj hm
      have hκ_succ : app κseq (succ m) = app j (app κseq m) := omegaRec_succ dj hm
      rw [hJ_succ, hκ_succ]
      refine ⟨ee.1.app hJm_M₂, ?_⟩
      have hpushed := (UP.emb3 (p := fun M a b c => Mover3 M a b c)
        (UP.mover3 UT.last.old.old UT.last.old .last)
        hM₂_st hM₂_st ee hvL_M₂ hJm_M₂ (hκseq_ord_and_M₂ m hm).2).mp hMm
      rwa [hj_vL] at hpushed
  -- Deduce `∀ n ∈ omega V, |pow κ_n| ∈ κ_{n+1} ⊆ lam` via `no_onto_of_fixed_dom_mover`:
  have hpow_sub_M₁ : ∀ n, n ∈ omega V → pow (app κseq n) ⊆ M₁ := fun n hn A hA =>
    hsub_01 (hcl_lam.2.2.2.2 (ord_mem_vRank olam (hκseq_in_lam n hn)) (mem_pow.mp hA))
  let rkSlice : V → V := fun n => collapseRank W θ₀ (pow (app κseq n))
  have hrkSlice_spec : ∀ n, n ∈ omega V →
      let γn := repl (pow (app κseq n)) (app (rkSlice n))
      γn ∈ app κseq (succ n) ∧
      Onto (rkSlice n) (pow (app κseq n)) γn ∧
      (∀ A₁ A₂, A₁ ∈ pow (app κseq n) → A₂ ∈ pow (app κseq n) →
        app (rkSlice n) A₁ = app (rkSlice n) A₂ → A₁ = A₂) := by
    intro n hn
    obtain ⟨_, _, hrk_onto, hrk_inj, hbound⟩ :=
      onto_ord_induces_collapse oθ₀ hW (hpow_sub_M₁ n hn)
    have hsn := succ_mem_omega hn
    obtain ⟨_, ⟨oκ1, hκ1_vL, hJ1_fun, ⟨fc, _, hop_fc, hlt_fc⟩, hfix_ord, hfix_pow,
      hpres_onto, hpres_op⟩⟩ := hMover_all (succ n) hsn
    let J₁ := app Jseq (succ n)
    let κ₁ := app κseq (succ n)
    let P₀ := pow (app κseq n)
    have hP₀_vL : P₀ ∈ vL :=
      hcl_lam.2.2.2.1 (ord_mem_vRank olam (hκseq_in_lam n hn))
    have hP₀_sub_vL : P₀ ⊆ vL := fun A hA => hvL_tr P₀ hP₀_vL A hA
    have hκ₁_sub_vL : κ₁ ⊆ vL := fun α hα => hvL_tr κ₁ hκ1_vL α hα
    obtain ⟨hJP₀_op, hJA_op⟩ := hfix_pow (app κseq n) (hκseq_step n hn) P₀ hP₀_vL rfl
    have hJP₀ : app J₁ P₀ = P₀ := (hJ1_fun.op_mem.mp hJP₀_op).2.symm
    have hJA : ∀ A, A ∈ P₀ → app J₁ A = A := fun A hA =>
      (hJ1_fun.op_mem.mp (hJA_op A hA)).2.symm
    have hmove_κ₁ : κ₁ ∈ app J₁ κ₁ := (hJ1_fun.op_mem.mp hop_fc).2 ▸ hlt_fc
    have hfix_κ₁ : ∀ α, α ∈ κ₁ → app J₁ α = α := fun α hα =>
      (hJ1_fun.op_mem.mp (hfix_ord α hα)).2.symm
    have hno_onto : ∀ g, ¬ Onto g P₀ κ₁ := by
      intro g hg
      have hg_vL : g ∈ vL := by
        have hbin_vL : bin P₀ κ₁ ∈ vL := vRank_limit_bin olam hω_lam hlim_lam hP₀_vL hκ1_vL
        exact hcl_lam.2.2.2.2 (hcl_lam.2.2.2.1 (hcl_lam.2.2.2.1 hbin_vL)) fun z hz => by
          obtain ⟨x, hx, rfl⟩ := hg.1.mem.mp hz
          exact op_mem_pow (mem_bin.mpr (.inl hx)) (mem_bin.mpr (.inr (hg.1.app hx)))
      exact no_onto_of_fixed_dom_mover hP₀_sub_vL hκ₁_sub_vL hJP₀ hJA hmove_κ₁ hfix_κ₁
        (fun h hh honto => hpres_onto P₀ hP₀_vL κ₁ hκ1_vL h hh honto
          (app J₁ P₀) (hJ1_fun.app hP₀_vL) (hJ1_fun.op_mem.mpr ⟨hP₀_vL, rfl⟩)
          (app J₁ κ₁) (hJ1_fun.app hκ1_vL) (hJ1_fun.op_mem.mpr ⟨hκ1_vL, rfl⟩)
          (app J₁ h) (hJ1_fun.app hh) (hJ1_fun.op_mem.mpr ⟨hh, rfl⟩))
        (fun h x y hh hx hy hop => hpres_op h hh x hx y hy hop
          (app J₁ h) (hJ1_fun.app hh) (hJ1_fun.op_mem.mpr ⟨hh, rfl⟩)
          (app J₁ x) (hJ1_fun.app hx) (hJ1_fun.op_mem.mpr ⟨hx, rfl⟩)
          (app J₁ y) (hJ1_fun.app hy) (hJ1_fun.op_mem.mpr ⟨hy, rfl⟩))
        hg_vL hg
    exact ⟨hbound κ₁ oκ1 (h0_in_κseq (succ n) hsn) hno_onto, hrk_onto, hrk_inj⟩
  -- 4. Shift-`+1` slice injection `encSeq : pow lam × lam ↪ S_ω := funcs (omega V) lam`:
  let Sω := funcs (omega V) lam
  have hSω_sub_M₁ : Sω ⊆ M₁ := fun s hs => by
    have hs_fun := mem_funcs.mp hs
    refine (mem_vRank_succ_iff olam).mpr fun z hz => ?_
    obtain ⟨m, hm, rfl⟩ := hs_fun.mem.mp hz
    exact vRank_limit_op olam hω_lam hlim_lam
      (ord_mem_vRank olam (olam.mem_trans hω_lam hm))
      (ord_mem_vRank olam (hs_fun.app hm))
  have hsucc_inj : ∀ (a b : V), Ord a → Ord b → succ a = succ b → a = b := fun a b oa ob heq => by
    rcases oa.trichotomy ob with hlt | hsame | hgt
    · have hmem : b ∈ succ a := heq ▸ self_mem_succ b
      rcases mem_succ.mp hmem with hba | rfl
      · exact (mem_not_self a (oa.mem_trans hba hlt)).elim
      · rfl
    · exact hsame
    · have hmem : a ∈ succ b := heq.symm ▸ self_mem_succ a
      rcases mem_succ.mp hmem with hab | rfl
      · exact (mem_not_self b (ob.mem_trans hab hgt)).elim
      · rfl
  let predNat : V → V := fun m => desc (fun n => n ∈ omega V ∧ m = succ n)
  have hpred_succ : ∀ n, n ∈ omega V → predNat (succ n) = n := fun n hn =>
    desc_eq ⟨hn, rfl⟩ fun n' ⟨hn', heq⟩ => hsucc_inj n' n (ord_omega.mem hn') (ord_omega.mem hn) heq.symm
  let encVal : V → V → V → V := fun A γ m =>
    ifSet (m = (∅ : V)) γ
      (app (rkSlice (predNat m)) (cap A (app κseq (predNat m))))
  let encSeq : V → V → V := fun A γ => graph (omega V) (encVal A γ)
  have henc_mem : ∀ A γ, A ⊆ lam → γ ∈ lam → encSeq A γ ∈ Sω := by
    intro A γ _ hγ
    have dEnc : T₁ (encVal A γ) := by
      unfold encVal predNat rkSlice collapseRank leastIdx κseq iterOrdSeq; definable
    refine mem_funcs.mpr (isFun_graph dEnc fun m hm => ?_)
    -- Use `omega_induction` on `m ∈ omega V` to distinguish `∅` vs `succ n`:
    have hcase : m = (∅ : V) ∨ ∃ n, n ∈ omega V ∧ m = succ n := by
      refine omega_induction (fun k => k = (∅ : V) ∨ ∃ n, n ∈ omega V ∧ k = succ n)
        (by definable) (.inl rfl) (fun n hn _ => .inr ⟨n, hn, rfl⟩) m hm
    rcases hcase with rfl | ⟨n, hn, rfl⟩
    · dsimp only [encVal]; rw [ifSet_pos rfl]; exact hγ
    · have hne0 : succ n ≠ (∅ : V) := fun h =>
        not_mem_empty n (h ▸ self_mem_succ n)
      dsimp only [encVal]
      rw [ifSet_neg hne0, hpred_succ n hn]
      obtain ⟨hγn_in, hrk_onto, _⟩ := hrkSlice_spec n hn
      have hcap_pow : cap A (app κseq n) ∈ pow (app κseq n) :=
        mem_pow.mpr fun _ hz => (mem_cap.mp hz).2
      exact olam.mem_trans (hκseq_in_lam (succ n) (succ_mem_omega hn))
        ((olam.mem (hκseq_in_lam (succ n) (succ_mem_omega hn))).mem_trans
          hγn_in (hrk_onto.1.app hcap_pow))
  have henc_inj : ∀ A₁ γ₁ A₂ γ₂,
      A₁ ⊆ lam → γ₁ ∈ lam → A₂ ⊆ lam → γ₂ ∈ lam →
      encSeq A₁ γ₁ = encSeq A₂ γ₂ → A₁ = A₂ ∧ γ₁ = γ₂ := by
    intro A₁ γ₁ A₂ γ₂ hA₁ _ hA₂ _ heq
    have d1 : T₁ (encVal A₁ γ₁) := by
      unfold encVal predNat rkSlice collapseRank leastIdx κseq iterOrdSeq; definable
    have d2 : T₁ (encVal A₂ γ₂) := by
      unfold encVal predNat rkSlice collapseRank leastIdx κseq iterOrdSeq; definable
    have h0eq : app (encSeq A₁ γ₁) (∅ : V) = app (encSeq A₂ γ₂) (∅ : V) := by rw [heq]
    rw [app_graph d1 empty_mem_omega, app_graph d2 empty_mem_omega] at h0eq
    dsimp only [encVal] at h0eq
    rw [ifSet_pos rfl, ifSet_pos rfl] at h0eq
    refine ⟨?_, h0eq⟩
    have hcap_eq : ∀ n, n ∈ omega V → cap A₁ (app κseq n) = cap A₂ (app κseq n) := by
      intro n hn
      have hsn := succ_mem_omega hn
      have hseq : app (encSeq A₁ γ₁) (succ n) = app (encSeq A₂ γ₂) (succ n) := by rw [heq]
      rw [app_graph d1 hsn, app_graph d2 hsn] at hseq
      have hne0 : succ n ≠ (∅ : V) := fun h => not_mem_empty n (h ▸ self_mem_succ n)
      dsimp only [encVal] at hseq
      rw [ifSet_neg hne0, ifSet_neg hne0, hpred_succ n hn] at hseq
      exact (hrkSlice_spec n hn).2.2 _ _
        (mem_pow.mpr fun _ hz => (mem_cap.mp hz).2)
        (mem_pow.mpr fun _ hz => (mem_cap.mp hz).2) hseq
    apply ext; intro z
    constructor
    · intro hz1
      have hz_sup : z ∈ rankSup j κ₀ := hlam_sup ▸ hA₁ z hz1
      obtain ⟨w, hw, hzw⟩ := mem_un.mp hz_sup
      obtain ⟨n, hn, rfl⟩ := (mem_repl dκseq_app).mp hw
      have hzin : z ∈ cap A₁ (app κseq n) := mem_cap.mpr ⟨hz1, hzw⟩
      rw [hcap_eq n hn] at hzin
      exact (mem_cap.mp hzin).1
    · intro hz2
      have hz_sup : z ∈ rankSup j κ₀ := hlam_sup ▸ hA₂ z hz2
      obtain ⟨w, hw, hzw⟩ := mem_un.mp hz_sup
      obtain ⟨n, hn, rfl⟩ := (mem_repl dκseq_app).mp hw
      have hzin : z ∈ cap A₂ (app κseq n) := mem_cap.mpr ⟨hz2, hzw⟩
      rw [← hcap_eq n hn] at hzin
      exact (mem_cap.mp hzin).1
  -- 5. Initial cardinal `θ` of `S_ω = funcs (omega V) lam`:
  obtain ⟨oγω, _, hrkω_onto, hrkω_inj, _⟩ :=
    onto_ord_induces_collapse oθ₀ hW hSω_sub_M₁
  let γω := repl Sω (app (collapseRank W θ₀ Sω))
  change Ord γω at oγω
  let cardCand := sep (succ γω) (fun η =>
    Ord η ∧ ∃ B, Onto B Sω η ∧ ∀ s₁ s₂, s₁ ∈ Sω → s₂ ∈ Sω → app B s₁ = app B s₂ → s₁ = s₂)
  have dCand : D₁ (fun η =>
    Ord η ∧ ∃ B, Onto B Sω η ∧ ∀ s₁ s₂, s₁ ∈ Sω → s₂ ∈ Sω → app B s₁ = app B s₂ → s₁ = s₂) := by
    definable
  have hCand_ne : cardCand ≠ ∅ := neEmpty_of_mem
    ((mem_sep dCand).mpr ⟨self_mem_succ γω, oγω, collapseRank W θ₀ Sω, hrkω_onto, hrkω_inj⟩)
  have hCand_sub : cardCand ⊆ succ γω := fun _ hz => ((mem_sep dCand).mp hz).1
  obtain ⟨θ, hθ_mem, hθ_min⟩ := oγω.succ.minimal hCand_sub hCand_ne
  obtain ⟨hθ_sγω, oθ, Bθ, hBθ_onto, hBθ_inj⟩ := (mem_sep dCand).mp hθ_mem
  -- Nonemptiness `∅ ∈ θ` and initial-cardinal non-surjectivity `∀ ξ ∈ θ, ∀ h, ¬ Onto h ξ θ`:
  have hconst0_Sω : graph (omega V) (fun _ => (∅ : V)) ∈ Sω :=
    mem_funcs.mpr (isFun_graph (by definable) fun _ _ => h0_lam)
  have h0_θ : (∅ : V) ∈ θ := by
    have hval_θ : app Bθ (graph (omega V) (fun _ => (∅ : V))) ∈ θ := hBθ_onto.1.app hconst0_Sω
    rcases ord_empty.trichotomy oθ with hlt | heq | hgt
    · exact hlt
    · rw [← heq] at hval_θ; exact (not_mem_empty _ hval_θ).elim
    · exact (not_mem_empty _ hgt).elim
  have hθ_no_surj_lt : ∀ ξ, ξ ∈ θ → ∀ h, ¬ Onto h ξ θ := by
    intro ξ hξ h hh_onto
    have oξ : Ord ξ := oθ.mem hξ
    -- Compose `h : ξ ↠ θ` with `Bθ⁻¹ : θ ↠ Sω` to obtain a surjection `Hξ : ξ ↠ Sω`:
    let Binv : V → V := fun δ => desc (fun s => s ∈ Sω ∧ app Bθ s = δ)
    have hBinv_spec : ∀ δ, δ ∈ θ → Binv δ ∈ Sω ∧ app Bθ (Binv δ) = δ := by
      intro δ hδ
      obtain ⟨s, hs, hBs⟩ := hBθ_onto.2 δ hδ
      have heq : Binv δ = s :=
        desc_eq ⟨hs, hBs⟩ fun s' ⟨hs', hBs'⟩ => hBθ_inj s' s hs' hs (hBs'.trans hBs.symm)
      rw [heq]; exact ⟨hs, hBs⟩
    let Hξ := graph ξ (fun α => Binv (app h α))
    have dHξ : T₁ (fun α => Binv (app h α)) := by unfold Binv; definable
    have hHξ_onto : Onto Hξ ξ Sω := by
      refine ⟨isFun_graph dHξ fun α hα => (hBinv_spec (app h α) (hh_onto.1.app hα)).1, ?_⟩
      intro s hs
      obtain ⟨α, hα, hhα⟩ := hh_onto.2 (app Bθ s) (hBθ_onto.1.app hs)
      refine ⟨α, hα, (app_graph dHξ hα).trans ?_⟩
      rw [hhα]
      obtain ⟨hs', hBs'⟩ := hBinv_spec (app Bθ s) (hBθ_onto.1.app hs)
      exact hBθ_inj _ s hs' hs hBs'
    obtain ⟨oη', hη'_sub_ξ, hrk'_onto, hrk'_inj, _⟩ :=
      onto_ord_induces_collapse oξ hHξ_onto (fun _ u => u)
    let η' := repl Sω (app (collapseRank Hξ ξ Sω))
    change Ord η' at oη'
    have hη'_lt_θ : η' ∈ θ := by
      rcases (oη'.subset_iff oξ).mp hη'_sub_ξ with h1 | h2
      · exact oθ.mem_trans hξ h1
      · exact h2 ▸ hξ
    have hη'_sγω : η' ∈ succ γω :=
      oγω.succ.mem_trans hθ_sγω hη'_lt_θ
    have hη'_cand : η' ∈ cardCand :=
      (mem_sep dCand).mpr ⟨hη'_sγω, oη', collapseRank Hξ ξ Sω, hrk'_onto, hrk'_inj⟩
    exact mem_not_self η' (hθ_min η' hη'_cand η' hη'_lt_θ)
  -- 6. Bijection `funcs (omega V) A ↔ θ` for every `A ⊆ lam` with `∃ b, IsBijM b lam A`:
  have hfuncsA_bij_θ : ∀ A, A ⊆ lam → (∃ b, IsBijM b lam A) →
      ∃ Ψ, Onto Ψ (funcs (omega V) A) θ ∧
        ∀ s₁ s₂, s₁ ∈ funcs (omega V) A → s₂ ∈ funcs (omega V) A →
          app Ψ s₁ = app Ψ s₂ → s₁ = s₂ := by
    intro A _ ⟨b, hb_onto, hb_inj⟩
    let binv : V → V := fun y => desc (fun x => x ∈ lam ∧ app b x = y)
    have hbinv_spec : ∀ y, y ∈ A → binv y ∈ lam ∧ app b (binv y) = y := by
      intro y hy
      obtain ⟨x, hx, hbx⟩ := hb_onto.2 y hy
      have heq : binv y = x := desc_eq ⟨hx, hbx⟩ fun x' ⟨hx', hbx'⟩ =>
        hb_inj x' hx' x hx y hy (hb_onto.1.op_mem.mpr ⟨hx', hbx'.symm⟩)
          (hb_onto.1.op_mem.mpr ⟨hx, hbx.symm⟩)
      rw [heq]; exact ⟨hx, hbx⟩
    have hbinv_left : ∀ x, x ∈ lam → binv (app b x) = x := fun x hx =>
      desc_eq ⟨hx, rfl⟩ fun x' ⟨hx', hbx'⟩ =>
        hb_inj x' hx' x hx (app b x) (hb_onto.1.app hx)
          (hb_onto.1.op_mem.mpr ⟨hx', hbx'.symm⟩) (hb_onto.1.op_mem.mpr ⟨hx, rfl⟩)
    let pullSeq : V → V := fun s => graph (omega V) (fun n => binv (app s n))
    have dpull : ∀ s, T₁ (fun n => binv (app s n)) := fun _ => by unfold binv; definable
    have hpull_mem : ∀ s, s ∈ funcs (omega V) A → pullSeq s ∈ Sω := fun s hs =>
      mem_funcs.mpr (isFun_graph (dpull s) fun n hn =>
        (hbinv_spec (app s n) ((mem_funcs.mp hs).app hn)).1)
    let Ψ := graph (funcs (omega V) A) (fun s => app Bθ (pullSeq s))
    have dΨ : T₁ (fun s => app Bθ (pullSeq s)) := by unfold pullSeq binv; definable
    refine ⟨Ψ, ⟨isFun_graph dΨ fun s hs => hBθ_onto.1.app (hpull_mem s hs), ?_⟩, ?_⟩
    · intro δ hδ
      obtain ⟨u, hu, hBu⟩ := hBθ_onto.2 δ hδ
      have hu_fun := mem_funcs.mp hu
      let s := graph (omega V) (fun n => app b (app u n))
      have hs_in : s ∈ funcs (omega V) A :=
        mem_funcs.mpr (isFun_graph (by definable) fun n hn => hb_onto.1.app (hu_fun.app hn))
      have hpull_s : pullSeq s = u := by
        apply ext; intro z
        rw [(mem_funcs.mp (hpull_mem s hs_in)).mem, hu_fun.mem]
        refine exists_congr fun n => and_congr_right fun hn => ?_
        rw [app_graph (dpull s) hn, app_graph (by definable) hn, hbinv_left (app u n) (hu_fun.app hn)]
      refine ⟨s, hs_in, (app_graph dΨ hs_in).trans ?_⟩
      rw [hpull_s, hBu]
    · intro s₁ s₂ hs₁ hs₂ heq
      rw [app_graph dΨ hs₁, app_graph dΨ hs₂] at heq
      have hp_eq : pullSeq s₁ = pullSeq s₂ :=
        hBθ_inj _ _ (hpull_mem s₁ hs₁) (hpull_mem s₂ hs₂) heq
      have hf₁ := mem_funcs.mp hs₁
      have hf₂ := mem_funcs.mp hs₂
      apply ext; intro z
      rw [hf₁.mem, hf₂.mem]
      refine exists_congr fun n => and_congr_right fun hn => ?_
      have hn_eq : app (pullSeq s₁) n = app (pullSeq s₂) n := by rw [hp_eq]
      rw [app_graph (dpull s₁) hn, app_graph (dpull s₂) hn] at hn_eq
      have hb_eq : app b (binv (app s₁ n)) = app b (binv (app s₂ n)) := congrArg (app b) hn_eq
      rw [(hbinv_spec _ (hf₁.app hn)).2, (hbinv_spec _ (hf₂.app hn)).2] at hb_eq
      rw [hb_eq]
  -- 7. Transfinite recursion of length `θ` building `${}^\omega\lambda$-Jónsson `F_flat ∈ M₂`:
  let HasBijLam : V → Prop := fun A => A ⊆ lam ∧ ∃ b, b ∈ M₁ ∧ IsBijM b lam A
  have hid_lam_M₁ : graph lam (fun x => x) ∈ M₁ :=
    (mem_vRank_succ_iff olam).mpr fun z hz => by
      obtain ⟨x, hx, rfl⟩ := (mem_graph (by definable)).mp hz
      exact vRank_limit_op olam hω_lam hlim_lam (ord_mem_vRank olam hx) (ord_mem_vRank olam hx)
  have hid_lam_bij : HasBijLam lam := by
    refine ⟨fun _ h => h, graph lam (fun x => x), hid_lam_M₁,
      ⟨⟨isFun_graph (by definable) fun _ h => h, fun y hy =>
        ⟨y, hy, app_graph (by definable) hy⟩⟩, ?_⟩⟩
    intro x₁ hx₁ x₂ hx₂ _ _ h1 h2
    have e1 := ((isFun_graph (a := lam) (b := lam) (f := fun x => x) (by definable)
      fun _ h => h).op_mem.mp h1).2.trans (app_graph (by definable) hx₁)
    have e2 := ((isFun_graph (a := lam) (b := lam) (f := fun x => x) (by definable)
      fun _ h => h).op_mem.mp h2).2.trans (app_graph (by definable) hx₂)
    exact e1.symm.trans e2
  let isCodePair : V → V → V → Prop := fun ξ A γ =>
    HasBijLam A ∧ γ ∈ lam ∧ app Bθ (encSeq A γ) = ξ
  let A_at : V → V := fun ξ =>
    ifSet (∃ A, ∃ γ, isCodePair ξ A γ)
      (desc (fun A => ∃ γ, isCodePair ξ A γ)) lam
  let γ_at : V → V := fun ξ =>
    ifSet (∃ A, ∃ γ, isCodePair ξ A γ)
      (desc (fun γ => ∃ A, isCodePair ξ A γ)) (∅ : V)
  have hCode_valid : ∀ ξ, ξ ∈ θ → HasBijLam (A_at ξ) ∧ γ_at ξ ∈ lam := by
    intro ξ _
    by_cases hex : ∃ A, ∃ γ, isCodePair ξ A γ
    · obtain ⟨A₀, γ₀, h₀⟩ := hex
      have hAeq : A_at ξ = A₀ := by
        dsimp only [A_at]; rw [ifSet_pos ⟨A₀, γ₀, h₀⟩]
        refine desc_eq ⟨γ₀, h₀⟩ fun A' ⟨γ', h'⟩ => ?_
        have hB_eq : encSeq A' γ' = encSeq A₀ γ₀ :=
          hBθ_inj _ _ (henc_mem A' γ' h'.1.1 h'.2.1) (henc_mem A₀ γ₀ h₀.1.1 h₀.2.1)
            (h'.2.2.trans h₀.2.2.symm)
        exact (henc_inj A' γ' A₀ γ₀ h'.1.1 h'.2.1 h₀.1.1 h₀.2.1 hB_eq).1
      have hγeq : γ_at ξ = γ₀ := by
        dsimp only [γ_at]; rw [ifSet_pos ⟨A₀, γ₀, h₀⟩]
        refine desc_eq ⟨A₀, h₀⟩ fun γ' ⟨A', h'⟩ => ?_
        have hB_eq : encSeq A' γ' = encSeq A₀ γ₀ :=
          hBθ_inj _ _ (henc_mem A' γ' h'.1.1 h'.2.1) (henc_mem A₀ γ₀ h₀.1.1 h₀.2.1)
            (h'.2.2.trans h₀.2.2.symm)
        exact (henc_inj A' γ' A₀ γ₀ h'.1.1 h'.2.1 h₀.1.1 h₀.2.1 hB_eq).2
      rw [hAeq, hγeq]; exact ⟨h₀.1, h₀.2.1⟩
    · dsimp only [A_at, γ_at]; rw [ifSet_neg hex, ifSet_neg hex]
      exact ⟨hid_lam_bij, h0_lam⟩
  have hCode_hit : ∀ A γ, HasBijLam A → γ ∈ lam →
      ∃ ξ, ξ ∈ θ ∧ A_at ξ = A ∧ γ_at ξ = γ := by
    intro A γ hAb hγ
    let ξ := app Bθ (encSeq A γ)
    have hξ : ξ ∈ θ := hBθ_onto.1.app (henc_mem A γ hAb.1 hγ)
    have hcp : isCodePair ξ A γ := ⟨hAb, hγ, rfl⟩
    have hex : ∃ A', ∃ γ', isCodePair ξ A' γ' := ⟨A, γ, hcp⟩
    refine ⟨ξ, hξ, ?_, ?_⟩
    · dsimp only [A_at]; rw [ifSet_pos hex]
      refine desc_eq ⟨γ, hcp⟩ fun A' ⟨γ', h'⟩ => ?_
      have hB_eq := hBθ_inj _ _ (henc_mem A' γ' h'.1.1 h'.2.1) (henc_mem A γ hAb.1 hγ) h'.2.2
      exact (henc_inj A' γ' A γ h'.1.1 h'.2.1 hAb.1 hγ hB_eq).1
    · dsimp only [γ_at]; rw [ifSet_pos hex]
      refine desc_eq ⟨A, hcp⟩ fun γ' ⟨A', h'⟩ => ?_
      have hB_eq := hBθ_inj _ _ (henc_mem A' γ' h'.1.1 h'.2.1) (henc_mem A γ hAb.1 hγ) h'.2.2
      exact (henc_inj A' γ' A γ h'.1.1 h'.2.1 hAb.1 hγ hB_eq).2
  -- Step function `stepSeq ξ Hrec` selecting the `leastIdx W θ₀`-minimal unused `s ∈ funcs ω (A_at ξ)`:
  let stepSeq : V → V → V := fun ξ Hrec =>
    app W (first (repl (diff (funcs (omega V) (A_at ξ)) (repl ξ (app Hrec))) (leastIdx W θ₀)))
  have dStepSeq : T₂ stepSeq := by
    unfold stepSeq leastIdx A_at isCodePair HasBijLam IsBijM encSeq encVal predNat rkSlice
      collapseRank κseq iterOrdSeq
    definable
  have hStep_local : PredLocal θ (fun x y => x ∈ y) stepSeq := by
    intro ξ hξ u v heq
    have hsame : repl ξ (app u) = repl ξ (app v) := by
      apply ext; intro y
      rw [mem_repl (by definable), mem_repl (by definable)]
      exact ⟨fun ⟨η, hη, e⟩ => ⟨η, hη, e.trans (app_eq_on (heq η (oθ.mem_trans hξ hη) hη))⟩,
        fun ⟨η, hη, e⟩ => ⟨η, hη, e.trans (app_eq_on (heq η (oθ.mem_trans hξ hη) hη)).symm⟩⟩
    dsimp only [stepSeq]
    rw [hsame]
  let seqChoice := recGraph θ (fun x y => x ∈ y) stepSeq
  have hseqChoice_spec : ∀ ξ, ξ ∈ θ →
      app seqChoice ξ ∈ funcs (omega V) (A_at ξ) ∧
      (∀ η, η ∈ ξ → app seqChoice η ≠ app seqChoice ξ) := by
    intro ξ hξ
    have hev : app seqChoice ξ = stepSeq ξ seqChoice :=
      (mem_wfOn θ).rec_eq (by definable) dStepSeq hStep_local hξ
    obtain ⟨⟨hA_sub, b, _, hb_bij⟩, _⟩ := hCode_valid ξ hξ
    obtain ⟨Ψ, hΨ_onto, _⟩ := hfuncsA_bij_θ (A_at ξ) hA_sub ⟨b, hb_bij⟩
    let FA := funcs (omega V) (A_at ξ)
    let U := diff FA (repl ξ (app seqChoice))
    have hU_ne : U ≠ ∅ := by
      intro hU_emp
      have hFA_sub : FA ⊆ repl ξ (app seqChoice) := by
        intro s hs
        by_cases hmem : s ∈ repl ξ (app seqChoice)
        · exact hmem
        · have hm : s ∈ U := mem_diff.mpr ⟨hs, hmem⟩
          rw [hU_emp] at hm
          exact (not_mem_empty s hm).elim
      let hsurj_fn := graph ξ (fun η =>
        ifSet (app seqChoice η ∈ FA) (app Ψ (app seqChoice η)) (∅ : V))
      have dhf : T₁ (fun η =>
        ifSet (app seqChoice η ∈ FA) (app Ψ (app seqChoice η)) (∅ : V)) := by definable
      have hh_onto : Onto hsurj_fn ξ θ := by
        refine ⟨isFun_graph dhf fun η _ => ?_, fun δ hδ => ?_⟩
        · by_cases h1 : app seqChoice η ∈ FA
          · rw [ifSet_pos h1]; exact hΨ_onto.1.app h1
          · rw [ifSet_neg h1]; exact h0_θ
        · obtain ⟨s, hsFA, hΨs⟩ := hΨ_onto.2 δ hδ
          obtain ⟨η, hηξ, hs_eq⟩ := (mem_repl (by definable)).mp (hFA_sub s hsFA)
          refine ⟨η, hηξ, (app_graph dhf hηξ).trans ?_⟩
          rw [← hs_eq, ifSet_pos hsFA, hΨs]
      exact hθ_no_surj_lt ξ hξ hsurj_fn hh_onto
    have hFA_sub_Sω : FA ⊆ Sω := fun s hs =>
      mem_funcs.mpr ⟨(mem_funcs.mp hs).1, fun n hn => hA_sub _ ((mem_funcs.mp hs).app hn)⟩
    obtain ⟨s₀, hs₀U⟩ := exists_mem hU_ne
    have hdIdx : T₁ (leastIdx W θ₀) := by unfold leastIdx; definable
    let idxSet := repl U (leastIdx W θ₀)
    have hidx_ne : idxSet ≠ ∅ :=
      neEmpty_of_mem ((mem_repl hdIdx).mpr ⟨s₀, hs₀U, rfl⟩)
    have hidx_sub : idxSet ⊆ θ₀ := by
      intro ζ hζ
      obtain ⟨s, hsU, rfl⟩ := (mem_repl hdIdx).mp hζ
      exact (leastIdx_mem_and_app oθ₀ hW (hSω_sub_M₁ s (hFA_sub_Sω s (mem_diff.mp hsU).1))).1
    have hfirst_in : first idxSet ∈ idxSet := first_mem oθ₀ hidx_sub hidx_ne
    obtain ⟨s_min, hs_min_U, hmin_eq⟩ := (mem_repl hdIdx).mp hfirst_in
    have hW_smin : app W (first idxSet) = s_min := by
      rw [hmin_eq]
      exact (leastIdx_mem_and_app oθ₀ hW
        (hSω_sub_M₁ s_min (hFA_sub_Sω s_min (mem_diff.mp hs_min_U).1))).2
    have hval_eq : app seqChoice ξ = s_min := hev.trans hW_smin
    rw [hval_eq]
    obtain ⟨hs_FA, hs_not_rep⟩ := mem_diff.mp hs_min_U
    refine ⟨hs_FA, fun η hη heq => hs_not_rep ?_⟩
    exact (mem_repl (by definable)).mpr ⟨η, hη, heq.symm⟩
  have hseqChoice_inj : ∀ ξ₁ ξ₂, ξ₁ ∈ θ → ξ₂ ∈ θ →
      app seqChoice ξ₁ = app seqChoice ξ₂ → ξ₁ = ξ₂ := by
    intro ξ₁ ξ₂ h₁ h₂ heq
    rcases (oθ.mem h₁).trichotomy (oθ.mem h₂) with hlt | hsame | hgt
    · exact ((hseqChoice_spec ξ₂ h₂).2 ξ₁ hlt heq).elim
    · exact hsame
    · exact ((hseqChoice_spec ξ₁ h₁).2 ξ₂ hgt heq.symm).elim
  -- Define `Fval : V → V` and flat-coded graph `Fflat ∈ M₂ = vRank (succ (succ lam))`:
  let Fval : V → V := fun s =>
    ifSet (∃ ξ, ξ ∈ θ ∧ app seqChoice ξ = s)
      (γ_at (desc (fun ξ => ξ ∈ θ ∧ app seqChoice ξ = s))) (∅ : V)
  have hFval_in_lam : ∀ s, s ∈ Sω → Fval s ∈ lam := by
    intro s _
    by_cases hex : ∃ ξ, ξ ∈ θ ∧ app seqChoice ξ = s
    · obtain ⟨ξ₀, hξ₀, hs₀⟩ := hex
      dsimp only [Fval]; rw [ifSet_pos ⟨ξ₀, hξ₀, hs₀⟩]
      have hdesc : desc (fun ξ => ξ ∈ θ ∧ app seqChoice ξ = s) = ξ₀ :=
        desc_eq ⟨hξ₀, hs₀⟩ fun ξ' ⟨hξ', hs'⟩ =>
          hseqChoice_inj ξ' ξ₀ hξ' hξ₀ (hs'.trans hs₀.symm)
      rw [hdesc]
      exact (hCode_valid ξ₀ hξ₀).2
    · dsimp only [Fval]; rw [ifSet_neg hex]; exact h0_lam
  have hFval_at_seq : ∀ ξ, ξ ∈ θ → Fval (app seqChoice ξ) = γ_at ξ := by
    intro ξ hξ
    have hex : ∃ ξ', ξ' ∈ θ ∧ app seqChoice ξ' = app seqChoice ξ := ⟨ξ, hξ, rfl⟩
    dsimp only [Fval]; rw [ifSet_pos hex]
    have hdesc : desc (fun ξ' => ξ' ∈ θ ∧ app seqChoice ξ' = app seqChoice ξ) = ξ :=
      desc_eq ⟨hξ, rfl⟩ fun ξ' ⟨hξ', hs'⟩ => hseqChoice_inj ξ' ξ hξ' hξ hs'
    rw [hdesc]
  have hflatPair_Sω_M₁ : ∀ s γ, s ∈ Sω → γ ∈ lam → flatPair s γ ∈ M₁ := by
    intro s γ hs hγ
    have hs_sub : s ⊆ vL := (mem_vRank_succ_iff olam).mp (hSω_sub_M₁ s hs)
    have hγ_sub : γ ⊆ vL := fun α hα => ord_mem_vRank olam (olam.mem_trans hγ hα)
    have h0_vL : (∅ : V) ∈ vL := ord_mem_vRank olam h0_lam
    have h1_vL : succ (∅ : V) ∈ vL := ord_mem_vRank olam h1_lam
    refine (mem_vRank_succ_iff olam).mpr fun w hw => ?_
    rcases mem_bin.mp hw with hw0 | hw1
    · obtain ⟨u, hu, rfl⟩ := (mem_repl (by definable)).mp hw0
      exact vRank_limit_op olam hω_lam hlim_lam h0_vL (hs_sub u hu)
    · obtain ⟨v, hv, rfl⟩ := (mem_repl (by definable)).mp hw1
      exact vRank_limit_op olam hω_lam hlim_lam h1_vL (hγ_sub v hv)
  let Fflat := sep M₁ (fun z => ∃ s, s ∈ Sω ∧ z = flatPair s (Fval s))
  have dFflat : D₁ (fun z => ∃ s, s ∈ Sω ∧ z = flatPair s (Fval s)) := by
    unfold Fval γ_at isCodePair HasBijLam IsBijM encSeq encVal predNat rkSlice
      collapseRank leastIdx κseq iterOrdSeq seqChoice stepSeq A_at flatPair
    definable
  have hFflat_M₂ : Fflat ∈ M₂ :=
    (mem_vRank_succ_iff olam.succ).mpr fun z hz => ((mem_sep dFflat).mp hz).1
  -- 8. Verify `JonssonFlatM M₂ ∅ (succ ∅) (omega V) lam Fflat` and push along `ee : M₂ ≺ M₂`:
  have hJonsson_hold : JonssonFlatM M₂ (∅ : V) (succ (∅ : V)) (omega V) lam Fflat := by
    refine ⟨?_, ?_⟩
    · intro s _ γ₁ _ γ₂ _ z₁ _ hz₁ z₂ _ hz₂ h1 h2
      rw [isFlatPairM_iff.mp hz₁] at h1
      rw [isFlatPairM_iff.mp hz₂] at h2
      obtain ⟨_, s₁, _, heq1⟩ := (mem_sep dFflat).mp h1
      obtain ⟨_, s₂, _, heq2⟩ := (mem_sep dFflat).mp h2
      obtain ⟨rfl, hγ₁_eq⟩ := flatPair_inj heq1
      obtain ⟨hs_eq, hγ₂_eq⟩ := flatPair_inj heq2
      rw [hγ₁_eq, hγ₂_eq, hs_eq]
    · intro A _ hA_sub ⟨b, _, hb_bij⟩ γ hγ
      have hb_M₁ : b ∈ M₁ := (mem_vRank_succ_iff olam).mpr fun z hz => by
        obtain ⟨x, hx, rfl⟩ := hb_bij.1.1.mem.mp hz
        exact vRank_limit_op olam hω_lam hlim_lam
          (ord_mem_vRank olam hx) (ord_mem_vRank olam (hA_sub _ (hb_bij.1.1.app hx)))
      obtain ⟨ξ, hξ, hAξ, hγξ⟩ := hCode_hit A γ ⟨hA_sub, b, hb_M₁, hb_bij⟩ hγ
      let s := app seqChoice ξ
      have hs_FA : s ∈ funcs (omega V) A := hAξ ▸ (hseqChoice_spec ξ hξ).1
      have hs_Sω : s ∈ Sω :=
        mem_funcs.mpr ⟨(mem_funcs.mp hs_FA).1, fun n hn => hA_sub _ ((mem_funcs.mp hs_FA).app hn)⟩
      have hFs : Fval s = γ := (hFval_at_seq ξ hξ).trans hγξ
      have hz_M₁ : flatPair s γ ∈ M₁ := hflatPair_Sω_M₁ s γ hs_Sω hγ
      refine ⟨s, hsub_12 (hSω_sub_M₁ s hs_Sω), mem_funcs.mp hs_FA,
        flatPair s γ, hsub_12 hz_M₁, isFlatPairM_iff.mpr rfl, ?_⟩
      exact (mem_sep dFflat).mpr ⟨hz_M₁, s, hs_Sω, hFs ▸ rfl⟩
  have h0_M₂ : (∅ : V) ∈ M₂ := hsub_02 (ord_mem_vRank olam h0_lam)
  have h1_M₂ : succ (∅ : V) ∈ M₂ := hsub_02 (ord_mem_vRank olam h1_lam)
  have hj_0 : app j (∅ : V) = (∅ : V) := hj_fix_ω (∅ : V) empty_mem_omega
  have hj_1 : app j (succ (∅ : V)) = succ (∅ : V) :=
    hj_fix_ω (succ (∅ : V)) (succ_mem_omega empty_mem_omega)
  have hJonsson_pushed : JonssonFlatM M₂ (∅ : V) (succ (∅ : V)) (omega V) lam (app j Fflat) := by
    have h1 := (UP.emb5_st (p := fun M a b c d e => JonssonFlatM M a b c d e)
      (UP.jonssonFlatM UT.last.old.old.old.old UT.last.old.old.old
        UT.last.old.old UT.last.old .last)
      hM₂_st hM₂_st ee h0_M₂ h1_M₂ hω_M₂ hlam_M₂ hFflat_M₂).mp hJonsson_hold
    rwa [hj_0, hj_1, hj_ω, hj_lam] at h1
  -- 9. Instantiate `hJonsson_pushed` at `A := repl lam (app j)` and `γ := κ₀`:
  let jLam := repl lam (app j)
  have hj_in_lam : ∀ α, α ∈ lam → app j α ∈ lam := fun α hα => by
    have h1 := (ee.preserves (hsub_02 (ord_mem_vRank olam hα)) hlam_M₂).mp hα
    rwa [hj_lam] at h1
  have hjLam_sub : jLam ⊆ lam := by
    intro y hy
    obtain ⟨α, hα, rfl⟩ := (mem_repl dj).mp hy
    exact hj_in_lam α hα
  have hjLam_M₂ : jLam ∈ M₂ := hsub_12 ((mem_vRank_succ_iff olam).mpr fun y hy =>
    ord_mem_vRank olam (hjLam_sub y hy))
  let bj := graph lam (app j)
  have hbj_fun : IsFun bj lam jLam :=
    isFun_graph dj fun α hα => (mem_repl dj).mpr ⟨α, hα, rfl⟩
  have hbj_M₂ : bj ∈ M₂ := hsub_12 ((mem_vRank_succ_iff olam).mpr fun z hz => by
    obtain ⟨α, hα, rfl⟩ := hbj_fun.mem.mp hz
    exact vRank_limit_op olam hω_lam hlim_lam
      (ord_mem_vRank olam hα) (ord_mem_vRank olam (hjLam_sub _ (hbj_fun.app hα))))
  have hbj_bij : IsBijM bj lam jLam := by
    refine ⟨⟨hbj_fun, fun y hy => ?_⟩, ?_⟩
    · obtain ⟨α, hα, rfl⟩ := (mem_repl dj).mp hy
      exact ⟨α, hα, app_graph dj hα⟩
    · intro α₁ hα₁ α₂ hα₂ _ _ h1 h2
      have e1 : app j α₁ = app bj α₁ := (app_graph dj hα₁).symm
      have e2 : app j α₂ = app bj α₂ := (app_graph dj hα₂).symm
      have heq : app j α₁ = app j α₂ := by
        rw [e1, e2, ← (hbj_fun.op_mem.mp h1).2, ← (hbj_fun.op_mem.mp h2).2]
      exact (ee.injective (hsub_02 (ord_mem_vRank olam hα₁))
        (hsub_02 (ord_mem_vRank olam hα₂))).mpr heq
  obtain ⟨s, hs_M₂, hs_fun, z', hz'_M₂, hz'_fp, hz'_in⟩ :=
    hJonsson_pushed.2 jLam hjLam_M₂ hjLam_sub ⟨bj, hbj_M₂, hbj_bij⟩ κ₀ hκ₀_lam
  -- 10. Pull `s : omega V → j[lam]` back to `t : omega V → lam` with `app j t = s`:
  let preJ : V → V := fun y => desc (fun α => α ∈ lam ∧ app j α = y)
  have hpreJ_spec : ∀ n, n ∈ omega V → preJ (app s n) ∈ lam ∧ app j (preJ (app s n)) = app s n := by
    intro n hn
    obtain ⟨α, hα, hαeq⟩ := (mem_repl dj).mp (hs_fun.app hn)
    have hαeq' : app j α = app s n := hαeq.symm
    have heq : preJ (app s n) = α := desc_eq ⟨hα, hαeq'⟩ fun α' ⟨hα', hα'eq⟩ =>
      (ee.injective (hsub_02 (ord_mem_vRank olam hα'))
        (hsub_02 (ord_mem_vRank olam hα))).mpr (hα'eq.trans hαeq'.symm)
    rw [heq]; exact ⟨hα, hαeq'⟩
  let t := graph (omega V) (fun n => preJ (app s n))
  have dt : T₁ (fun n => preJ (app s n)) := by unfold preJ; definable
  have ht_fun : IsFun t (omega V) lam :=
    isFun_graph dt fun n hn => (hpreJ_spec n hn).1
  have ht_Sω : t ∈ Sω := mem_funcs.mpr ht_fun
  have ht_M₂ : t ∈ M₂ := hsub_12 (hSω_sub_M₁ t ht_Sω)
  have hjt_fun : IsFun (app j t) (omega V) lam := by
    have h1 := (UP.emb3 (p := fun _ g a b => IsFun g a b)
      (UP.isFun subTr_tr161 UT.last.old.old UT.last.old .last)
      hM₂_st hM₂_st ee ht_M₂ hω_M₂ hlam_M₂).mp ht_fun
    rwa [hj_ω, hj_lam] at h1
  have hjt_eq_s : app j t = s := by
    apply ext; intro w
    rw [hjt_fun.mem, hs_fun.mem]
    refine exists_congr fun n => and_congr_right fun hn => ?_
    have hn_M₂ : n ∈ M₂ := hsub_02 (ord_mem_vRank olam (olam.mem_trans hω_lam hn))
    have htn_M₂ : app t n ∈ M₂ := hsub_02 (ord_mem_vRank olam (ht_fun.app hn))
    have hop_pushed := (UP.emb3 (p := fun _ a b g => op a b ∈ g)
      (UP.opMem subTr_tr161 UT.last.old.old UT.last.old .last)
      hM₂_st hM₂_st ee hn_M₂ htn_M₂ ht_M₂).mp (ht_fun.op_mem.mpr ⟨hn, rfl⟩)
    rw [hj_fix_ω n hn, app_graph dt hn, (hpreJ_spec n hn).2] at hop_pushed
    rw [← (hjt_fun.op_mem.mp hop_pushed).2]
  -- Push `(t, δ := Fval t, z := flatPair t δ ∈ Fflat)` along `ee : M₂ ≺ M₂` and collide with `κ₀`:
  let δ := Fval t
  have hδ_lam : δ ∈ lam := hFval_in_lam t ht_Sω
  have hδ_M₂ : δ ∈ M₂ := hsub_02 (ord_mem_vRank olam hδ_lam)
  let z := flatPair t δ
  have hz_M₁ : z ∈ M₁ := hflatPair_Sω_M₁ t δ ht_Sω hδ_lam
  have hz_M₂ : z ∈ M₂ := hsub_12 hz_M₁
  have hz_in_F : z ∈ Fflat := (mem_sep dFflat).mpr ⟨hz_M₁, t, ht_Sω, rfl⟩
  have hjz_fp : IsFlatPairM M₂ (∅ : V) (succ (∅ : V)) (app j z) s (app j δ) := by
    have h1 := (UP.emb5_st (p := fun M a b c d e => IsFlatPairM M a b c d e)
      (UP.isFlatPairM UT.last.old.old.old.old UT.last.old.old.old
        UT.last.old.old UT.last.old .last)
      hM₂_st hM₂_st ee h0_M₂ h1_M₂ hz_M₂ ht_M₂ hδ_M₂).mp (isFlatPairM_iff.mpr rfl)
    rwa [hj_0, hj_1, hjt_eq_s] at h1
  have hjz_in : app j z ∈ app j Fflat := (ee.preserves hz_M₂ hFflat_M₂).mp hz_in_F
  have hjδ_lam : app j δ ∈ lam := hj_in_lam δ hδ_lam
  have hjδ_eq_κ₀ : app j δ = κ₀ :=
    hJonsson_pushed.1 s hs_M₂ (app j δ) hjδ_lam κ₀ hκ₀_lam
      (app j z) (ee.1.app hz_M₂) hjz_fp z' hz'_M₂ hz'_fp hjz_in hz'_in
  -- Final critical-point non-attainment contradiction:
  rcases (olam.mem hδ_lam).trichotomy cjc.1 with hlt | heq | hgt
  · have hfix := cjc.2.2 δ hlt
    exact mem_not_self κ₀ ((hfix.symm.trans hjδ_eq_κ₀) ▸ hlt)
  · rw [heq] at hjδ_eq_κ₀; exact cjc.2.1 hjδ_eq_κ₀
  · have hκ₀_M₂ : κ₀ ∈ M₂ := hsub_02 (ord_mem_vRank olam hκ₀_lam)
    have hlt_j : app j κ₀ ∈ app j δ := (ee.preserves hκ₀_M₂ hδ_M₂).mp hgt
    rw [hjδ_eq_κ₀] at hlt_j
    exact mem_not_self κ₀ (cjc.1.mem_trans hlt_j hκ₀_lt_jκ₀)

/-! ## 4. Rank-into-Rank Below `κ` Choice Cliff & End-to-End Theorem 3D (`OneExtendible κ` + `FirstOrderTR0 κ`) -/

/-- **First-Order `ZF` Theorem 2 (`no_closedRank_elem_rankSup_lt_wellOrder_vRank_succ`):**
    For any `ClosedRank κ` and any `q : vRank κ ≺ vRank κ` with `CriticalAt q κ₀` (`κ₀ ∈ κ`)
    whose critical supremum `λ := rankSup q κ₀` lies strictly below `κ` (`λ ∈ κ`, `Ord λ`,
    `κ₀ ∈ λ`, `app q λ = λ` — sharpening the exact `λ(q) < κ` guard separating Kunen refutation
    from `ZFC + I_3(κ)`!), **`WellOrderable (vRank (succ λ))` (`WO(V_{λ+1})`) proves `False`**! -/
theorem no_closedRank_elem_rankSup_lt_wellOrder_vRank_succ {κ q κ₀ : V}
    (cκ : ClosedRank κ)
    (eq : Elementary (vRank κ) q)
    (cqc : CriticalAt q κ₀)
    (olam : Ord (rankSup q κ₀))
    (hlam_κ : rankSup q κ₀ ∈ κ)
    (hκ₀_lam : κ₀ ∈ rankSup q κ₀)
    (hq_lam : app q (rankSup q κ₀) = rankSup q κ₀)
    (hWO : WellOrderable (vRank (succ (rankSup q κ₀)))) :
    False := by
  let lam := rankSup q κ₀
  have hMκ : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have hss_κ : succ (succ lam) ∈ κ := cκ.limit _ (cκ.limit lam hlam_κ)
  have hss_M : succ (succ lam) ∈ vRank κ := ord_mem_vRank cκ.ord hss_κ
  have hvss_M : vRank (succ (succ lam)) ∈ vRank κ := vRank_mem_vRank cκ.ord hss_κ
  have hq_succ : ∀ α, α ∈ κ → app q (succ α) = succ (app q α) := fun α hα =>
    (UP.emb2 (p := fun _ a b => b = succ a) (UP.isSucc (fun _ h => h.trans) UT.last.old .last)
      hMκ hMκ eq.toElemEmb (ord_mem_vRank cκ.ord hα)
      (ord_mem_vRank cκ.ord (cκ.limit α hα))).mp rfl
  have hq_ss : app q (succ (succ lam)) = succ (succ lam) := by
    rw [hq_succ (succ lam) (cκ.limit lam hlam_κ), hq_succ lam hlam_κ, hq_lam]
  have hq_vss : app q (vRank (succ (succ lam))) = vRank (succ (succ lam)) := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hMκ hMκ eq.toElemEmb hss_M hvss_M).mp
      ((isVRankM_iff hMκ olam.succ.succ hss_M hvss_M).mpr rfl)
    rw [hq_ss] at h1
    exact (isVRankM_iff hMκ olam.succ.succ hss_M (eq.toElemEmb.1.app hvss_M)).mp h1
  let j := graph (vRank (succ (succ lam))) (app q)
  have ej : Elementary (vRank (succ (succ lam))) j :=
    elementary_restrict_submodel (trans_vRank cκ.ord) hvss_M eq hq_vss
  have dq : T₁ (app q) := by definable
  have dj : T₁ (app j) := by definable
  have hκ₀_vss : κ₀ ∈ vRank (succ (succ lam)) :=
    ord_mem_vRank olam.succ.succ
      (olam.succ.succ.mem_trans (self_mem_succ _) (mem_succ.mpr (.inl hκ₀_lam)))
  have cjc : CriticalAt j κ₀ := by
    refine ⟨cqc.1, ?_, fun α hα => ?_⟩
    · rw [app_graph dq hκ₀_vss]; exact cqc.2.1
    · have hα_vss : α ∈ vRank (succ (succ lam)) :=
        ord_mem_vRank olam.succ.succ
          (olam.succ.succ.mem_trans (self_mem_succ _)
            (mem_succ.mpr (.inl (olam.mem_trans hκ₀_lam hα))))
      rw [app_graph dq hα_vss]; exact cqc.2.2 α hα
  -- Verify `iterOrdSeq j κ₀` agrees pointwise with `iterOrdSeq q κ₀`, so `rankSup j κ₀ = lam`:
  have hiter_in_lam : ∀ n, n ∈ omega V → app (iterOrdSeq q κ₀) n ∈ lam := by
    obtain ⟨hinc, _, _⟩ := eq.vRank_props cκ
    have hκ₀_κ : κ₀ ∈ κ := cκ.ord.mem_trans hlam_κ hκ₀_lam
    have hκ₀_lt : κ₀ ∈ app q κ₀ :=
      (hinc κ₀ hκ₀_κ).2.resolve_left (Ne.symm cqc.2.1)
    have h_in_κ : ∀ n, n ∈ omega V → app (iterOrdSeq q κ₀) n ∈ κ := by
      refine omega_induction (fun n => app (iterOrdSeq q κ₀) n ∈ κ)
        (by unfold iterOrdSeq; definable) ?_ ?_
      · unfold iterOrdSeq; rw [omegaRec_zero dq]; exact hκ₀_κ
      · intro n hn ihn; unfold iterOrdSeq; rw [omegaRec_succ dq hn]; exact (hinc _ ihn).1
    have h_step : ∀ n, n ∈ omega V →
        app (iterOrdSeq q κ₀) n ∈ app (iterOrdSeq q κ₀) (succ n) := by
      refine omega_induction
        (fun n => app (iterOrdSeq q κ₀) n ∈ app (iterOrdSeq q κ₀) (succ n))
        (by unfold iterOrdSeq; definable) ?_ ?_
      · unfold iterOrdSeq
        rw [omegaRec_zero dq, omegaRec_succ dq empty_mem_omega, omegaRec_zero dq]
        exact hκ₀_lt
      · intro n hn ihn
        have e1 : app (iterOrdSeq q κ₀) (succ n) = app q (app (iterOrdSeq q κ₀) n) :=
          omegaRec_succ dq hn
        have e2 : app (iterOrdSeq q κ₀) (succ (succ n)) =
            app q (app (iterOrdSeq q κ₀) (succ n)) := omegaRec_succ dq (succ_mem_omega hn)
        rw [e1, e2]
        exact (eq.toElemEmb.preserves (ord_mem_vRank cκ.ord (h_in_κ n hn))
          (ord_mem_vRank cκ.ord (h_in_κ (succ n) (succ_mem_omega hn)))).mp ihn
    intro n hn
    exact mem_un.mpr ⟨app (iterOrdSeq q κ₀) (succ n),
      (mem_repl (by definable)).mpr ⟨succ n, succ_mem_omega hn, rfl⟩, h_step n hn⟩
  have hiter_eq : ∀ n, n ∈ omega V → app (iterOrdSeq j κ₀) n = app (iterOrdSeq q κ₀) n := by
    refine omega_induction
      (fun n => app (iterOrdSeq j κ₀) n = app (iterOrdSeq q κ₀) n)
      (by unfold iterOrdSeq; definable) ?_ ?_
    · unfold iterOrdSeq; rw [omegaRec_zero dj, omegaRec_zero dq]
    · intro n hn ihn
      have e1 : app (iterOrdSeq j κ₀) (succ n) = app j (app (iterOrdSeq j κ₀) n) :=
        omegaRec_succ dj hn
      have e2 : app (iterOrdSeq q κ₀) (succ n) = app q (app (iterOrdSeq q κ₀) n) :=
        omegaRec_succ dq hn
      rw [e1, e2, ihn]
      have hqn_vss : app (iterOrdSeq q κ₀) n ∈ vRank (succ (succ lam)) :=
        ord_mem_vRank olam.succ.succ
          (olam.succ.succ.mem_trans (self_mem_succ _)
            (mem_succ.mpr (.inl (hiter_in_lam n hn))))
      exact app_graph dq hqn_vss
  have hsup_eq : lam = rankSup j κ₀ := by
    apply ext; intro z
    rw [show lam = rankSup q κ₀ from rfl, rankSup, rankSup, iterOrdSup, iterOrdSup,
        mem_un, mem_un]
    constructor
    · rintro ⟨w, hw, hzw⟩
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hw
      exact ⟨app (iterOrdSeq j κ₀) n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩,
        (hiter_eq n hn).symm ▸ hzw⟩
    · rintro ⟨w, hw, hzw⟩
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hw
      exact ⟨app (iterOrdSeq q κ₀) n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩,
        (hiter_eq n hn) ▸ hzw⟩
  exact no_i1_rankSup_wellOrder_vRank_succ olam ej cjc hκ₀_lam hsup_eq hWO

/-- **First-Order `ZF` Theorem 3 (`no_1extendible_elem_vRank_wellOrder_vRank_succ_lambda` — Theorem 3D Sharp `WO(V_{λ+1})` Form):**
    Under any 1-extendible witness `(κ, H, p)` and ANY single elementary self-embedding
    `q : vRank κ ≺ vRank κ` with `CriticalAt q κ₀` (`κ₀ ∈ κ`), `OneExtendible κ` automatically
    forces `λ := rankSup q κ₀ ∈ κ` (`oneExtendible_rankSup_props`), refuting
    **`WellOrderable (vRank (succ (rankSup q κ₀)))` (`WO(V_{λ+1})`)** (`⊢ False`)! -/
theorem no_1extendible_elem_vRank_wellOrder_vRank_succ_lambda {κ H p q κ₀ : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q κ₀) (hκ₀_κ : κ₀ ∈ κ)
    (hWO : WellOrderable (vRank (succ (rankSup q κ₀)))) :
    False := by
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨_, olam, hlam_κ, hκ₀_lam, hq_lam⟩ :=
    oneExtendible_rankSup_props oκ oH ep cp eq cqc hκ₀_κ
  exact no_closedRank_elem_rankSup_lt_wellOrder_vRank_succ
    cκ eq cqc olam hlam_κ hκ₀_lam hq_lam hWO

/-- **First-Order `ZF` Theorem 4 (`no_1extendible_firstOrderTR0_wellOrder_vRank` — Theorem 3D `WO(V_κ)` Form):**
    Pure `ZF` refutes **`OneExtendible κ ∧ FirstOrderTR0 κ ∧ WellOrderable (vRank κ)`**
    (and a fortiori `FirstOrderTR κ` or `FirstOrderTRAmenable κ` + `WO(V_κ)` → **`False`**)! -/
theorem no_1extendible_firstOrderTR0_wellOrder_vRank {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hTR0 : FirstOrderTR0 κ)
    (hWO : WellOrderable (vRank κ)) :
    False := by
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  have h0_vκ : (∅ : V) ∈ vRank κ :=
    ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem empty_mem_omega)
  obtain ⟨q, κ₀, eq, cqc, hκ₀_κ, _⟩ := hTR0 (∅ : V) h0_vκ
  obtain ⟨_, olam, hlam_κ, _, _⟩ :=
    oneExtendible_rankSup_props oκ oH ep cp eq cqc hκ₀_κ
  have hslam_κ : succ (rankSup q κ₀) ∈ κ := cκ.limit _ hlam_κ
  have hv_sub : vRank (succ (rankSup q κ₀)) ⊆ vRank κ :=
    vRank_mono_sub olam.succ oκ (oκ.mem_subset hslam_κ)
  exact no_1extendible_elem_vRank_wellOrder_vRank_succ_lambda oκ oH ep cp eq cqc hκ₀_κ
    (wellOrderable_mono hv_sub hWO)

/-! ## 5. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.no_i1_rankSup_wellOrder_vRank_succ
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ₀ : V,
      Ord lam → Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ₀ → κ₀ ∈ lam → lam = rankSup j κ₀ →
      WellOrderable (vRank (succ lam)) → False := by
  letI := m.modelsZF.interface
  intro lam j κ₀ olam ej cjc hκ₀ hsup hWO
  exact _root_.Bk.no_i1_rankSup_wellOrder_vRank_succ olam ej cjc hκ₀ hsup hWO

theorem ModelsZFAxioms.no_closedRank_elem_rankSup_lt_wellOrder_vRank_succ
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q κ₀ : V,
      ClosedRank κ → Elementary (vRank κ) q → CriticalAt q κ₀ →
      Ord (rankSup q κ₀) → rankSup q κ₀ ∈ κ → κ₀ ∈ rankSup q κ₀ →
      app q (rankSup q κ₀) = rankSup q κ₀ →
      WellOrderable (vRank (succ (rankSup q κ₀))) → False := by
  letI := m.modelsZF.interface
  intro κ q κ₀ cκ eq cqc olam hlam hκ₀ hqlam hWO
  exact _root_.Bk.no_closedRank_elem_rankSup_lt_wellOrder_vRank_succ
    cκ eq cqc olam hlam hκ₀ hqlam hWO

theorem ModelsZFAxioms.no_1extendible_elem_vRank_wellOrder_vRank_succ_lambda
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q κ₀ : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank κ) q → CriticalAt q κ₀ → κ₀ ∈ κ →
      WellOrderable (vRank (succ (rankSup q κ₀))) → False := by
  letI := m.modelsZF.interface
  intro κ H p q κ₀ oκ oH ep cp eq cqc hκ₀ hWO
  exact _root_.Bk.no_1extendible_elem_vRank_wellOrder_vRank_succ_lambda
    oκ oH ep cp eq cqc hκ₀ hWO

theorem ModelsZFAxioms.no_1extendible_firstOrderTR0_wellOrder_vRank
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      FirstOrderTR0 κ → WellOrderable (vRank κ) → False := by
  letI := m.modelsZF.interface
  intro κ H p oκ oH ep cp hTR0 hWO
  exact _root_.Bk.no_1extendible_firstOrderTR0_wellOrder_vRank oκ oH ep cp hTR0 hWO

end
end Bk
