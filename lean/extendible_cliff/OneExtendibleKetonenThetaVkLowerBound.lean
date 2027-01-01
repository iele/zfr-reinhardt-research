import OneExtendibleKHThetaVkPlusOneGapCliff

/-!
# Pure-`ZF` Ketonen Supremum Lower Bound `sup_{W ∈ KW κ κ} (succ (kRank W)) ≥ Θ(V_κ)` & Exact `Θ(V_κ)`–`Θ(V_{κ+1})` Sandwich (`Wave 52 Gen-160`, `LW-488`..`LW-490`, 93rd Audit)

Historic `Gen-160` / **250th Lean 4 Module** / **`210,000+` Verified Lean 4 Lines** / **18th `extendible_cliff/` Module** / **490th Structural Lemma** Milestone!

Closes the **pure choiceless `ZF` lower bound of Theorem 1(1)** in
`docs/topics/04_second_order_and_tr/one_extendible_totally_reinhardt_boundaries.md` (line 37)
end-to-end over `Bk.ModelsZFAxioms V` (**zero `TR`, zero `AC`, zero `DC`** — from
`OneExtendible κ` `(κ, H, p)` alone!), while avoiding ordinal multiplication `κ · γ` and both
left/right ordinal-addition absorption traps (`Wave52Gen160T2`, 93rd Structural Audit `LW-489`):

1. **Principal & Trace `KW` Membership + Regressive Pullback (`prin_mem_KW`, `oneExtendible_traceLaws`, `oneExtendible_trace_mem_KW`, `oneExtendible_strictMono_push_KRel`)**:
   - Every principal ultrafilter `prin ζ ξ := sep (pow ζ) (fun A => ξ ∈ A)` (`ξ ∈ ζ ∈ κ`) lies in
     `KW κ ζ` via `mem_KW_of_measure` with evaluation measure `m(f) := app f ξ`.
   - Every 1-extendible trace `trace p κ η` (`η ∈ H`) lies in `KW κ κ`.
   - Given `g₁, g₂ : κ → κ` with `g₂` injective on `κ` and `app (app p g₁) κ ∈ app (app p g₂) κ`,
     the regressive principal-ultrafilter family `w(ζ) := prin ζ (hVal ζ)` on
     `Y := {g₂(ξ) | ξ ∈ κ ∧ g₁(ξ) ∈ g₂(ξ)}` witnesses
     **`KRel κ κ (trace p κ (app (app p g₁) κ)) (trace p κ (app (app p g₂) κ))`**.
2. **Parameter-Free Gödel Square Pairing (`sqPair`) Inside `ClosedRank κ`**:
   - Defined as `app (rank (sqDom (succ (bin x y))) sqLtOrd) (op x y)` on ordinals, eliminating
     ordinal multiplication `κ · γ`, injective on ordinals (`sqPair_inj`), strictly increasing in
     **both** coordinates simultaneously (`sqPair_lt_left`, `sqPair_lt_right`), and closed inside
     every `ClosedRank κ` (`sqPair_mem_closedRank`).
3. **Cut-Rank Collapse (`cutRankFun`) & First-Order `IsCutCollapseMapM` Transfer (`oneExtendible_cutRankFun_push_eval`)**:
   - For any `Z₀ ⊆ vRank κ`, `Ord β` (`β ∈ H`), and surjection `Onto f₀ Z₀ β`, the canonical
     prewellorder `pwoRel Z₀ f₀ ⊆ vRank κ` (`∈ vRank (succ κ)`) induces a cut-collapse function
     `f_β := cutRankFun κ Z₀ (pwoRel Z₀ f₀) : κ → κ` (`∈ vRank (succ κ)`).
   - Pushing `IsCutCollapseMapM` along `p : vRank (succ κ) ≺ vRank (succ H)` and evaluating at
     `ξ = κ ∈ H` (using `cH : ClosedRank H` and `cap (app p Z₀) (vRank κ) = Z₀` from `p ↾ V_κ = id`)
     yields **`app (app p f_β) κ = β`** by `isOntoOrdMap_unique`!
4. **Pure-`ZF` Ketonen Supremum Lower Bound & Exact `Θ(V_κ)`–`Θ(V_{κ+1})` Sandwich (`oneExtendible_ketonenSup_ge_theta_vRank`, `oneExtendible_ketonenSup_no_surj_from_vRank`, `oneExtendible_ketonenSup_theta_sandwich`)**:
   - Pairing `g_β(ξ) := sqPair (app f_β ξ) ξ` makes every `g_β : κ → κ` injective on `κ` (by
     `sqPair_inj` alone!) and transfers `β₁ ∈ β₂` to `app (app p g_{β₁}) κ ∈ app (app p g_{β₂}) κ`,
     producing a strictly `KRel`-increasing `KW κ κ`-chain `β ↦ W_β` with `β ⊆ app (kRank κ κ) W_β`.
   - Defining `ketonenSup κ := un (repl (KW κ κ) (fun W => succ (app (kRank κ κ) W)))`, every
     `Z ⊆ vRank κ`, `Ord γ`, and `Onto f Z γ` satisfies **`γ ∈ ketonenSup κ`** (`succ γ ⊆ ketonenSup κ`),
     hence **`∀ Z ⊆ vRank κ, ∀ f, ¬ Onto f Z (ketonenSup κ)`** (`Θ(V_κ) ≤ ketonenSup κ ≤ Θ(V_{κ+1})`),
     lifted end-to-end across all `m : ModelsZFAxioms V`!
-/

set_option autoImplicit false

namespace Bk
noncomputable section

variable {V : Type} [ZF V]

private theorem isVM_tr160 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem ord_bin_of_ord160 {a b : V} (oa : Ord a) (ob : Ord b) : Ord (bin a b) := by
  rcases oa.trichotomy ob with hlt | rfl | hgt
  · have heq : bin a b = b := ext fun z =>
      ⟨fun h => by rcases mem_bin.mp h with ha | hb; exact ob.mem_trans hlt ha; exact hb,
       fun hb => mem_bin.mpr (.inr hb)⟩
    rw [heq]; exact ob
  · have heq : bin a a = a := ext fun z =>
      ⟨fun h => by rcases mem_bin.mp h with ha | ha <;> exact ha,
       fun ha => mem_bin.mpr (.inl ha)⟩
    rw [heq]; exact oa
  · have heq : bin a b = a := ext fun z =>
      ⟨fun h => by rcases mem_bin.mp h with ha | hb; exact ha; exact oa.mem_trans hgt hb,
       fun ha => mem_bin.mpr (.inl ha)⟩
    rw [heq]; exact oa

private theorem ElemEmb.v_cap160 {M N e x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hx : x ∈ M) (hy : y ∈ M) (hc : cap x y ∈ M) :
    app e (cap x y) = cap (app e x) (app e y) :=
  (UP.emb3 (p := fun _ a b c => c = cap a b)
    (UP.isCap isVM_tr160 UT.last.old.old UT.last.old .last) hM hN ee hx hy hc).mp rfl

private theorem ElemEmb.v_diff160 {M N e x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hx : x ∈ M) (hy : y ∈ M) (hd : diff x y ∈ M) :
    app e (diff x y) = diff (app e x) (app e y) :=
  (UP.emb3 (p := fun _ a b c => c = diff a b)
    (UP.isDiff isVM_tr160 UT.last.old.old UT.last.old .last) hM hN ee hx hy hd).mp rfl

private theorem ElemEmb.v_fun160 {M N e f a b : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (ha : a ∈ M) (hb : b ∈ M) :
    IsFun f a b ↔ IsFun (app e f) (app e a) (app e b) :=
  UP.emb3 (p := fun _ u v w => IsFun u v w)
    (UP.isFun isVM_tr160 UT.last.old.old UT.last.old .last) hM hN ee hf ha hb

/-! ## 1. Principal Ultrafilters in `KW κ ζ` & Regressive Pullback `oneExtendible_strictMono_push_KRel` -/

/-- Principal ultrafilter on `ζ` concentrated at `ξ ∈ ζ`. -/
def prin (ζ ξ : V) : V :=
  sep (pow ζ) (fun A => ξ ∈ A)

theorem mem_prin {ζ ξ A : V} : A ∈ prin ζ ξ ↔ A ⊆ ζ ∧ ξ ∈ A := by
  unfold prin
  rw [mem_sep (by definable), mem_pow]

theorem prin_ultra {ζ ξ : V} (hξ : ξ ∈ ζ) : Ultra ζ (prin ζ ξ) := by
  refine ⟨fun _ h => mem_pow.mpr (mem_prin.mp h).1,
    mem_prin.mpr ⟨fun _ h => h, hξ⟩, ?_, ?_⟩
  · intro A B hA hB
    rw [mem_prin, mem_prin, mem_prin, mem_cap]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨⟨hA, h1⟩, ⟨hB, h2⟩⟩,
      fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨fun _ hz => hA _ (mem_cap.mp hz).1, h1, h2⟩⟩
  · intro A hA
    rw [mem_prin, mem_prin, mem_diff]
    exact ⟨fun ⟨_, _, hnot⟩ ⟨_, hin⟩ => hnot hin,
      fun hnot => ⟨fun _ hz => (mem_diff.mp hz).1, hξ, fun hin => hnot ⟨hA, hin⟩⟩⟩

/-- Every principal ultrafilter `prin ζ ξ` (`ξ ∈ ζ ∈ κ`) lies in `KW κ ζ`. -/
theorem prin_mem_KW {κ ζ ξ : V} (oκ : Ord κ) (_hζ : ζ ∈ κ) (hξ : ξ ∈ ζ) :
    prin ζ ξ ∈ KW κ ζ := by
  refine mem_KW_of_measure (prin_ultra hξ) (fun f => app f ξ) (by definable) ?_ ?_ (fun _ => oκ) ?_
  · intro f hf
    exact oκ.mem ((mem_funcs.mp hf).app hξ)
  · intro f _ g _ hlt
    exact (mem_less.mp (mem_prin.mp hlt).2).2
  · intro _ f hf
    exact (mem_funcs.mp hf).app hξ

/-- `TraceLaws p κ κ` for any 1-extendible witness `(κ, H, p)`. -/
theorem oneExtendible_traceLaws {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p)
    (cp : CriticalAt p κ) :
    TraceLaws p κ κ := by
  obtain ⟨hpκ, _, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hA_M : ∀ A, A ⊆ κ → A ∈ vRank (succ κ) := fun A hA =>
    (mem_vRank_succ_iff oκ).mpr fun x hx => ord_mem_vRank oκ (hA x hx)
  have hf_M : ∀ f, IsFun f κ κ → f ∈ vRank (succ κ) := fun f hf =>
    (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨x, hx, rfl⟩ := hf.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit
        (ord_mem_vRank oκ hx) (ord_mem_vRank oκ (hf.app hx))
  refine ⟨hpκ.symm ▸ oH, ?_, ?_, ?_, ?_⟩
  · intro A B hA hB
    exact ElemEmb.v_cap160 hMκ hMH ep (hA_M A hA) (hA_M B hB)
      (hA_M _ (fun _ h => hA _ (mem_cap.mp h).1))
  · intro A hA
    exact ElemEmb.v_diff160 hMκ hMH ep hκM (hA_M A hA)
      (hA_M _ (fun _ h => (mem_diff.mp h).1))
  · intro f hf
    exact (ElemEmb.v_fun160 hMκ hMH ep (hf_M f hf) hκM hκM).mp hf
  · intro f g hf hg
    have hLM : less κ f g ∈ vRank (succ κ) := hA_M _ (fun _ h => (mem_less.mp h).1)
    have hpf : IsFun (app p f) (app p κ) (app p κ) :=
      (ElemEmb.v_fun160 hMκ hMH ep (hf_M f hf) hκM hκM).mp hf
    have hpg : IsFun (app p g) (app p κ) (app p κ) :=
      (ElemEmb.v_fun160 hMκ hMH ep (hf_M g hg) hκM hκM).mp hg
    let dL : UP IsVModel (Ctx.nil V).more.more.more.more
        (fun M i => IsLessRel M i.1.1.1.2 i.1.1.2 i.1.2 i.2) :=
      UP.isLessRel isVM_tr160 UT.last.old.old.old UT.last.old.old UT.last.old .last
    let v4 : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
      match k with | ⟨0, _⟩ => i.1.1.1.2 | ⟨1, _⟩ => i.1.1.2 | ⟨2, _⟩ => i.1.2 | ⟨3, _⟩ => i.2
    have hn4 : NamesU (Γ := (Ctx.nil V).more.more.more.more) v4 := by
      constructor
      rintro _ (rfl | ⟨_, h1, rfl⟩)
      · exact ⟨⟨3, by omega⟩, fun _ => rfl⟩
      · rcases h1 with rfl | ⟨_, h2, rfl⟩
        · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
        · rcases h2 with rfl | ⟨_, h3, rfl⟩
          · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
          · rcases h3 with rfl | ⟨_, h4, _⟩
            · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
            · exact h4.elim
    obtain ⟨φ, hφ⟩ := dL.compile hn4
    have hiM : InM (vRank (succ κ)) (Γ := (Ctx.nil V).more.more.more.more)
        (((((), κ), f), g), less κ f g) :=
      ((((InM.nil _ ()).more hκM).more (hf_M f hf)).more (hf_M g hg)).more hLM
    have hiN : InM (vRank (succ H)) (Γ := (Ctx.nil V).more.more.more.more)
        (((((), app p κ), app p f), app p g), app p (less κ f g)) :=
      ((((InM.nil _ ()).more (ep.1.app hκM)).more (ep.1.app (hf_M f hf))).more
        (ep.1.app (hf_M g hg))).more (ep.1.app hLM)
    have hvM : ∀ k, v4 (((((), κ), f), g), less κ f g) k ∈ vRank (succ κ) :=
      fun k => match k with
        | ⟨0, _⟩ => hκM | ⟨1, _⟩ => hf_M f hf | ⟨2, _⟩ => hf_M g hg | ⟨3, _⟩ => hLM
    have hsat := (ep.2 φ _ hvM).mp ((hφ _ hMκ _ hiM).mpr
      ((isLessRel_iff hMκ.trans hκM (hf_M f hf) (hf_M g hg) hLM hf hg).mpr rfl))
    have hf4 : (fun k => app p (v4 (((((), κ), f), g), less κ f g) k)) =
        v4 (((((), app p κ), app p f), app p g), app p (less κ f g)) := by
      funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    rw [hf4] at hsat
    exact (isLessRel_iff hMH.trans (ep.1.app hκM) (ep.1.app (hf_M f hf))
      (ep.1.app (hf_M g hg)) (ep.1.app hLM) hpf hpg).mp ((hφ _ hMH _ hiN).mp hsat)

/-- Every 1-extendible trace `trace p κ η` (`η ∈ H`) belongs to `KW κ κ`. -/
theorem oneExtendible_trace_mem_KW {κ H p η : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p)
    (cp : CriticalAt p κ)
    (hη : η ∈ H) :
    trace p κ η ∈ KW κ κ := by
  obtain ⟨hpκ, _, _, _, _⟩ := OneExtendible.props oκ oH ep cp
  exact trace_mem_KW (oneExtendible_traceLaws oκ oH ep cp)
    (hpκ.symm ▸ hη) (fun bad => (mem_not_self κ bad).elim)

/-- **Regressive Pullback `KRel` Theorem (`oneExtendible_strictMono_push_KRel`):**
    For any 1-extendible witness `(κ, H, p)` and `g₁, g₂ : κ → κ` with `g₂` injective on `κ`,
    if `app (app p g₁) κ ∈ app (app p g₂) κ`, then
    **`KRel κ κ (trace p κ (app (app p g₁) κ)) (trace p κ (app (app p g₂) κ))`**. -/
theorem oneExtendible_strictMono_push_KRel {κ H p g₁ g₂ : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p)
    (cp : CriticalAt p κ)
    (hg₁ : IsFun g₁ κ κ) (hg₂ : IsFun g₂ κ κ)
    (hinj : ∀ ξ₁ ξ₂, ξ₁ ∈ κ → ξ₂ ∈ κ → app g₂ ξ₁ = app g₂ ξ₂ → ξ₁ = ξ₂)
    (hlt : app (app p g₁) κ ∈ app (app p g₂) κ) :
    KRel κ κ (trace p κ (app (app p g₁) κ)) (trace p κ (app (app p g₂) κ)) := by
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hA_M : ∀ A, A ⊆ κ → A ∈ vRank (succ κ) := fun A hA =>
    (mem_vRank_succ_iff oκ).mpr fun x hx => ord_mem_vRank oκ (hA x hx)
  have hf_M : ∀ f, IsFun f κ κ → f ∈ vRank (succ κ) := fun f hf =>
    (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨x, hx, rfl⟩ := hf.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit
        (ord_mem_vRank oκ hx) (ord_mem_vRank oκ (hf.app hx))
  have hg₁M : g₁ ∈ vRank (succ κ) := hf_M g₁ hg₁
  have hg₂M : g₂ ∈ vRank (succ κ) := hf_M g₂ hg₂
  have hpg₁_fun : IsFun (app p g₁) H H := by
    have h1 := (ElemEmb.v_fun160 hMκ hMH ep hg₁M hκM hκM).mp hg₁; rwa [hpκ] at h1
  have hpg₂_fun : IsFun (app p g₂) H H := by
    have h1 := (ElemEmb.v_fun160 hMκ hMH ep hg₂M hκM hκM).mp hg₂; rwa [hpκ] at h1
  let X := sep κ (fun ξ => app g₁ ξ ∈ app g₂ ξ)
  let Y := sep κ (fun ζ => ∃ ξ, ξ ∈ X ∧ app g₂ ξ = ζ)
  let hVal : V → V := fun ζ => desc (fun y => ∃ ξ, ξ ∈ X ∧ app g₂ ξ = ζ ∧ y = app g₁ ξ)
  let w := graph Y (fun ζ => prin ζ (hVal ζ))
  have hY_app : ∀ ξ, ξ ∈ X → app g₂ ξ ∈ Y := fun ξ hξ =>
    (mem_sep (by definable)).mpr ⟨hg₂.app ((mem_sep (by definable)).mp hξ).1, ξ, hξ, rfl⟩
  have hh_eq : ∀ ξ, ξ ∈ X → hVal (app g₂ ξ) = app g₁ ξ := by
    intro ξ hξ
    have hξκ : ξ ∈ κ := ((mem_sep (by definable)).mp hξ).1
    refine desc_eq (x := app g₁ ξ) ⟨ξ, hξ, rfl, rfl⟩ ?_
    rintro y ⟨ξ', hξ', heq, rfl⟩
    have hξ'κ : ξ' ∈ κ := ((mem_sep (by definable)).mp hξ').1
    rw [hinj ξ' ξ hξ'κ hξκ heq]
  have hw_app : ∀ ξ, ξ ∈ X → app w (app g₂ ξ) = prin (app g₂ ξ) (app g₁ ξ) := by
    intro ξ hξ
    rw [app_graph (by unfold prin hVal; definable) (hY_app ξ hξ), hh_eq ξ hξ]
  have hY_sub_kValid : Y ⊆ kValid κ κ w := by
    intro ζ hζ
    obtain ⟨hζκ, ξ, hξ, rfl⟩ := (mem_sep (by definable)).mp hζ
    have hlt_ξ : app g₁ ξ ∈ app g₂ ξ := ((mem_sep (by definable)).mp hξ).2
    refine mem_kValid.mpr ⟨hζκ, ?_⟩
    rw [hw_app ξ hξ]
    exact prin_mem_KW oκ hζκ hlt_ξ
  have push_imp : ∀ S, S ⊆ κ →
      (∀ ξ, ξ ∈ κ → app g₁ ξ ∈ app g₂ ξ → app g₂ ξ ∈ S) →
      app (app p g₂) κ ∈ app p S := by
    intro S hS hall
    have hSM : S ∈ vRank (succ κ) := hA_M S hS
    let P : V → V → V → V → V → Prop := fun M k f₁ f₂ T =>
      ∀ ξ, ξ ∈ k → ∀ y₁, y₁ ∈ M → op ξ y₁ ∈ f₁ → ∀ y₂, y₂ ∈ M → op ξ y₂ ∈ f₂ →
        y₁ ∈ y₂ → y₂ ∈ T
    have dP : UP IsVModel (Ctx.nil V).more.more.more.more
        (fun M i => P M i.1.1.1.2 i.1.1.2 i.1.2 i.2) :=
      UP.ball isVM_tr160 UT.last.old.old.old
        (.all (.imp (UP.opMem isVM_tr160 UT.last.old .last UT.last.old.old.old.old)
          (.all (.imp (UP.opMem isVM_tr160 UT.last.old.old .last UT.last.old.old.old.old)
            (.imp (.mem UT.last.old .last) (.mem .last UT.last.old.old.old))))))
    let v4 : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
      match k with | ⟨0, _⟩ => i.1.1.1.2 | ⟨1, _⟩ => i.1.1.2 | ⟨2, _⟩ => i.1.2 | ⟨3, _⟩ => i.2
    have hn4 : NamesU (Γ := (Ctx.nil V).more.more.more.more) v4 := by
      constructor
      rintro _ (rfl | ⟨_, h1, rfl⟩)
      · exact ⟨⟨3, by omega⟩, fun _ => rfl⟩
      · rcases h1 with rfl | ⟨_, h2, rfl⟩
        · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
        · rcases h2 with rfl | ⟨_, h3, rfl⟩
          · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
          · rcases h3 with rfl | ⟨_, h4, _⟩
            · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
            · exact h4.elim
    obtain ⟨φ, hφ⟩ := dP.compile hn4
    have hκP : P (vRank (succ κ)) κ g₁ g₂ S := by
      intro ξ hξ y₁ _ h1 y₂ _ h2 h12
      have e1 := (hg₁.op_mem.mp h1).2
      have e2 := (hg₂.op_mem.mp h2).2
      rw [e1, e2] at h12
      exact e2 ▸ hall ξ hξ h12
    have hiM : InM (vRank (succ κ)) (Γ := (Ctx.nil V).more.more.more.more)
        (((((), κ), g₁), g₂), S) :=
      ((((InM.nil _ ()).more hκM).more hg₁M).more hg₂M).more hSM
    have hiN : InM (vRank (succ H)) (Γ := (Ctx.nil V).more.more.more.more)
        (((((), app p κ), app p g₁), app p g₂), app p S) :=
      ((((InM.nil _ ()).more (ep.1.app hκM)).more (ep.1.app hg₁M)).more
        (ep.1.app hg₂M)).more (ep.1.app hSM)
    have hvM : ∀ k, v4 (((((), κ), g₁), g₂), S) k ∈ vRank (succ κ) :=
      fun k => match k with | ⟨0, _⟩ => hκM | ⟨1, _⟩ => hg₁M | ⟨2, _⟩ => hg₂M | ⟨3, _⟩ => hSM
    have hsat := (ep.2 φ _ hvM).mp ((hφ _ hMκ _ hiM).mpr hκP)
    have hf4 : (fun k => app p (v4 (((((), κ), g₁), g₂), S) k)) =
        v4 (((((), app p κ), app p g₁), app p g₂), app p S) := by
      funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    rw [hf4] at hsat
    have hHP : P (vRank (succ H)) (app p κ) (app p g₁) (app p g₂) (app p S) :=
      (hφ _ hMH _ hiN).mp hsat
    have hy₁M : app (app p g₁) κ ∈ vRank (succ H) :=
      ord_mem_vRank oH.succ (mem_succ.mpr (.inl (hpg₁_fun.app hκH)))
    have hy₂M : app (app p g₂) κ ∈ vRank (succ H) :=
      ord_mem_vRank oH.succ (mem_succ.mpr (.inl (hpg₂_fun.app hκH)))
    exact hHP κ (hpκ.symm ▸ hκH)
      (app (app p g₁) κ) hy₁M (hpg₁_fun.op_mem.mpr ⟨hκH, rfl⟩)
      (app (app p g₂) κ) hy₂M (hpg₂_fun.op_mem.mpr ⟨hκH, rfl⟩) hlt
  have push_iff : ∀ A B, A ⊆ κ → B ⊆ κ →
      (∀ ξ, ξ ∈ κ → app g₁ ξ ∈ app g₂ ξ → (app g₁ ξ ∈ A ↔ app g₂ ξ ∈ B)) →
      (app (app p g₁) κ ∈ app p A ↔ app (app p g₂) κ ∈ app p B) := by
    intro A B hA hB hall
    have hAM : A ∈ vRank (succ κ) := hA_M A hA
    have hBM : B ∈ vRank (succ κ) := hA_M B hB
    let Q : V → V → V → V → V → V → Prop := fun M k f₁ f₂ U T =>
      ∀ ξ, ξ ∈ k → ∀ y₁, y₁ ∈ M → op ξ y₁ ∈ f₁ → ∀ y₂, y₂ ∈ M → op ξ y₂ ∈ f₂ →
        y₁ ∈ y₂ → (y₁ ∈ U ↔ y₂ ∈ T)
    have dQ : UP IsVModel (Ctx.nil V).more.more.more.more.more
        (fun M i => Q M i.1.1.1.1.2 i.1.1.1.2 i.1.1.2 i.1.2 i.2) :=
      UP.ball isVM_tr160 UT.last.old.old.old.old
        (.all (.imp (UP.opMem isVM_tr160 UT.last.old .last UT.last.old.old.old.old.old)
          (.all (.imp (UP.opMem isVM_tr160 UT.last.old.old .last UT.last.old.old.old.old.old)
            (.imp (.mem UT.last.old .last)
              (.iff (.mem UT.last.old UT.last.old.old.old.old)
                (.mem .last UT.last.old.old.old)))))))
    let v5 : (Ctx.nil V).more.more.more.more.more.I → Fin 5 → V := fun i k =>
      match k with
      | ⟨0, _⟩ => i.1.1.1.1.2 | ⟨1, _⟩ => i.1.1.1.2 | ⟨2, _⟩ => i.1.1.2
      | ⟨3, _⟩ => i.1.2 | ⟨4, _⟩ => i.2
    have hn5 : NamesU (Γ := (Ctx.nil V).more.more.more.more.more) v5 := by
      constructor
      rintro _ (rfl | ⟨_, h1, rfl⟩)
      · exact ⟨⟨4, by omega⟩, fun _ => rfl⟩
      · rcases h1 with rfl | ⟨_, h2, rfl⟩
        · exact ⟨⟨3, by omega⟩, fun _ => rfl⟩
        · rcases h2 with rfl | ⟨_, h3, rfl⟩
          · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
          · rcases h3 with rfl | ⟨_, h4, rfl⟩
            · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
            · rcases h4 with rfl | ⟨_, h5, _⟩
              · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
              · exact h5.elim
    obtain ⟨ψ, hψ⟩ := dQ.compile hn5
    have hκQ : Q (vRank (succ κ)) κ g₁ g₂ A B := by
      intro ξ hξ y₁ _ h1 y₂ _ h2 h12
      have e1 := (hg₁.op_mem.mp h1).2
      have e2 := (hg₂.op_mem.mp h2).2
      rw [e1, e2] at h12
      rw [e1, e2]
      exact hall ξ hξ h12
    have hiM : InM (vRank (succ κ)) (Γ := (Ctx.nil V).more.more.more.more.more)
        ((((((), κ), g₁), g₂), A), B) :=
      (((((InM.nil _ ()).more hκM).more hg₁M).more hg₂M).more hAM).more hBM
    have hiN : InM (vRank (succ H)) (Γ := (Ctx.nil V).more.more.more.more.more)
        ((((((), app p κ), app p g₁), app p g₂), app p A), app p B) :=
      (((((InM.nil _ ()).more (ep.1.app hκM)).more (ep.1.app hg₁M)).more
        (ep.1.app hg₂M)).more (ep.1.app hAM)).more (ep.1.app hBM)
    have hvM : ∀ k, v5 ((((((), κ), g₁), g₂), A), B) k ∈ vRank (succ κ) :=
      fun k => match k with
        | ⟨0, _⟩ => hκM | ⟨1, _⟩ => hg₁M | ⟨2, _⟩ => hg₂M | ⟨3, _⟩ => hAM | ⟨4, _⟩ => hBM
    have hsat := (ep.2 ψ _ hvM).mp ((hψ _ hMκ _ hiM).mpr hκQ)
    have hf5 : (fun k => app p (v5 ((((((), κ), g₁), g₂), A), B) k)) =
        v5 ((((((), app p κ), app p g₁), app p g₂), app p A), app p B) := by
      funext k; match k with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
    rw [hf5] at hsat
    have hHQ : Q (vRank (succ H)) (app p κ) (app p g₁) (app p g₂) (app p A) (app p B) :=
      (hψ _ hMH _ hiN).mp hsat
    have hy₁M : app (app p g₁) κ ∈ vRank (succ H) :=
      ord_mem_vRank oH.succ (mem_succ.mpr (.inl (hpg₁_fun.app hκH)))
    have hy₂M : app (app p g₂) κ ∈ vRank (succ H) :=
      ord_mem_vRank oH.succ (mem_succ.mpr (.inl (hpg₂_fun.app hκH)))
    exact hHQ κ (hpκ.symm ▸ hκH)
      (app (app p g₁) κ) hy₁M (hpg₁_fun.op_mem.mpr ⟨hκH, rfl⟩)
      (app (app p g₂) κ) hy₂M (hpg₂_fun.op_mem.mpr ⟨hκH, rfl⟩) hlt
  refine ⟨w, ?_, ?_⟩
  · refine mem_trace.mpr ⟨kValid_sub κ κ w, ?_⟩
    exact push_imp (kValid κ κ w) (kValid_sub κ κ w) fun ξ hξ hlt_ξ =>
      hY_sub_kValid _ (hY_app ξ ((mem_sep (by definable)).mpr ⟨hξ, hlt_ξ⟩))
  · apply ext; intro A
    rw [mem_trace, mem_kSum, mem_trace]
    refine and_congr_right fun hA => ?_
    have hiff := push_iff A (kPull κ w A) hA (kPull_sub κ w A) fun ξ hξ hlt_ξ => by
      have hξX : ξ ∈ X := (mem_sep (by definable)).mpr ⟨hξ, hlt_ξ⟩
      rw [mem_kPull, hw_app ξ hξX, mem_prin, mem_cap]
      exact ⟨fun hin => ⟨hg₂.app hξ, fun _ hz => (mem_cap.mp hz).2, hin, hlt_ξ⟩,
        fun ⟨_, _, hin, _⟩ => hin⟩
    exact ⟨fun h => ⟨kPull_sub κ w A, hiff.mp h⟩, fun ⟨_, h⟩ => hiff.mpr h⟩

/-! ## 2. Parameter-Free Gödel Square Pairing `sqPair` Inside `ClosedRank κ` -/

/-- Cartesian square `a × a` inside `pow (pow a)`. -/
def sqDom (a : V) : V :=
  sep (pow (pow a)) (fun p => ∃ x, x ∈ a ∧ ∃ y, y ∈ a ∧ p = op x y)

theorem mem_sqDom {a p : V} :
    p ∈ sqDom a ↔ ∃ x, x ∈ a ∧ ∃ y, y ∈ a ∧ p = op x y := by
  unfold sqDom
  rw [mem_sep (by definable)]
  constructor
  · exact And.right
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨op_mem_pow hx hy, x, hx, y, hy, rfl⟩

/-- Gödel's `(max, lex)` square order `<_{sq}` on ordered pairs of ordinals. -/
def sqLtOrd (p₁ p₂ : V) : Prop :=
  ∃ x₁ y₁ x₂ y₂ : V, p₁ = op x₁ y₁ ∧ p₂ = op x₂ y₂ ∧
    (bin x₁ y₁ ∈ bin x₂ y₂ ∨
      (bin x₁ y₁ = bin x₂ y₂ ∧ (x₁ ∈ x₂ ∨ (x₁ = x₂ ∧ y₁ ∈ y₂))))

theorem sqLtOrd_def : D₂ (sqLtOrd (V := V)) := by
  unfold sqLtOrd; definable

theorem sqLtOrd_op_iff {x₁ y₁ x₂ y₂ : V} :
    sqLtOrd (op x₁ y₁) (op x₂ y₂) ↔
      (bin x₁ y₁ ∈ bin x₂ y₂ ∨
        (bin x₁ y₁ = bin x₂ y₂ ∧ (x₁ ∈ x₂ ∨ (x₁ = x₂ ∧ y₁ ∈ y₂)))) := by
  unfold sqLtOrd
  constructor
  · rintro ⟨u₁, v₁, u₂, v₂, h1, h2, hrel⟩
    obtain ⟨rfl, rfl⟩ := op_inj h1
    obtain ⟨rfl, rfl⟩ := op_inj h2
    exact hrel
  · exact fun hrel => ⟨x₁, y₁, x₂, y₂, rfl, rfl, hrel⟩

private theorem mem_bin_ord160 {α x y : V} (oα : Ord α) (hx : x ∈ α) (hy : y ∈ α) :
    bin x y ∈ α :=
  (ord_bin_in_of_mem oα hx hy).2.1

theorem wfOn_sqLtOrd {α : V} (oα : Ord α) : WFOn (sqDom α) sqLtOrd := by
  intro s hs hne
  obtain ⟨p_init, hp_init⟩ := exists_mem hne
  obtain ⟨xi, hxi, yi, hyi, rfl⟩ := mem_sqDom.mp (hs p_init hp_init)
  let mSet := sep α (fun m => ∃ x, x ∈ α ∧ ∃ y, y ∈ α ∧ op x y ∈ s ∧ bin x y = m)
  have dmSet : D₁ (fun m => ∃ x, x ∈ α ∧ ∃ y, y ∈ α ∧ op x y ∈ s ∧ bin x y = m) := by definable
  have hm_ne : mSet ≠ ∅ := neEmpty_of_mem
    ((mem_sep dmSet).mpr ⟨mem_bin_ord160 oα hxi hyi, xi, hxi, yi, hyi, hp_init, rfl⟩)
  obtain ⟨m₀, hm₀, hm₀_min⟩ := foundation hm_ne
  obtain ⟨_, x_a, hx_a, y_a, hy_a, hop_a, hbin_a⟩ := (mem_sep dmSet).mp hm₀
  let xSet := sep α (fun x => ∃ y, y ∈ α ∧ op x y ∈ s ∧ bin x y = m₀)
  have dxSet : D₁ (fun x => ∃ y, y ∈ α ∧ op x y ∈ s ∧ bin x y = m₀) := by definable
  have hx_ne : xSet ≠ ∅ := neEmpty_of_mem
    ((mem_sep dxSet).mpr ⟨hx_a, y_a, hy_a, hop_a, hbin_a⟩)
  obtain ⟨x₀, hx₀, hx₀_min⟩ := foundation hx_ne
  obtain ⟨hx₀α, y_b, hy_b, hop_b, hbin_b⟩ := (mem_sep dxSet).mp hx₀
  let ySet := sep α (fun y => op x₀ y ∈ s ∧ bin x₀ y = m₀)
  have dySet : D₁ (fun y => op x₀ y ∈ s ∧ bin x₀ y = m₀) := by definable
  have hy_ne : ySet ≠ ∅ := neEmpty_of_mem
    ((mem_sep dySet).mpr ⟨hy_b, hop_b, hbin_b⟩)
  obtain ⟨y₀, hy₀, hy₀_min⟩ := foundation hy_ne
  obtain ⟨_, hop₀, hbin₀⟩ := (mem_sep dySet).mp hy₀
  refine ⟨op x₀ y₀, hop₀, fun q hqs hlt => ?_⟩
  obtain ⟨x, hxα, y, hyα, rfl⟩ := mem_sqDom.mp (hs q hqs)
  have hrel := sqLtOrd_op_iff.mp hlt
  rw [hbin₀] at hrel
  rcases hrel with hlt_m | ⟨heq_m, hlt_x | ⟨rfl, hlt_y⟩⟩
  · exact hm₀_min (bin x y) hlt_m
      ((mem_sep dmSet).mpr ⟨mem_bin_ord160 oα hxα hyα, x, hxα, y, hyα, hqs, rfl⟩)
  · exact hx₀_min x hlt_x ((mem_sep dxSet).mpr ⟨hxα, y, hyα, hqs, heq_m⟩)
  · exact hy₀_min y hlt_y ((mem_sep dySet).mpr ⟨hyα, hqs, heq_m⟩)

theorem sqLtOrd_pred_mem_sqDom {α β q p : V} (oα : Ord α) (oβ : Ord β)
    (hp : p ∈ sqDom α) (hq : q ∈ sqDom β) (hlt : sqLtOrd q p) : q ∈ sqDom α := by
  obtain ⟨x, hxα, y, hyα, rfl⟩ := mem_sqDom.mp hp
  obtain ⟨u, huβ, v, hvβ, rfl⟩ := mem_sqDom.mp hq
  have hbin_xy : bin x y ∈ α := mem_bin_ord160 oα hxα hyα
  have hbin_uv : bin u v ∈ α := by
    rcases sqLtOrd_op_iff.mp hlt with h1 | ⟨h2, _⟩
    · exact oα.mem_trans hbin_xy h1
    · rwa [h2]
  have huα : u ∈ α :=
    oα.subset_mem (oβ.mem huβ) hbin_uv (fun z hz => mem_bin.mpr (.inl hz))
  have hvα : v ∈ α :=
    oα.subset_mem (oβ.mem hvβ) hbin_uv (fun z hz => mem_bin.mpr (.inr hz))
  exact mem_sqDom.mpr ⟨u, huα, v, hvα, rfl⟩

theorem rank_sqLtOrd_indep {α β p : V} (oα : Ord α) (oβ : Ord β)
    (hpα : p ∈ sqDom α) (hpβ : p ∈ sqDom β) :
    app (rank (sqDom α) sqLtOrd) p = app (rank (sqDom β) sqLtOrd) p := by
  have wfα := wfOn_sqLtOrd oα
  have wfβ := wfOn_sqLtOrd oβ
  refine wfα.induction
    (fun z => z ∈ sqDom β → app (rank (sqDom α) sqLtOrd) z = app (rank (sqDom β) sqLtOrd) z)
    (by unfold sqDom sqLtOrd; definable) ?_ p hpα hpβ
  intro z hzα ih hzβ
  apply ext; intro b
  rw [wfα.rank_mem_iff sqLtOrd_def hzα, wfβ.rank_mem_iff sqLtOrd_def hzβ]
  constructor
  · rintro ⟨w, hwα, hwz, hb⟩
    have hwβ : w ∈ sqDom β := sqLtOrd_pred_mem_sqDom oβ oα hzβ hwα hwz
    exact ⟨w, hwβ, hwz, ih w hwα hwz hwβ ▸ hb⟩
  · rintro ⟨w, hwβ, hwz, hb⟩
    have hwα : w ∈ sqDom α := sqLtOrd_pred_mem_sqDom oα oβ hzα hwβ hwz
    exact ⟨w, hwα, hwz, (ih w hwα hwz hwβ).symm ▸ hb⟩

/-- Parameter-free Gödel square pairing `sqPair x y` on ordinals. -/
def sqPair (x y : V) : V :=
  app (rank (sqDom (succ (bin x y))) sqLtOrd) (op x y)

theorem sqPair_df : T₂ (sqPair (V := V)) := by
  unfold sqPair sqDom sqLtOrd; definable

theorem op_mem_sqDom_self {x y : V} (ox : Ord x) (oy : Ord y) :
    op x y ∈ sqDom (succ (bin x y)) := by
  have ob := (ord_bin_of_ord160 ox oy).succ
  have hx : x ∈ succ (bin x y) :=
    ob.subset_mem ox (self_mem_succ _) (fun z hz => mem_bin.mpr (.inl hz))
  have hy : y ∈ succ (bin x y) :=
    ob.subset_mem oy (self_mem_succ _) (fun z hz => mem_bin.mpr (.inr hz))
  exact mem_sqDom.mpr ⟨x, hx, y, hy, rfl⟩

theorem ord_sqPair {x y : V} (ox : Ord x) (oy : Ord y) : Ord (sqPair x y) :=
  (wfOn_sqLtOrd (ord_bin_of_ord160 ox oy).succ).rankOrd sqLtOrd_def (op_mem_sqDom_self ox oy)

/-- `sqPair` is injective on ordinals. -/
theorem sqPair_inj {x₁ y₁ x₂ y₂ : V}
    (ox₁ : Ord x₁) (oy₁ : Ord y₁) (ox₂ : Ord x₂) (oy₂ : Ord y₂)
    (heq : sqPair x₁ y₁ = sqPair x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  let γ := succ (bin (bin x₁ y₁) (bin x₂ y₂))
  have oγ : Ord γ := (ord_bin_of_ord160 (ord_bin_of_ord160 ox₁ oy₁) (ord_bin_of_ord160 ox₂ oy₂)).succ
  have hx₁ : x₁ ∈ γ := oγ.subset_mem ox₁ (self_mem_succ _)
    (fun z hz => mem_bin.mpr (.inl (mem_bin.mpr (.inl hz))))
  have hy₁ : y₁ ∈ γ := oγ.subset_mem oy₁ (self_mem_succ _)
    (fun z hz => mem_bin.mpr (.inl (mem_bin.mpr (.inr hz))))
  have hx₂ : x₂ ∈ γ := oγ.subset_mem ox₂ (self_mem_succ _)
    (fun z hz => mem_bin.mpr (.inr (mem_bin.mpr (.inl hz))))
  have hy₂ : y₂ ∈ γ := oγ.subset_mem oy₂ (self_mem_succ _)
    (fun z hz => mem_bin.mpr (.inr (mem_bin.mpr (.inr hz))))
  have hp₁ : op x₁ y₁ ∈ sqDom γ := mem_sqDom.mpr ⟨x₁, hx₁, y₁, hy₁, rfl⟩
  have hp₂ : op x₂ y₂ ∈ sqDom γ := mem_sqDom.mpr ⟨x₂, hx₂, y₂, hy₂, rfl⟩
  have wfγ := wfOn_sqLtOrd oγ
  have heqγ : app (rank (sqDom γ) sqLtOrd) (op x₁ y₁) = app (rank (sqDom γ) sqLtOrd) (op x₂ y₂) := by
    rw [← rank_sqLtOrd_indep (ord_bin_of_ord160 ox₁ oy₁).succ oγ (op_mem_sqDom_self ox₁ oy₁) hp₁,
        ← rank_sqLtOrd_indep (ord_bin_of_ord160 ox₂ oy₂).succ oγ (op_mem_sqDom_self ox₂ oy₂) hp₂]
    exact heq
  rcases (ord_bin_of_ord160 ox₁ oy₁).trichotomy (ord_bin_of_ord160 ox₂ oy₂) with hMlt | hMeq | hMgt
  · have hlt := wfγ.rank_lt sqLtOrd_def hp₁ hp₂ (sqLtOrd_op_iff.mpr (.inl hMlt))
    rw [heqγ] at hlt; exact (mem_not_self _ hlt).elim
  · rcases ox₁.trichotomy ox₂ with hxlt | rfl | hxgt
    · have hlt := wfγ.rank_lt sqLtOrd_def hp₁ hp₂ (sqLtOrd_op_iff.mpr (.inr ⟨hMeq, .inl hxlt⟩))
      rw [heqγ] at hlt; exact (mem_not_self _ hlt).elim
    · rcases oy₁.trichotomy oy₂ with hylt | rfl | hygt
      · have hlt := wfγ.rank_lt sqLtOrd_def hp₁ hp₂ (sqLtOrd_op_iff.mpr (.inr ⟨hMeq, .inr ⟨rfl, hylt⟩⟩))
        rw [heqγ] at hlt; exact (mem_not_self _ hlt).elim
      · exact ⟨rfl, rfl⟩
      · have hlt := wfγ.rank_lt sqLtOrd_def hp₂ hp₁
          (sqLtOrd_op_iff.mpr (.inr ⟨hMeq.symm, .inr ⟨rfl, hygt⟩⟩))
        rw [heqγ] at hlt; exact (mem_not_self _ hlt).elim
    · have hlt := wfγ.rank_lt sqLtOrd_def hp₂ hp₁ (sqLtOrd_op_iff.mpr (.inr ⟨hMeq.symm, .inl hxgt⟩))
      rw [heqγ] at hlt; exact (mem_not_self _ hlt).elim
  · have hlt := wfγ.rank_lt sqLtOrd_def hp₂ hp₁ (sqLtOrd_op_iff.mpr (.inl hMgt))
    rw [heqγ] at hlt; exact (mem_not_self _ hlt).elim

/-- Strict monotonicity of `sqPair` in the left coordinate (`x₁ ∈ x₂ → sqPair x₁ y ∈ sqPair x₂ y`). -/
theorem sqPair_lt_left {x₁ x₂ y : V}
    (ox₁ : Ord x₁) (ox₂ : Ord x₂) (oy : Ord y) (hlt : x₁ ∈ x₂) :
    sqPair x₁ y ∈ sqPair x₂ y := by
  let γ := succ (bin (bin x₁ y) (bin x₂ y))
  have oγ : Ord γ := (ord_bin_of_ord160 (ord_bin_of_ord160 ox₁ oy) (ord_bin_of_ord160 ox₂ oy)).succ
  have hx₁ : x₁ ∈ γ := oγ.subset_mem ox₁ (self_mem_succ _)
    (fun z hz => mem_bin.mpr (.inl (mem_bin.mpr (.inl hz))))
  have hy₁ : y ∈ γ := oγ.subset_mem oy (self_mem_succ _)
    (fun z hz => mem_bin.mpr (.inl (mem_bin.mpr (.inr hz))))
  have hx₂ : x₂ ∈ γ := oγ.subset_mem ox₂ (self_mem_succ _)
    (fun z hz => mem_bin.mpr (.inr (mem_bin.mpr (.inl hz))))
  have hp₁ : op x₁ y ∈ sqDom γ := mem_sqDom.mpr ⟨x₁, hx₁, y, hy₁, rfl⟩
  have hp₂ : op x₂ y ∈ sqDom γ := mem_sqDom.mpr ⟨x₂, hx₂, y, hy₁, rfl⟩
  have hbin_sub : bin x₁ y ⊆ bin x₂ y := fun z hz => by
    rcases mem_bin.mp hz with hx | hy
    · exact mem_bin.mpr (.inl (ox₂.mem_trans hlt hx))
    · exact mem_bin.mpr (.inr hy)
  have hrel : sqLtOrd (op x₁ y) (op x₂ y) := by
    rcases ((ord_bin_of_ord160 ox₁ oy).subset_iff (ord_bin_of_ord160 ox₂ oy)).mp hbin_sub with h1 | h2
    · exact sqLtOrd_op_iff.mpr (.inl h1)
    · exact sqLtOrd_op_iff.mpr (.inr ⟨h2, .inl hlt⟩)
  unfold sqPair
  rw [rank_sqLtOrd_indep (ord_bin_of_ord160 ox₁ oy).succ oγ (op_mem_sqDom_self ox₁ oy) hp₁,
      rank_sqLtOrd_indep (ord_bin_of_ord160 ox₂ oy).succ oγ (op_mem_sqDom_self ox₂ oy) hp₂]
  exact (wfOn_sqLtOrd oγ).rank_lt sqLtOrd_def hp₁ hp₂ hrel

/-- Strict monotonicity of `sqPair` in the right coordinate (`y₁ ∈ y₂ → sqPair x y₁ ∈ sqPair x y₂`). -/
theorem sqPair_lt_right {x y₁ y₂ : V}
    (ox : Ord x) (oy₁ : Ord y₁) (oy₂ : Ord y₂) (hlt : y₁ ∈ y₂) :
    sqPair x y₁ ∈ sqPair x y₂ := by
  let γ := succ (bin (bin x y₁) (bin x y₂))
  have oγ : Ord γ := (ord_bin_of_ord160 (ord_bin_of_ord160 ox oy₁) (ord_bin_of_ord160 ox oy₂)).succ
  have hx : x ∈ γ := oγ.subset_mem ox (self_mem_succ _)
    (fun z hz => mem_bin.mpr (.inl (mem_bin.mpr (.inl hz))))
  have hy₁ : y₁ ∈ γ := oγ.subset_mem oy₁ (self_mem_succ _)
    (fun z hz => mem_bin.mpr (.inl (mem_bin.mpr (.inr hz))))
  have hy₂ : y₂ ∈ γ := oγ.subset_mem oy₂ (self_mem_succ _)
    (fun z hz => mem_bin.mpr (.inr (mem_bin.mpr (.inr hz))))
  have hp₁ : op x y₁ ∈ sqDom γ := mem_sqDom.mpr ⟨x, hx, y₁, hy₁, rfl⟩
  have hp₂ : op x y₂ ∈ sqDom γ := mem_sqDom.mpr ⟨x, hx, y₂, hy₂, rfl⟩
  have hbin_sub : bin x y₁ ⊆ bin x y₂ := fun z hz => by
    rcases mem_bin.mp hz with hxz | hyz
    · exact mem_bin.mpr (.inl hxz)
    · exact mem_bin.mpr (.inr (oy₂.mem_trans hlt hyz))
  have hrel : sqLtOrd (op x y₁) (op x y₂) := by
    rcases ((ord_bin_of_ord160 ox oy₁).subset_iff (ord_bin_of_ord160 ox oy₂)).mp hbin_sub with h1 | h2
    · exact sqLtOrd_op_iff.mpr (.inl h1)
    · exact sqLtOrd_op_iff.mpr (.inr ⟨h2, .inr ⟨rfl, hlt⟩⟩)
  unfold sqPair
  rw [rank_sqLtOrd_indep (ord_bin_of_ord160 ox oy₁).succ oγ (op_mem_sqDom_self ox oy₁) hp₁,
      rank_sqLtOrd_indep (ord_bin_of_ord160 ox oy₂).succ oγ (op_mem_sqDom_self ox oy₂) hp₂]
  exact (wfOn_sqLtOrd oγ).rank_lt sqLtOrd_def hp₁ hp₂ hrel

/-- Closure of `sqPair` inside every `ClosedRank κ`. -/
theorem sqPair_mem_closedRank {κ x y : V}
    (cκ : ClosedRank κ) (hx : x ∈ κ) (hy : y ∈ κ) :
    sqPair x y ∈ κ := by
  have ox : Ord x := cκ.ord.mem hx
  have oy : Ord y := cκ.ord.mem hy
  have hs_in : succ (bin x y) ∈ κ := cκ.limit _ (mem_bin_ord160 cκ.ord hx hy)
  have hs_v : succ (bin x y) ∈ vRank κ := ord_mem_vRank cκ.ord hs_in
  have hcl := vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit
  have hdom_v : sqDom (succ (bin x y)) ∈ vRank κ :=
    hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 hs_v)) fun _ hz =>
      ((mem_sep (by definable)).mp hz).1
  have hrk_fun : IsFun (rank (sqDom (succ (bin x y))) sqLtOrd) (sqDom (succ (bin x y))) κ :=
    (cκ.rank_mem_vRank hdom_v sqLtOrd_def (wfOn_sqLtOrd (ord_bin_of_ord160 ox oy).succ)).2
  exact hrk_fun.app (op_mem_sqDom_self ox oy)

/-! ## 3. Cut-Rank Collapse `cutRankFun` & First-Order `IsCutCollapseMapM` Transfer (`p(f_β)(κ) = β`) -/

/-- Canonical prewellorder `R ⊆ vRank κ` induced by an ordinal-valued map `f₀` on `Z₀ ⊆ vRank κ`. -/
def pwoRel (κ Z₀ f₀ : V) : V :=
  sep (vRank κ) (fun z => ∃ x, x ∈ Z₀ ∧ ∃ y, y ∈ Z₀ ∧ z = op x y ∧ app f₀ x ⊆ app f₀ y)

/-- Strict relation `<_R` of a prewellorder `R`. -/
def ltPwo (R x y : V) : Prop :=
  op x y ∈ R ∧ op y x ∉ R

/-- Mostowski collapse height of `(S, ltPwo R)`. -/
def cutOtp (S R : V) : V :=
  un (repl S (fun x => succ (app (rank S (ltPwo R)) x)))

/-- On any subset `S ⊆ Z₀`, `rank S (ltPwo (pwoRel κ Z₀ f₀))` is an `IsOntoOrdMap` onto
    `cutOtp S (pwoRel κ Z₀ f₀)`. -/
theorem pwoRel_cut_isOntoOrdMap {κ Z₀ f₀ β S : V}
    (cκ : ClosedRank κ) (hZ₀ : Z₀ ⊆ vRank κ) (oβ : Ord β)
    (hf₀ : IsFun f₀ Z₀ β) (hS : S ⊆ Z₀) :
    let R := pwoRel κ Z₀ f₀
    WFOn S (ltPwo R) ∧
    IsOntoOrdMap (rank S (ltPwo R)) S (cutOtp S R) R := by
  let R := pwoRel κ Z₀ f₀
  have dR : D₁ (fun z => ∃ x, x ∈ Z₀ ∧ ∃ y, y ∈ Z₀ ∧ z = op x y ∧ app f₀ x ⊆ app f₀ y) := by
    definable
  have hop_R : ∀ x y, x ∈ Z₀ → y ∈ Z₀ → (op x y ∈ R ↔ app f₀ x ⊆ app f₀ y) := by
    intro x y hx hy
    rw [show R = pwoRel κ Z₀ f₀ from rfl, pwoRel, mem_sep dR]
    constructor
    · rintro ⟨_, x', _, y', _, heq, hsub⟩
      obtain ⟨rfl, rfl⟩ := op_inj heq
      exact hsub
    · intro hsub
      exact ⟨vRank_limit_op cκ.ord cκ.omega_mem cκ.limit (hZ₀ x hx) (hZ₀ y hy),
        x, hx, y, hy, rfl, hsub⟩
  have hlt_R : ∀ x y, x ∈ Z₀ → y ∈ Z₀ → (ltPwo R x y ↔ app f₀ x ∈ app f₀ y) := by
    intro x y hx hy
    have ofx : Ord (app f₀ x) := oβ.mem (hf₀.app hx)
    have ofy : Ord (app f₀ y) := oβ.mem (hf₀.app hy)
    rw [ltPwo, hop_R x y hx hy, hop_R y x hy hx]
    constructor
    · rintro ⟨hsub, hnsub⟩
      rcases (ofx.subset_iff ofy).mp hsub with hlt | heq
      · exact hlt
      · exact (hnsub fun _ hz => heq.symm ▸ hz).elim
    · intro hlt
      exact ⟨ofy.mem_subset hlt, fun hrev => mem_not_self (app f₀ x) (hrev _ hlt)⟩
  have dLt : D₂ (ltPwo R) := by unfold ltPwo; definable
  have hwf : WFOn S (ltPwo R) := by
    intro Y hYS hYne
    let fY := repl Y (app f₀)
    have hfY_sub : fY ⊆ β := by
      intro δ hδ
      obtain ⟨y, hy, rfl⟩ := (mem_repl (by definable)).mp hδ
      exact hf₀.app (hS y (hYS y hy))
    obtain ⟨y₀, hy₀⟩ := exists_mem hYne
    have hfY_ne : fY ≠ ∅ :=
      neEmpty_of_mem ((mem_repl (by definable)).mpr ⟨y₀, hy₀, rfl⟩)
    obtain ⟨δ₀, hδ₀, hmin_δ₀⟩ := oβ.minimal hfY_sub hfY_ne
    obtain ⟨x₀, hx₀Y, rfl⟩ := (mem_repl (by definable)).mp hδ₀
    refine ⟨x₀, hx₀Y, fun y hyY hlt => ?_⟩
    have hlt_f : app f₀ y ∈ app f₀ x₀ :=
      (hlt_R y x₀ (hS y (hYS y hyY)) (hS x₀ (hYS x₀ hx₀Y))).mp hlt
    have hle := hmin_δ₀ (app f₀ y) ((mem_repl (by definable)).mpr ⟨y, hyY, rfl⟩)
    exact mem_not_self (app f₀ y) (hle _ hlt_f)
  let rk := rank S (ltPwo R)
  let α := cutOtp S R
  have hsurj_pred : ∀ x, x ∈ S → ∀ y, y ∈ app rk x → ∃ z, z ∈ S ∧ app rk z = y := by
    refine hwf.induction (fun x => ∀ y, y ∈ app rk x → ∃ z, z ∈ S ∧ app rk z = y)
      (by unfold rk ltPwo; definable) ?_
    intro x hx ih y hy
    obtain ⟨z, hz, hrzx, rfl | hyz⟩ := (hwf.rank_mem_iff dLt hx).mp hy
    · exact ⟨z, hz, rfl⟩
    · exact ih z hz hrzx y hyz
  have hα_mem : ∀ y, y ∈ α ↔ ∃ x, x ∈ S ∧ (y = app rk x ∨ y ∈ app rk x) := by
    intro y
    rw [show α = cutOtp S R from rfl, cutOtp, mem_un]
    constructor
    · rintro ⟨w, hw, hyw⟩
      obtain ⟨x, hx, rfl⟩ := (mem_repl (by unfold ltPwo; definable)).mp hw
      exact ⟨x, hx, (mem_succ.mp hyw).symm⟩
    · rintro ⟨x, hx, h⟩
      refine ⟨succ (app rk x), (mem_repl (by unfold ltPwo; definable)).mpr ⟨x, hx, rfl⟩,
        mem_succ.mpr h.symm⟩
  have hα_surj : ∀ y, y ∈ α → ∃ x, x ∈ S ∧ app rk x = y := by
    intro y hy
    obtain ⟨x, hx, rfl | hyx⟩ := (hα_mem y).mp hy
    · exact ⟨x, hx, rfl⟩
    · exact hsurj_pred x hx y hyx
  have oα : Ord α := by
    refine ⟨?_, ?_⟩
    · intro y hy z hz
      obtain ⟨x, hx, rfl⟩ := hα_surj y hy
      exact (hα_mem z).mpr ⟨x, hx, .inr hz⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hα_surj y hy
      exact (hwf.rankOrd dLt hx).1
  have hrk_fun : IsFun rk S α := by
    refine ⟨?_, fun x hx => (hα_mem _).mpr ⟨x, hx, .inl rfl⟩⟩
    unfold rk rank recGraph
    apply ext; intro z
    rw [mem_graph (by unfold ltPwo; definable), mem_graph (by unfold ltPwo; definable)]
    exact exists_congr fun u => and_congr_right fun hu => by
      rw [app_graph (by unfold ltPwo; definable) hu]
  have hrk_eq_of_feq : ∀ x y, x ∈ S → y ∈ S → app f₀ x = app f₀ y → app rk x = app rk y := by
    intro x y hx hy hfeq
    apply ext; intro δ
    rw [hwf.rank_mem_iff dLt hx, hwf.rank_mem_iff dLt hy]
    exact exists_congr fun z => and_congr_right fun hz => and_congr_left fun _ => by
      rw [hlt_R z x (hS z hz) (hS x hx), hlt_R z y (hS z hz) (hS y hy), hfeq]
  have hrk_iff : ∀ x y, x ∈ S → y ∈ S → (op x y ∈ R ↔ app rk x ⊆ app rk y) := by
    intro x y hx hy
    rw [hop_R x y (hS x hx) (hS y hy)]
    have ofx : Ord (app f₀ x) := oβ.mem (hf₀.app (hS x hx))
    have ofy : Ord (app f₀ y) := oβ.mem (hf₀.app (hS y hy))
    have orx : Ord (app rk x) := oα.mem (hrk_fun.app hx)
    have ory : Ord (app rk y) := oα.mem (hrk_fun.app hy)
    rcases ofx.trichotomy ofy with hlt | heq | hgt
    · have hrlt : app rk x ∈ app rk y :=
        hwf.rank_lt dLt hx hy ((hlt_R x y (hS x hx) (hS y hy)).mpr hlt)
      exact ⟨fun _ => ory.mem_subset hrlt, fun _ => ofy.mem_subset hlt⟩
    · have hreq : app rk x = app rk y := hrk_eq_of_feq x y hx hy heq
      exact ⟨fun _ _ hz => hreq ▸ hz, fun _ _ hz => heq ▸ hz⟩
    · have hrgt : app rk y ∈ app rk x :=
        hwf.rank_lt dLt hy hx ((hlt_R y x (hS y hy) (hS x hx)).mpr hgt)
      exact ⟨fun hsub => (mem_not_self (app f₀ y) (hsub _ hgt)).elim,
        fun hsub => (mem_not_self (app rk y) (hsub _ hrgt)).elim⟩
  exact ⟨hwf, oα, hrk_fun, hα_surj, hrk_iff⟩

/-- Cut-rank function `cutRankFun κ Z₀ R : κ → κ` mapping `ξ ∈ κ` to `cutOtp (cap Z₀ (vRank ξ)) R`. -/
def cutRankFun (κ Z₀ R : V) : V :=
  graph κ (fun ξ => cutOtp (cap Z₀ (vRank ξ)) R)

/-- First-order `IsVModel` predicate certifying that `f_cut : k → k` records the Mostowski
    prewellorder collapse height of `(cap Z₀ V_ξ, R)` for every `ξ ∈ k`. -/
def IsCutCollapseMapM (M k Z₀ R f_cut : V) : Prop :=
  IsFun f_cut k k ∧
  ∀ ξ, ξ ∈ k → ∀ Vξ, Vξ ∈ M → IsVRankM M ξ Vξ →
    ∀ S, S ∈ M → S = cap Z₀ Vξ →
      ∃ π, π ∈ M ∧ ∃ α, α ∈ k ∧ op ξ α ∈ f_cut ∧ IsOntoOrdMapM M π S α R

theorem UP.isCutCollapseMapM {Γ : Ctx V} {k Z₀ R f_cut : V → Γ.I → V}
    (dk : UT IsVModel Γ k) (dZ : UT IsVModel Γ Z₀)
    (dR : UT IsVModel Γ R) (df : UT IsVModel Γ f_cut) :
    UP IsVModel Γ (fun M i => IsCutCollapseMapM M (k M i) (Z₀ M i) (R M i) (f_cut M i)) :=
  .and (UP.isFun isVM_tr160 df dk dk)
    (UP.ball isVM_tr160 dk
      (.all (.imp (UP.isVRankM UT.last.old .last)
        (.all (.imp (UP.isCap isVM_tr160 dZ.old.old.old UT.last.old .last)
          (.ex (UP.bex isVM_tr160 dk.old.old.old.old
            (.and (UP.opMem isVM_tr160 UT.last.old.old.old.old .last df.old.old.old.old.old)
              (UP.isOntoOrdMapM UT.last.old UT.last.old.old .last dR.old.old.old.old.old)))))))))

/-- **Cut-Rank Transfer Theorem (`oneExtendible_cutRankFun_push_eval`):**
    For any 1-extendible witness `(κ, H, p)`, `Z₀ ⊆ vRank κ`, `Ord β`, and `Onto f₀ Z₀ β`,
    `f_cut := cutRankFun κ Z₀ (pwoRel κ Z₀ f₀)` satisfies `IsFun f_cut κ κ` and
    **`app (app p f_cut) κ = β`**! -/
theorem oneExtendible_cutRankFun_push_eval {κ H p Z₀ f₀ β : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p)
    (cp : CriticalAt p κ)
    (hZ₀ : Z₀ ⊆ vRank κ) (oβ : Ord β) (honto : Onto f₀ Z₀ β) :
    let R := pwoRel κ Z₀ f₀
    let f_cut := cutRankFun κ Z₀ R
    IsFun f_cut κ κ ∧ app (app p f_cut) κ = β := by
  obtain ⟨hpκ, hκH, hp_fix, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  let R := pwoRel κ Z₀ f₀
  let f_cut := cutRankFun κ Z₀ R
  have dCut : T₁ (fun ξ => cutOtp (cap Z₀ (vRank ξ)) R) := by
    unfold cutOtp ltPwo; definable
  have hcut_in_κ : ∀ ξ, ξ ∈ κ →
      let S := cap Z₀ (vRank ξ)
      S ∈ vRank κ ∧ rank S (ltPwo R) ∈ vRank κ ∧ cutOtp S R ∈ κ ∧
      IsOntoOrdMap (rank S (ltPwo R)) S (cutOtp S R) R := by
    intro ξ hξ
    let S := cap Z₀ (vRank ξ)
    have hS_sub_Z₀ : S ⊆ Z₀ := fun _ hz => (mem_cap.mp hz).1
    have hS_v : S ∈ vRank κ :=
      (vRank_limit_closed oκ cκ.omega_mem cκ.limit).2.2.2.2
        (vRank_mem_vRank oκ hξ) fun _ hz => (mem_cap.mp hz).2
    obtain ⟨hwf, honto_S⟩ := pwoRel_cut_isOntoOrdMap cκ hZ₀ oβ honto.1 hS_sub_Z₀
    obtain ⟨hrk_v, hrk_κ⟩ := cκ.rank_mem_vRank hS_v (by unfold ltPwo; definable) hwf
    have oα := honto_S.1
    have hsurj_α := honto_S.2.2.1
    have hα_sub_κ : cutOtp S R ⊆ κ := by
      intro δ hδ
      obtain ⟨x, hxS, rfl⟩ := hsurj_α δ hδ
      exact hrk_κ.app hxS
    have hα_ne_κ : cutOtp S R ≠ κ := by
      intro heq
      have hsurj_κ : ∀ y, y ∈ κ → ∃ x, x ∈ S ∧ app (rank S (ltPwo R)) x = y := heq ▸ hsurj_α
      exact cκ.no_surj_vRank S hS_v S (fun _ h => h) (rank S (ltPwo R)) ⟨hrk_κ, hsurj_κ⟩
    exact ⟨hS_v, hrk_v, oα.mem_of_subset_ne oκ hα_sub_κ hα_ne_κ, honto_S⟩
  have hf_fun : IsFun f_cut κ κ :=
    isFun_graph dCut fun ξ hξ => (hcut_in_κ ξ hξ).2.2.1
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hsub_Mκ : ∀ {u : V}, u ∈ vRank κ → u ∈ vRank (succ κ) :=
    fun {u} hu => vRank_mono_mem oκ.succ (self_mem_succ κ) u hu
  have hsub_MH : ∀ {u : V}, u ∈ vRank H → u ∈ vRank (succ H) :=
    fun {u} hu => vRank_mono_mem oH.succ (self_mem_succ H) u hu
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hZ₀M : Z₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr hZ₀
  have hRM : R ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz =>
    ((mem_sep (by definable)).mp hz).1
  have hfM : f_cut ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨ξ, hξ, rfl⟩ := hf_fun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit
      (ord_mem_vRank oκ hξ) (ord_mem_vRank oκ (hf_fun.app hξ))
  have hCutM_κ : IsCutCollapseMapM (vRank (succ κ)) κ Z₀ R f_cut := by
    refine ⟨hf_fun, fun ξ hξ Vξ hVξM hVR S _ hSeq => ?_⟩
    have hVξ_eq : Vξ = vRank ξ :=
      (isVRankM_iff hMκ (oκ.mem hξ) (hsub_Mκ (ord_mem_vRank oκ hξ)) hVξM).mp hVR
    rw [hVξ_eq] at hSeq
    obtain ⟨_, hrk_v, hα_κ, honto_S⟩ := hcut_in_κ ξ hξ
    refine ⟨rank (cap Z₀ (vRank ξ)) (ltPwo R), hsub_Mκ hrk_v,
      cutOtp (cap Z₀ (vRank ξ)) R, hα_κ, ?_, ?_⟩
    · refine hf_fun.op_mem.mpr ⟨hξ, ?_⟩
      have hev := app_graph (a := κ) (f := fun ξ => cutOtp (cap Z₀ (vRank ξ)) R)
        (by unfold cutOtp ltPwo; definable) hξ
      exact hev.symm
    · rw [hSeq]
      refine (isOntoOrdMapM_iff fun x y hx hy => ?_).mpr honto_S
      exact hsub_Mκ (vRank_limit_op oκ cκ.omega_mem cκ.limit
        (hZ₀ x (mem_cap.mp hx).1) (hZ₀ y (mem_cap.mp hy).1))
  -- Compile and push `IsCutCollapseMapM` along `ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p`:
  let dC : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M i => IsCutCollapseMapM M i.1.1.1.2 i.1.1.2 i.1.2 i.2) :=
    UP.isCutCollapseMapM UT.last.old.old.old UT.last.old.old UT.last.old .last
  let v4 : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
    match k with | ⟨0, _⟩ => i.1.1.1.2 | ⟨1, _⟩ => i.1.1.2 | ⟨2, _⟩ => i.1.2 | ⟨3, _⟩ => i.2
  have hn4 : NamesU (Γ := (Ctx.nil V).more.more.more.more) v4 := by
    constructor
    rintro _ (rfl | ⟨_, h1, rfl⟩)
    · exact ⟨⟨3, by omega⟩, fun _ => rfl⟩
    · rcases h1 with rfl | ⟨_, h2, rfl⟩
      · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
      · rcases h2 with rfl | ⟨_, h3, rfl⟩
        · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
        · rcases h3 with rfl | ⟨_, h4, _⟩
          · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
          · exact h4.elim
  obtain ⟨φ, hφ⟩ := dC.compile hn4
  have hiM : InM (vRank (succ κ)) (Γ := (Ctx.nil V).more.more.more.more)
      (((((), κ), Z₀), R), f_cut) :=
    ((((InM.nil _ ()).more hκM).more hZ₀M).more hRM).more hfM
  have hiN : InM (vRank (succ H)) (Γ := (Ctx.nil V).more.more.more.more)
      (((((), app p κ), app p Z₀), app p R), app p f_cut) :=
    ((((InM.nil _ ()).more (ep.1.app hκM)).more (ep.1.app hZ₀M)).more
      (ep.1.app hRM)).more (ep.1.app hfM)
  have hvM : ∀ k, v4 (((((), κ), Z₀), R), f_cut) k ∈ vRank (succ κ) :=
    fun k => match k with | ⟨0, _⟩ => hκM | ⟨1, _⟩ => hZ₀M | ⟨2, _⟩ => hRM | ⟨3, _⟩ => hfM
  have hsat := (ep.2 φ _ hvM).mp ((hφ _ hMκ _ hiM).mpr hCutM_κ)
  have hf4 : (fun k => app p (v4 (((((), κ), Z₀), R), f_cut) k)) =
      v4 (((((), app p κ), app p Z₀), app p R), app p f_cut) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [hf4] at hsat
  have hCutM_H : IsCutCollapseMapM (vRank (succ H)) (app p κ) (app p Z₀) (app p R) (app p f_cut) :=
    (hφ _ hMH _ hiN).mp hsat
  rw [hpκ] at hCutM_H
  -- Evaluate `hCutM_H` at `ξ = κ ∈ H`, `Vξ = vRank κ`, and `S = Z₀ = cap (app p Z₀) (vRank κ)`:
  have hvκ_H : vRank κ ∈ vRank H := vRank_mem_vRank oH hκH
  have hZ₀_H : Z₀ ∈ vRank H := vRank_mono_mem oH (cH.limit κ hκH) Z₀ hZ₀M
  have hcap_Z₀ : Z₀ = cap (app p Z₀) (vRank κ) := by
    apply ext; intro z
    rw [mem_cap]
    constructor
    · intro hz
      have hzv : z ∈ vRank κ := hZ₀ z hz
      have hpz : app p z ∈ app p Z₀ := (ep.preserves (hsub_Mκ hzv) hZ₀M).mp hz
      rw [hp_fix z hzv] at hpz
      exact ⟨hpz, hzv⟩
    · rintro ⟨hpz, hzv⟩
      rw [← hp_fix z hzv] at hpz
      exact (ep.preserves (hsub_Mκ hzv) hZ₀M).mpr hpz
  obtain ⟨π', _, α', _, hop_α', hontoM'⟩ :=
    hCutM_H.2 κ hκH (vRank κ) (hsub_MH hvκ_H)
      ((isVRankM_iff hMH oκ (hsub_MH (ord_mem_vRank oH hκH)) (hsub_MH hvκ_H)).mpr rfl)
      Z₀ (hsub_MH hZ₀_H) hcap_Z₀
  have hpf_eq : app (app p f_cut) κ = α' := ((hCutM_H.1.op_mem.mp hop_α').2).symm
  have honto_pR : IsOntoOrdMap π' Z₀ α' (app p R) :=
    (isOntoOrdMapM_iff fun x y hx hy =>
      hsub_MH (vRank_limit_op oH cH.omega_mem cH.limit
        (vRank_mono_mem oH hκH x (hZ₀ x hx))
        (vRank_mono_mem oH hκH y (hZ₀ y hy)))).mp hontoM'
  -- Since `p ↾ vRank κ = id`, `(x, y) ∈ app p R ↔ (x, y) ∈ R` for all `x, y ∈ Z₀`:
  have honto_R : IsOntoOrdMap π' Z₀ α' R := by
    refine ⟨honto_pR.1, honto_pR.2.1, honto_pR.2.2.1, fun x y hx hy => ?_⟩
    have hxy_v : op x y ∈ vRank κ :=
      vRank_limit_op oκ cκ.omega_mem cκ.limit (hZ₀ x hx) (hZ₀ y hy)
    have hiff_p : op x y ∈ R ↔ op x y ∈ app p R := by
      have h := ep.preserves (hsub_Mκ hxy_v) hRM
      rwa [hp_fix (op x y) hxy_v] at h
    exact hiff_p.trans (honto_pR.2.2.2 x y hx hy)
  -- Meanwhile, `f₀ : Z₀ ↠ β` directly satisfies `IsOntoOrdMap f₀ Z₀ β R`:
  have honto_f₀ : IsOntoOrdMap f₀ Z₀ β R := by
    refine ⟨oβ, honto.1, honto.2, fun x y hx hy => ?_⟩
    rw [show R = pwoRel κ Z₀ f₀ from rfl, pwoRel,
      mem_sep (by definable)]
    constructor
    · rintro ⟨_, x', _, y', _, heq, hsub⟩
      obtain ⟨rfl, rfl⟩ := op_inj heq
      exact hsub
    · intro hsub
      exact ⟨vRank_limit_op oκ cκ.omega_mem cκ.limit (hZ₀ x hx) (hZ₀ y hy),
        x, hx, y, hy, rfl, hsub⟩
  exact ⟨hf_fun, hpf_eq.trans (isOntoOrdMap_unique honto_R honto_f₀).1⟩

/-! ## 4. Ketonen Supremum `ketonenSup κ` & Pure-`ZF` Theorem 1(1) Lower Bound + Sandwich -/

/-- Supremum of `succ (app (kRank κ κ) W)` across all Ketonen ultrafilters `W ∈ KW κ κ`. -/
def ketonenSup (κ : V) : V :=
  un (repl (KW κ κ) (fun W => succ (app (kRank κ κ) W)))

/-- `ketonenSup κ` is an ordinal strictly below `H` containing `app (kRank κ κ) W` for every
    `W ∈ KW κ κ`. -/
theorem oneExtendible_ketonenSup_ord_and_mem_target {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p)
    (cp : CriticalAt p κ) :
    Ord (ketonenSup κ) ∧
    ketonenSup κ ∈ H ∧
    (∀ W, W ∈ KW κ κ → app (kRank κ κ) W ∈ ketonenSup κ) := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hwf : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf oκ
  have hclH := vRank_limit_closed oH cH.omega_mem cH.limit
  have hKW_vH : KW κ κ ∈ vRank H :=
    hclH.2.2.2.2 (hclH.2.2.2.1 (hclH.2.2.2.1 (ord_mem_vRank oH hκH))) (KW_sub κ κ)
  have hrk_H : IsFun (kRank κ κ) (KW κ κ) H :=
    Thin.bound cκ.thin oκ cH.thin oH hκH
  have hmem_iff : ∀ α, α ∈ ketonenSup κ ↔
      ∃ W, W ∈ KW κ κ ∧ (α = app (kRank κ κ) W ∨ α ∈ app (kRank κ κ) W) := by
    intro α
    rw [ketonenSup, mem_un]
    constructor
    · rintro ⟨s, hs, hαs⟩
      obtain ⟨W, hW, rfl⟩ := (mem_repl (by definable)).mp hs
      exact ⟨W, hW, (mem_succ.mp hαs).symm⟩
    · rintro ⟨W, hW, h⟩
      exact ⟨succ (app (kRank κ κ) W), (mem_repl (by definable)).mpr ⟨W, hW, rfl⟩,
        mem_succ.mpr h.symm⟩
  have hsurj_pred : ∀ W, W ∈ KW κ κ → ∀ y, y ∈ app (kRank κ κ) W →
      ∃ D, D ∈ KW κ κ ∧ app (kRank κ κ) D = y := by
    refine hwf.induction (fun W => ∀ y, y ∈ app (kRank κ κ) W →
      ∃ D, D ∈ KW κ κ ∧ app (kRank κ κ) D = y) (by definable) ?_
    intro W hW ih y hy
    obtain ⟨D, hD, hDW, rfl | hyD⟩ := (hwf.rank_mem_iff (KRel_def κ κ) hW).mp hy
    · exact ⟨D, hD, rfl⟩
    · exact ih D hD hDW y hyD
  have hsurj : ∀ α, α ∈ ketonenSup κ → ∃ W, W ∈ KW κ κ ∧ app (kRank κ κ) W = α := by
    intro α hα
    obtain ⟨W, hW, rfl | hlt⟩ := (hmem_iff α).mp hα
    · exact ⟨W, hW, rfl⟩
    · exact hsurj_pred W hW α hlt
  have oSup : Ord (ketonenSup κ) := by
    refine ⟨?_, ?_⟩
    · intro α hα δ hδα
      obtain ⟨W, hW, rfl⟩ := hsurj α hα
      exact (hmem_iff δ).mpr ⟨W, hW, .inr hδα⟩
    · intro α hα
      obtain ⟨W, hW, rfl⟩ := hsurj α hα
      exact (oH.mem (hrk_H.app hW)).1
  have hsub_H : ketonenSup κ ⊆ H := by
    intro α hα
    obtain ⟨W, hW, rfl⟩ := hsurj α hα
    exact hrk_H.app hW
  have hne_H : ketonenSup κ ≠ H := by
    intro heq
    rw [heq] at hsurj
    exact cH.no_surj_vRank (KW κ κ) hKW_vH (KW κ κ) (fun _ h => h) (kRank κ κ) ⟨hrk_H, hsurj⟩
  exact ⟨oSup, oSup.mem_of_subset_ne oH hsub_H hne_H,
    fun W hW => (hmem_iff _).mpr ⟨W, hW, .inl rfl⟩⟩

/-- **First-Order `ZF` Theorem 1 (`oneExtendible_ketonenSup_subset_of_onto_vRank`, Zero Choice / Zero `TR`):**
    For any 1-extendible witness `(κ, H, p)`, any subset `Z ⊆ vRank κ`, any ordinal `γ`, and any
    surjection `Onto f Z γ`, **`γ ⊆ ketonenSup κ`**! -/
theorem oneExtendible_ketonenSup_subset_of_onto_vRank {κ H p Z f γ : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p)
    (cp : CriticalAt p κ)
    (hZ : Z ⊆ vRank κ) (oγ : Ord γ) (honto : Onto f Z γ) :
    γ ⊆ ketonenSup κ := by
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oSup, _, hW_in_sup⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  have hwf : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf oκ
  -- 1. First verify `γ ∈ H` via `cH.no_surj_vRank`:
  have hγH : γ ∈ H := by
    rcases oH.trichotomy oγ with hHlt | hHeq | hγlt
    · exfalso
      have hH_sub : H ⊆ γ := oγ.mem_subset hHlt
      let ZH := sep Z (fun x => app f x ∈ H)
      let fH := graph ZH (app f)
      have hZH_sub : ZH ⊆ vRank κ := fun x hx => hZ x ((mem_sep (by definable)).mp hx).1
      have hfH_fun : IsFun fH ZH H :=
        isFun_graph (by definable) fun x hx => ((mem_sep (by definable)).mp hx).2
      have hfH_surj : ∀ y, y ∈ H → ∃ x, x ∈ ZH ∧ app fH x = y := by
        intro y hy
        obtain ⟨x, hxZ, hfx⟩ := honto.2 y (hH_sub y hy)
        have hxZH : x ∈ ZH := (mem_sep (by definable)).mpr ⟨hxZ, hfx ▸ hy⟩
        exact ⟨x, hxZH, (app_graph (by definable) hxZH).trans hfx⟩
      exact cH.no_surj_vRank (vRank κ) (vRank_mem_vRank oH hκH) ZH hZH_sub fH ⟨hfH_fun, hfH_surj⟩
    · exfalso
      rw [← hHeq] at honto
      exact cH.no_surj_vRank (vRank κ) (vRank_mem_vRank oH hκH) Z hZ f honto
    · exact hγlt
  -- 2. For every `β ∈ γ`, construct the cut-collapse function `f_β` and square-paired function `g_β`:
  let Zsub : V → V := fun β => sep Z (fun x => app f x ∈ β)
  let fsub : V → V := fun β => graph (Zsub β) (app f)
  let fcut : V → V := fun β => cutRankFun κ (Zsub β) (pwoRel κ (Zsub β) (fsub β))
  let gpairFun : V → V := fun β => graph κ (fun ξ => sqPair (app (fcut β) ξ) ξ)
  let Wchain : V → V := fun β => trace p κ (app (app p (gpairFun β)) κ)
  have hfcut_spec : ∀ β, β ∈ γ →
      IsFun (fcut β) κ κ ∧ app (app p (fcut β)) κ = β := by
    intro β hβ
    have oβ : Ord β := oγ.mem hβ
    have hZβ : Zsub β ⊆ vRank κ := fun x hx => hZ x ((mem_sep (by definable)).mp hx).1
    have hfβ_onto : Onto (fsub β) (Zsub β) β := by
      refine ⟨isFun_graph (by definable) fun x hx => ((mem_sep (by definable)).mp hx).2, ?_⟩
      intro α hα
      obtain ⟨x, hxZ, hfx⟩ := honto.2 α (oγ.mem_trans hβ hα)
      have hxZβ : x ∈ Zsub β := (mem_sep (by definable)).mpr ⟨hxZ, hfx ▸ hα⟩
      exact ⟨x, hxZβ, (app_graph (by definable) hxZβ).trans hfx⟩
    exact oneExtendible_cutRankFun_push_eval oκ oH ep cp hZβ oβ hfβ_onto
  have dg_term : ∀ β, T₁ (fun ξ => sqPair (app (fcut β) ξ) ξ) := fun β => by
    unfold sqPair sqDom sqLtOrd; definable
  have hg_fun : ∀ β, β ∈ γ → IsFun (gpairFun β) κ κ := fun β hβ =>
    isFun_graph (dg_term β) fun ξ hξ =>
      sqPair_mem_closedRank cκ ((hfcut_spec β hβ).1.app hξ) hξ
  have hg_inj : ∀ β, β ∈ γ →
      ∀ ξ₁ ξ₂, ξ₁ ∈ κ → ξ₂ ∈ κ → app (gpairFun β) ξ₁ = app (gpairFun β) ξ₂ → ξ₁ = ξ₂ := by
    intro β hβ ξ₁ ξ₂ hξ₁ hξ₂ heq
    rw [app_graph (dg_term β) hξ₁, app_graph (dg_term β) hξ₂] at heq
    exact (sqPair_inj
      (oκ.mem ((hfcut_spec β hβ).1.app hξ₁)) (oκ.mem hξ₁)
      (oκ.mem ((hfcut_spec β hβ).1.app hξ₂)) (oκ.mem hξ₂) heq).2
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hf_M : ∀ g, IsFun g κ κ → g ∈ vRank (succ κ) := fun g hg =>
    (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨x, hx, rfl⟩ := hg.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit
        (ord_mem_vRank oκ hx) (ord_mem_vRank oκ (hg.app hx))
  have hW_mem : ∀ β, β ∈ γ → Wchain β ∈ KW κ κ := by
    intro β hβ
    have hpg : IsFun (app p (gpairFun β)) H H := by
      have h1 := (ElemEmb.v_fun160 hMκ hMH ep (hf_M _ (hg_fun β hβ)) hκM hκM).mp (hg_fun β hβ)
      rwa [hpκ] at h1
    exact oneExtendible_trace_mem_KW oκ oH ep cp (hpg.app hκH)
  -- 3. Prove `β₁ ∈ β₂ → KRel κ κ (Wchain β₁) (Wchain β₂)` by pushing pointwise left-monotonicity:
  have hW_mono : ∀ β₁ β₂, β₁ ∈ γ → β₂ ∈ γ → β₁ ∈ β₂ →
      KRel κ κ (Wchain β₁) (Wchain β₂) := by
    intro β₁ β₂ hβ₁ hβ₂ h12
    obtain ⟨hf₁, hpf₁⟩ := hfcut_spec β₁ hβ₁
    obtain ⟨hf₂, hpf₂⟩ := hfcut_spec β₂ hβ₂
    have hg₁ := hg_fun β₁ hβ₁
    have hg₂ := hg_fun β₂ hβ₂
    have hf₁M := hf_M _ hf₁
    have hf₂M := hf_M _ hf₂
    have hg₁M := hf_M _ hg₁
    have hg₂M := hf_M _ hg₂
    have hpf₁_H : IsFun (app p (fcut β₁)) H H := by
      have h := (ElemEmb.v_fun160 hMκ hMH ep hf₁M hκM hκM).mp hf₁; rwa [hpκ] at h
    have hpf₂_H : IsFun (app p (fcut β₂)) H H := by
      have h := (ElemEmb.v_fun160 hMκ hMH ep hf₂M hκM hκM).mp hf₂; rwa [hpκ] at h
    have hpg₁_H : IsFun (app p (gpairFun β₁)) H H := by
      have h := (ElemEmb.v_fun160 hMκ hMH ep hg₁M hκM hκM).mp hg₁; rwa [hpκ] at h
    have hpg₂_H : IsFun (app p (gpairFun β₂)) H H := by
      have h := (ElemEmb.v_fun160 hMκ hMH ep hg₂M hκM hκM).mp hg₂; rwa [hpκ] at h
    let R5 : V → V → V → V → V → V → Prop := fun M k u₁ u₂ w₁ w₂ =>
      ∀ ξ, ξ ∈ k →
        ∀ a₁, a₁ ∈ M → op ξ a₁ ∈ u₁ →
        ∀ a₂, a₂ ∈ M → op ξ a₂ ∈ u₂ →
        ∀ b₁, b₁ ∈ M → op ξ b₁ ∈ w₁ →
        ∀ b₂, b₂ ∈ M → op ξ b₂ ∈ w₂ →
          a₁ ∈ a₂ → b₁ ∈ b₂
    have dR5 : UP IsVModel (Ctx.nil V).more.more.more.more.more
        (fun M i => R5 M i.1.1.1.1.2 i.1.1.1.2 i.1.1.2 i.1.2 i.2) :=
      UP.ball isVM_tr160 UT.last.old.old.old.old
        (.all (.imp (UP.opMem isVM_tr160 UT.last.old .last UT.last.old.old.old.old.old)
          (.all (.imp (UP.opMem isVM_tr160 UT.last.old.old .last UT.last.old.old.old.old.old)
            (.all (.imp (UP.opMem isVM_tr160 UT.last.old.old.old .last UT.last.old.old.old.old.old)
              (.all (.imp (UP.opMem isVM_tr160 UT.last.old.old.old.old .last UT.last.old.old.old.old.old)
                (.imp (.mem UT.last.old.old.old UT.last.old.old)
                  (.mem UT.last.old .last))))))))))
    let v5 : (Ctx.nil V).more.more.more.more.more.I → Fin 5 → V := fun i k =>
      match k with
      | ⟨0, _⟩ => i.1.1.1.1.2 | ⟨1, _⟩ => i.1.1.1.2 | ⟨2, _⟩ => i.1.1.2
      | ⟨3, _⟩ => i.1.2 | ⟨4, _⟩ => i.2
    have hn5 : NamesU (Γ := (Ctx.nil V).more.more.more.more.more) v5 := by
      constructor
      rintro _ (rfl | ⟨_, h1, rfl⟩)
      · exact ⟨⟨4, by omega⟩, fun _ => rfl⟩
      · rcases h1 with rfl | ⟨_, h2, rfl⟩
        · exact ⟨⟨3, by omega⟩, fun _ => rfl⟩
        · rcases h2 with rfl | ⟨_, h3, rfl⟩
          · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
          · rcases h3 with rfl | ⟨_, h4, rfl⟩
            · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
            · rcases h4 with rfl | ⟨_, h5, _⟩
              · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
              · exact h5.elim
    obtain ⟨ψ, hψ⟩ := dR5.compile hn5
    have hκR5 : R5 (vRank (succ κ)) κ (fcut β₁) (fcut β₂) (gpairFun β₁) (gpairFun β₂) := by
      intro ξ hξ a₁ _ ha₁ a₂ _ ha₂ b₁ _ hb₁ b₂ _ hb₂ ha12
      have ea₁ := (hf₁.op_mem.mp ha₁).2
      have ea₂ := (hf₂.op_mem.mp ha₂).2
      have eb₁ := (hg₁.op_mem.mp hb₁).2
      have eb₂ := (hg₂.op_mem.mp hb₂).2
      rw [ea₁, ea₂] at ha12
      have eg₁ : app (gpairFun β₁) ξ = sqPair (app (fcut β₁) ξ) ξ :=
        app_graph (by unfold sqPair sqDom sqLtOrd; definable) hξ
      have eg₂ : app (gpairFun β₂) ξ = sqPair (app (fcut β₂) ξ) ξ :=
        app_graph (by unfold sqPair sqDom sqLtOrd; definable) hξ
      rw [eb₁, eb₂, eg₁, eg₂]
      exact sqPair_lt_left (oκ.mem (hf₁.app hξ)) (oκ.mem (hf₂.app hξ)) (oκ.mem hξ) ha12
    have hiM : InM (vRank (succ κ)) (Γ := (Ctx.nil V).more.more.more.more.more)
        ((((((), κ), fcut β₁), fcut β₂), gpairFun β₁), gpairFun β₂) :=
      (((((InM.nil _ ()).more hκM).more hf₁M).more hf₂M).more hg₁M).more hg₂M
    have hiN : InM (vRank (succ H)) (Γ := (Ctx.nil V).more.more.more.more.more)
        ((((((), app p κ), app p (fcut β₁)), app p (fcut β₂)),
          app p (gpairFun β₁)), app p (gpairFun β₂)) :=
      (((((InM.nil _ ()).more (ep.1.app hκM)).more (ep.1.app hf₁M)).more
        (ep.1.app hf₂M)).more (ep.1.app hg₁M)).more (ep.1.app hg₂M)
    have hvM : ∀ k, v5 ((((((), κ), fcut β₁), fcut β₂), gpairFun β₁), gpairFun β₂) k ∈
        vRank (succ κ) :=
      fun k => match k with
        | ⟨0, _⟩ => hκM | ⟨1, _⟩ => hf₁M | ⟨2, _⟩ => hf₂M | ⟨3, _⟩ => hg₁M | ⟨4, _⟩ => hg₂M
    have hsat := (ep.2 ψ _ hvM).mp ((hψ _ hMκ _ hiM).mpr hκR5)
    have hf5 : (fun k => app p (v5 ((((((), κ), fcut β₁), fcut β₂), gpairFun β₁), gpairFun β₂) k)) =
        v5 ((((((), app p κ), app p (fcut β₁)), app p (fcut β₂)),
          app p (gpairFun β₁)), app p (gpairFun β₂)) := by
      funext k; match k with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
    rw [hf5] at hsat
    have hHR5 := (hψ _ hMH _ hiN).mp hsat
    have ha₁M : app (app p (fcut β₁)) κ ∈ vRank (succ H) :=
      ord_mem_vRank oH.succ (mem_succ.mpr (.inl (hpf₁_H.app hκH)))
    have ha₂M : app (app p (fcut β₂)) κ ∈ vRank (succ H) :=
      ord_mem_vRank oH.succ (mem_succ.mpr (.inl (hpf₂_H.app hκH)))
    have hb₁M : app (app p (gpairFun β₁)) κ ∈ vRank (succ H) :=
      ord_mem_vRank oH.succ (mem_succ.mpr (.inl (hpg₁_H.app hκH)))
    have hb₂M : app (app p (gpairFun β₂)) κ ∈ vRank (succ H) :=
      ord_mem_vRank oH.succ (mem_succ.mpr (.inl (hpg₂_H.app hκH)))
    have hpg_lt : app (app p (gpairFun β₁)) κ ∈ app (app p (gpairFun β₂)) κ :=
      hHR5 κ (hpκ.symm ▸ hκH)
        (app (app p (fcut β₁)) κ) ha₁M (hpf₁_H.op_mem.mpr ⟨hκH, rfl⟩)
        (app (app p (fcut β₂)) κ) ha₂M (hpf₂_H.op_mem.mpr ⟨hκH, rfl⟩)
        (app (app p (gpairFun β₁)) κ) hb₁M (hpg₁_H.op_mem.mpr ⟨hκH, rfl⟩)
        (app (app p (gpairFun β₂)) κ) hb₂M (hpg₂_H.op_mem.mpr ⟨hκH, rfl⟩)
        (by rw [hpf₁, hpf₂]; exact h12)
    exact oneExtendible_strictMono_push_KRel oκ oH ep cp hg₁ hg₂ (hg_inj β₂ hβ₂) hpg_lt
  -- 4. Transfinite induction `∀ β ∈ γ, β ⊆ app (kRank κ κ) (Wchain β)`:
  have h_climb : ∀ β, β ∈ γ → β ⊆ app (kRank κ κ) (Wchain β) := by
    refine oγ.induction (fun β => β ⊆ app (kRank κ κ) (Wchain β))
      (by unfold Wchain gpairFun fcut fsub Zsub cutRankFun cutOtp ltPwo pwoRel sqPair sqDom sqLtOrd;
          definable) ?_
    intro β hβ ih δ hδβ
    have hδγ : δ ∈ γ := oγ.mem_trans hβ hδβ
    have hδ_sub : δ ⊆ app (kRank κ κ) (Wchain δ) := ih δ hδβ
    have hrk_lt : app (kRank κ κ) (Wchain δ) ∈ app (kRank κ κ) (Wchain β) :=
      kRank_lt hwf (hW_mem δ hδγ) (hW_mem β hβ) (hW_mono δ β hδγ hβ hδβ)
    have ork_β : Ord (app (kRank κ κ) (Wchain β)) :=
      oSup.mem (hW_in_sup _ (hW_mem β hβ))
    have ork_δ : Ord (app (kRank κ κ) (Wchain δ)) :=
      oSup.mem (hW_in_sup _ (hW_mem δ hδγ))
    rcases ( (oγ.mem hδγ).subset_iff ork_δ ).mp hδ_sub with h1 | h2
    · exact ork_β.mem_trans hrk_lt h1
    · exact h2.symm ▸ hrk_lt
  -- 5. Conclude `γ ⊆ ketonenSup κ`:
  intro β hβ
  have hsub := h_climb β hβ
  have hW_sup : app (kRank κ κ) (Wchain β) ∈ ketonenSup κ := hW_in_sup _ (hW_mem β hβ)
  rcases ((oγ.mem hβ).subset_iff (oSup.mem hW_sup)).mp hsub with hlt | heq
  · exact oSup.mem_trans hW_sup hlt
  · exact heq.symm ▸ hW_sup

/-- **First-Order `ZF` Theorem 2 (`oneExtendible_ketonenSup_ge_theta_vRank`, Strict Membership `γ ∈ ketonenSup κ`):**
    For any 1-extendible witness `(κ, H, p)`, any subset `Z ⊆ vRank κ`, any ordinal `γ`, and any
    surjection `Onto f Z γ`, **`γ ∈ ketonenSup κ`** (`succ γ ⊆ ketonenSup κ`)! -/
theorem oneExtendible_ketonenSup_ge_theta_vRank {κ H p Z f γ : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p)
    (cp : CriticalAt p κ)
    (hZ : Z ⊆ vRank κ) (oγ : Ord γ) (honto : Onto f Z γ) :
    γ ∈ ketonenSup κ := by
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  -- Extend `f : Z ↠ γ` to a surjection `f' : Z' ↠ succ γ` inside `vRank κ` via tagged pairs:
  let tag0 : V := (∅ : V)
  let tag1 : V := succ (∅ : V)
  let pt1 : V := op tag1 (∅ : V)
  let Z' : V := bin (repl Z (op tag0)) (up pt1 pt1)
  have h0_v : tag0 ∈ vRank κ := ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem empty_mem_omega)
  have h1_v : tag1 ∈ vRank κ :=
    ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem (succ_mem_omega empty_mem_omega))
  have hpt1_v : pt1 ∈ vRank κ := vRank_limit_op oκ cκ.omega_mem cκ.limit h1_v h0_v
  have hZ'_sub : Z' ⊆ vRank κ := by
    intro z hz
    rcases mem_bin.mp hz with hz0 | hz1
    · obtain ⟨x, hxZ, rfl⟩ := (mem_repl (by definable)).mp hz0
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit h0_v (hZ x hxZ)
    · rcases mem_up.mp hz1 with rfl | rfl <;> exact hpt1_v
  let fVal : V → V := fun z =>
    desc (fun y => (∃ x, x ∈ Z ∧ z = op tag0 x ∧ y = app f x) ∨ (z = pt1 ∧ y = γ))
  have dfVal : T₁ fVal := by unfold fVal pt1 tag0 tag1; definable
  let f' := graph Z' fVal
  have htag_ne : tag0 ≠ tag1 := by
    intro h
    have hm : (∅ : V) ∈ tag1 := self_mem_succ (∅ : V)
    rw [← h] at hm
    exact not_mem_empty (∅ : V) hm
  have hfVal_0 : ∀ x, x ∈ Z → fVal (op tag0 x) = app f x := by
    intro x hxZ
    refine desc_eq (.inl ⟨x, hxZ, rfl, rfl⟩) ?_
    rintro y (⟨x', _, heq, rfl⟩ | ⟨heq, _⟩)
    · rw [(op_inj heq).2]
    · exact (htag_ne (op_inj heq).1).elim
  have hfVal_1 : fVal pt1 = γ := by
    refine desc_eq (.inr ⟨rfl, rfl⟩) ?_
    rintro y (⟨x', _, heq, _⟩ | ⟨_, rfl⟩)
    · exact (htag_ne (op_inj heq).1.symm).elim
    · rfl
  have hf'_onto : Onto f' Z' (succ γ) := by
    refine ⟨isFun_graph dfVal ?_, ?_⟩
    · intro z hz
      rcases mem_bin.mp hz with hz0 | hz1
      · obtain ⟨x, hxZ, rfl⟩ := (mem_repl (by definable)).mp hz0
        rw [hfVal_0 x hxZ]
        exact mem_succ.mpr (.inl (honto.1.app hxZ))
      · rcases mem_up.mp hz1 with rfl | rfl
        · rw [hfVal_1]; exact self_mem_succ γ
        · rw [hfVal_1]; exact self_mem_succ γ
    · intro δ hδ
      rcases mem_succ.mp hδ with hδγ | rfl
      · obtain ⟨x, hxZ, hfx⟩ := honto.2 δ hδγ
        have hz' : op tag0 x ∈ Z' :=
          mem_bin.mpr (.inl ((mem_repl (by definable)).mpr ⟨x, hxZ, rfl⟩))
        exact ⟨op tag0 x, hz', (app_graph dfVal hz').trans ((hfVal_0 x hxZ).trans hfx)⟩
      · have hz' : pt1 ∈ Z' := mem_bin.mpr (.inr (mem_up.mpr (.inl rfl)))
        exact ⟨pt1, hz', (app_graph dfVal hz').trans hfVal_1⟩
  have hsub := oneExtendible_ketonenSup_subset_of_onto_vRank oκ oH ep cp hZ'_sub oγ.succ hf'_onto
  exact hsub γ (self_mem_succ γ)

/-- **First-Order `ZF` Corollary 3 (`oneExtendible_ketonenSup_no_surj_from_vRank`):**
    No subset `Z ⊆ vRank κ = V_κ` admits a surjection onto `ketonenSup κ`
    (`ketonenSup κ ≥ Θ(V_κ)` in pure choiceless `ZF`, zero `TR`, zero `AC`, zero `DC`)! -/
theorem oneExtendible_ketonenSup_no_surj_from_vRank {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p)
    (cp : CriticalAt p κ) :
    ∀ Z f, Z ⊆ vRank κ → ¬ Onto f Z (ketonenSup κ) := by
  obtain ⟨oSup, _, _⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  intro Z f hZ honto
  exact mem_not_self (ketonenSup κ)
    (oneExtendible_ketonenSup_ge_theta_vRank oκ oH ep cp hZ oSup honto)

/-- **First-Order `ZF` Master Theorem 4 (`oneExtendible_ketonenSup_theta_sandwich`):**
    Complete pure-`ZF` Theorem 1(1) `Θ(V_κ)`–`Θ(V_{κ+1})` sandwich for every 1-extendible
    witness `(κ, H, p)` (**zero `TR`, zero `AC`, zero `DC`**):
    1. `Ord (ketonenSup κ)` and `ketonenSup κ ∈ H`;
    2. **Upper bound (`≤ Θ(V_{κ+1})`)**: every `W ∈ KW κ κ` has `succ (app (kRank κ κ) W)`
       explicitly surjected onto by a subset `S ⊆ vRank (succ κ) = V_{κ+1}`;
    3. **Lower bound (`≥ Θ(V_κ)`)**: every `Z ⊆ vRank κ = V_κ`, `Ord γ`, and `Onto f Z γ`
       satisfies `γ ∈ ketonenSup κ`, and no subset `Z ⊆ vRank κ` surjects onto `ketonenSup κ`! -/
theorem oneExtendible_ketonenSup_theta_sandwich {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p)
    (cp : CriticalAt p κ) :
    Ord (ketonenSup κ) ∧
    ketonenSup κ ∈ H ∧
    (∀ W, W ∈ KW κ κ →
      ∃ S F, S ⊆ vRank (succ κ) ∧ Onto F S (succ (app (kRank κ κ) W))) ∧
    (∀ Z γ f, Z ⊆ vRank κ → Ord γ → Onto f Z γ → γ ∈ ketonenSup κ) ∧
    (∀ Z f, Z ⊆ vRank κ → ¬ Onto f Z (ketonenSup κ)) := by
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oSup, hSupH, _⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  exact ⟨oSup, hSupH,
    fun W hW => kRank_succ_onto_from_vRankSucc cκ hW,
    fun _ _ _ hZ oγ honto => oneExtendible_ketonenSup_ge_theta_vRank oκ oH ep cp hZ oγ honto,
    oneExtendible_ketonenSup_no_surj_from_vRank oκ oH ep cp⟩

/-! ## 5. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.oneExtendible_strictMono_push_KRel
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p g₁ g₂ : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsFun g₁ κ κ → IsFun g₂ κ κ →
      (∀ ξ₁ ξ₂, ξ₁ ∈ κ → ξ₂ ∈ κ → app g₂ ξ₁ = app g₂ ξ₂ → ξ₁ = ξ₂) →
      app (app p g₁) κ ∈ app (app p g₂) κ →
      KRel κ κ (trace p κ (app (app p g₁) κ)) (trace p κ (app (app p g₂) κ)) := by
  letI := m.modelsZF.interface
  intro κ H p g₁ g₂ oκ oH ep cp hg₁ hg₂ hinj hlt
  exact _root_.Bk.oneExtendible_strictMono_push_KRel oκ oH ep cp hg₁ hg₂ hinj hlt

theorem ModelsZFAxioms.oneExtendible_ketonenSup_ge_theta_vRank
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p Z f γ : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Z ⊆ vRank κ → Ord γ → Onto f Z γ → γ ∈ ketonenSup κ := by
  letI := m.modelsZF.interface
  intro κ H p Z f γ oκ oH ep cp hZ oγ honto
  exact _root_.Bk.oneExtendible_ketonenSup_ge_theta_vRank oκ oH ep cp hZ oγ honto

theorem ModelsZFAxioms.oneExtendible_ketonenSup_no_surj_from_vRank
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      ∀ Z f, Z ⊆ vRank κ → ¬ Onto f Z (ketonenSup κ) := by
  letI := m.modelsZF.interface
  intro κ H p oκ oH ep cp
  exact _root_.Bk.oneExtendible_ketonenSup_no_surj_from_vRank oκ oH ep cp

theorem ModelsZFAxioms.oneExtendible_ketonenSup_theta_sandwich
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Ord (ketonenSup κ) ∧
      ketonenSup κ ∈ H ∧
      (∀ W, W ∈ KW κ κ →
        ∃ S F, S ⊆ vRank (succ κ) ∧ Onto F S (succ (app (kRank κ κ) W))) ∧
      (∀ Z γ f, Z ⊆ vRank κ → Ord γ → Onto f Z γ → γ ∈ ketonenSup κ) ∧
      (∀ Z f, Z ⊆ vRank κ → ¬ Onto f Z (ketonenSup κ)) := by
  letI := m.modelsZF.interface
  intro κ H p oκ oH ep cp
  exact _root_.Bk.oneExtendible_ketonenSup_theta_sandwich oκ oH ep cp

end
end Bk
