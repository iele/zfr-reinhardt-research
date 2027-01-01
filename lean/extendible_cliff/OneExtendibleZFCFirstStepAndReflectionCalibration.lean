import OneExtendibleChoiceCliffKunenVk

/-!
# Pure-`ZF` `KW` Absoluteness, Localized `WO(V_{κ+1})` First-Step Ketonen Lower Bound (`β₁ = ρ_κ(D₀) ≥ Θ(V_κ)`), & `2-ext(κ)` Downward Reflection (`Wave 52 Gen-162`, `LW-494`..`LW-496`, 95th Audit Milestone)

20th `extendible_cliff/` End-to-End First-Order `ZF` Module (`254th` Total Lean 4 Module),
completing 100% of `docs/topics/04_second_order_and_tr/one_extendible_totally_reinhardt_boundaries.md`
across all first-order models `m : ModelsZFAxioms V` of `ZF`:

1. **Pure-`ZF` Countable Completeness of `KW` & `ClosedRank` Absoluteness (`kw_omega_complete`, `isKWM_iff`, `oneExtendible_target_kw_absolute` — Zero Choice!)**:
   - Every `u ∈ KW h a` (`Ord a`, `a ⊆ h`) is countably complete (`OmegaComplete a u`) in pure `ZF`.
   - Any `TransSet M` containing `a`, `pow a`, and `pow (funcs a a)` (in particular `vRank H` for any
     `ClosedRank H` with `κ ∈ H`) computes `KW a a` 100% absolutely in pure `ZF` (`zero AC`, `zero DC`),
     resolving the 95th Structural Audit (`LW-495`) on baseline line 39.
2. **Exact `ω`-Complete Characterization of `KW κ i` & `KW κ κ` & Localized `WO(V_{κ+1})` Theorem 1(2) (`oneExtendible_wo_vRankSucc_first_step_ge_theta_vRank`, `zfc_oneExtendible_first_step_ge_theta_vRank`)**:
   - Under `OneExtendible κ H p` and `WellOrderable (vRank κ)`, `u ∈ KW κ i ↔ Ultra i u ∧ OmegaComplete i u`
     for all `i ∈ κ`; under `WellOrderable (vRank (succ κ))`, `u ∈ KW κ κ ↔ Ultra κ u ∧ OmegaComplete κ u`.
   - In pure choiceless `ZF`, the `ω`-complete step-certificate pullback set `B_cut` for any
     `Z₀ ⊆ vRank κ` and `Onto f₀ Z₀ γ` (`Ord γ`) lies in `D₀ = trace p κ κ`
     (`oneExtendible_cutRank_cert_trace_mem`).
   - Adding localized **`WellOrderable (vRank (succ κ))` (`WO(V_{κ+1})`)** alone (a fortiori global `ZFC`)
     selects canonical witnesses `(W_i, C_i, π_i) ∈ vRank κ`, identifies `app (app p w) κ = kSum κ D₀ w`,
     and proves **`γ ∈ app (kRank κ κ) (trace p κ κ) = app (oneExtSeed κ p) (succ ∅)` (`β₁ ≥ Θ(V_κ)`)**!
3. **Pure-`ZF` `2-ext(κ)` Restriction & Downward Reflection to `D₀`-Measure-1 Many `i < κ` (`TwoExtendible`, `twoExtendible_restr_oneExtendible`, `twoExtendible_reflects_oneExtendible_measure_one` — Zero Choice!)**:
   - While Kuratowski graphs `p₀ = graph (vRank (succ κ)) (app p)` lie in `V_{H+4}`, flat-pair coding
     places `p0_flat ∈ vRank (succ (succ H)) = V_{H+2}`, reflecting `1-ext` (for every 4-variable
     formula `φ : Formula Var4`, decoded back to a genuine Kuratowski map `q ∈ vRank κ`) down to a
     `D₀`-measure-1 set of `i ∈ κ` in pure `ZF`!
-/

set_option autoImplicit false

namespace Bk
noncomputable section

variable {V : Type} [ZF V]

private theorem subTr_tr162 (M : V) (hM : SubTransSet M) : TransSet M := hM.1

private theorem subTransSet_vRank_succ162 {β : V} (oβ : Ord β) : SubTransSet (vRank (succ β)) :=
  ⟨trans_vRank oβ.succ, fun _ _ hx hyx =>
    (mem_vRank_succ_iff oβ).mpr fun z hz => ((mem_vRank_succ_iff oβ).mp hx) z (hyx z hz)⟩

private def sg162 (x : V) : V := up x x

private theorem sg162_df {Γ : Ctx V} {x : Γ.I → V} (dx : DT Γ x) :
    DT Γ (fun i => sg162 (x i)) := up_df dx dx

private theorem up_mem_vRank_succ162 {α a b : V} (oα : Ord α)
    (ha : a ∈ vRank α) (hb : b ∈ vRank α) : up a b ∈ vRank (succ α) := by
  rw [vRank_succ oα, mem_pow]
  intro t ht
  rcases mem_up.mp ht with rfl | rfl <;> assumption

private theorem UP.emb5_st162 {p : V → V → V → V → V → V → Prop}
    (hp : UP SubTransSet (Ctx.nil V).more.more.more.more.more
      (fun M i => p M i.1.1.1.1.2 i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {M N e x₁ x₂ x₃ x₄ x₅ : V}
    (hM : SubTransSet M) (hN : SubTransSet N) (ee : ElemEmb M N e)
    (h1 : x₁ ∈ M) (h2 : x₂ ∈ M) (h3 : x₃ ∈ M) (h4 : x₄ ∈ M) (h5 : x₅ ∈ M) :
    p M x₁ x₂ x₃ x₄ x₅ ↔
      p N (app e x₁) (app e x₂) (app e x₃) (app e x₄) (app e x₅) := by
  let v5 : (Ctx.nil V).more.more.more.more.more.I → Fin 5 → V := fun i k =>
    match k with
    | ⟨0, _⟩ => i.1.1.1.1.2
    | ⟨1, _⟩ => i.1.1.1.2
    | ⟨2, _⟩ => i.1.1.2
    | ⟨3, _⟩ => i.1.2
    | ⟨4, _⟩ => i.2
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

private theorem UP.emb6_st162 {p : V → V → V → V → V → V → V → Prop}
    (hp : UP SubTransSet (Ctx.nil V).more.more.more.more.more.more
      (fun M i => p M i.1.1.1.1.1.2 i.1.1.1.1.2 i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {M N e x₁ x₂ x₃ x₄ x₅ x₆ : V}
    (hM : SubTransSet M) (hN : SubTransSet N) (ee : ElemEmb M N e)
    (h1 : x₁ ∈ M) (h2 : x₂ ∈ M) (h3 : x₃ ∈ M) (h4 : x₄ ∈ M) (h5 : x₅ ∈ M) (h6 : x₆ ∈ M) :
    p M x₁ x₂ x₃ x₄ x₅ x₆ ↔
      p N (app e x₁) (app e x₂) (app e x₃) (app e x₄) (app e x₅) (app e x₆) := by
  let v6 : (Ctx.nil V).more.more.more.more.more.more.I → Fin 6 → V := fun i k =>
    match k with
    | ⟨0, _⟩ => i.1.1.1.1.1.2
    | ⟨1, _⟩ => i.1.1.1.1.2
    | ⟨2, _⟩ => i.1.1.1.2
    | ⟨3, _⟩ => i.1.1.2
    | ⟨4, _⟩ => i.1.2
    | ⟨5, _⟩ => i.2
  have hn6 : NamesU (Γ := (Ctx.nil V).more.more.more.more.more.more) v6 := by
    constructor
    rintro _ (rfl | ⟨_, a1, rfl⟩)
    · exact ⟨⟨5, by omega⟩, fun _ => rfl⟩
    · rcases a1 with rfl | ⟨_, a2, rfl⟩
      · exact ⟨⟨4, by omega⟩, fun _ => rfl⟩
      · rcases a2 with rfl | ⟨_, a3, rfl⟩
        · exact ⟨⟨3, by omega⟩, fun _ => rfl⟩
        · rcases a3 with rfl | ⟨_, a4, rfl⟩
          · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
          · rcases a4 with rfl | ⟨_, a5, rfl⟩
            · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
            · rcases a5 with rfl | ⟨_, a6, _⟩
              · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
              · exact a6.elim
  obtain ⟨φ, hφ⟩ := hp.compile hn6
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more.more.more.more)
      (((((((), x₁), x₂), x₃), x₄), x₅), x₆) :=
    ((((((InM.nil M ()).more h1).more h2).more h3).more h4).more h5).more h6
  have hiN : InM N (Γ := (Ctx.nil V).more.more.more.more.more.more)
      (((((((), app e x₁), app e x₂), app e x₃), app e x₄), app e x₅), app e x₆) :=
    ((((((InM.nil N ()).more (ee.1.app h1)).more (ee.1.app h2)).more
      (ee.1.app h3)).more (ee.1.app h4)).more (ee.1.app h5)).more (ee.1.app h6)
  have hvM : ∀ k, v6 (((((((), x₁), x₂), x₃), x₄), x₅), x₆) k ∈ M := fun k => match k with
    | ⟨0, _⟩ => h1 | ⟨1, _⟩ => h2 | ⟨2, _⟩ => h3 | ⟨3, _⟩ => h4 | ⟨4, _⟩ => h5 | ⟨5, _⟩ => h6
  have hs := ee.2 φ _ hvM
  have hf : (fun k => app e (v6 (((((((), x₁), x₂), x₃), x₄), x₅), x₆) k)) =
      v6 (((((((), app e x₁), app e x₂), app e x₃), app e x₄), app e x₅), app e x₆) := by
    funext k; match k with
      | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
  rw [hf] at hs
  exact (hφ M hM _ hiM).symm.trans (hs.trans (hφ N hN _ hiN))

/-! ## 1. Pure-`ZF` Countable Completeness of `KW h a` & `ClosedRank` Absoluteness -/

/-- Countable (`ω^V`-)completeness of a set filter `u` on `a`: every sequence `F : ω^V → pow a`
    of sets in `u` has intersection `sep a (fun x => ∀ n ∈ ω^V, x ∈ app F n) ∈ u`. -/
def OmegaComplete (a u : V) : Prop :=
  ∀ F, IsFun F (omega V) (pow a) →
    (∀ n, n ∈ omega V → app F n ∈ u) →
      sep a (fun x => ∀ n, n ∈ omega V → x ∈ app F n) ∈ u

/-- No proper ultrafilter `Ultra a u` contains `∅`. -/
theorem empty_not_mem_ultra {a u : V} (hu : Ultra a u) : (∅ : V) ∉ u := by
  have hsub : (∅ : V) ⊆ a := fun _ h => (not_mem_empty _ h).elim
  have hdiff : diff a (∅ : V) = a := ext fun x => by
    rw [mem_diff]
    exact ⟨fun h => h.1, fun hx => ⟨hx, not_mem_empty x⟩⟩
  have hda : diff a (∅ : V) ∈ u := hdiff.symm ▸ hu.full
  exact (hu.diff_iff hsub).mp hda

private theorem un_succ_omega_eq {n : V} (hn : n ∈ omega V) : un (succ n) = n := by
  have on_ : Ord n := ord_omega.mem hn
  apply ext; intro z
  rw [mem_un]
  constructor
  · rintro ⟨y, hy, hzy⟩
    rcases mem_succ.mp hy with hyn | rfl
    · exact on_.mem_trans hyn hzy
    · exact hzy
  · intro hzn
    exact ⟨n, self_mem_succ n, hzn⟩

/-- **Pure-`ZF` Theorem (`kw_omega_complete`, Zero Choice!)**:
    For every ordinal `a`, every `h` with `a ⊆ h`, and every Ketonen ultrafilter `u ∈ KW h a`,
    `u` is countably complete (`OmegaComplete a u`)! -/
theorem kw_omega_complete {h a u : V} (oa : Ord a) (hsub : a ⊆ h) (hu_kw : u ∈ KW h a) :
    OmegaComplete a u := by
  have hu : Ultra a u := ultra_of_mem_KW hu_kw
  have hwf : WFOn (funcs a h) (fRel a u) := fWF hu_kw
  intro F hF_fun hF_in
  let Iall := sep a (fun x => ∀ n, n ∈ omega V → x ∈ app F n)
  have dI : D₁ (fun x => ∀ n, n ∈ omega V → x ∈ app F n) := by definable
  have hI_sub : Iall ⊆ a := fun _ hx => ((mem_sep dI).mp hx).1
  apply Classical.byContradiction; intro hI_not
  have hB_in : diff a Iall ∈ u := (hu.diff_iff hI_sub).mpr hI_not
  have h_inf_case : omega V ⊆ a → False := by
    intro hω_sub_a
    have hω_sub_h : omega V ⊆ h := fun z hz => hsub z (hω_sub_a z hz)
    let C : V → V := fun k => sep a (fun x => ∀ m, m ∈ succ k → x ∈ app F m)
    have dC : ∀ k, D₁ (fun x => ∀ m, m ∈ succ k → x ∈ app F m) := fun _ => by definable
    have hC_in : ∀ k, k ∈ omega V → C k ∈ u := by
      refine omega_induction (fun k => C k ∈ u) (by unfold C; definable) ?_ ?_
      · have heq : C (∅ : V) = app F (∅ : V) := ext fun x => by
          rw [mem_sep (dC ∅)]
          constructor
          · rintro ⟨_, hall⟩; exact hall ∅ (self_mem_succ ∅)
          · intro hx
            refine ⟨mem_pow.mp (hF_fun.app empty_mem_omega) x hx, fun m hm => ?_⟩
            rcases mem_succ.mp hm with h0 | rfl
            · exact (not_mem_empty m h0).elim
            · exact hx
        rw [heq]; exact hF_in ∅ empty_mem_omega
      · intro k hk ihk
        have heq : C (succ k) = cap (C k) (app F (succ k)) := ext fun x => by
          rw [mem_sep (dC (succ k)), mem_cap, mem_sep (dC k)]
          constructor
          · rintro ⟨hxa, hall⟩
            exact ⟨⟨hxa, fun m hm => hall m (mem_succ.mpr (.inl hm))⟩,
              hall (succ k) (self_mem_succ (succ k))⟩
          · rintro ⟨⟨hxa, hall⟩, hsk⟩
            refine ⟨hxa, fun m hm => ?_⟩
            rcases mem_succ.mp hm with h1 | rfl
            · exact hall m h1
            · exact hsk
        rw [heq]; exact hu.cap_mem ihk (hF_in (succ k) (succ_mem_omega hk))
    let iterPred : V → V := fun N => omegaRec N un
    have diter_shift : ∀ k, k ∈ omega V →
        ∀ M, M ∈ omega V → app (iterPred (succ M)) (succ k) = app (iterPred M) k := by
      refine omega_induction
        (fun k => ∀ M, M ∈ omega V → app (iterPred (succ M)) (succ k) = app (iterPred M) k)
        (by unfold iterPred; definable) ?_ ?_
      · intro M hM
        dsimp only [iterPred]
        rw [omegaRec_succ (by definable) empty_mem_omega, omegaRec_zero (by definable),
            omegaRec_zero (by definable), un_succ_omega_eq hM]
      · intro k hk ihk M hM
        dsimp only [iterPred] at ihk ⊢
        rw [omegaRec_succ (by definable) (succ_mem_omega hk), ihk M hM,
            omegaRec_succ (by definable) hk]
    have hiter_props : ∀ k, k ∈ omega V →
        ∀ N, N ∈ omega V → app (iterPred N) k ∈ omega V ∧
          (k ∈ N → app (iterPred N) (succ k) ∈ app (iterPred N) k) := by
      refine omega_induction
        (fun k => ∀ N, N ∈ omega V → app (iterPred N) k ∈ omega V ∧
          (k ∈ N → app (iterPred N) (succ k) ∈ app (iterPred N) k))
        (by unfold iterPred; definable) ?_ ?_
      · intro N hN
        rcases omega_zero_or_succ hN with rfl | ⟨M, hM, rfl⟩
        · dsimp only [iterPred]; rw [omegaRec_zero (by definable)]
          exact ⟨empty_mem_omega, fun h => (not_mem_empty _ h).elim⟩
        · refine ⟨?_, fun _ => ?_⟩
          · dsimp only [iterPred]; rw [omegaRec_zero (by definable)]; exact succ_mem_omega hM
          · rw [diter_shift ∅ empty_mem_omega M hM]
            dsimp only [iterPred]
            rw [omegaRec_zero (by definable), omegaRec_zero (by definable)]
            exact self_mem_succ M
      · intro k hk ihk N hN
        rcases omega_zero_or_succ hN with rfl | ⟨M, hM, rfl⟩
        · dsimp only [iterPred]
          rw [omegaRec_succ (by definable) hk]
          have h0 : app (omegaRec (∅ : V) un) k = (∅ : V) := by
            have hall : ∀ m, m ∈ omega V → app (omegaRec (∅ : V) un) m = (∅ : V) :=
              omega_induction (fun m => app (omegaRec (∅ : V) un) m = (∅ : V))
                (by definable) (omegaRec_zero (by definable)) fun m hm ihm => by
                  rw [omegaRec_succ (by definable) hm, ihm]
                  apply ext; intro z; rw [mem_un]
                  exact ⟨fun ⟨_, hy, _⟩ => (not_mem_empty _ hy).elim,
                    fun h => (not_mem_empty _ h).elim⟩
            exact hall k hk
          rw [h0]
          have hun0 : un (∅ : V) = (∅ : V) := ext fun z => by
            rw [mem_un]
            exact ⟨fun ⟨_, hy, _⟩ => (not_mem_empty _ hy).elim,
              fun h => (not_mem_empty _ h).elim⟩
          rw [hun0]
          exact ⟨empty_mem_omega, fun h => (not_mem_empty _ h).elim⟩
        · rw [diter_shift k hk M hM, diter_shift (succ k) (succ_mem_omega hk) M hM]
          refine ⟨(ihk M hM).1, fun hsk => (ihk M hM).2 ?_⟩
          rcases (ord_omega.mem hk).trichotomy (ord_omega.mem hM) with hlt | rfl | hgt
          · exact hlt
          · exact (mem_not_self (succ k) hsk).elim
          · rcases mem_succ.mp hsk with h1 | heq
            · have hkm : k ∈ M := (ord_omega.mem hM).mem_trans h1 (self_mem_succ k)
              exact (mem_not_self M ((ord_omega.mem hM).mem_trans hkm hgt)).elim
            · have hkm : k ∈ M := heq ▸ self_mem_succ k
              exact (mem_not_self M ((ord_omega.mem hM).mem_trans hkm hgt)).elim
    let B := diff a Iall
    let failSet : V → V := fun x => sep (omega V) (fun k => x ∉ C k)
    let Nx : V → V := fun x => first (failSet x)
    have hNx_spec : ∀ x, x ∈ B → Nx x ∈ omega V ∧ x ∉ C (Nx x) := by
      intro x hxB
      obtain ⟨hxa, hx_notI⟩ := mem_diff.mp hxB
      have dfS : D₁ (fun k => x ∉ C k) := by unfold C; definable
      have hne : failSet x ≠ (∅ : V) := by
        intro heq
        apply hx_notI
        refine (mem_sep dI).mpr ⟨hxa, fun n hn => ?_⟩
        apply Classical.byContradiction; intro hnot
        have h_in_f : n ∈ failSet x := (mem_sep dfS).mpr ⟨hn, fun hxC =>
          hnot (((mem_sep (dC n)).mp hxC).2 n (self_mem_succ n))⟩
        exact not_mem_empty n (heq ▸ h_in_f)
      have hf_in : Nx x ∈ failSet x :=
        first_mem ord_omega (fun _ h => ((mem_sep dfS).mp h).1) hne
      exact (mem_sep dfS).mp hf_in
    let gfn : V → V := fun k =>
      graph a (fun x => ifSet (x ∈ B) (app (iterPred (Nx x)) k) (∅ : V))
    have dg_body : ∀ k, T₁ (fun x => ifSet (x ∈ B) (app (iterPred (Nx x)) k) (∅ : V)) :=
      fun _ => by unfold B Iall Nx failSet C iterPred; definable
    have dgfn : T₁ gfn := by unfold gfn B Iall Nx failSet C iterPred; definable
    have hg_mem : ∀ k, k ∈ omega V → gfn k ∈ funcs a h := by
      intro k hk
      refine mem_funcs.mpr (isFun_graph (dg_body k) fun x _ => ?_)
      by_cases hxB : x ∈ B
      · rw [ifSet_pos hxB]
        exact hω_sub_h _ (hiter_props k hk (Nx x) (hNx_spec x hxB).1).1
      · rw [ifSet_neg hxB]
        exact hω_sub_h _ empty_mem_omega
    have hg_step : ∀ k, k ∈ omega V → fRel a u (gfn (succ k)) (gfn k) := by
      intro k hk
      have hBC : cap B (C k) ∈ u := hu.cap_mem hB_in (hC_in k hk)
      refine hu.mono hBC ?_ (fun _ hz => (mem_less.mp hz).1)
      intro x hx
      obtain ⟨hxB, hxCk⟩ := mem_cap.mp hx
      have hxa : x ∈ a := (mem_diff.mp hxB).1
      obtain ⟨hNx_ω, hx_not_CNx⟩ := hNx_spec x hxB
      have hk_lt_Nx : k ∈ Nx x := by
        rcases (ord_omega.mem hk).trichotomy (ord_omega.mem hNx_ω) with hlt | heq | hgt
        · exact hlt
        · exact (hx_not_CNx (heq ▸ hxCk)).elim
        · exfalso; apply hx_not_CNx
          refine (mem_sep (dC (Nx x))).mpr ⟨hxa, fun m hm => ?_⟩
          have hm_sk : m ∈ succ k := by
            rcases mem_succ.mp hm with h1 | rfl
            · exact mem_succ.mpr (.inl ((ord_omega.mem hk).mem_trans hgt h1))
            · exact mem_succ.mpr (.inl hgt)
          exact ((mem_sep (dC k)).mp hxCk).2 m hm_sk
      refine mem_less.mpr ⟨hxa, ?_⟩
      have e1 : app (gfn (succ k)) x = ifSet (x ∈ B) (app (iterPred (Nx x)) (succ k)) (∅ : V) :=
        app_graph (dg_body (succ k)) hxa
      have e2 : app (gfn k) x = ifSet (x ∈ B) (app (iterPred (Nx x)) k) (∅ : V) :=
        app_graph (dg_body k) hxa
      rw [e1, e2, ifSet_pos hxB, ifSet_pos hxB]
      exact (hiter_props k hk (Nx x) hNx_ω).2 hk_lt_Nx
    let Sset := repl (omega V) gfn
    have hS_sub : Sset ⊆ funcs a h := by
      intro f hf
      obtain ⟨k, hk, rfl⟩ := (mem_repl dgfn).mp hf
      exact hg_mem k hk
    have hS_ne : Sset ≠ (∅ : V) :=
      neEmpty_of_mem ((mem_repl dgfn).mpr ⟨∅, empty_mem_omega, rfl⟩)
    obtain ⟨f_min, hf_min, hmin⟩ := hwf Sset hS_sub hS_ne
    obtain ⟨k₀, hk₀, rfl⟩ := (mem_repl dgfn).mp hf_min
    exact hmin (gfn (succ k₀))
      ((mem_repl dgfn).mpr ⟨succ k₀, succ_mem_omega hk₀, rfl⟩) (hg_step k₀ hk₀)
  rcases oa.trichotomy ord_omega with ha_fin | heq_ω | hω_in_a
  · have hno_all_miss : ∃ x₀, x₀ ∈ a ∧ sg162 x₀ ∈ u := by
      apply Classical.byContradiction; intro hnone
      have hdiff_k : ∀ k, k ∈ omega V → (k ⊆ a → diff a k ∈ u) := by
        refine omega_induction (fun k => k ⊆ a → diff a k ∈ u) (by definable) ?_ ?_
        · intro _
          have heq : diff a (∅ : V) = a := ext fun z => by
            rw [mem_diff]; exact ⟨fun h => h.1, fun hz => ⟨hz, not_mem_empty z⟩⟩
          rw [heq]; exact hu.full
        · intro m _ ihm hsm
          have hm_in_a : m ∈ a := hsm m (self_mem_succ m)
          have hm_sub_a : m ⊆ a := fun z hz => hsm z (mem_succ.mpr (.inl hz))
          have hsg_sub : sg162 m ⊆ a := fun z hz => by
            rcases mem_up.mp hz with rfl | rfl <;> exact hm_in_a
          have hsg_not : sg162 m ∉ u := fun h => hnone ⟨m, hm_in_a, h⟩
          have hd1 : diff a m ∈ u := ihm hm_sub_a
          have hd2 : diff a (sg162 m) ∈ u := (hu.diff_iff hsg_sub).mpr hsg_not
          have hcap_eq : cap (diff a m) (diff a (sg162 m)) = diff a (succ m) := ext fun z => by
            rw [mem_cap, mem_diff, mem_diff, mem_diff, mem_succ]
            constructor
            · rintro ⟨⟨hza, hzm⟩, ⟨_, hzsg⟩⟩
              refine ⟨hza, ?_⟩
              rintro (h1 | rfl)
              · exact hzm h1
              · exact hzsg (mem_up.mpr (.inl rfl))
            · rintro ⟨hza, hnot⟩
              refine ⟨⟨hza, fun h1 => hnot (.inl h1)⟩, ⟨hza, fun h2 => ?_⟩⟩
              rcases mem_up.mp h2 with rfl | rfl <;> exact hnot (.inr rfl)
          rw [← hcap_eq]; exact hu.cap_mem hd1 hd2
      have hempty : diff a a = (∅ : V) := ext fun z => by
        rw [mem_diff]
        exact ⟨fun h => (h.2 h.1).elim, fun h => (not_mem_empty z h).elim⟩
      exact empty_not_mem_ultra hu (hempty ▸ hdiff_k a ha_fin (fun _ h => h))
    obtain ⟨x₀, hx₀a, hsg_in⟩ := hno_all_miss
    have hx₀_all : x₀ ∈ Iall := by
      refine (mem_sep dI).mpr ⟨hx₀a, fun n hn => ?_⟩
      have hcap_in : cap (sg162 x₀) (app F n) ∈ u := hu.cap_mem hsg_in (hF_in n hn)
      have hne : cap (sg162 x₀) (app F n) ≠ (∅ : V) := fun heq =>
        empty_not_mem_ultra hu (heq ▸ hcap_in)
      obtain ⟨z, hz⟩ := exists_mem hne
      obtain ⟨hz1, hz2⟩ := mem_cap.mp hz
      rcases mem_up.mp hz1 with rfl | rfl <;> exact hz2
    have hcap0 : cap (sg162 x₀) (diff a Iall) = (∅ : V) := ext fun z => by
      rw [mem_cap, mem_diff]
      refine ⟨fun ⟨hz1, _, hznot⟩ => ?_, fun h => (not_mem_empty z h).elim⟩
      rcases mem_up.mp hz1 with rfl | rfl <;> exact (hznot hx₀_all).elim
    exact empty_not_mem_ultra hu (hcap0 ▸ hu.cap_mem hsg_in hB_in)
  · exact h_inf_case (fun _ h => heq_ω ▸ h)
  · exact h_inf_case (oa.mem_subset hω_in_a)

/-! ### `ClosedRank` Absoluteness of `KW a a` in Pure `ZF` (`zero AC`, `zero DC`) -/

def IsUltraM (M a D : V) : Prop :=
  (∀ A, A ∈ D → A ⊆ a) ∧
  a ∈ D ∧
  (∀ A, A ∈ M → A ⊆ a → ∀ B, B ∈ M → B ⊆ a →
    ((∃ C, C ∈ M ∧ C = cap A B ∧ C ∈ D) ↔ A ∈ D ∧ B ∈ D)) ∧
  (∀ A, A ∈ M → A ⊆ a →
    ((∃ C, C ∈ M ∧ C = diff a A ∧ C ∈ D) ↔ A ∉ D))

def IsFRelM (M a D f g : V) : Prop :=
  ∃ L, L ∈ M ∧ (∀ x, x ∈ M → (x ∈ L ↔ x ∈ a ∧ ∃ y, y ∈ M ∧ ∃ z, z ∈ M ∧
    op x y ∈ f ∧ op x z ∈ g ∧ y ∈ z)) ∧ L ∈ D

def IsWFOnFuncsM (M F a D : V) : Prop :=
  ∀ s, s ∈ M → s ⊆ F → (∃ x, x ∈ M ∧ x ∈ s) →
    ∃ f, f ∈ s ∧ ∀ g, g ∈ s → ¬ IsFRelM M a D g f

def IsKWM (M a PPa F K : V) : Prop :=
  (∀ D, D ∈ K → D ∈ PPa) ∧
  ∀ D, D ∈ PPa → (D ∈ K ↔ IsUltraM M a D ∧ IsWFOnFuncsM M F a D)

theorem isUltraM_iff {M a D : V} (hM : TransSet M) (hPa : pow a ∈ M) :
    IsUltraM M a D ↔ Ultra a D := by
  have hsubM : ∀ A, A ⊆ a → A ∈ M := fun A hA => hM _ hPa _ (mem_pow.mpr hA)
  constructor
  · rintro ⟨hsub, hfull, hcap, hdiff⟩
    refine ⟨fun A hA => mem_pow.mpr (hsub A hA), hfull, ?_, ?_⟩
    · intro A B hA hB
      have hCM : cap A B ∈ M := hsubM (cap A B) (fun _ hz => hA _ (mem_cap.mp hz).1)
      have h := hcap A (hsubM A hA) hA B (hsubM B hB) hB
      exact ⟨fun hc => h.mp ⟨cap A B, hCM, rfl, hc⟩,
             fun ⟨hAD, hBD⟩ => by obtain ⟨C, _, rfl, hCD⟩ := h.mpr ⟨hAD, hBD⟩; exact hCD⟩
    · intro A hA
      have hDM : diff a A ∈ M := hsubM (diff a A) (fun _ hz => (mem_diff.mp hz).1)
      have h := hdiff A (hsubM A hA) hA
      exact ⟨fun hd => h.mp ⟨diff a A, hDM, rfl, hd⟩,
             fun hnot => by obtain ⟨C, _, rfl, hCD⟩ := h.mpr hnot; exact hCD⟩
  · rintro ⟨hsub, hfull, hcap, hdiff⟩
    refine ⟨fun A hA => mem_pow.mp (hsub A hA), hfull, ?_, ?_⟩
    · intro A _ hA B _ hB
      have hCM : cap A B ∈ M := hsubM (cap A B) (fun _ hz => hA _ (mem_cap.mp hz).1)
      exact ⟨fun ⟨C, _, hC, hCD⟩ => (hcap A B hA hB).mp (hC ▸ hCD),
             fun hAB => ⟨cap A B, hCM, rfl, (hcap A B hA hB).mpr hAB⟩⟩
    · intro A _ hA
      have hDM : diff a A ∈ M := hsubM (diff a A) (fun _ hz => (mem_diff.mp hz).1)
      exact ⟨fun ⟨C, _, hC, hCD⟩ => (hdiff A hA).mp (hC ▸ hCD),
             fun hnot => ⟨diff a A, hDM, rfl, (hdiff A hA).mpr hnot⟩⟩

theorem isFRelM_iff {M a D f g : V} (hM : TransSet M) (haM : a ∈ M) (hPa : pow a ∈ M)
    (hf : IsFun f a a) (hg : IsFun g a a) :
    IsFRelM M a D f g ↔ fRel a D f g := by
  have hLM : less a f g ∈ M := hM _ hPa _ (mem_pow.mpr fun _ hx => (mem_less.mp hx).1)
  have hiff : ∀ x, x ∈ less a f g ↔ x ∈ a ∧ ∃ y, y ∈ M ∧ ∃ z, z ∈ M ∧
      op x y ∈ f ∧ op x z ∈ g ∧ y ∈ z := by
    intro x; rw [mem_less]
    exact ⟨fun ⟨hx, hlt⟩ => ⟨hx, app f x, hM _ haM _ (hf.app hx), app g x, hM _ haM _ (hg.app hx),
      hf.op_mem.mpr ⟨hx, rfl⟩, hg.op_mem.mpr ⟨hx, rfl⟩, hlt⟩,
      fun ⟨hx, y, _, z, _, hy, hz, hyz⟩ => ⟨hx, (hf.op_mem.mp hy).2 ▸ (hg.op_mem.mp hz).2 ▸ hyz⟩⟩
  constructor
  · rintro ⟨L, hLin, hL, hLD⟩
    have heq : L = less a f g := ext fun x =>
      ⟨fun hxL => (hiff x).mpr ((hL x (hM _ hLin _ hxL)).mp hxL),
       fun hxl => (hL x (hM _ hLM _ hxl)).mpr ((hiff x).mp hxl)⟩
    unfold fRel; rw [← heq]; exact hLD
  · intro hLD; exact ⟨less a f g, hLM, fun x _ => hiff x, hLD⟩

theorem isWFOnFuncsM_iff {M a D : V} (hM : TransSet M) (haM : a ∈ M)
    (hPa : pow a ∈ M) (hPF : pow (funcs a a) ∈ M) :
    IsWFOnFuncsM M (funcs a a) a D ↔ WFOn (funcs a a) (fRel a D) := by
  have hssM : ∀ s, s ⊆ funcs a a → s ∈ M := fun s hs => hM _ hPF _ (mem_pow.mpr hs)
  constructor
  · intro h s hs hne
    obtain ⟨x₀, hx₀⟩ := exists_mem hne
    have hsM : s ∈ M := hssM s hs
    obtain ⟨f, hfs, hmin⟩ := h s hsM hs ⟨x₀, hM _ hsM _ hx₀, hx₀⟩
    exact ⟨f, hfs, fun g hgs hrel => hmin g hgs
      ((isFRelM_iff hM haM hPa (mem_funcs.mp (hs g hgs)) (mem_funcs.mp (hs f hfs))).mpr hrel)⟩
  · intro h s _ hs ⟨x₀, _, hx₀⟩
    obtain ⟨f, hfs, hmin⟩ := h s hs (neEmpty_of_mem hx₀)
    exact ⟨f, hfs, fun g hgs hrel => hmin g hgs
      ((isFRelM_iff hM haM hPa (mem_funcs.mp (hs g hgs)) (mem_funcs.mp (hs f hfs))).mp hrel)⟩

theorem isKWM_iff {M a K : V} (hM : TransSet M) (haM : a ∈ M)
    (hPa : pow a ∈ M) (hPF : pow (funcs a a) ∈ M) :
    IsKWM M a (pow (pow a)) (funcs a a) K ↔ K = KW a a := by
  constructor
  · rintro ⟨hsub, hiff⟩
    apply ext; intro D
    constructor
    · intro hDK
      obtain ⟨huM, hwM⟩ := (hiff D (hsub D hDK)).mp hDK
      exact mem_KW.mpr ⟨(isUltraM_iff hM hPa).mp huM,
        (isWFOnFuncsM_iff hM haM hPa hPF).mp hwM, fun ha => (mem_not_self a ha).elim⟩
    · intro hDK
      obtain ⟨hu, hw, _⟩ := mem_KW.mp hDK
      exact (hiff D (mem_pow.mpr hu.subset)).mpr
        ⟨(isUltraM_iff hM hPa).mpr hu, (isWFOnFuncsM_iff hM haM hPa hPF).mpr hw⟩
  · rintro rfl
    refine ⟨fun D hD => KW_sub a a D hD, fun D _ => ?_⟩
    rw [mem_KW]
    exact ⟨fun ⟨hu, hw, _⟩ =>
      ⟨(isUltraM_iff hM hPa).mpr hu, (isWFOnFuncsM_iff hM haM hPa hPF).mpr hw⟩,
     fun ⟨huM, hwM⟩ =>
      ⟨(isUltraM_iff hM hPa).mp huM, (isWFOnFuncsM_iff hM haM hPa hPF).mp hwM,
       fun ha => (mem_not_self a ha).elim⟩⟩

theorem closedRank_kw_bounds_in_vRank {M a : V} (oM : Ord M) (cM : ClosedRank M) (ha : a ∈ M) :
    pow a ∈ vRank M ∧ pow (pow a) ∈ vRank M ∧ pow (funcs a a) ∈ vRank M ∧ KW a a ∈ vRank M := by
  have hcl := vRank_limit_closed oM cM.omega_mem cM.limit
  have ha_v : a ∈ vRank M := ord_mem_vRank oM ha
  have hpa_v : pow a ∈ vRank M := hcl.2.2.2.1 ha_v
  have hppa_v : pow (pow a) ∈ vRank M := hcl.2.2.2.1 hpa_v
  have hfa_v : funcs a a ∈ vRank M := vRank_limit_funcs oM cM.omega_mem cM.limit ha_v ha_v
  have hpfa_v : pow (funcs a a) ∈ vRank M := hcl.2.2.2.1 hfa_v
  have hkw_v : KW a a ∈ vRank M := hcl.2.2.2.2 hppa_v (KW_sub a a)
  exact ⟨hpa_v, hppa_v, hpfa_v, hkw_v⟩

theorem oneExtendible_target_kw_absolute {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    KW κ κ ∈ vRank H ∧ IsKWM (vRank H) κ (pow (pow κ)) (funcs κ κ) (KW κ κ) := by
  obtain ⟨_, hκH, _, _, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨hpa, _, hpfa, hkw⟩ := closedRank_kw_bounds_in_vRank oH cH hκH
  exact ⟨hkw, (isKWM_iff (trans_vRank oH) (ord_mem_vRank oH hκH) hpa hpfa).mpr rfl⟩

/-! ## 2. Exact `ω`-Complete Characterization of `KW κ i` & `KW κ κ` Under Localized `WellOrderable` -/

theorem mem_KW_lower_iff_ultra_omegaComplete {κ H p i u : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hWO : WellOrderable (vRank κ)) (hi : i ∈ κ) :
    u ∈ KW κ i ↔ Ultra i u ∧ OmegaComplete i u := by
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  have oi : Ord i := oκ.mem hi
  constructor
  · intro hu_kw
    exact ⟨ultra_of_mem_KW hu_kw, kw_omega_complete oi (oκ.mem_subset hi) hu_kw⟩
  · rintro ⟨hu, hωc⟩
    have hfuncs_iη_vκ : ∀ η, η ∈ κ → funcs i η ∈ vRank κ := fun η hη =>
      vRank_limit_funcs oκ cκ.omega_mem cκ.limit (ord_mem_vRank oκ hi) (ord_mem_vRank oκ hη)
    have hbound_f : ∀ f, f ∈ funcs i κ → ∃ η, η ∈ κ ∧ (∅ : V) ∈ η ∧ f ∈ funcs i η := by
      intro f hf
      have hfun : IsFun f i κ := mem_funcs.mp hf
      obtain ⟨_, oSup, hSup_κ⟩ := oneExtendible_regular oκ oH ep cp hi hfun
      let η := succ (un (repl i (app f)))
      have hηκ : η ∈ κ := cκ.limit _ hSup_κ
      have h0η : (∅ : V) ∈ η := by
        rcases ord_empty.trichotomy oSup with hlt | heq | hgt
        · exact mem_succ.mpr (.inl hlt)
        · exact mem_succ.mpr (.inr heq)
        · exact (not_mem_empty _ hgt).elim
      have hf_η : f ∈ funcs i η := by
        refine mem_funcs.mpr ⟨hfun.1, fun x hx => ?_⟩
        have hfx_ord : Ord (app f x) := oκ.mem (hfun.app hx)
        have hfx_sub : app f x ⊆ un (repl i (app f)) := fun z hz =>
          mem_un.mpr ⟨app f x, (mem_repl (by definable)).mpr ⟨x, hx, rfl⟩, hz⟩
        rcases (hfx_ord.subset_iff oSup).mp hfx_sub with hlt | heq
        · exact mem_succ.mpr (.inl hlt)
        · exact mem_succ.mpr (.inr heq)
      exact ⟨η, hηκ, h0η, hf_η⟩
    have hfuncs_sub_vκ : funcs i κ ⊆ vRank κ := by
      intro f hf
      obtain ⟨η, hηκ, _, hf_η⟩ := hbound_f f hf
      exact trans_vRank oκ _ (hfuncs_iη_vκ η hηκ) _ hf_η
    have hwf : WFOn (funcs i κ) (fRel i u) := by
      obtain ⟨θ₀, W, oθ₀, hW⟩ := hWO
      intro s hs_sub hs_ne
      apply Classical.byContradiction; intro hno_min
      have hpred_ne : ∀ f, f ∈ s → sep s (fun g => fRel i u g f) ≠ (∅ : V) := by
        intro f hfs heq
        apply hno_min
        refine ⟨f, hfs, fun g hgs hrel => ?_⟩
        have h_in : g ∈ sep s (fun g => fRel i u g f) :=
          (mem_sep (by unfold fRel; definable)).mpr ⟨hgs, hrel⟩
        exact not_mem_empty g (heq ▸ h_in)
      have hs_vκ : s ⊆ vRank κ := fun f hf => hfuncs_sub_vκ f (hs_sub f hf)
      have hdIdx : T₁ (leastIdx W θ₀) := by unfold leastIdx; definable
      let pickMin : V → V := fun X => app W (first (repl X (leastIdx W θ₀)))
      have hpick_spec : ∀ X, X ⊆ vRank κ → X ≠ (∅ : V) → pickMin X ∈ X := by
        intro X hXv hXne
        obtain ⟨x₀, hx₀⟩ := exists_mem hXne
        have hidx_ne : repl X (leastIdx W θ₀) ≠ (∅ : V) :=
          neEmpty_of_mem ((mem_repl hdIdx).mpr ⟨x₀, hx₀, rfl⟩)
        have hidx_sub : repl X (leastIdx W θ₀) ⊆ θ₀ := by
          intro ζ hζ
          obtain ⟨x, hx, rfl⟩ := (mem_repl hdIdx).mp hζ
          exact (leastIdx_mem_and_app oθ₀ hW (hXv x hx)).1
        have hf_in := first_mem oθ₀ hidx_sub hidx_ne
        obtain ⟨x_m, hxm_X, hmin_eq⟩ := (mem_repl hdIdx).mp hf_in
        dsimp only [pickMin]
        rw [hmin_eq, (leastIdx_mem_and_app oθ₀ hW (hXv x_m hxm_X)).2]
        exact hxm_X
      let f₀ := pickMin s
      have hf₀_s : f₀ ∈ s := hpick_spec s hs_vκ hs_ne
      let nextF : V → V := fun f => pickMin (sep s (fun g => fRel i u g f))
      have dnextF : T₁ nextF := by unfold nextF pickMin leastIdx fRel; definable
      have hnext_spec : ∀ f, f ∈ s → nextF f ∈ s ∧ fRel i u (nextF f) f := by
        intro f hfs
        have hsub_p : sep s (fun g => fRel i u g f) ⊆ vRank κ :=
          fun g hg => hs_vκ g ((mem_sep (by unfold fRel; definable)).mp hg).1
        exact (mem_sep (by unfold fRel; definable)).mp (hpick_spec _ hsub_p (hpred_ne f hfs))
      let Fseq := omegaRec f₀ nextF
      have hFseq_s : ∀ n, n ∈ omega V → app Fseq n ∈ s := by
        refine omega_induction (fun n => app Fseq n ∈ s) (by unfold Fseq; definable) ?_ ?_
        · unfold Fseq; rw [omegaRec_zero dnextF]; exact hf₀_s
        · intro n hn ihn; unfold Fseq; rw [omegaRec_succ dnextF hn]; exact (hnext_spec _ ihn).1
      have hFseq_rel : ∀ n, n ∈ omega V → fRel i u (app Fseq (succ n)) (app Fseq n) := by
        intro n hn
        have heq : app Fseq (succ n) = nextF (app Fseq n) := omegaRec_succ dnextF hn
        rw [heq]; exact (hnext_spec _ (hFseq_s n hn)).2
      let Lfam := graph (omega V) (fun n => less i (app Fseq (succ n)) (app Fseq n))
      have dLbody : T₁ (fun n => less i (app Fseq (succ n)) (app Fseq n)) := by
        unfold Fseq nextF pickMin leastIdx fRel; definable
      have hLfam_fun : IsFun Lfam (omega V) (pow i) :=
        isFun_graph dLbody fun _ _ => mem_pow.mpr fun _ hz => (mem_less.mp hz).1
      have hLfam_u : ∀ n, n ∈ omega V → app Lfam n ∈ u := by
        intro n hn; rw [app_graph dLbody hn]; exact hFseq_rel n hn
      have hLinf_u : sep i (fun x => ∀ n, n ∈ omega V → x ∈ app Lfam n) ∈ u :=
        hωc Lfam hLfam_fun hLfam_u
      have hLinf_ne : sep i (fun x => ∀ n, n ∈ omega V → x ∈ app Lfam n) ≠ (∅ : V) :=
        fun heq => empty_not_mem_ultra hu (heq ▸ hLinf_u)
      obtain ⟨x_star, hx_star⟩ := exists_mem hLinf_ne
      have hx_all := ((mem_sep (by definable)).mp hx_star).2
      have hx_desc : ∀ n, n ∈ omega V →
          app (app Fseq (succ n)) x_star ∈ app (app Fseq n) x_star := by
        intro n hn
        have h1 := hx_all n hn
        rw [app_graph dLbody hn] at h1
        exact (mem_less.mp h1).2
      have dEval : T₁ (fun n => app (app Fseq n) x_star) := by
        unfold Fseq nextF pickMin leastIdx fRel; definable
      let Oset := repl (omega V) (fun n => app (app Fseq n) x_star)
      have hOset_sub : Oset ⊆ κ := by
        intro α hα
        obtain ⟨n, hn, rfl⟩ := (mem_repl dEval).mp hα
        exact (mem_funcs.mp (hs_sub _ (hFseq_s n hn))).app ((mem_sep (by definable)).mp hx_star).1
      have hOset_ne : Oset ≠ (∅ : V) :=
        neEmpty_of_mem ((mem_repl dEval).mpr ⟨∅, empty_mem_omega, rfl⟩)
      obtain ⟨α₀, hα₀_in, hα₀_min⟩ := oκ.minimal hOset_sub hOset_ne
      obtain ⟨n₀, hn₀, rfl⟩ := (mem_repl dEval).mp hα₀_in
      have hsn_in : app (app Fseq (succ n₀)) x_star ∈ Oset :=
        (mem_repl dEval).mpr ⟨succ n₀, succ_mem_omega hn₀, rfl⟩
      exact mem_not_self _ (hα₀_min _ hsn_in _ (hx_desc n₀ hn₀))
    refine mem_KW.mpr ⟨hu, hwf, fun _ f hf => ?_⟩
    obtain ⟨η, hηκ, h0η, hf_η⟩ := hbound_f f hf
    have oη : Ord η := oκ.mem hηκ
    let Fη := funcs i η
    have hFη_vκ : Fη ∈ vRank κ := hfuncs_iη_vκ η hηκ
    have hFη_sub : Fη ⊆ funcs i κ := fun g hg =>
      mem_funcs.mpr ⟨(mem_funcs.mp hg).1, fun x hx => oκ.mem_trans hηκ ((mem_funcs.mp hg).app hx)⟩
    have hwf_η : WFOn Fη (fRel i u) :=
      fun s hs hne => hwf s (fun z hz => hFη_sub z (hs z hz)) hne
    let clamp : V → V := fun g => graph i (fun x => ifSet (app g x ∈ η) (app g x) (∅ : V))
    have dclamp_b : ∀ g, T₁ (fun x => ifSet (app g x ∈ η) (app g x) (∅ : V)) :=
      fun _ => by definable
    have hclamp_mem : ∀ g, clamp g ∈ Fη := fun g =>
      mem_funcs.mpr (isFun_graph (dclamp_b g) fun x _ => by
        by_cases h : app g x ∈ η
        · rw [ifSet_pos h]; exact h
        · rw [ifSet_neg h]; exact h0η)
    have hle_clamp : ∀ g, g ∈ funcs i κ →
        sep i (fun x => app g x ∈ η) ∈ u →
        app (rank (funcs i κ) (fRel i u)) g ⊆ app (rank Fη (fRel i u)) (clamp g) := by
      refine hwf.induction (fun g =>
          sep i (fun x => app g x ∈ η) ∈ u →
          app (rank (funcs i κ) (fRel i u)) g ⊆ app (rank Fη (fRel i u)) (clamp g))
        (by unfold clamp; definable) ?_
      intro g hg_in ih hg_good b hb
      obtain ⟨h, hh_in, hrel_hg, hcase⟩ := (hwf.rank_mem_iff (fRel_def i u) hg_in).mp hb
      have hA_u : cap (less i h g) (sep i (fun x => app g x ∈ η)) ∈ u :=
        hu.cap_mem hrel_hg hg_good
      have hh_good : sep i (fun x => app h x ∈ η) ∈ u := by
        refine hu.mono hA_u ?_ (fun _ hz => ((mem_sep (by definable)).mp hz).1)
        intro x hx
        obtain ⟨hxl, hxg⟩ := mem_cap.mp hx
        obtain ⟨hxi, hlt⟩ := mem_less.mp hxl
        exact (mem_sep (by definable)).mpr ⟨hxi, oη.mem_trans (((mem_sep (by definable)).mp hxg).2) hlt⟩
      have hrel_clamp : fRel i u (clamp h) (clamp g) := by
        refine hu.mono hA_u ?_ (fun _ hz => (mem_less.mp hz).1)
        intro x hx
        obtain ⟨hxl, hxg⟩ := mem_cap.mp hx
        obtain ⟨hxi, hlt⟩ := mem_less.mp hxl
        have hgη : app g x ∈ η := ((mem_sep (by definable)).mp hxg).2
        have hhη : app h x ∈ η := oη.mem_trans hgη hlt
        refine mem_less.mpr ⟨hxi, ?_⟩
        have e1 : app (clamp h) x = ifSet (app h x ∈ η) (app h x) (∅ : V) :=
          app_graph (dclamp_b h) hxi
        have e2 : app (clamp g) x = ifSet (app g x ∈ η) (app g x) (∅ : V) :=
          app_graph (dclamp_b g) hxi
        rw [e1, e2, ifSet_pos hhη, ifSet_pos hgη]
        exact hlt
      have hlt_rk : app (rank Fη (fRel i u)) (clamp h) ∈ app (rank Fη (fRel i u)) (clamp g) :=
        hwf_η.rank_lt (fRel_def i u) (hclamp_mem h) (hclamp_mem g) hrel_clamp
      have hsub_ih := ih h hh_in hrel_hg hh_good
      have ork_g : Ord (app (rank Fη (fRel i u)) (clamp g)) :=
        hwf_η.rankOrd (fRel_def i u) (hclamp_mem g)
      rcases hcase with rfl | hmem
      · exact ork_g.subset_mem (hwf.rankOrd (fRel_def i u) hh_in) hlt_rk hsub_ih
      · exact ork_g.mem_trans hlt_rk (hsub_ih b hmem)
    have hf_good : sep i (fun x => app f x ∈ η) ∈ u := by
      have heq : sep i (fun x => app f x ∈ η) = i := ext fun x => by
        rw [mem_sep (by definable)]
        exact ⟨fun h => h.1, fun hxi => ⟨hxi, (mem_funcs.mp hf_η).app hxi⟩⟩
      rw [heq]; exact hu.full
    have hbound_η : app (rank Fη (fRel i u)) (clamp f) ∈ κ :=
      hwf_η.rank_bound (fRel_def i u) oκ
        (fun s hs g hg hsurj => cκ.no_surj_vRank Fη hFη_vκ s hs g ⟨hg, hsurj⟩)
        (hclamp_mem f)
    exact oκ.subset_mem (hwf.rankOrd (fRel_def i u) hf) hbound_η (hle_clamp f hf hf_good)

theorem mem_KW_diag_iff_ultra_omegaComplete {κ u : V}
    (oκ : Ord κ) (cκ : ClosedRank κ) (hWO1 : WellOrderable (vRank (succ κ))) :
    u ∈ KW κ κ ↔ Ultra κ u ∧ OmegaComplete κ u := by
  constructor
  · intro hu_kw
    exact ⟨ultra_of_mem_KW hu_kw, kw_omega_complete oκ (fun _ h => h) hu_kw⟩
  · rintro ⟨hu, hωc⟩
    have hfuncs_sub : funcs κ κ ⊆ vRank (succ κ) := by
      intro f hf
      have hfun := mem_funcs.mp hf
      refine (mem_vRank_succ_iff oκ).mpr fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := hfun.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit
        (ord_mem_vRank oκ hx) (ord_mem_vRank oκ (hfun.app hx))
    have hwf : WFOn (funcs κ κ) (fRel κ u) := by
      obtain ⟨θ₁, W₁, oθ₁, hW₁⟩ := hWO1
      intro s hs_sub hs_ne
      apply Classical.byContradiction; intro hno_min
      have hpred_ne : ∀ f, f ∈ s → sep s (fun g => fRel κ u g f) ≠ (∅ : V) := by
        intro f hfs heq
        apply hno_min
        refine ⟨f, hfs, fun g hgs hrel => ?_⟩
        have h_in : g ∈ sep s (fun g => fRel κ u g f) :=
          (mem_sep (by unfold fRel; definable)).mpr ⟨hgs, hrel⟩
        exact not_mem_empty g (heq ▸ h_in)
      have hs_v1 : s ⊆ vRank (succ κ) := fun f hf => hfuncs_sub f (hs_sub f hf)
      have hdIdx : T₁ (leastIdx W₁ θ₁) := by unfold leastIdx; definable
      let pickMin : V → V := fun X => app W₁ (first (repl X (leastIdx W₁ θ₁)))
      have hpick_spec : ∀ X, X ⊆ vRank (succ κ) → X ≠ (∅ : V) → pickMin X ∈ X := by
        intro X hXv hXne
        obtain ⟨x₀, hx₀⟩ := exists_mem hXne
        have hidx_ne : repl X (leastIdx W₁ θ₁) ≠ (∅ : V) :=
          neEmpty_of_mem ((mem_repl hdIdx).mpr ⟨x₀, hx₀, rfl⟩)
        have hidx_sub : repl X (leastIdx W₁ θ₁) ⊆ θ₁ := by
          intro ζ hζ
          obtain ⟨x, hx, rfl⟩ := (mem_repl hdIdx).mp hζ
          exact (leastIdx_mem_and_app oθ₁ hW₁ (hXv x hx)).1
        have hf_in := first_mem oθ₁ hidx_sub hidx_ne
        obtain ⟨x_m, hxm_X, hmin_eq⟩ := (mem_repl hdIdx).mp hf_in
        dsimp only [pickMin]
        rw [hmin_eq, (leastIdx_mem_and_app oθ₁ hW₁ (hXv x_m hxm_X)).2]
        exact hxm_X
      let f₀ := pickMin s
      have hf₀_s : f₀ ∈ s := hpick_spec s hs_v1 hs_ne
      let nextF : V → V := fun f => pickMin (sep s (fun g => fRel κ u g f))
      have dnextF : T₁ nextF := by unfold nextF pickMin leastIdx fRel; definable
      have hnext_spec : ∀ f, f ∈ s → nextF f ∈ s ∧ fRel κ u (nextF f) f := by
        intro f hfs
        have hsub_p : sep s (fun g => fRel κ u g f) ⊆ vRank (succ κ) :=
          fun g hg => hs_v1 g ((mem_sep (by unfold fRel; definable)).mp hg).1
        exact (mem_sep (by unfold fRel; definable)).mp (hpick_spec _ hsub_p (hpred_ne f hfs))
      let Fseq := omegaRec f₀ nextF
      have hFseq_s : ∀ n, n ∈ omega V → app Fseq n ∈ s := by
        refine omega_induction (fun n => app Fseq n ∈ s) (by unfold Fseq; definable) ?_ ?_
        · unfold Fseq; rw [omegaRec_zero dnextF]; exact hf₀_s
        · intro n hn ihn; unfold Fseq; rw [omegaRec_succ dnextF hn]; exact (hnext_spec _ ihn).1
      have hFseq_rel : ∀ n, n ∈ omega V → fRel κ u (app Fseq (succ n)) (app Fseq n) := by
        intro n hn
        have heq : app Fseq (succ n) = nextF (app Fseq n) := omegaRec_succ dnextF hn
        rw [heq]; exact (hnext_spec _ (hFseq_s n hn)).2
      let Lfam := graph (omega V) (fun n => less κ (app Fseq (succ n)) (app Fseq n))
      have dLbody : T₁ (fun n => less κ (app Fseq (succ n)) (app Fseq n)) := by
        unfold Fseq nextF pickMin leastIdx fRel; definable
      have hLfam_fun : IsFun Lfam (omega V) (pow κ) :=
        isFun_graph dLbody fun _ _ => mem_pow.mpr fun _ hz => (mem_less.mp hz).1
      have hLfam_u : ∀ n, n ∈ omega V → app Lfam n ∈ u := by
        intro n hn; rw [app_graph dLbody hn]; exact hFseq_rel n hn
      have hLinf_u : sep κ (fun x => ∀ n, n ∈ omega V → x ∈ app Lfam n) ∈ u :=
        hωc Lfam hLfam_fun hLfam_u
      have hLinf_ne : sep κ (fun x => ∀ n, n ∈ omega V → x ∈ app Lfam n) ≠ (∅ : V) :=
        fun heq => empty_not_mem_ultra hu (heq ▸ hLinf_u)
      obtain ⟨x_star, hx_star⟩ := exists_mem hLinf_ne
      have hx_all := ((mem_sep (by definable)).mp hx_star).2
      have hx_desc : ∀ n, n ∈ omega V →
          app (app Fseq (succ n)) x_star ∈ app (app Fseq n) x_star := by
        intro n hn
        have h1 := hx_all n hn
        rw [app_graph dLbody hn] at h1
        exact (mem_less.mp h1).2
      have dEval : T₁ (fun n => app (app Fseq n) x_star) := by
        unfold Fseq nextF pickMin leastIdx fRel; definable
      let Oset := repl (omega V) (fun n => app (app Fseq n) x_star)
      have hOset_sub : Oset ⊆ κ := by
        intro α hα
        obtain ⟨n, hn, rfl⟩ := (mem_repl dEval).mp hα
        exact (mem_funcs.mp (hs_sub _ (hFseq_s n hn))).app ((mem_sep (by definable)).mp hx_star).1
      have hOset_ne : Oset ≠ (∅ : V) :=
        neEmpty_of_mem ((mem_repl dEval).mpr ⟨∅, empty_mem_omega, rfl⟩)
      obtain ⟨α₀, hα₀_in, hα₀_min⟩ := oκ.minimal hOset_sub hOset_ne
      obtain ⟨n₀, hn₀, rfl⟩ := (mem_repl dEval).mp hα₀_in
      have hsn_in : app (app Fseq (succ n₀)) x_star ∈ Oset :=
        (mem_repl dEval).mpr ⟨succ n₀, succ_mem_omega hn₀, rfl⟩
      exact mem_not_self _ (hα₀_min _ hsn_in _ (hx_desc n₀ hn₀))
    exact mem_KW.mpr ⟨hu, hwf, fun h => (mem_not_self κ h).elim⟩

/-! ## 3. Pure-`ZF` Measure-1 Step-Certificate Reflection & Localized `WO(V_{κ+1})` Theorem 1(2) -/

def IsOmegaUltraIn (_M₁ M₀ ω₀ a u : V) : Prop :=
  (∀ A, A ∈ u → A ⊆ a) ∧
  a ∈ u ∧
  (∀ A, A ∈ M₀ → A ⊆ a → ∀ B, B ∈ M₀ → B ⊆ a →
    ((∃ C, C ∈ M₀ ∧ C = cap A B ∧ C ∈ u) ↔ A ∈ u ∧ B ∈ u)) ∧
  (∀ A, A ∈ M₀ → A ⊆ a →
    ((∃ C, C ∈ M₀ ∧ C = diff a A ∧ C ∈ u) ↔ A ∉ u)) ∧
  (∀ F, F ∈ M₀ → IsFun F ω₀ M₀ →
    (∀ n, n ∈ ω₀ → ∀ X, X ∈ M₀ → op n X ∈ F → X ⊆ a ∧ X ∈ u) →
      ∃ I, I ∈ M₀ ∧
        (∀ x, x ∈ a → (x ∈ I ↔ ∀ n, n ∈ ω₀ → ∀ X, X ∈ M₀ → op n X ∈ F → x ∈ X)) ∧
        I ⊆ a ∧ I ∈ u)

theorem UP.isOmegaUltraIn {Γ : Ctx V} {M₀ ω₀ a u : V → Γ.I → V}
    (dM₀ : UT SubTransSet Γ M₀) (dω : UT SubTransSet Γ ω₀)
    (da : UT SubTransSet Γ a) (du : UT SubTransSet Γ u) :
    UP SubTransSet Γ (fun M₁ i => IsOmegaUltraIn M₁ (M₀ M₁ i) (ω₀ M₁ i) (a M₁ i) (u M₁ i)) := by
  unfold IsOmegaUltraIn
  have dSub : ∀ {Γ' : Ctx V} {x y : V → Γ'.I → V},
      UT SubTransSet Γ' x → UT SubTransSet Γ' y →
      UP SubTransSet Γ' (fun M i => x M i ⊆ y M i) :=
    fun dx dy => UP.ball subTr_tr162 dx (.mem .last dy.old)
  refine .and (UP.ball subTr_tr162 du (dSub .last da.old))
    (.and (.mem da du)
      (.and ?_ (.and ?_ ?_)))
  · exact UP.ball subTr_tr162 dM₀ (.imp (dSub .last da.old)
      (UP.ball subTr_tr162 dM₀.old (.imp (dSub .last da.old.old)
        (.iff
          (UP.bex subTr_tr162 dM₀.old.old
            (.and (UP.isCap subTr_tr162 UT.last.old.old UT.last.old .last)
              (.mem .last du.old.old.old)))
          (.and (.mem UT.last.old du.old.old) (.mem .last du.old.old))))))
  · exact UP.ball subTr_tr162 dM₀ (.imp (dSub .last da.old)
      (.iff
        (UP.bex subTr_tr162 dM₀.old
          (.and (UP.isDiff subTr_tr162 da.old.old UT.last.old .last)
            (.mem .last du.old.old)))
        (.neg (.mem .last du.old))))
  · exact UP.ball subTr_tr162 dM₀
      (.imp (UP.isFun subTr_tr162 .last dω.old dM₀.old)
        (.imp
          (UP.ball subTr_tr162 dω.old
            (UP.ball subTr_tr162 dM₀.old.old
              (.imp (UP.opMem subTr_tr162 UT.last.old .last UT.last.old.old)
                (.and (dSub .last da.old.old.old) (.mem .last du.old.old.old)))))
          (UP.bex subTr_tr162 dM₀.old
            (.and
              (UP.ball subTr_tr162 da.old.old
                (.iff (.mem .last UT.last.old)
                  (UP.ball subTr_tr162 dω.old.old.old
                    (UP.ball subTr_tr162 dM₀.old.old.old.old
                      (.imp (UP.opMem subTr_tr162 UT.last.old .last UT.last.old.old.old.old)
                        (.mem UT.last.old.old .last))))))
              (.and (dSub .last da.old.old) (.mem .last du.old.old))))))

theorem isOmegaUltraIn_iff {M₁ M₀ a u : V}
    (oM₀ : Ord M₀) (cM₀ : ClosedRank M₀) (ha : a ∈ M₀) :
    IsOmegaUltraIn M₁ (vRank M₀) (omega V) a u ↔ Ultra a u ∧ OmegaComplete a u := by
  have hcl := vRank_limit_closed oM₀ cM₀.omega_mem cM₀.limit
  have htr : TransSet (vRank M₀) := trans_vRank oM₀
  have ha_v : a ∈ vRank M₀ := ord_mem_vRank oM₀ ha
  have hpa_v : pow a ∈ vRank M₀ := hcl.2.2.2.1 ha_v
  have hsub_v : ∀ A, A ⊆ a → A ∈ vRank M₀ := fun A hA => htr _ hpa_v _ (mem_pow.mpr hA)
  have hF_v : ∀ F, IsFun F (omega V) (pow a) → F ∈ vRank M₀ := fun F hF =>
    htr _ (vRank_limit_funcs oM₀ cM₀.omega_mem cM₀.limit
      (ord_mem_vRank oM₀ cM₀.omega_mem) hpa_v) _ (mem_funcs.mpr hF)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hu : Ultra a u := (isUltraM_iff htr hpa_v).mp ⟨h1, h2, h3, h4⟩
    refine ⟨hu, fun F hF_fun hF_in => ?_⟩
    have hFM : F ∈ vRank M₀ := hF_v F hF_fun
    have hF_M₀ : IsFun F (omega V) (vRank M₀) :=
      ⟨hF_fun.1, fun n hn => htr _ hpa_v _ (hF_fun.app hn)⟩
    obtain ⟨I, _, hI_iff, hI_sub, hI_u⟩ := h5 F hFM hF_M₀ fun n hn X _ hop => by
      rw [(hF_fun.op_mem.mp hop).2]; exact ⟨mem_pow.mp (hF_fun.app hn), hF_in n hn⟩
    have heq : sep a (fun x => ∀ n, n ∈ omega V → x ∈ app F n) = I := ext fun x => by
      rw [mem_sep (by definable)]
      constructor
      · rintro ⟨hxa, hall⟩
        exact (hI_iff x hxa).mpr fun n hn X _ hop => by
          rw [(hF_fun.op_mem.mp hop).2]; exact hall n hn
      · intro hxI
        have hxa : x ∈ a := hI_sub x hxI
        exact ⟨hxa, fun n hn => (hI_iff x hxa).mp hxI n hn (app F n)
          (htr _ hpa_v _ (hF_fun.app hn)) (hF_fun.op_mem.mpr ⟨hn, rfl⟩)⟩
    rw [heq]; exact hI_u
  · rintro ⟨hu, hωc⟩
    obtain ⟨h1, h2, h3, h4⟩ := (isUltraM_iff htr hpa_v).mpr hu
    refine ⟨h1, h2, h3, h4, fun F _ hF_M₀ hF_spec => ?_⟩
    have hF_pow : IsFun F (omega V) (pow a) :=
      ⟨hF_M₀.1, fun n hn => mem_pow.mpr
        (hF_spec n hn (app F n) (hF_M₀.app hn) (hF_M₀.op_mem.mpr ⟨hn, rfl⟩)).1⟩
    have hF_u : ∀ n, n ∈ omega V → app F n ∈ u := fun n hn =>
      (hF_spec n hn (app F n) (hF_M₀.app hn) (hF_M₀.op_mem.mpr ⟨hn, rfl⟩)).2
    let I := sep a (fun x => ∀ n, n ∈ omega V → x ∈ app F n)
    have hI_sub : I ⊆ a := fun _ hx => ((mem_sep (by definable)).mp hx).1
    refine ⟨I, hsub_v I hI_sub, fun x hxa => ?_, hI_sub, hωc F hF_pow hF_u⟩
    rw [mem_sep (by definable)]
    exact ⟨fun ⟨_, hall⟩ n hn X _ hop => by rw [(hF_M₀.op_mem.mp hop).2]; exact hall n hn,
      fun hall => ⟨hxa, fun n hn => hall n hn (app F n) (hF_M₀.app hn)
        (hF_M₀.op_mem.mpr ⟨hn, rfl⟩)⟩⟩

def IsOmegaKRelIn (M₁ M₀ ω₀ a v u : V) : Prop :=
  ∃ w, w ∈ M₀ ∧ IsFun w a M₀ ∧
    (∃ Vset, Vset ∈ M₀ ∧ Vset ⊆ a ∧ Vset ∈ u ∧
      ∀ j, j ∈ Vset → ∃ wj, wj ∈ M₀ ∧ op j wj ∈ w ∧ IsOmegaUltraIn M₁ M₀ ω₀ j wj) ∧
    (∀ A, A ∈ v → A ⊆ a) ∧
    (∀ A, A ∈ M₀ → A ⊆ a →
      (A ∈ v ↔ ∃ Pset, Pset ∈ M₀ ∧ Pset ⊆ a ∧ Pset ∈ u ∧
        ∀ j, j ∈ a →
          (j ∈ Pset ↔ ∃ C, C ∈ M₀ ∧ C = cap A j ∧
            ∃ wj, wj ∈ M₀ ∧ op j wj ∈ w ∧ C ∈ wj)))

theorem UP.isOmegaKRelIn {Γ : Ctx V} {M₀ ω₀ a v u : V → Γ.I → V}
    (dM₀ : UT SubTransSet Γ M₀) (dω : UT SubTransSet Γ ω₀)
    (da : UT SubTransSet Γ a) (dv : UT SubTransSet Γ v) (du : UT SubTransSet Γ u) :
    UP SubTransSet Γ (fun M₁ i =>
      IsOmegaKRelIn M₁ (M₀ M₁ i) (ω₀ M₁ i) (a M₁ i) (v M₁ i) (u M₁ i)) := by
  unfold IsOmegaKRelIn
  have dSub : ∀ {Γ' : Ctx V} {x y : V → Γ'.I → V},
      UT SubTransSet Γ' x → UT SubTransSet Γ' y →
      UP SubTransSet Γ' (fun M i => x M i ⊆ y M i) :=
    fun dx dy => UP.ball subTr_tr162 dx (.mem .last dy.old)
  refine UP.bex subTr_tr162 dM₀
    (.and (UP.isFun subTr_tr162 .last da.old dM₀.old)
      (.and ?_ (.and (UP.ball subTr_tr162 dv.old (dSub .last da.old.old)) ?_)))
  · exact UP.bex subTr_tr162 dM₀.old
      (.and (dSub .last da.old.old)
        (.and (.mem .last du.old.old)
          (UP.ball subTr_tr162 .last
            (UP.bex subTr_tr162 dM₀.old.old.old
              (.and (UP.opMem subTr_tr162 UT.last.old .last UT.last.old.old.old)
                (UP.isOmegaUltraIn dM₀.old.old.old.old dω.old.old.old.old UT.last.old .last))))))
  · exact UP.ball subTr_tr162 dM₀.old
      (.imp (dSub .last da.old.old)
        (.iff (.mem .last dv.old.old)
          (UP.bex subTr_tr162 dM₀.old.old
            (.and (dSub .last da.old.old.old)
              (.and (.mem .last du.old.old.old)
                (UP.ball subTr_tr162 da.old.old.old
                  (.iff (.mem .last UT.last.old)
                    (UP.bex subTr_tr162 dM₀.old.old.old.old
                      (.and (UP.isCap subTr_tr162 UT.last.old.old.old UT.last.old .last)
                        (UP.bex subTr_tr162 dM₀.old.old.old.old.old
                          (.and (UP.opMem subTr_tr162 UT.last.old.old .last UT.last.old.old.old.old.old)
                            (.mem UT.last.old .last))))))))))))

def IsOmegaKRankCertIn (M₁ M₀ ω₀ a α W₀ C π : V) : Prop :=
  Ord a ∧ Ord α ∧
  W₀ ∈ C ∧
  (∀ D, D ∈ C → D ∈ M₀ ∧ IsOmegaUltraIn M₁ M₀ ω₀ a D) ∧
  (∀ u, u ∈ C → ∃ β, β ∈ M₀ ∧ (β ∈ α ∨ β = α) ∧ op u β ∈ π) ∧
  (∀ u, u ∈ C → ∀ β₁, β₁ ∈ M₀ → ∀ β₂, β₂ ∈ M₀ →
    op u β₁ ∈ π → op u β₂ ∈ π → β₁ = β₂) ∧
  op W₀ α ∈ π ∧
  (∀ u, u ∈ C → ∀ β, β ∈ M₀ → op u β ∈ π →
    ∀ δ, δ ∈ β → ∃ v, v ∈ C ∧ IsOmegaKRelIn M₁ M₀ ω₀ a v u ∧ op v δ ∈ π)

theorem UP.isOmegaKRankCertIn {Γ : Ctx V}
    {M₀ ω₀ a α W₀ C π : V → Γ.I → V}
    (dM₀ : UT SubTransSet Γ M₀) (dω : UT SubTransSet Γ ω₀)
    (da : UT SubTransSet Γ a) (dα : UT SubTransSet Γ α)
    (dW : UT SubTransSet Γ W₀) (dC : UT SubTransSet Γ C) (dπ : UT SubTransSet Γ π) :
    UP SubTransSet Γ (fun M₁ i =>
      IsOmegaKRankCertIn M₁ (M₀ M₁ i) (ω₀ M₁ i) (a M₁ i) (α M₁ i)
        (W₀ M₁ i) (C M₁ i) (π M₁ i)) :=
  .and (UP.ord subTr_tr162 da)
    (.and (UP.ord subTr_tr162 dα)
      (.and (.mem dW dC)
        (.and
          (UP.ball subTr_tr162 dC
            (.and (.mem .last dM₀.old)
              (UP.isOmegaUltraIn dM₀.old dω.old da.old .last)))
          (.and
            (UP.ball subTr_tr162 dC
              (UP.bex subTr_tr162 dM₀.old
                (.and (.or (.mem .last dα.old.old) (.eq .last dα.old.old))
                  (UP.opMem subTr_tr162 UT.last.old .last dπ.old.old))))
            (.and
              (UP.ball subTr_tr162 dC
                (UP.ball subTr_tr162 dM₀.old
                  (UP.ball subTr_tr162 dM₀.old.old
                    (.imp (UP.opMem subTr_tr162 UT.last.old.old UT.last.old dπ.old.old.old)
                      (.imp (UP.opMem subTr_tr162 UT.last.old.old .last dπ.old.old.old)
                        (.eq UT.last.old .last))))))
              (.and (UP.opMem subTr_tr162 dW dα dπ)
                (UP.ball subTr_tr162 dC
                  (UP.ball subTr_tr162 dM₀.old
                    (.imp (UP.opMem subTr_tr162 UT.last.old .last dπ.old.old)
                      (UP.ball subTr_tr162 .last
                        (UP.bex subTr_tr162 dC.old.old.old
                          (.and
                            (UP.isOmegaKRelIn dM₀.old.old.old.old dω.old.old.old.old
                              da.old.old.old.old .last UT.last.old.old.old)
                            (UP.opMem subTr_tr162 .last UT.last.old dπ.old.old.old.old)))))))))))))

def HasOmegaKRankCertIn (M₁ M₀ ω₀ f_cut i : V) : Prop :=
  ∃ α, α ∈ M₀ ∧ op i α ∈ f_cut ∧
    ∃ W₀, W₀ ∈ M₀ ∧ ∃ C, C ∈ M₀ ∧ ∃ π, π ∈ M₀ ∧
      IsOmegaKRankCertIn M₁ M₀ ω₀ i α W₀ C π

theorem UP.hasOmegaKRankCertIn {Γ : Ctx V} {M₀ ω₀ f_cut i_t : V → Γ.I → V}
    (dM₀ : UT SubTransSet Γ M₀) (dω : UT SubTransSet Γ ω₀)
    (df : UT SubTransSet Γ f_cut) (di : UT SubTransSet Γ i_t) :
    UP SubTransSet Γ (fun M₁ j =>
      HasOmegaKRankCertIn M₁ (M₀ M₁ j) (ω₀ M₁ j) (f_cut M₁ j) (i_t M₁ j)) :=
  UP.bex subTr_tr162 dM₀
    (.and (UP.opMem subTr_tr162 di.old .last df.old)
      (UP.bex subTr_tr162 dM₀.old
        (UP.bex subTr_tr162 dM₀.old.old
          (UP.bex subTr_tr162 dM₀.old.old.old
            (UP.isOmegaKRankCertIn dM₀.old.old.old.old dω.old.old.old.old
              di.old.old.old.old UT.last.old.old.old
              UT.last.old.old UT.last.old .last)))))

/-- **Pure-`ZF` Theorem (`oneExtendible_cutRank_cert_trace_mem`, Zero Choice!)**:
    For any 1-extendible witness `(κ, H, p)` and any `Z₀ ⊆ vRank κ`, `Ord γ`, `Onto f₀ Z₀ γ`,
    with `f_cut := cutRankFun κ Z₀ (pwoRel κ Z₀ f₀)`, the certificate set
    `B_cut := sep κ (HasOmegaKRankCertIn (vRank (succ κ)) (vRank κ) (omega V) f_cut)`
    belongs to **`trace p κ κ` (`D₀`) in pure choiceless `ZF`**! -/
theorem oneExtendible_cutRank_cert_trace_mem {κ H p Z₀ f₀ γ : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hZ₀ : Z₀ ⊆ vRank κ) (oγ : Ord γ) (honto : Onto f₀ Z₀ γ) :
    let f_cut := cutRankFun κ Z₀ (pwoRel κ Z₀ f₀)
    sep κ (HasOmegaKRankCertIn (vRank (succ κ)) (vRank κ) (omega V) f_cut) ∈ trace p κ κ := by
  obtain ⟨hpκ, hκH, hp_fix, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hcl_H := vRank_limit_closed oH cH.omega_mem cH.limit
  have htr_H : TransSet (vRank H) := trans_vRank oH
  let R := pwoRel κ Z₀ f₀
  let f_cut := cutRankFun κ Z₀ R
  obtain ⟨hf_fun, hpf_eval⟩ := oneExtendible_cutRankFun_push_eval oκ oH ep cp hZ₀ oγ honto
  have hγ_ksup : γ ∈ ketonenSup κ :=
    oneExtendible_ketonenSup_ge_theta_vRank oκ oH ep cp hZ₀ oγ honto
  obtain ⟨S_W, hSW_repl, hγ_sW⟩ := mem_un.mp hγ_ksup
  obtain ⟨W_star, hW_kw, rfl⟩ :=
    (mem_repl (show T₁ (fun W => succ (app (kRank κ κ) W)) by definable)).mp hSW_repl
  have hwf_κ : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf oκ
  have ork_W : Ord (app (kRank κ κ) W_star) := hwf_κ.rankOrd (KRel_def κ κ) hW_kw
  have hγ_sub_W : γ ⊆ app (kRank κ κ) W_star := by
    rcases mem_succ.mp hγ_sW with hlt | rfl
    · exact ork_W.mem_subset hlt
    · exact fun _ h => h
  have hZ₀_vH : Z₀ ∈ vRank H := by
    have hZ₀_v1 : Z₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr hZ₀
    exact vRank_mono_sub oκ.succ oH (fun α hα => by
      rcases mem_succ.mp hα with h1 | rfl
      · exact oH.mem_trans hκH h1
      · exact hκH) Z₀ hZ₀_v1
  have hγ_H : γ ∈ H := by
    apply Classical.byContradiction; intro hnot
    have hH_sub_γ : H ⊆ γ := oH.of_not_mem oγ hnot
    let S_H := sep Z₀ (fun x => app f₀ x ∈ H)
    have hSH_sub : S_H ⊆ Z₀ := fun _ hx => ((mem_sep (by definable)).mp hx).1
    let g_H := graph S_H (app f₀)
    have hg_fun : IsFun g_H S_H H :=
      isFun_graph (by definable) fun _ hx => ((mem_sep (by definable)).mp hx).2
    have hg_onto : Onto g_H S_H H := ⟨hg_fun, fun α hα => by
      obtain ⟨x, hxZ, hfx⟩ := honto.2 α (hH_sub_γ α hα)
      have hxS : x ∈ S_H := (mem_sep (by definable)).mpr ⟨hxZ, hfx ▸ hα⟩
      exact ⟨x, hxS, (app_graph (by definable) hxS).trans hfx⟩⟩
    exact cH.no_surj_vRank Z₀ hZ₀_vH S_H hSH_sub g_H hg_onto
  have hγ_vH : γ ∈ vRank H := ord_mem_vRank oH hγ_H
  have hsγ_vH : succ γ ∈ vRank H := ord_mem_vRank oH (cH.limit γ hγ_H)
  obtain ⟨hpk_vH, _, _, hkw_vH⟩ := closedRank_kw_bounds_in_vRank oH cH hκH
  let C_star := bin (sep (KW κ κ) (fun u => app (kRank κ κ) u ∈ γ)) (sg162 W_star)
  have hC_sub_kw : C_star ⊆ KW κ κ := by
    intro u hu
    rcases mem_bin.mp hu with h1 | h2
    · exact ((mem_sep (by definable)).mp h1).1
    · rcases mem_up.mp h2 with rfl | rfl <;> exact hW_kw
  have hC_vH : C_star ∈ vRank H := hcl_H.2.2.2.2 hkw_vH hC_sub_kw
  have hW_vH : W_star ∈ vRank H := htr_H _ hkw_vH _ hW_kw
  let π_val : V → V := fun u => ifSet (u = W_star) γ (app (kRank κ κ) u)
  have dπ_val : T₁ π_val := by unfold π_val; definable
  let π_star := graph C_star π_val
  have hπ_fun : IsFun π_star C_star (succ γ) := by
    refine isFun_graph dπ_val fun u hu => ?_
    dsimp only [π_val]
    by_cases heq : u = W_star
    · rw [ifSet_pos heq]; exact self_mem_succ γ
    · rw [ifSet_neg heq]
      rcases mem_bin.mp hu with h1 | h2
      · exact mem_succ.mpr (.inl ((mem_sep (by definable)).mp h1).2)
      · rcases mem_up.mp h2 with h | h <;> exact (heq h).elim
  have hπ_vH : π_star ∈ vRank H :=
    htr_H _ (vRank_limit_funcs oH cH.omega_mem cH.limit hC_vH hsγ_vH) _ (mem_funcs.mpr hπ_fun)
  -- Verify `IsOmegaKRankCertIn (vRank (succ H)) (vRank H) (omega V) κ γ W_star C_star π_star`:
  have hCert_top :
      IsOmegaKRankCertIn (vRank (succ H)) (vRank H) (omega V) κ γ W_star C_star π_star := by
    refine ⟨oκ, oγ, mem_bin.mpr (.inr (mem_up.mpr (.inl rfl))), ?_, ?_, ?_, ?_, ?_⟩
    · intro D hDC
      have hD_kw := hC_sub_kw D hDC
      exact ⟨htr_H _ hkw_vH _ hD_kw,
        (isOmegaUltraIn_iff oH cH hκH).mpr
          ⟨ultra_of_mem_KW hD_kw, kw_omega_complete oκ (fun _ h => h) hD_kw⟩⟩
    · intro u huC
      have hβ_sγ : app π_star u ∈ succ γ := hπ_fun.app huC
      exact ⟨app π_star u, htr_H _ hsγ_vH _ hβ_sγ, mem_succ.mp hβ_sγ, hπ_fun.op_mem.mpr ⟨huC, rfl⟩⟩
    · intro u _ β₁ _ β₂ _ h1 h2
      exact (hπ_fun.op_mem.mp h1).2.trans (hπ_fun.op_mem.mp h2).2.symm
    · have hWC : W_star ∈ C_star := mem_bin.mpr (.inr (mem_up.mpr (.inl rfl)))
      have heq : app π_star W_star = γ := by
        rw [app_graph dπ_val hWC]; dsimp only [π_val]; rw [ifSet_pos rfl]
      exact hπ_fun.op_mem.mpr ⟨hWC, heq.symm⟩
    · intro u huC β _ hop_uβ δ hδβ
      have hβ_eq : β = app π_star u := (hπ_fun.op_mem.mp hop_uβ).2
      rw [hβ_eq, app_graph dπ_val huC] at hδβ
      have hu_kw : u ∈ KW κ κ := hC_sub_kw u huC
      have hδ_both : δ ∈ γ ∧ δ ∈ app (kRank κ κ) u := by
        dsimp only [π_val] at hδβ
        by_cases heq : u = W_star
        · rw [ifSet_pos heq] at hδβ
          exact ⟨hδβ, heq ▸ hγ_sub_W δ hδβ⟩
        · rw [ifSet_neg heq] at hδβ
          rcases mem_bin.mp huC with h1 | h2
          · exact ⟨oγ.mem_trans (((mem_sep (by definable)).mp h1).2) hδβ, hδβ⟩
          · rcases mem_up.mp h2 with h | h <;> exact (heq h).elim
      obtain ⟨w', hw'_v1, hval_u, hv_kw, hrk_v⟩ :=
        kSum_trimmed_witness_exact cκ hu_kw hδ_both.2
      let v := kSum κ u w'
      change v ∈ KW κ κ at hv_kw
      change app (kRank κ κ) v = δ at hrk_v
      have hv_C : v ∈ C_star :=
        mem_bin.mpr (.inl ((mem_sep (by definable)).mpr ⟨hv_kw, hrk_v ▸ hδ_both.1⟩))
      have hv_ne_W : v ≠ W_star := by
        intro heq
        have hγ_sub_δ : γ ⊆ δ := hrk_v ▸ heq ▸ hγ_sub_W
        exact mem_not_self δ (hγ_sub_δ δ hδ_both.1)
      have hop_vδ : op v δ ∈ π_star := by
        have happ : app π_star v = δ := by
          rw [app_graph dπ_val hv_C]; dsimp only [π_val]; rw [ifSet_neg hv_ne_W, hrk_v]
        exact hπ_fun.op_mem.mpr ⟨hv_C, happ.symm⟩
      -- Pad `w'` to a total function `w0 : κ → vRank κ ⊆ vRank H`:
      let Vset := kValid κ κ w'
      let w0 := graph κ (fun j => ifSet (j ∈ Vset) (app w' j) (∅ : V))
      have dw0_b : T₁ (fun j => ifSet (j ∈ Vset) (app w' j) (∅ : V)) := by
        unfold Vset kValid; definable
      have hw0_v1 : w0 ∈ vRank (succ κ) := by
        refine (mem_vRank_succ_iff oκ).mpr fun z hz => ?_
        obtain ⟨j, hj, rfl⟩ := (mem_graph dw0_b).mp hz
        have hj_v : j ∈ vRank κ := ord_mem_vRank oκ hj
        have hval_v : (ifSet (j ∈ Vset) (app w' j) (∅ : V)) ∈ vRank κ := by
          by_cases hjV : j ∈ Vset
          · rw [ifSet_pos hjV]
            have hkw_j := (mem_kValid.mp hjV).2
            have hppj := (closedRank_kw_bounds_in_vRank oκ cκ hj).2.1
            exact trans_vRank oκ _ hppj _ (KW_sub κ j _ hkw_j)
          · rw [ifSet_neg hjV]
            exact (vRank_limit_closed oκ cκ.omega_mem cκ.limit).1
        exact vRank_limit_op oκ cκ.omega_mem cκ.limit hj_v hval_v
      have hv1_in_vH : vRank (succ κ) ∈ vRank H := vRank_mem_vRank oH (cH.limit κ hκH)
      have hw0_vH : w0 ∈ vRank H := htr_H _ hv1_in_vH _ hw0_v1
      have hw0_fun : IsFun w0 κ (vRank H) := by
        refine isFun_graph dw0_b fun j hj => ?_
        by_cases hjV : j ∈ Vset
        · rw [ifSet_pos hjV]
          have hkw_j := (mem_kValid.mp hjV).2
          have hppj := (closedRank_kw_bounds_in_vRank oH cH (oH.mem_trans hκH hj)).2.1
          exact htr_H _ hppj _ (KW_sub κ j _ hkw_j)
        · rw [ifSet_neg hjV]; exact hcl_H.1
      have hVset_sub : Vset ⊆ κ := kValid_sub κ κ w'
      have hVset_vH : Vset ∈ vRank H := htr_H _ hpk_vH _ (mem_pow.mpr hVset_sub)
      have hrel_om : IsOmegaKRelIn (vRank (succ H)) (vRank H) (omega V) κ v u := by
        refine ⟨w0, hw0_vH, hw0_fun, ?_, fun A hAv => (mem_kSum.mp hAv).1, ?_⟩
        · refine ⟨Vset, hVset_vH, hVset_sub, hval_u, fun j hjV => ?_⟩
          obtain ⟨hjκ, hw'j_kw⟩ := mem_kValid.mp hjV
          have happ_j : app w0 j = app w' j := by
            rw [app_graph dw0_b hjκ, ifSet_pos hjV]
          refine ⟨app w0 j, hw0_fun.app hjκ, hw0_fun.op_mem.mpr ⟨hjκ, rfl⟩, ?_⟩
          rw [happ_j]
          exact (isOmegaUltraIn_iff oH cH (oH.mem_trans hκH hjκ)).mpr
            ⟨ultra_of_mem_KW hw'j_kw,
             kw_omega_complete (oκ.mem hjκ) (oκ.mem_subset hjκ) hw'j_kw⟩
        · intro A _ hA_sub
          rw [show v = kSum κ u w' from rfl, mem_kSum]
          have hagree : ∀ j, j ∈ Vset → (j ∈ kPull κ w' A ↔ j ∈ kPull κ w0 A) := by
            intro j hjV
            have hjκ := (mem_kValid.mp hjV).1
            rw [mem_kPull, mem_kPull, app_graph dw0_b hjκ, ifSet_pos hjV]
          have hiff_u := (ultra_of_mem_KW hu_kw).iff_of_agree hval_u
            (kPull_sub κ w' A) (kPull_sub κ w0 A) hagree
          constructor
          · rintro ⟨_, hpull⟩
            have hp0_u : kPull κ w0 A ∈ u := hiff_u.mp hpull
            have hp0_vH : kPull κ w0 A ∈ vRank H :=
              htr_H _ hpk_vH _ (mem_pow.mpr (kPull_sub κ w0 A))
            refine ⟨kPull κ w0 A, hp0_vH, kPull_sub κ w0 A, hp0_u, fun j hjκ => ?_⟩
            rw [mem_kPull]
            constructor
            · rintro ⟨_, hcap_in⟩
              have hcap_vH : cap A j ∈ vRank H :=
                htr_H _ hpk_vH _ (mem_pow.mpr fun _ hz => hA_sub _ (mem_cap.mp hz).1)
              exact ⟨cap A j, hcap_vH, rfl, app w0 j, hw0_fun.app hjκ,
                hw0_fun.op_mem.mpr ⟨hjκ, rfl⟩, hcap_in⟩
            · rintro ⟨C, _, rfl, wj, _, hop, hCin⟩
              rw [(hw0_fun.op_mem.mp hop).2] at hCin
              exact ⟨hjκ, hCin⟩
          · rintro ⟨Pset, _, hP_sub, hP_u, hP_iff⟩
            have hP_eq : Pset = kPull κ w0 A := ext fun j => by
              constructor
              · intro hjP
                have hjκ := hP_sub j hjP
                obtain ⟨C, _, rfl, wj, _, hop, hCin⟩ := (hP_iff j hjκ).mp hjP
                rw [(hw0_fun.op_mem.mp hop).2] at hCin
                exact mem_kPull.mpr ⟨hjκ, hCin⟩
              · intro hjP
                obtain ⟨hjκ, hCin⟩ := mem_kPull.mp hjP
                have hcap_vH : cap A j ∈ vRank H :=
                  htr_H _ hpk_vH _ (mem_pow.mpr fun _ hz => hA_sub _ (mem_cap.mp hz).1)
                exact (hP_iff j hjκ).mpr ⟨cap A j, hcap_vH, rfl, app w0 j, hw0_fun.app hjκ,
                  hw0_fun.op_mem.mpr ⟨hjκ, rfl⟩, hCin⟩
            rw [hP_eq] at hP_u
            exact ⟨hA_sub, hiff_u.mpr hP_u⟩
      exact ⟨v, hv_C, hrel_om, hop_vδ⟩
  -- Pull back `HasOmegaKRankCertIn` across `ep : vRank (succ κ) ≺ vRank (succ H)`:
  have hM1_κ : SubTransSet (vRank (succ κ)) := subTransSet_vRank_succ162 oκ
  have hM1_H : SubTransSet (vRank (succ H)) := subTransSet_vRank_succ162 oH
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  let B_cut := sep κ (HasOmegaKRankCertIn (vRank (succ κ)) (vRank κ) (omega V) f_cut)
  have dB : D₁ (HasOmegaKRankCertIn (vRank (succ κ)) (vRank κ) (omega V) f_cut) := by
    unfold HasOmegaKRankCertIn IsOmegaKRankCertIn IsOmegaKRelIn IsOmegaUltraIn; definable
  have hB_sub : B_cut ⊆ κ := fun _ hi => ((mem_sep dB).mp hi).1
  have hB_M1 : B_cut ∈ vRank (succ κ) :=
    (mem_vRank_succ_iff oκ).mpr fun i hi => ord_mem_vRank oκ (hB_sub i hi)
  have hκ_M1 : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hvκ_M1 : vRank κ ∈ vRank (succ κ) := vRank_mem_vRank_succ oκ
  have hω_vκ : omega V ∈ vRank κ := ord_mem_vRank oκ cκ.omega_mem
  have hω_M1 : omega V ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) _ hω_vκ
  have hf_M1 : f_cut ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨ξ, hξ, rfl⟩ := hf_fun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit
      (ord_mem_vRank oκ hξ) (ord_mem_vRank oκ (hf_fun.app hξ))
  have hp_vκ : app p (vRank κ) = vRank H := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hMκ hMH ep hκ_M1 hvκ_M1).mp
      ((isVRankM_iff hMκ oκ hκ_M1 hvκ_M1).mpr rfl)
    rw [hpκ] at h1
    exact (isVRankM_iff hMH oH (hpκ ▸ ep.1.app hκ_M1) (ep.1.app hvκ_M1)).mp h1
  have hp_ω : app p (omega V) = omega V := hp_fix (omega V) hω_vκ
  have hpf_fun : IsFun (app p f_cut) H H := by
    have h1 := (UP.emb3 (p := fun _ g a b => IsFun g a b)
      (UP.isFun subTr_tr162 UT.last.old.old UT.last.old .last)
      hM1_κ hM1_H ep hf_M1 hκ_M1 hκ_M1).mp hf_fun
    rwa [hpκ] at h1
  have hop_κγ : op κ γ ∈ app p f_cut := hpf_fun.op_mem.mpr ⟨hκH, hpf_eval.symm⟩
  have hHas_top :
      HasOmegaKRankCertIn (vRank (succ H)) (vRank H) (omega V) (app p f_cut) κ :=
    ⟨γ, hγ_vH, hop_κγ, W_star, hW_vH, C_star, hC_vH, π_star, hπ_vH, hCert_top⟩
  have hspec_κ : ∀ i, i ∈ κ →
      (i ∈ B_cut ↔ HasOmegaKRankCertIn (vRank (succ κ)) (vRank κ) (omega V) f_cut i) :=
    fun i hi => ⟨fun h => ((mem_sep dB).mp h).2, fun h => (mem_sep dB).mpr ⟨hi, h⟩⟩
  have hspec_H : ∀ i, i ∈ H →
      (i ∈ app p B_cut ↔
        HasOmegaKRankCertIn (vRank (succ H)) (vRank H) (omega V) (app p f_cut) i) := by
    have h1 := (UP.emb5_st162
      (p := fun M₁ B k V₀ ω₀ fc => ∀ i, i ∈ k → (i ∈ B ↔ HasOmegaKRankCertIn M₁ V₀ ω₀ fc i))
      (UP.ball subTr_tr162 UT.last.old.old.old
        (.iff (.mem .last UT.last.old.old.old.old.old)
          (UP.hasOmegaKRankCertIn UT.last.old.old.old UT.last.old.old UT.last.old .last)))
      hM1_κ hM1_H ep hB_M1 hκ_M1 hvκ_M1 hω_M1 hf_M1).mp hspec_κ
    rwa [hpκ, hp_vκ, hp_ω] at h1
  exact mem_trace.mpr ⟨hB_sub, (hspec_H κ hκH).mpr hHas_top⟩

/-- **First-Order `ZF` Theorem 1(2) — Sharp Localized `WO(V_{κ+1})` Form
    (`oneExtendible_wo_vRankSucc_first_step_ge_theta_vRank`):**
    Under any 1-extendible witness `(κ, H, p)` and localized **`WellOrderable (vRank (succ κ))`
    (`WO(V_{κ+1})`)** alone (zero `WO(V_H)`, zero global `ZFC`, zero external `DC_ω`),
    **already at step `n = 1`**, `β₁ = app (oneExtSeed κ p) (succ ∅) = app (kRank κ κ) (trace p κ κ)`
    dominates every ordinal `γ < Θ(V_κ)`:
    `∀ Z₀ ⊆ vRank κ, ∀ γ, Ord γ → ∀ f₀, Onto f₀ Z₀ γ → γ ∈ app (kRank κ κ) (trace p κ κ)`
    (and `γ ∈ app (oneExtSeed κ p) (succ ∅)`)! -/
theorem oneExtendible_wo_vRankSucc_first_step_ge_theta_vRank {κ H p Z₀ f₀ γ : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hWO1 : WellOrderable (vRank (succ κ)))
    (hZ₀ : Z₀ ⊆ vRank κ) (oγ : Ord γ) (honto : Onto f₀ Z₀ γ) :
    γ ∈ app (kRank κ κ) (trace p κ κ) ∧ γ ∈ app (oneExtSeed κ p) (succ ∅) := by
  obtain ⟨hpκ, hκH, hp_fix, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hWO0 : WellOrderable (vRank κ) :=
    wellOrderable_mono (vRank_mono_mem oκ.succ (self_mem_succ κ)) hWO1
  have ⟨θ₀, W₀, oθ₀, hW₀⟩ := hWO0
  have hM1_κ : SubTransSet (vRank (succ κ)) := subTransSet_vRank_succ162 oκ
  have hM1_H : SubTransSet (vRank (succ H)) := subTransSet_vRank_succ162 oH
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  let R := pwoRel κ Z₀ f₀
  let f_cut := cutRankFun κ Z₀ R
  obtain ⟨hf_fun, hpf_eval⟩ := oneExtendible_cutRankFun_push_eval oκ oH ep cp hZ₀ oγ honto
  let B_cut := sep κ (HasOmegaKRankCertIn (vRank (succ κ)) (vRank κ) (omega V) f_cut)
  have dB : D₁ (HasOmegaKRankCertIn (vRank (succ κ)) (vRank κ) (omega V) f_cut) := by
    unfold HasOmegaKRankCertIn IsOmegaKRankCertIn IsOmegaKRelIn IsOmegaUltraIn; definable
  have hB_D0 : B_cut ∈ trace p κ κ :=
    oneExtendible_cutRank_cert_trace_mem oκ oH ep cp hZ₀ oγ honto
  have hB_sub : B_cut ⊆ κ := fun _ hi => ((mem_sep dB).mp hi).1
  -- Canonical `W₀`-least witness selection `(W_i, C_i, π_i) ∈ vRank κ` for each `i ∈ B_cut`:
  let isPack : V → V → Prop := fun i z =>
    ∃ Wi, Wi ∈ vRank κ ∧ ∃ Ci, Ci ∈ vRank κ ∧ ∃ πi, πi ∈ vRank κ ∧
      z = op Wi (op Ci πi) ∧
      IsOmegaKRankCertIn (vRank (succ κ)) (vRank κ) (omega V) i (app f_cut i) Wi Ci πi
  have dPack : ∀ i, D₁ (isPack i) := fun _ => by
    unfold isPack IsOmegaKRankCertIn IsOmegaKRelIn IsOmegaUltraIn; definable
  let Cand : V → V := fun i => sep (vRank κ) (isPack i)
  have hdIdx : T₁ (leastIdx W₀ θ₀) := by unfold leastIdx; definable
  let pickZ : V → V := fun i => app W₀ (first (repl (Cand i) (leastIdx W₀ θ₀)))
  have hpickZ_spec : ∀ i, i ∈ B_cut →
      pickZ i ∈ vRank κ ∧ isPack i (pickZ i) := by
    intro i hiB
    obtain ⟨hiκ, α, _, hop_iα, Wi, hWi, Ci, hCi, πi, hπi, hcert⟩ := (mem_sep dB).mp hiB
    have hα_eq : α = app f_cut i := (hf_fun.op_mem.mp hop_iα).2
    rw [hα_eq] at hcert
    have hz_vκ : op Wi (op Ci πi) ∈ vRank κ :=
      vRank_limit_op oκ cκ.omega_mem cκ.limit hWi
        (vRank_limit_op oκ cκ.omega_mem cκ.limit hCi hπi)
    have hz_cand : op Wi (op Ci πi) ∈ Cand i :=
      (mem_sep (dPack i)).mpr ⟨hz_vκ, Wi, hWi, Ci, hCi, πi, hπi, rfl, hcert⟩
    have hCand_sub : Cand i ⊆ vRank κ := fun _ hz => ((mem_sep (dPack i)).mp hz).1
    have hidx_ne : repl (Cand i) (leastIdx W₀ θ₀) ≠ (∅ : V) :=
      neEmpty_of_mem ((mem_repl hdIdx).mpr ⟨op Wi (op Ci πi), hz_cand, rfl⟩)
    have hidx_sub : repl (Cand i) (leastIdx W₀ θ₀) ⊆ θ₀ := by
      intro ζ hζ
      obtain ⟨z, hz, rfl⟩ := (mem_repl hdIdx).mp hζ
      exact (leastIdx_mem_and_app oθ₀ hW₀ (hCand_sub z hz)).1
    have hf_in := first_mem oθ₀ hidx_sub hidx_ne
    obtain ⟨z_m, hzm_C, hmin_eq⟩ := (mem_repl hdIdx).mp hf_in
    dsimp only [pickZ]
    rw [hmin_eq, (leastIdx_mem_and_app oθ₀ hW₀ (hCand_sub z_m hzm_C)).2]
    exact (mem_sep (dPack i)).mp hzm_C
  let fstOp : V → V := fun z => desc (fun a => ∃ b, z = op a b)
  let sndOp : V → V := fun z => desc (fun b => ∃ a, z = op a b)
  have hfst_eq : ∀ a b : V, fstOp (op a b) = a := fun a b =>
    desc_eq ⟨b, rfl⟩ fun a' ⟨_, heq⟩ => (op_inj heq.symm).1
  have hsnd_eq : ∀ a b : V, sndOp (op a b) = b := fun a b =>
    desc_eq ⟨a, rfl⟩ fun b' ⟨_, heq⟩ => (op_inj heq.symm).2
  let wFam := graph κ (fun i => ifSet (i ∈ B_cut) (fstOp (pickZ i)) (∅ : V))
  let packFam := graph κ (fun i =>
    ifSet (i ∈ B_cut) (pickZ i) (op (∅ : V) (op (∅ : V) (∅ : V))))
  have dw_b : T₁ (fun i => ifSet (i ∈ B_cut) (fstOp (pickZ i)) (∅ : V)) := by
    unfold B_cut fstOp pickZ Cand isPack leastIdx f_cut R cutRankFun cutOtp ltPwo pwoRel
      HasOmegaKRankCertIn IsOmegaKRankCertIn IsOmegaKRelIn IsOmegaUltraIn; definable
  have dpack_b : T₁ (fun i =>
      ifSet (i ∈ B_cut) (pickZ i) (op (∅ : V) (op (∅ : V) (∅ : V)))) := by
    unfold B_cut pickZ Cand isPack leastIdx f_cut R cutRankFun cutOtp ltPwo pwoRel
      HasOmegaKRankCertIn IsOmegaKRankCertIn IsOmegaKRelIn IsOmegaUltraIn; definable
  have hcl_κ := vRank_limit_closed oκ cκ.omega_mem cκ.limit
  have h000_vκ : op (∅ : V) (op (∅ : V) (∅ : V)) ∈ vRank κ :=
    vRank_limit_op oκ cκ.omega_mem cκ.limit hcl_κ.1
      (vRank_limit_op oκ cκ.omega_mem cκ.limit hcl_κ.1 hcl_κ.1)
  have hwFam_fun : IsFun wFam κ (vRank κ) := by
    refine isFun_graph dw_b fun i _ => ?_
    by_cases hiB : i ∈ B_cut
    · rw [ifSet_pos hiB]
      obtain ⟨_, Wi, hWi, Ci, _, πi, _, hzeq, _⟩ := hpickZ_spec i hiB
      rw [hzeq, hfst_eq]; exact hWi
    · rw [ifSet_neg hiB]; exact hcl_κ.1
  have hpack_fun : IsFun packFam κ (vRank κ) := by
    refine isFun_graph dpack_b fun i _ => ?_
    by_cases hiB : i ∈ B_cut
    · rw [ifSet_pos hiB]; exact (hpickZ_spec i hiB).1
    · rw [ifSet_neg hiB]; exact h000_vκ
  have hwFam_M1 : wFam ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨i, hi, rfl⟩ := hwFam_fun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit (ord_mem_vRank oκ hi) (hwFam_fun.app hi)
  have hpack_M1 : packFam ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨i, hi, rfl⟩ := hpack_fun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit (ord_mem_vRank oκ hi) (hpack_fun.app hi)
  -- 1. `kValid κ κ wFam ∈ D₀ = trace p κ κ`:
  obtain ⟨htr_laws, hb0, _, hs_eq, hb_step, hs_kw, _, _⟩ := oneExtSeries_spec oκ oH ep cp
  have hD0_eq : app (oneExtSeries κ p) (∅ : V) = trace p κ κ := by
    rw [hs_eq ∅ empty_mem_omega, hb0]
  have hD0_kw : trace p κ κ ∈ KW κ κ := hD0_eq ▸ hs_kw ∅ empty_mem_omega
  have hu_D0 : Ultra κ (trace p κ κ) := ultra_of_mem_KW hD0_kw
  have hB_sub_valid : B_cut ⊆ kValid κ κ wFam := by
    intro i hiB
    have hiκ := hB_sub i hiB
    obtain ⟨_, Wi, hWi, Ci, _, πi, _, hzeq, hcert⟩ := hpickZ_spec i hiB
    have hw_eq : app wFam i = Wi := by
      rw [app_graph dw_b hiκ, ifSet_pos hiB, hzeq, hfst_eq]
    have hWi_om : IsOmegaUltraIn (vRank (succ κ)) (vRank κ) (omega V) i Wi :=
      (hcert.2.2.2.1 Wi hcert.2.2.1).2
    have hWi_uo := (isOmegaUltraIn_iff oκ cκ hiκ).mp hWi_om
    have hWi_kw : Wi ∈ KW κ i :=
      (mem_KW_lower_iff_ultra_omegaComplete oκ oH ep cp hWO0 hiκ).mpr hWi_uo
    exact mem_kValid.mpr ⟨hiκ, hw_eq ▸ hWi_kw⟩
  have hvalid_D0 : kValid κ κ wFam ∈ trace p κ κ :=
    hu_D0.mono hB_D0 hB_sub_valid (kValid_sub κ κ wFam)
  -- 2. Identify `E := app (app p wFam) κ = kSum κ (trace p κ κ) wFam`:
  have hκ_M1 : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hvκ_M1 : vRank κ ∈ vRank (succ κ) := vRank_mem_vRank_succ oκ
  have hω_M1 : omega V ∈ vRank (succ κ) :=
    vRank_mono_mem oκ.succ (self_mem_succ κ) _ (ord_mem_vRank oκ cκ.omega_mem)
  have hf_M1 : f_cut ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨ξ, hξ, rfl⟩ := hf_fun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit
      (ord_mem_vRank oκ hξ) (ord_mem_vRank oκ (hf_fun.app hξ))
  have hB_M1 : B_cut ∈ vRank (succ κ) :=
    (mem_vRank_succ_iff oκ).mpr fun i hi => ord_mem_vRank oκ (hB_sub i hi)
  have hp_vκ : app p (vRank κ) = vRank H := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hMκ hMH ep hκ_M1 hvκ_M1).mp
      ((isVRankM_iff hMκ oκ hκ_M1 hvκ_M1).mpr rfl)
    rw [hpκ] at h1
    exact (isVRankM_iff hMH oH (hpκ ▸ ep.1.app hκ_M1) (ep.1.app hvκ_M1)).mp h1
  have hp_ω : app p (omega V) = omega V := hp_fix (omega V) (ord_mem_vRank oκ cκ.omega_mem)
  have hpw_fun : IsFun (app p wFam) H (vRank H) := by
    have h1 := (UP.emb3 (p := fun _ g a b => IsFun g a b)
      (UP.isFun subTr_tr162 UT.last.old.old UT.last.old .last)
      hM1_κ hM1_H ep hwFam_M1 hκ_M1 hvκ_M1).mp hwFam_fun
    rwa [hpκ, hp_vκ] at h1
  have hppack_fun : IsFun (app p packFam) H (vRank H) := by
    have h1 := (UP.emb3 (p := fun _ g a b => IsFun g a b)
      (UP.isFun subTr_tr162 UT.last.old.old UT.last.old .last)
      hM1_κ hM1_H ep hpack_M1 hκ_M1 hvκ_M1).mp hpack_fun
    rwa [hpκ, hp_vκ] at h1
  have hpf_fun : IsFun (app p f_cut) H H := by
    have h1 := (UP.emb3 (p := fun _ g a b => IsFun g a b)
      (UP.isFun subTr_tr162 UT.last.old.old UT.last.old .last)
      hM1_κ hM1_H ep hf_M1 hκ_M1 hκ_M1).mp hf_fun
    rwa [hpκ] at h1
  -- Push certificate family to coordinate `κ ∈ app p B_cut`:
  have hκ_in_pB : κ ∈ app p B_cut := (mem_trace.mp hB_D0).2
  have hfam_κ : ∀ i, i ∈ B_cut →
      ∀ α, α ∈ vRank κ → op i α ∈ f_cut →
      ∀ Wi, Wi ∈ vRank κ → op i Wi ∈ wFam →
      ∀ z, z ∈ vRank κ → op i z ∈ packFam →
        ∃ Ci, Ci ∈ vRank κ ∧ ∃ πi, πi ∈ vRank κ ∧
          z = op Wi (op Ci πi) ∧
          IsOmegaKRankCertIn (vRank (succ κ)) (vRank κ) (omega V) i α Wi Ci πi := by
    intro i hiB α _ hop_α Wi _ hop_W z _ hop_z
    have hiκ := hB_sub i hiB
    have hα_eq : α = app f_cut i := (hf_fun.op_mem.mp hop_α).2
    have hW_eq : Wi = app wFam i := (hwFam_fun.op_mem.mp hop_W).2
    have hz_eq : z = app packFam i := (hpack_fun.op_mem.mp hop_z).2
    obtain ⟨_, Wi', hWi', Ci, hCi, πi, hπi, hpick_eq, hcert⟩ := hpickZ_spec i hiB
    have hw_val : app wFam i = Wi' := by
      rw [app_graph dw_b hiκ, ifSet_pos hiB, hpick_eq, hfst_eq]
    have hp_val : app packFam i = pickZ i := by
      rw [app_graph dpack_b hiκ, ifSet_pos hiB]
    rw [hα_eq, hW_eq, hw_val, hz_eq, hp_val]
    exact ⟨Ci, hCi, πi, hπi, hpick_eq, hcert⟩
  have hfam_H := (UP.emb6_st162
    (p := fun M₁ B V₀ ω₀ fc wf pf =>
      ∀ i, i ∈ B →
        ∀ α, α ∈ V₀ → op i α ∈ fc →
        ∀ Wi, Wi ∈ V₀ → op i Wi ∈ wf →
        ∀ z, z ∈ V₀ → op i z ∈ pf →
          ∃ Ci, Ci ∈ V₀ ∧ ∃ πi, πi ∈ V₀ ∧
            (∃ w, w ∈ M₁ ∧ w = op Ci πi ∧ z = op Wi w) ∧
            IsOmegaKRankCertIn M₁ V₀ ω₀ i α Wi Ci πi)
    (UP.ball subTr_tr162 UT.last.old.old.old.old.old
      (UP.ball subTr_tr162 UT.last.old.old.old.old.old
        (.imp (UP.opMem subTr_tr162 UT.last.old .last UT.last.old.old.old.old)
          (UP.ball subTr_tr162 UT.last.old.old.old.old.old.old
            (.imp (UP.opMem subTr_tr162 UT.last.old.old .last UT.last.old.old.old.old)
              (UP.ball subTr_tr162 UT.last.old.old.old.old.old.old.old
                (.imp (UP.opMem subTr_tr162 UT.last.old.old.old .last UT.last.old.old.old.old)
                  (UP.bex subTr_tr162 UT.last.old.old.old.old.old.old.old.old
                    (UP.bex subTr_tr162 UT.last.old.old.old.old.old.old.old.old.old
                      (.and
                        (.ex (.and (UP.isOp subTr_tr162 UT.last.old.old UT.last.old .last)
                          (UP.isOp subTr_tr162 UT.last.old.old.old.old .last UT.last.old.old.old)))
                        (UP.isOmegaKRankCertIn
                          UT.last.old.old.old.old.old.old.old.old.old.old
                          UT.last.old.old.old.old.old.old.old.old.old
                          UT.last.old.old.old.old.old
                          UT.last.old.old.old.old
                          UT.last.old.old.old
                          UT.last.old .last)))))))))))
    hM1_κ hM1_H ep hB_M1 hvκ_M1 hω_M1 hf_M1 hwFam_M1 hpack_M1).mp
    (by
      intro i hiB α hα hop1 Wi hWi hop2 z hz hop3
      obtain ⟨Ci, hCi, πi, hπi, heq_z, hcert⟩ := hfam_κ i hiB α hα hop1 Wi hWi hop2 z hz hop3
      have hop_Cπ_M1 : op Ci πi ∈ vRank (succ κ) :=
        vRank_mono_mem oκ.succ (self_mem_succ κ) _
          (vRank_limit_op oκ cκ.omega_mem cκ.limit hCi hπi)
      exact ⟨Ci, hCi, πi, hπi, ⟨op Ci πi, hop_Cπ_M1, rfl, heq_z⟩, hcert⟩)
  rw [hp_vκ, hp_ω] at hfam_H
  let E := app (app p wFam) κ
  have hE_vH : E ∈ vRank H := hpw_fun.app hκH
  have hγ_vH : γ ∈ vRank H := ord_mem_vRank oH (hpf_eval ▸ hpf_fun.app hκH)
  obtain ⟨C_top, _, π_top, _, _, hCert_E⟩ :=
    hfam_H κ hκ_in_pB γ hγ_vH (hpf_fun.op_mem.mpr ⟨hκH, hpf_eval.symm⟩)
      E hE_vH (hpw_fun.op_mem.mpr ⟨hκH, rfl⟩)
      (app (app p packFam) κ) (hppack_fun.app hκH) (hppack_fun.op_mem.mpr ⟨hκH, rfl⟩)
  -- Verify `E = kSum κ (trace p κ κ) wFam`:
  have hE_eq_kSum : E = kSum κ (trace p κ κ) wFam := by
    have hE_om : IsOmegaUltraIn (vRank (succ H)) (vRank H) (omega V) κ E :=
      (hCert_E.2.2.2.1 E hCert_E.2.2.1).2
    have hE_sub : ∀ A, A ∈ E → A ⊆ κ := hE_om.1
    apply ext; intro A
    rw [mem_kSum]
    constructor
    · intro hAE
      have hA_sub : A ⊆ κ := hE_sub A hAE
      have hA_M1 : A ∈ vRank (succ κ) :=
        (mem_vRank_succ_iff oκ).mpr fun x hx => ord_mem_vRank oκ (hA_sub x hx)
      let P := kPull κ wFam A
      have hP_sub : P ⊆ κ := kPull_sub κ wFam A
      have hP_M1 : P ∈ vRank (succ κ) :=
        (mem_vRank_succ_iff oκ).mpr fun i hi => ord_mem_vRank oκ (hP_sub i hi)
      have hpull_κ : ∀ i, i ∈ κ →
          (i ∈ P ↔ ∃ C, C ∈ vRank κ ∧ C = cap A i ∧
            ∃ wi, wi ∈ vRank κ ∧ op i wi ∈ wFam ∧ C ∈ wi) := by
        intro i hiκ
        rw [show P = kPull κ wFam A from rfl, mem_kPull]
        constructor
        · rintro ⟨_, hCin⟩
          have hC_vκ : cap A i ∈ vRank κ :=
            trans_vRank oκ _ ((closedRank_kw_bounds_in_vRank oκ cκ hiκ).1) _
              (mem_pow.mpr fun _ hz => (mem_cap.mp hz).2)
          exact ⟨cap A i, hC_vκ, rfl, app wFam i, hwFam_fun.app hiκ,
            hwFam_fun.op_mem.mpr ⟨hiκ, rfl⟩, hCin⟩
        · rintro ⟨C, _, rfl, wi, _, hop, hCin⟩
          rw [(hwFam_fun.op_mem.mp hop).2] at hCin
          exact ⟨hiκ, hCin⟩
      have hpull_H := (UP.emb5_st162
        (p := fun _ k V₀ A' P' wf =>
          ∀ i, i ∈ k → (i ∈ P' ↔ ∃ C, C ∈ V₀ ∧ C = cap A' i ∧
            ∃ wi, wi ∈ V₀ ∧ op i wi ∈ wf ∧ C ∈ wi))
        (UP.ball subTr_tr162 UT.last.old.old.old.old
          (.iff (.mem .last UT.last.old.old)
            (UP.bex subTr_tr162 UT.last.old.old.old.old
              (.and (UP.isCap subTr_tr162 UT.last.old.old.old.old UT.last.old .last)
                (UP.bex subTr_tr162 UT.last.old.old.old.old.old
                  (.and (UP.opMem subTr_tr162 UT.last.old.old .last UT.last.old.old.old)
                    (.mem UT.last.old .last)))))))
        hM1_κ hM1_H ep hκ_M1 hvκ_M1 hA_M1 hP_M1 hwFam_M1).mp hpull_κ
      rw [hpκ, hp_vκ] at hpull_H
      have hcap_pA : cap (app p A) κ = A := ext fun x => by
        rw [mem_cap]
        constructor
        · rintro ⟨hxpA, hxκ⟩
          have hx_M1 : x ∈ vRank (succ κ) :=
            vRank_mono_mem oκ.succ (self_mem_succ κ) _ (ord_mem_vRank oκ hxκ)
          have hpx : app p x = x := cp.2.2 x hxκ
          exact (ep.preserves hx_M1 hA_M1).mpr (hpx.symm ▸ hxpA)
        · intro hxA
          have hxκ : x ∈ κ := hA_sub x hxA
          have hx_M1 : x ∈ vRank (succ κ) :=
            vRank_mono_mem oκ.succ (self_mem_succ κ) _ (ord_mem_vRank oκ hxκ)
          have hpx : app p x = x := cp.2.2 x hxκ
          exact ⟨hpx ▸ (ep.preserves hx_M1 hA_M1).mp hxA, hxκ⟩
      have hA_vH : A ∈ vRank H :=
        trans_vRank oH _ ((closedRank_kw_bounds_in_vRank oH cH hκH).1) _ (mem_pow.mpr hA_sub)
      have hκ_in_pP : κ ∈ app p P := (hpull_H κ hκH).mpr
        ⟨A, hA_vH, hcap_pA.symm, E, hE_vH, hpw_fun.op_mem.mpr ⟨hκH, rfl⟩, hAE⟩
      exact ⟨hA_sub, mem_trace.mpr ⟨hP_sub, hκ_in_pP⟩⟩
    · rintro ⟨hA_sub, hP_D0⟩
      have hA_M1 : A ∈ vRank (succ κ) :=
        (mem_vRank_succ_iff oκ).mpr fun x hx => ord_mem_vRank oκ (hA_sub x hx)
      let P := kPull κ wFam A
      have hP_sub : P ⊆ κ := kPull_sub κ wFam A
      have hP_M1 : P ∈ vRank (succ κ) :=
        (mem_vRank_succ_iff oκ).mpr fun i hi => ord_mem_vRank oκ (hP_sub i hi)
      have hpull_κ : ∀ i, i ∈ κ →
          (i ∈ P ↔ ∃ C, C ∈ vRank κ ∧ C = cap A i ∧
            ∃ wi, wi ∈ vRank κ ∧ op i wi ∈ wFam ∧ C ∈ wi) := by
        intro i hiκ
        rw [show P = kPull κ wFam A from rfl, mem_kPull]
        constructor
        · rintro ⟨_, hCin⟩
          have hC_vκ : cap A i ∈ vRank κ :=
            trans_vRank oκ _ ((closedRank_kw_bounds_in_vRank oκ cκ hiκ).1) _
              (mem_pow.mpr fun _ hz => (mem_cap.mp hz).2)
          exact ⟨cap A i, hC_vκ, rfl, app wFam i, hwFam_fun.app hiκ,
            hwFam_fun.op_mem.mpr ⟨hiκ, rfl⟩, hCin⟩
        · rintro ⟨C, _, rfl, wi, _, hop, hCin⟩
          rw [(hwFam_fun.op_mem.mp hop).2] at hCin
          exact ⟨hiκ, hCin⟩
      have hpull_H := (UP.emb5_st162
        (p := fun _ k V₀ A' P' wf =>
          ∀ i, i ∈ k → (i ∈ P' ↔ ∃ C, C ∈ V₀ ∧ C = cap A' i ∧
            ∃ wi, wi ∈ V₀ ∧ op i wi ∈ wf ∧ C ∈ wi))
        (UP.ball subTr_tr162 UT.last.old.old.old.old
          (.iff (.mem .last UT.last.old.old)
            (UP.bex subTr_tr162 UT.last.old.old.old.old
              (.and (UP.isCap subTr_tr162 UT.last.old.old.old.old UT.last.old .last)
                (UP.bex subTr_tr162 UT.last.old.old.old.old.old
                  (.and (UP.opMem subTr_tr162 UT.last.old.old .last UT.last.old.old.old)
                    (.mem UT.last.old .last)))))))
        hM1_κ hM1_H ep hκ_M1 hvκ_M1 hA_M1 hP_M1 hwFam_M1).mp hpull_κ
      rw [hpκ, hp_vκ] at hpull_H
      have hcap_pA : cap (app p A) κ = A := ext fun x => by
        rw [mem_cap]
        constructor
        · rintro ⟨hxpA, hxκ⟩
          have hx_M1 : x ∈ vRank (succ κ) :=
            vRank_mono_mem oκ.succ (self_mem_succ κ) _ (ord_mem_vRank oκ hxκ)
          have hpx : app p x = x := cp.2.2 x hxκ
          exact (ep.preserves hx_M1 hA_M1).mpr (hpx.symm ▸ hxpA)
        · intro hxA
          have hxκ : x ∈ κ := hA_sub x hxA
          have hx_M1 : x ∈ vRank (succ κ) :=
            vRank_mono_mem oκ.succ (self_mem_succ κ) _ (ord_mem_vRank oκ hxκ)
          have hpx : app p x = x := cp.2.2 x hxκ
          exact ⟨hpx ▸ (ep.preserves hx_M1 hA_M1).mp hxA, hxκ⟩
      obtain ⟨C, _, hCeq, wi, _, hop_w, hCin⟩ := (hpull_H κ hκH).mp (mem_trace.mp hP_D0).2
      rw [hCeq, hcap_pA] at hCin
      rwa [(hpw_fun.op_mem.mp hop_w).2] at hCin
  -- 3. Soundness of `(E, C_top, π_top)` using `WO(V_{κ+1})` (`mem_KW_diag_iff_ultra_omegaComplete`):
  have hwf_κ : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf oκ
  have hC_top_kw : ∀ u, u ∈ C_top → u ∈ KW κ κ := by
    intro u huC
    have huom := (isOmegaUltraIn_iff oH cH hκH).mp (hCert_E.2.2.2.1 u huC).2
    exact (mem_KW_diag_iff_ultra_omegaComplete oκ cκ hWO1).mpr huom
  have hKRel_sound : ∀ v u, u ∈ C_top →
      IsOmegaKRelIn (vRank (succ H)) (vRank H) (omega V) κ v u → KRel κ κ v u := by
    intro v u huC ⟨w0, _, hw0_fun, ⟨Vset, _, hV_sub, hV_u, hV_valid⟩, hv_sub, hv_iff⟩
    have hV_sub_kv : Vset ⊆ kValid κ κ w0 := by
      intro j hjV
      have hjκ := hV_sub j hjV
      obtain ⟨wj, _, hop_j, hwj_om⟩ := hV_valid j hjV
      rw [(hw0_fun.op_mem.mp hop_j).2] at hwj_om
      have hwj_uo := (isOmegaUltraIn_iff oH cH (oH.mem_trans hκH hjκ)).mp hwj_om
      have hwj_kw := (mem_KW_lower_iff_ultra_omegaComplete oκ oH ep cp hWO0 hjκ).mpr hwj_uo
      exact mem_kValid.mpr ⟨hjκ, hwj_kw⟩
    have hu_u : Ultra κ u := ultra_of_mem_KW (hC_top_kw u huC)
    refine ⟨w0, hu_u.mono hV_u hV_sub_kv (kValid_sub κ κ w0), ext fun A => ?_⟩
    rw [mem_kSum]
    have hpk_vH := (closedRank_kw_bounds_in_vRank oH cH hκH).1
    constructor
    · intro hAv
      have hA_sub : A ⊆ κ := hv_sub A hAv
      have hA_vH : A ∈ vRank H := trans_vRank oH _ hpk_vH _ (mem_pow.mpr hA_sub)
      obtain ⟨Pset, _, hP_sub, hP_u, hP_iff⟩ := (hv_iff A hA_vH hA_sub).mp hAv
      have hP_eq : Pset = kPull κ w0 A := ext fun j => by
        constructor
        · intro hjP
          have hjκ := hP_sub j hjP
          obtain ⟨C, _, rfl, wj, _, hop, hCin⟩ := (hP_iff j hjκ).mp hjP
          rw [(hw0_fun.op_mem.mp hop).2] at hCin
          exact mem_kPull.mpr ⟨hjκ, hCin⟩
        · intro hjP
          obtain ⟨hjκ, hCin⟩ := mem_kPull.mp hjP
          have hC_vH : cap A j ∈ vRank H :=
            trans_vRank oH _ hpk_vH _ (mem_pow.mpr fun _ hz => hA_sub _ (mem_cap.mp hz).1)
          exact (hP_iff j hjκ).mpr ⟨cap A j, hC_vH, rfl, app w0 j, hw0_fun.app hjκ,
            hw0_fun.op_mem.mpr ⟨hjκ, rfl⟩, hCin⟩
      rw [hP_eq] at hP_u
      exact ⟨hA_sub, hP_u⟩
    · rintro ⟨hA_sub, hpull_u⟩
      have hA_vH : A ∈ vRank H := trans_vRank oH _ hpk_vH _ (mem_pow.mpr hA_sub)
      have hp_vH : kPull κ w0 A ∈ vRank H :=
        trans_vRank oH _ hpk_vH _ (mem_pow.mpr (kPull_sub κ w0 A))
      refine (hv_iff A hA_vH hA_sub).mpr ⟨kPull κ w0 A, hp_vH, kPull_sub κ w0 A, hpull_u, ?_⟩
      intro j hjκ
      rw [mem_kPull]
      constructor
      · rintro ⟨_, hCin⟩
        have hC_vH : cap A j ∈ vRank H :=
          trans_vRank oH _ hpk_vH _ (mem_pow.mpr fun _ hz => hA_sub _ (mem_cap.mp hz).1)
        exact ⟨cap A j, hC_vH, rfl, app w0 j, hw0_fun.app hjκ,
          hw0_fun.op_mem.mpr ⟨hjκ, rfl⟩, hCin⟩
      · rintro ⟨C, _, rfl, wj, _, hop, hCin⟩
        rw [(hw0_fun.op_mem.mp hop).2] at hCin
        exact ⟨hjκ, hCin⟩
  have hsound : ∀ u, u ∈ KW κ κ →
      (u ∈ C_top → ∀ β, β ∈ vRank H → op u β ∈ π_top → β ⊆ app (kRank κ κ) u) := by
    refine hwf_κ.induction
      (fun u => u ∈ C_top → ∀ β, β ∈ vRank H → op u β ∈ π_top → β ⊆ app (kRank κ κ) u)
      (by definable) ?_
    intro u hu_kw ih huC β hβ_vH hop_uβ δ hδβ
    obtain ⟨v, hvC, hrel_om, hop_vδ⟩ :=
      hCert_E.2.2.2.2.2.2.2 u huC β hβ_vH hop_uβ δ hδβ
    have hv_kw : v ∈ KW κ κ := hC_top_kw v hvC
    have hrel_vu : KRel κ κ v u := hKRel_sound v u huC hrel_om
    have hδ_vH : δ ∈ vRank H := trans_vRank oH _ hβ_vH _ hδβ
    have hδ_sub : δ ⊆ app (kRank κ κ) v := ih v hv_kw hrel_vu hvC δ hδ_vH hop_vδ
    have hrk_lt : app (kRank κ κ) v ∈ app (kRank κ κ) u := kRank_lt hwf_κ hv_kw hu_kw hrel_vu
    exact (hwf_κ.rankOrd (KRel_def κ κ) hu_kw).subset_mem
      (by
        rcases (hCert_E.2.2.2.2.1 u huC) with ⟨β', hβ'_vH, hβ'_le, hop'⟩
        have heq_β : β = β' := hCert_E.2.2.2.2.2.1 u huC β hβ_vH β' hβ'_vH hop_uβ hop'
        rw [heq_β] at hδβ
        rcases hβ'_le with hlt_γ | rfl
        · exact (oγ.mem hlt_γ).mem hδβ
        · exact oγ.mem hδβ)
      hrk_lt hδ_sub
  have hE_kw : E ∈ KW κ κ := hE_eq_kSum ▸ kSum_mem_KW oκ oκ (fun _ h => h) hD0_kw hvalid_D0
  have hγ_sub_E : γ ⊆ app (kRank κ κ) E :=
    hsound E hE_kw hCert_E.2.2.1 γ hγ_vH hCert_E.2.2.2.2.2.2.1
  have hKRel_ED0 : KRel κ κ E (trace p κ κ) := ⟨wFam, hvalid_D0, hE_eq_kSum⟩
  have hrkE_lt_D0 : app (kRank κ κ) E ∈ app (kRank κ κ) (trace p κ κ) :=
    kRank_lt hwf_κ hE_kw hD0_kw hKRel_ED0
  have hγ_in_D0 : γ ∈ app (kRank κ κ) (trace p κ κ) :=
    (hwf_κ.rankOrd (KRel_def κ κ) hD0_kw).subset_mem oγ hrkE_lt_D0 hγ_sub_E
  have hseed1_eq : app (oneExtSeed κ p) (succ (∅ : V)) = app (kRank κ κ) (trace p κ κ) := by
    rw [hb_step ∅ empty_mem_omega, hD0_eq]
  exact ⟨hγ_in_D0, hseed1_eq ▸ hγ_in_D0⟩

/-- **First-Order `ZF` Theorem 1(2) — Global `ZFC` Form
    (`zfc_oneExtendible_first_step_ge_theta_vRank`):**
    Under global Choice (`∀ X : V, WellOrderable X`), every 1-extendible witness `(κ, H, p)`
    satisfies `β₁ = app (oneExtSeed κ p) (succ ∅) ≥ Θ(V_κ)` already at step `n = 1`! -/
theorem zfc_oneExtendible_first_step_ge_theta_vRank {κ H p Z₀ f₀ γ : V}
    (hAC : ∀ X : V, WellOrderable X)
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hZ₀ : Z₀ ⊆ vRank κ) (oγ : Ord γ) (honto : Onto f₀ Z₀ γ) :
    γ ∈ app (kRank κ κ) (trace p κ κ) ∧ γ ∈ app (oneExtSeed κ p) (succ ∅) :=
  oneExtendible_wo_vRankSucc_first_step_ge_theta_vRank oκ oH ep cp
    (hAC (vRank (succ κ))) hZ₀ oγ honto

/-! ## 4. Pure-`ZF` `2-ext(κ)` Restriction & Downward Reflection to `D₀`-Measure-1 Many `i < κ` -/

/-- `TwoExtendible κ H p`: `p : V_{κ+2} ≺ V_{H+2}` with `crit(p) = κ`. -/
def TwoExtendible (κ H p : V) : Prop :=
  Ord κ ∧ Ord H ∧ ElemEmb (vRank (succ (succ κ))) (vRank (succ (succ H))) p ∧ CriticalAt p κ

private theorem elemEmb_preserves_submodel_sat162 {M₂ N₂ p X : V} {ι : Type}
    (hM₂ : TransSet M₂) (hN₂ : TransSet N₂)
    (ep : ElemEmb M₂ N₂ p) (φ : Formula ι)
    (hX : X ∈ M₂) (v : ι → V) (hv : ∀ a, v a ∈ X) :
    φ.sat X v ↔ φ.sat (app p X) (fun a => app p (v a)) := by
  have hunif : ∀ {α : Type} (θ : Formula α), ∃ χ : Formula (Option α),
      ∀ (W : V), TransSet W → ∀ (M₀ : V), M₀ ∈ W → ∀ (u : α → V), (∀ a, u a ∈ M₀) →
        (θ.sat M₀ u ↔ χ.sat W (extendEnv u M₀)) := by
    intro α θ
    induction θ with
    | mem a b => exact ⟨.mem (some a) (some b), fun _ _ _ _ _ _ => Iff.rfl⟩
    | eq a b => exact ⟨.eq (some a) (some b), fun _ _ _ _ _ _ => Iff.rfl⟩
    | neg a iha =>
      obtain ⟨χ, hχ⟩ := iha
      exact ⟨χ.neg, fun W hW M₀ hM₀ u hu => not_congr (hχ W hW M₀ hM₀ u hu)⟩
    | and a b iha ihb =>
      obtain ⟨χa, hχa⟩ := iha; obtain ⟨χb, hχb⟩ := ihb
      exact ⟨χa.and χb, fun W hW M₀ hM₀ u hu =>
        and_congr (hχa W hW M₀ hM₀ u hu) (hχb W hW M₀ hM₀ u hu)⟩
    | all a iha =>
      obtain ⟨χ, hχ⟩ := iha
      have hstep : ∀ {β : Type} (a' : Formula (Option β)) (χ' : Formula (Option (Option β)))
          (_hχ' : ∀ (W : V), TransSet W → ∀ (M₀ : V), M₀ ∈ W →
            ∀ (u : Option β → V), (∀ i, u i ∈ M₀) →
              (a'.sat M₀ u ↔ χ'.sat W (extendEnv u M₀))),
          ∃ ξ : Formula (Option β), ∀ (W : V), TransSet W → ∀ (M₀ : V), M₀ ∈ W →
            ∀ (u : β → V), (∀ i, u i ∈ M₀) →
              ((Formula.all a').sat M₀ u ↔ ξ.sat W (extendEnv u M₀)) := by
        intro β a' χ' hχ'
        let swap : Option (Option β) → Option (Option β) := fun o =>
          match o with
          | none => some none
          | some none => none
          | some (some i) => some (some i)
        refine ⟨Formula.all ((Formula.mem none (some none)).imp (χ'.mapVar swap)),
          fun W hW M₀ hM₀ u hu => ?_⟩
        simp only [Formula.sat, Formula.sat_imp, Formula.sat_mapVar]
        constructor
        · intro hall x _ hxM
          have hext : (fun o => extendEnv (extendEnv u M₀) x (swap o)) =
              extendEnv (extendEnv u x) M₀ := by
            funext o; cases o with | none => rfl | some o2 => cases o2 <;> rfl
          rw [hext]
          exact (hχ' W hW M₀ hM₀ (extendEnv u x)
            (fun o => match o with | none => hxM | some i => hu i)).mp (hall x hxM)
        · intro hall x hxM
          have hxW : x ∈ W := hW M₀ hM₀ x hxM
          have hext : (fun o => extendEnv (extendEnv u M₀) x (swap o)) =
              extendEnv (extendEnv u x) M₀ := by
            funext o; cases o with | none => rfl | some o2 => cases o2 <;> rfl
          have h1 := hall x hxW hxM
          rw [hext] at h1
          exact (hχ' W hW M₀ hM₀ (extendEnv u x)
            (fun o => match o with | none => hxM | some i => hu i)).mpr h1
      exact hstep a χ hχ
  obtain ⟨χ, hχ⟩ := hunif φ
  have hpX : app p X ∈ N₂ := ep.1.app hX
  have hpv : ∀ a, app p (v a) ∈ app p X :=
    fun a => (ep.preserves (hM₂ X hX _ (hv a)) hX).mp (hv a)
  have hL := hχ M₂ hM₂ X hX v hv
  have hR := hχ N₂ hN₂ (app p X) hpX (fun a => app p (v a)) hpv
  have henv_mem : ∀ o : Option ι, extendEnv v X o ∈ M₂
    | none => hX
    | some a => hM₂ X hX _ (hv a)
  have hmap : (fun o => app p (extendEnv v X o)) = extendEnv (fun a => app p (v a)) (app p X) := by
    funext o; cases o <;> rfl
  have hmid := ep.2 χ (extendEnv v X) henv_mem
  rw [hmap] at hmid
  exact hL.trans (hmid.trans hR.symm)

/-- **Pure-`ZF` Theorem (`twoExtendible_restr_oneExtendible`, Zero Choice!)**:
    Every `TwoExtendible κ H p` (`p : V_{κ+2} ≺ V_{H+2}`, `crit(p) = κ`) restricts via
    `p₀ := graph (vRank (succ κ)) (app p)` to a full `OneExtendible` witness
    `ElemEmb (vRank (succ κ)) (vRank (succ H)) p₀` with `CriticalAt p₀ κ`,
    `p₀ ∈ vRank (succ (succ (succ (succ H))))` (`V_{H+4}`), and `trace p κ κ = trace p₀ κ κ`! -/
theorem twoExtendible_restr_oneExtendible {κ H p : V}
    (h2 : TwoExtendible κ H p) :
    let p₀ := graph (vRank (succ κ)) (app p)
    app p (vRank (succ κ)) = vRank (succ H) ∧
    ElemEmb (vRank (succ κ)) (vRank (succ H)) p₀ ∧
    CriticalAt p₀ κ ∧
    p₀ ∈ vRank (succ (succ (succ (succ H)))) ∧
    trace p κ κ = trace p₀ κ κ := by
  obtain ⟨oκ, oH, ep, cp⟩ := h2
  let M₂ := vRank (succ (succ κ))
  let N₂ := vRank (succ (succ H))
  have hM₂_st : SubTransSet M₂ := subTransSet_vRank_succ162 oκ.succ
  have hN₂_st : SubTransSet N₂ := subTransSet_vRank_succ162 oH.succ
  have hv1κ_M₂ : vRank (succ κ) ∈ M₂ := vRank_mem_vRank_succ oκ.succ
  have hv1H_N₂ : vRank (succ H) ∈ N₂ := vRank_mem_vRank_succ oH.succ
  have htop_κ : ∀ Y, Y ∈ M₂ → Y ⊆ vRank (succ κ) :=
    fun _ hY => (mem_vRank_succ_iff oκ.succ).mp hY
  have htop_p : ∀ Y, Y ∈ N₂ → Y ⊆ app p (vRank (succ κ)) :=
    (UP.emb1 (p := fun M X => ∀ Y, Y ∈ M → Y ⊆ X)
      (.all (UT.sub subTr_tr162 .last UT.last.old))
      hM₂_st hN₂_st ep hv1κ_M₂).mp htop_κ
  have hp_v1 : app p (vRank (succ κ)) = vRank (succ H) := by
    have hsub1 : app p (vRank (succ κ)) ⊆ vRank (succ H) :=
      (mem_vRank_succ_iff oH.succ).mp (ep.1.app hv1κ_M₂)
    have hsub2 : vRank (succ H) ⊆ app p (vRank (succ κ)) := htop_p (vRank (succ H)) hv1H_N₂
    exact ext fun z => ⟨hsub1 z, hsub2 z⟩
  let p₀ := graph (vRank (succ κ)) (app p)
  have dp : T₁ (app p) := by definable
  have hp_map : ∀ x, x ∈ vRank (succ κ) → app p x ∈ vRank (succ H) := by
    intro x hx
    have h1 := (ep.preserves (hM₂_st.1 _ hv1κ_M₂ _ hx) hv1κ_M₂).mp hx
    rwa [hp_v1] at h1
  have hp₀_fun : IsFun p₀ (vRank (succ κ)) (vRank (succ H)) :=
    isFun_graph dp hp_map
  have ep₀ : ElemEmb (vRank (succ κ)) (vRank (succ H)) p₀ := by
    refine ⟨hp₀_fun, fun {ι} φ v hv => ?_⟩
    have h1 := elemEmb_preserves_submodel_sat162 hM₂_st.1 hN₂_st.1 ep φ hv1κ_M₂ v hv
    rw [hp_v1] at h1
    have hmap : (fun a => app p (v a)) = (fun a => app p₀ (v a)) := by
      funext a; exact (app_graph dp (hv a)).symm
    rwa [hmap] at h1
  have hκ_v1 : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have cp₀ : CriticalAt p₀ κ := by
    refine ⟨oκ, ?_, fun x hx => ?_⟩
    · rw [app_graph dp hκ_v1]; exact cp.2.1
    · rw [app_graph dp (ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hx))]
      exact cp.2.2 x hx
  obtain ⟨_, hκH, _, _, _⟩ := OneExtendible.props oκ oH ep₀ cp₀
  have hp₀_v4 : p₀ ∈ vRank (succ (succ (succ (succ H)))) := by
    rw [vRank_succ oH.succ.succ.succ, mem_pow]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (mem_graph dp).mp hz
    have hxv : x ∈ vRank H :=
      vRank_mono_sub oκ.succ oH (fun α hα => by
        rcases mem_succ.mp hα with h1 | rfl
        · exact oH.mem_trans hκH h1
        · exact hκH) x hx
    have hxv' : x ∈ vRank (succ H) := vRank_mono_mem oH.succ (self_mem_succ H) x hxv
    have hpx_v : app p x ∈ vRank (succ H) := hp_map x hx
    exact up_mem_vRank_succ162 oH.succ.succ
      (up_mem_vRank_succ162 oH.succ hxv' hxv')
      (up_mem_vRank_succ162 oH.succ hxv' hpx_v)
  have htr_eq : trace p κ κ = trace p₀ κ κ := ext fun A => by
    rw [mem_trace, mem_trace]
    refine and_congr_right fun hA => ?_
    have hA_v1 : A ∈ vRank (succ κ) :=
      (mem_vRank_succ_iff oκ).mpr fun x hx => ord_mem_vRank oκ (hA x hx)
    rw [app_graph dp hA_v1]
  exact ⟨hp_v1, ep₀, cp₀, hp₀_v4, htr_eq⟩

/-! ### Bounded `SubTransSet` Flat-Coded `vRank` Table & `2-ext` Downward Reflection (`1-ext(i, κ)`) -/

def IsFlatVRankSuccM (M₂ t0 t1 α V0 V1 Tf : V) : Prop :=
  Ord α ∧
  (∀ β, β ∈ M₂ → (β ∈ α ∨ β = α) → ∃ Vβ, Vβ ∈ M₂ ∧ ∃ z, z ∈ Tf ∧ IsFlatPairM M₂ t0 t1 z β Vβ) ∧
  (∀ β, β ∈ M₂ → (β ∈ α ∨ β = α) → ∀ V1', V1' ∈ M₂ → ∀ V2', V2' ∈ M₂ →
    ∀ z1, z1 ∈ Tf → IsFlatPairM M₂ t0 t1 z1 β V1' →
    ∀ z2, z2 ∈ Tf → IsFlatPairM M₂ t0 t1 z2 β V2' → V1' = V2') ∧
  (∀ β, β ∈ M₂ → (β ∈ α ∨ β = α) → ∀ Vβ, Vβ ∈ M₂ → ∀ z, z ∈ Tf → IsFlatPairM M₂ t0 t1 z β Vβ →
    ∀ x, x ∈ M₂ →
      (x ∈ Vβ ↔ ∃ γ, γ ∈ β ∧ ∃ Vγ, Vγ ∈ M₂ ∧
        (∃ z', z' ∈ Tf ∧ IsFlatPairM M₂ t0 t1 z' γ Vγ) ∧ x ⊆ Vγ)) ∧
  (∃ z0, z0 ∈ Tf ∧ IsFlatPairM M₂ t0 t1 z0 α V0) ∧
  (∀ x, x ∈ M₂ → (x ∈ V1 ↔ x ⊆ V0))

theorem UP.isFlatVRankSuccM {Γ : Ctx V} {t0 t1 α V0 V1 Tf : V → Γ.I → V}
    (dt0 : UT SubTransSet Γ t0) (dt1 : UT SubTransSet Γ t1)
    (dα : UT SubTransSet Γ α) (dV0 : UT SubTransSet Γ V0)
    (dV1 : UT SubTransSet Γ V1) (dTf : UT SubTransSet Γ Tf) :
    UP SubTransSet Γ (fun M₂ i =>
      IsFlatVRankSuccM M₂ (t0 M₂ i) (t1 M₂ i) (α M₂ i) (V0 M₂ i) (V1 M₂ i) (Tf M₂ i)) := by
  unfold IsFlatVRankSuccM
  have dLe : ∀ {Γ' : Ctx V} (x y : V → Γ'.I → V),
      UT SubTransSet Γ' x → UT SubTransSet Γ' y →
      UP SubTransSet Γ' (fun M i => x M i ∈ y M i ∨ x M i = y M i) :=
    fun _ _ dx dy => .or (.mem dx dy) (.eq dx dy)
  refine .and (UP.ord subTr_tr162 dα) (.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_))))
  · exact .all (.imp (dLe _ _ .last dα.old)
      (.ex (UP.bex subTr_tr162 dTf.old.old
        (UP.isFlatPairM dt0.old.old.old dt1.old.old.old .last UT.last.old.old UT.last.old))))
  · exact .all (.imp (dLe _ _ .last dα.old)
      (.all (.all
        (UP.ball subTr_tr162 dTf.old.old.old
          (.imp (UP.isFlatPairM dt0.old.old.old.old dt1.old.old.old.old
                  .last UT.last.old.old.old UT.last.old.old)
            (UP.ball subTr_tr162 dTf.old.old.old.old
              (.imp (UP.isFlatPairM dt0.old.old.old.old.old dt1.old.old.old.old.old
                      .last UT.last.old.old.old.old UT.last.old.old)
                (.eq UT.last.old.old.old UT.last.old.old))))))))
  · exact .all (.imp (dLe _ _ .last dα.old)
      (.all (UP.ball subTr_tr162 dTf.old.old
        (.imp (UP.isFlatPairM dt0.old.old.old dt1.old.old.old .last UT.last.old.old UT.last.old)
          (.all (.iff (.mem .last UT.last.old.old)
            (UP.bex subTr_tr162 UT.last.old.old.old
              (.ex (.and
                (UP.bex subTr_tr162 dTf.old.old.old.old.old.old
                  (UP.isFlatPairM dt0.old.old.old.old.old.old.old dt1.old.old.old.old.old.old.old
                    .last UT.last.old.old UT.last.old))
                (UT.sub subTr_tr162 UT.last.old.old .last))))))))))
  · exact UP.bex subTr_tr162 dTf
      (UP.isFlatPairM dt0.old dt1.old .last dα.old dV0.old)
  · exact .all (.iff (.mem .last dV1.old) (UT.sub subTr_tr162 .last dV0.old))

private theorem isFlatVRankSuccM_sound {M₂ α V0 V1 Tf : V}
    (hM₂ : SubTransSet M₂) (hαM : α ∈ M₂) (hV0 : V0 ∈ M₂) (hV1 : V1 ∈ M₂)
    (h : IsFlatVRankSuccM M₂ (∅ : V) (succ (∅ : V)) α V0 V1 Tf) :
    V0 = vRank α ∧ V1 = vRank (succ α) := by
  obtain ⟨oα, hex, _, hrec, ⟨z0, hz0_in, hz0_fp⟩, hpow_iff⟩ := h
  have hle_M₂ : ∀ δ, δ ∈ succ α → δ ∈ M₂ := fun δ hδ => by
    rcases mem_succ.mp hδ with hlt | rfl
    · exact hM₂.1 _ hαM _ hlt
    · exact hαM
  have hβ_eq : ∀ β, β ∈ succ α →
      ∀ Vβ, Vβ ∈ M₂ → ∀ z, z ∈ Tf → IsFlatPairM M₂ (∅ : V) (succ (∅ : V)) z β Vβ →
        Vβ = vRank β := by
    refine oα.succ.induction
      (fun β => ∀ Vβ, Vβ ∈ M₂ → ∀ z, z ∈ Tf →
        IsFlatPairM M₂ (∅ : V) (succ (∅ : V)) z β Vβ → Vβ = vRank β)
      (by unfold IsFlatPairM; definable) ?_
    intro β hβ ih Vβ hVβ z hzTf hzfp
    have oβ : Ord β := oα.succ.mem hβ
    have hle : β ∈ α ∨ β = α := mem_succ.mp hβ
    have hβM : β ∈ M₂ := hle_M₂ β hβ
    apply ext; intro x
    rw [mem_vRank_iff oβ]
    constructor
    · intro hxV
      have hxM : x ∈ M₂ := hM₂.1 _ hVβ _ hxV
      obtain ⟨γ, hγβ, Vγ, hVγ, ⟨z', hz'Tf, hz'fp⟩, hx_sub⟩ :=
        (hrec β hβM hle Vβ hVβ z hzTf hzfp x hxM).mp hxV
      rw [ih γ hγβ Vγ hVγ z' hz'Tf hz'fp] at hx_sub
      exact ⟨γ, hγβ, hx_sub⟩
    · rintro ⟨γ, hγβ, hx_sub⟩
      have hγ_sa : γ ∈ succ α := oα.succ.mem_trans hβ hγβ
      obtain ⟨Vγ, hVγ, z', hz'Tf, hz'fp⟩ := hex γ (hle_M₂ γ hγ_sa) (mem_succ.mp hγ_sa)
      have hVγ_eq : Vγ = vRank γ := ih γ hγβ Vγ hVγ z' hz'Tf hz'fp
      rw [← hVγ_eq] at hx_sub
      have hxM : x ∈ M₂ := hM₂.2 Vγ x hVγ hx_sub
      exact (hrec β hβM hle Vβ hVβ z hzTf hzfp x hxM).mpr
        ⟨γ, hγβ, Vγ, hVγ, ⟨z', hz'Tf, hz'fp⟩, hx_sub⟩
  have hV0_eq : V0 = vRank α := hβ_eq α (self_mem_succ α) V0 hV0 z0 hz0_in hz0_fp
  have hV1_eq : V1 = vRank (succ α) := by
    apply ext; intro x
    rw [mem_vRank_succ_iff oα, ← hV0_eq]
    constructor
    · intro hx1; exact (hpow_iff x (hM₂.1 _ hV1 _ hx1)).mp hx1
    · intro hx_sub; exact (hpow_iff x (hM₂.2 V0 x hV0 hx_sub)).mpr hx_sub
  exact ⟨hV0_eq, hV1_eq⟩

/-- Definable 4-variable satisfaction wrapper `Sat4 φ M x₀ x₁ x₂ x₃` (`Sat4_df` resolved by `definable`). -/
def Sat4 (φ : Formula Var4) (M x₀ x₁ x₂ x₃ : V) : Prop :=
  φ.sat M (env4 x₀ x₁ x₂ x₃)

theorem Sat4_df {φ : Formula Var4} {Γ : Ctx V} {M x₀ x₁ x₂ x₃ : Γ.I → V}
    (dM : DT Γ M) (d0 : DT Γ x₀) (d1 : DT Γ x₁) (d2 : DT Γ x₂) (d3 : DT Γ x₃) :
    DP Γ (fun i => Sat4 φ (M i) (x₀ i) (x₁ i) (x₂ i) (x₃ i)) :=
  Formula.sat_df φ M dM _ fun a => match a with
    | none => d3
    | some none => d2
    | some (some none) => d1
    | some (some (some ())) => d0

def HasFlatOneExtTargetM (φ : Formula Var4) (M₂ t0 t1 h_top V1_top i : V) : Prop :=
  Ord i ∧ i ∈ h_top ∧
  ∃ V0i, V0i ∈ M₂ ∧ ∃ V1i, V1i ∈ M₂ ∧ ∃ Tfi, Tfi ∈ M₂ ∧
    IsFlatVRankSuccM M₂ t0 t1 i V0i V1i Tfi ∧
  ∃ qf, qf ∈ M₂ ∧
    (∀ x, x ∈ V1i → ∃ y, y ∈ V1_top ∧ ∃ z, z ∈ qf ∧ IsFlatPairM M₂ t0 t1 z x y) ∧
    (∀ x, x ∈ V1i → ∀ y1, y1 ∈ V1_top → ∀ y2, y2 ∈ V1_top →
      ∀ z1, z1 ∈ qf → IsFlatPairM M₂ t0 t1 z1 x y1 →
      ∀ z2, z2 ∈ qf → IsFlatPairM M₂ t0 t1 z2 x y2 → y1 = y2) ∧
    (∃ z_ih, z_ih ∈ qf ∧ IsFlatPairM M₂ t0 t1 z_ih i h_top) ∧
    (∀ ξ, ξ ∈ i → ∃ z_ξ, z_ξ ∈ qf ∧ IsFlatPairM M₂ t0 t1 z_ξ ξ ξ) ∧
    (∀ x1, x1 ∈ V1i → ∀ x2, x2 ∈ V1i → ∀ y1, y1 ∈ V1_top → ∀ y2, y2 ∈ V1_top →
      (∃ z1, z1 ∈ qf ∧ IsFlatPairM M₂ t0 t1 z1 x1 y1) →
      (∃ z2, z2 ∈ qf ∧ IsFlatPairM M₂ t0 t1 z2 x2 y2) →
      (x1 ∈ x2 ↔ y1 ∈ y2)) ∧
    (∀ x0, x0 ∈ V1i → ∀ x1, x1 ∈ V1i → ∀ x2, x2 ∈ V1i → ∀ x3, x3 ∈ V1i →
     ∀ y0, y0 ∈ V1_top → ∀ y1, y1 ∈ V1_top → ∀ y2, y2 ∈ V1_top → ∀ y3, y3 ∈ V1_top →
      (∃ z0, z0 ∈ qf ∧ IsFlatPairM M₂ t0 t1 z0 x0 y0) →
      (∃ z1, z1 ∈ qf ∧ IsFlatPairM M₂ t0 t1 z1 x1 y1) →
      (∃ z2, z2 ∈ qf ∧ IsFlatPairM M₂ t0 t1 z2 x2 y2) →
      (∃ z3, z3 ∈ qf ∧ IsFlatPairM M₂ t0 t1 z3 x3 y3) →
      (Sat4 φ V1i x0 x1 x2 x3 ↔ Sat4 φ V1_top y0 y1 y2 y3))

theorem UP.hasFlatOneExtTargetM (φ : Formula Var4) {Γ : Ctx V}
    {t0 t1 h_top V1_top i_t : V → Γ.I → V}
    (dt0 : UT SubTransSet Γ t0) (dt1 : UT SubTransSet Γ t1)
    (dh : UT SubTransSet Γ h_top) (dV1 : UT SubTransSet Γ V1_top)
    (di : UT SubTransSet Γ i_t) :
    UP SubTransSet Γ (fun M₂ j =>
      HasFlatOneExtTargetM φ M₂ (t0 M₂ j) (t1 M₂ j)
        (h_top M₂ j) (V1_top M₂ j) (i_t M₂ j)) := by
  unfold HasFlatOneExtTargetM Sat4
  have dvL : ∀ a : Var4,
      UT SubTransSet
        Γ.more.more.more.more.more.more.more.more.more.more.more.more
        (fun _ j => env4 (V := V) j.1.1.1.1.1.1.1.2 j.1.1.1.1.1.1.2 j.1.1.1.1.1.2 j.1.1.1.1.2 a) := by
    intro a; cases a with
    | none => exact UT.last.old.old.old.old
    | some a1 => cases a1 with
      | none => exact UT.last.old.old.old.old.old
      | some a2 => cases a2 with
        | none => exact UT.last.old.old.old.old.old.old
        | some u => cases u; exact UT.last.old.old.old.old.old.old.old
  have dvR : ∀ a : Var4,
      UT SubTransSet
        Γ.more.more.more.more.more.more.more.more.more.more.more.more
        (fun _ j => env4 (V := V) j.1.1.1.2 j.1.1.2 j.1.2 j.2 a) := by
    intro a; cases a with
    | none => exact .last
    | some a1 => cases a1 with
      | none => exact UT.last.old
      | some a2 => cases a2 with
        | none => exact UT.last.old.old
        | some u => cases u; exact UT.last.old.old.old
  refine .and (UP.ord subTr_tr162 di) (.and (.mem di dh)
    (.ex (.ex (.ex (.and
      (UP.isFlatVRankSuccM dt0.old.old.old dt1.old.old.old
        di.old.old.old UT.last.old.old UT.last.old .last)
      (.ex (.and ?_ (.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_)))))))))))
  · exact UP.ball subTr_tr162 UT.last.old.old
      (UP.bex subTr_tr162 dV1.old.old.old.old.old
        (UP.bex subTr_tr162 UT.last.old.old
          (UP.isFlatPairM
            dt0.old.old.old.old.old.old.old dt1.old.old.old.old.old.old.old
            .last UT.last.old.old UT.last.old)))
  · exact UP.ball subTr_tr162 UT.last.old.old
      (UP.ball subTr_tr162 dV1.old.old.old.old.old
        (UP.ball subTr_tr162 dV1.old.old.old.old.old.old
          (UP.ball subTr_tr162 UT.last.old.old.old
            (.imp
              (UP.isFlatPairM
                dt0.old.old.old.old.old.old.old.old dt1.old.old.old.old.old.old.old.old
                .last UT.last.old.old.old UT.last.old.old)
              (UP.ball subTr_tr162 UT.last.old.old.old.old
                (.imp
                  (UP.isFlatPairM
                    dt0.old.old.old.old.old.old.old.old.old dt1.old.old.old.old.old.old.old.old.old
                    .last UT.last.old.old.old.old UT.last.old.old)
                  (.eq UT.last.old.old.old UT.last.old.old)))))))
  · exact UP.bex subTr_tr162 .last
      (UP.isFlatPairM
        dt0.old.old.old.old.old dt1.old.old.old.old.old
        .last di.old.old.old.old.old dh.old.old.old.old.old)
  · exact UP.ball subTr_tr162 di.old.old.old.old
      (UP.bex subTr_tr162 UT.last.old
        (UP.isFlatPairM
          dt0.old.old.old.old.old.old dt1.old.old.old.old.old.old
          .last UT.last.old UT.last.old))
  · exact UP.ball subTr_tr162 UT.last.old.old
      (UP.ball subTr_tr162 UT.last.old.old.old
        (UP.ball subTr_tr162 dV1.old.old.old.old.old.old
          (UP.ball subTr_tr162 dV1.old.old.old.old.old.old.old
            (.imp
              (UP.bex subTr_tr162 UT.last.old.old.old.old
                (UP.isFlatPairM
                  dt0.old.old.old.old.old.old.old.old.old dt1.old.old.old.old.old.old.old.old.old
                  .last UT.last.old.old.old.old UT.last.old.old))
              (.imp
                (UP.bex subTr_tr162 UT.last.old.old.old.old
                  (UP.isFlatPairM
                    dt0.old.old.old.old.old.old.old.old.old dt1.old.old.old.old.old.old.old.old.old
                    .last UT.last.old.old.old UT.last.old))
                (.iff (.mem UT.last.old.old.old UT.last.old.old)
                      (.mem UT.last.old .last)))))))
  · exact UP.ball subTr_tr162 UT.last.old.old
      (UP.ball subTr_tr162 UT.last.old.old.old
        (UP.ball subTr_tr162 UT.last.old.old.old.old
          (UP.ball subTr_tr162 UT.last.old.old.old.old.old
            (UP.ball subTr_tr162 dV1.old.old.old.old.old.old.old.old
              (UP.ball subTr_tr162 dV1.old.old.old.old.old.old.old.old.old
                (UP.ball subTr_tr162 dV1.old.old.old.old.old.old.old.old.old.old
                  (UP.ball subTr_tr162 dV1.old.old.old.old.old.old.old.old.old.old.old
                    (.imp
                      (UP.bex subTr_tr162 UT.last.old.old.old.old.old.old.old.old
                        (UP.isFlatPairM
                          dt0.old.old.old.old.old.old.old.old.old.old.old.old.old
                          dt1.old.old.old.old.old.old.old.old.old.old.old.old.old
                          .last UT.last.old.old.old.old.old.old.old.old UT.last.old.old.old.old))
                      (.imp
                        (UP.bex subTr_tr162 UT.last.old.old.old.old.old.old.old.old
                          (UP.isFlatPairM
                            dt0.old.old.old.old.old.old.old.old.old.old.old.old.old
                            dt1.old.old.old.old.old.old.old.old.old.old.old.old.old
                            .last UT.last.old.old.old.old.old.old.old UT.last.old.old.old))
                        (.imp
                          (UP.bex subTr_tr162 UT.last.old.old.old.old.old.old.old.old
                            (UP.isFlatPairM
                              dt0.old.old.old.old.old.old.old.old.old.old.old.old.old
                              dt1.old.old.old.old.old.old.old.old.old.old.old.old.old
                              .last UT.last.old.old.old.old.old.old UT.last.old.old))
                          (.imp
                            (UP.bex subTr_tr162 UT.last.old.old.old.old.old.old.old.old
                              (UP.isFlatPairM
                                dt0.old.old.old.old.old.old.old.old.old.old.old.old.old
                                dt1.old.old.old.old.old.old.old.old.old.old.old.old.old
                                .last UT.last.old.old.old.old.old UT.last.old))
                            (.iff
                              (UP.formulaSat subTr_tr162 φ
                                (Γ := Γ.more.more.more.more.more.more.more.more.more.more.more.more)
                                (fun _ j => j.1.1.1.1.1.1.1.1.1.1.2)
                                UT.last.old.old.old.old.old.old.old.old.old.old _ dvL)
                              (UP.formulaSat subTr_tr162 φ
                                (Γ := Γ.more.more.more.more.more.more.more.more.more.more.more.more)
                                (fun M j => V1_top M j.1.1.1.1.1.1.1.1.1.1.1.1)
                                dV1.old.old.old.old.old.old.old.old.old.old.old.old _ dvR)))))))))))))

/-- Reflected `1-ext(i, κ)` witness at `i ∈ κ` (matching baseline Wall 3 line 84:
    `q : V_{i+1} → V_{κ+1}` with `CriticalAt q i`, `app q i = κ`, `∈`-preservation, and
    `φ`-elementarity, whose Ketonen series `oneExtSeries i q` has rank `< i + 5 < κ` and thus
    lies inside `vRank κ`)! -/
def ReflectedOneExtFor (φ : Formula Var4) (κ i : V) : Prop :=
  Ord i ∧ i ∈ κ ∧
  ∃ q, IsFun q (vRank (succ i)) (vRank (succ κ)) ∧
    CriticalAt q i ∧ app q i = κ ∧
    (∀ x y, x ∈ vRank (succ i) → y ∈ vRank (succ i) → (x ∈ y ↔ app q x ∈ app q y)) ∧
    (∀ x₀ x₁ x₂ x₃,
      x₀ ∈ vRank (succ i) → x₁ ∈ vRank (succ i) →
      x₂ ∈ vRank (succ i) → x₃ ∈ vRank (succ i) →
      (Sat4 φ (vRank (succ i)) x₀ x₁ x₂ x₃ ↔
       Sat4 φ (vRank (succ κ)) (app q x₀) (app q x₁) (app q x₂) (app q x₃)))

/-- **Pure-`ZF` Theorem (`twoExtendible_reflects_oneExtendible_measure_one`, Zero Choice!)**:
    Under `TwoExtendible κ H p` (`p : V_{κ+2} ≺ V_{H+2}`, `crit(p) = κ`), for **every** 4-variable
    formula `φ : Formula Var4`, the set of `i ∈ κ` admitting a reflected `1-ext(i, κ)` witness
    `q : V_{i+1} → V_{κ+1}` (`CriticalAt q i`, `app q i = κ`, preserving `∈` and `φ`) belongs to
    **`trace p κ κ` (`D₀`-measure 1) in pure choiceless `ZF`**! -/
theorem twoExtendible_reflects_oneExtendible_measure_one {κ H p : V}
    (h2 : TwoExtendible κ H p) (φ : Formula Var4) :
    sep κ (ReflectedOneExtFor φ κ) ∈ trace p κ κ := by
  obtain ⟨hp_v1, ep₀, cp₀, _, htr_eq⟩ := twoExtendible_restr_oneExtendible h2
  obtain ⟨oκ, oH, ep, cp⟩ := h2
  let p₀ := graph (vRank (succ κ)) (app p)
  change ElemEmb (vRank (succ κ)) (vRank (succ H)) p₀ at ep₀
  change CriticalAt p₀ κ at cp₀
  obtain ⟨hp₀κ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep₀ cp₀
  let M₂ := vRank (succ (succ κ))
  let N₂ := vRank (succ (succ H))
  have hM₂_st : SubTransSet M₂ := subTransSet_vRank_succ162 oκ.succ
  have hN₂_st : SubTransSet N₂ := subTransSet_vRank_succ162 oH.succ
  have hflat_v1H : ∀ x y, x ∈ vRank (succ H) → y ∈ vRank (succ H) →
      flatPair x y ∈ vRank (succ H) := by
    intro x y hx hy
    have hx_sub : x ⊆ vRank H := (mem_vRank_succ_iff oH).mp hx
    have hy_sub : y ⊆ vRank H := (mem_vRank_succ_iff oH).mp hy
    have h0_vH : (∅ : V) ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem empty_mem_omega)
    have h1_vH : succ (∅ : V) ∈ vRank H :=
      ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega empty_mem_omega))
    refine (mem_vRank_succ_iff oH).mpr fun w hw => ?_
    rcases mem_bin.mp hw with hw0 | hw1
    · obtain ⟨u, hu, rfl⟩ := (mem_repl (by definable)).mp hw0
      exact vRank_limit_op oH cH.omega_mem cH.limit h0_vH (hx_sub u hu)
    · obtain ⟨v, hv, rfl⟩ := (mem_repl (by definable)).mp hw1
      exact vRank_limit_op oH cH.omega_mem cH.limit h1_vH (hy_sub v hv)
  -- Build `Tfκ ∈ N₂` certifying `IsFlatVRankSuccM N₂ ∅ (succ ∅) κ (vRank κ) (vRank (succ κ)) Tfκ`:
  have hα_sub : κ ⊆ H := oH.mem_subset hκH
  have hv0κ_N₂ : vRank κ ∈ N₂ := vRank_mono_mem oH.succ.succ (self_mem_succ _) _
    ((mem_vRank_succ_iff oH).mpr (vRank_mono_sub oκ oH hα_sub))
  have hv1κ_N₂ : vRank (succ κ) ∈ N₂ := (mem_vRank_succ_iff oH.succ).mpr fun x hx =>
    (mem_vRank_succ_iff oH).mpr fun z hz =>
      vRank_mono_sub oκ oH hα_sub z (((mem_vRank_succ_iff oκ).mp hx) z hz)
  let Tfκ := sep (vRank (succ H)) (fun z => ∃ β, β ∈ succ κ ∧ z = flatPair β (vRank β))
  have dTf : D₁ (fun z => ∃ β, β ∈ succ κ ∧ z = flatPair β (vRank β)) := by
    unfold flatPair; definable
  have hTfκ_N₂ : Tfκ ∈ N₂ :=
    (mem_vRank_succ_iff oH.succ).mpr fun _ hz => ((mem_sep dTf).mp hz).1
  have hpair_Tf : ∀ β, β ∈ succ κ → flatPair β (vRank β) ∈ Tfκ := by
    intro β hβ
    have hβ_sub : β ⊆ H := by
      rcases mem_succ.mp hβ with hlt | rfl
      · exact oH.mem_subset (hα_sub β hlt)
      · exact hα_sub
    have hβ_v1H : β ∈ vRank (succ H) :=
      (mem_vRank_succ_iff oH).mpr fun ξ hξ => ord_mem_vRank oH (hβ_sub ξ hξ)
    have hvβ_v1H : vRank β ∈ vRank (succ H) :=
      (mem_vRank_succ_iff oH).mpr (vRank_mono_sub (oκ.succ.mem hβ) oH hβ_sub)
    exact (mem_sep dTf).mpr ⟨hflat_v1H β (vRank β) hβ_v1H hvβ_v1H, β, hβ, rfl⟩
  have hFlat_κ :
      IsFlatVRankSuccM N₂ (∅ : V) (succ (∅ : V)) κ (vRank κ) (vRank (succ κ)) Tfκ := by
    refine ⟨oκ, ?_, ?_, ?_, ?_, ?_⟩
    · intro β _ hle
      have hβ : β ∈ succ κ := mem_succ.mpr hle
      have hβ_sub : β ⊆ H := by
        rcases hle with hlt | rfl
        · exact oH.mem_subset (hα_sub β hlt)
        · exact hα_sub
      have hvβ_N₂ : vRank β ∈ N₂ :=
        vRank_mono_mem oH.succ.succ (self_mem_succ _) _
          ((mem_vRank_succ_iff oH).mpr (vRank_mono_sub (oκ.succ.mem hβ) oH hβ_sub))
      exact ⟨vRank β, hvβ_N₂, flatPair β (vRank β), hpair_Tf β hβ, isFlatPairM_iff.mpr rfl⟩
    · intro β _ _ V1' _ V2' _ z1 hz1 hfp1 z2 hz2 hfp2
      rw [isFlatPairM_iff.mp hfp1] at hz1
      rw [isFlatPairM_iff.mp hfp2] at hz2
      obtain ⟨_, β1, _, heq1⟩ := (mem_sep dTf).mp hz1
      obtain ⟨_, β2, _, heq2⟩ := (mem_sep dTf).mp hz2
      obtain ⟨rfl, h1⟩ := flatPair_inj heq1
      obtain ⟨hb, h2⟩ := flatPair_inj heq2
      rw [h1, h2, hb]
    · intro β _ hle Vβ _ z hz hfp x _
      have hβ : β ∈ succ κ := mem_succ.mpr hle
      rw [isFlatPairM_iff.mp hfp] at hz
      obtain ⟨_, β', _, heq⟩ := (mem_sep dTf).mp hz
      obtain ⟨rfl, rfl⟩ := flatPair_inj heq
      rw [mem_vRank_iff (oκ.succ.mem hβ)]
      constructor
      · rintro ⟨γ, hγβ, hx_sub⟩
        have hγ_sa : γ ∈ succ κ := oκ.succ.mem_trans hβ hγβ
        have hγ_sub : γ ⊆ H := oH.mem_subset (by
          rcases hle with hlt | rfl
          · exact oH.mem_trans (hα_sub β hlt) hγβ
          · exact hα_sub γ hγβ)
        have hvγ_N₂ : vRank γ ∈ N₂ :=
          vRank_mono_mem oH.succ.succ (self_mem_succ _) _
            ((mem_vRank_succ_iff oH).mpr (vRank_mono_sub (oκ.succ.mem hγ_sa) oH hγ_sub))
        exact ⟨γ, hγβ, vRank γ, hvγ_N₂,
          ⟨flatPair γ (vRank γ), hpair_Tf γ hγ_sa, isFlatPairM_iff.mpr rfl⟩, hx_sub⟩
      · rintro ⟨γ, hγβ, Vγ, _, ⟨z', hz', hfp'⟩, hx_sub⟩
        rw [isFlatPairM_iff.mp hfp'] at hz'
        obtain ⟨_, γ', _, heq'⟩ := (mem_sep dTf).mp hz'
        obtain ⟨rfl, rfl⟩ := flatPair_inj heq'
        exact ⟨γ, hγβ, hx_sub⟩
    · exact ⟨flatPair κ (vRank κ), hpair_Tf κ (self_mem_succ κ), isFlatPairM_iff.mpr rfl⟩
    · intro x _; exact mem_vRank_succ_iff oκ
  -- Build `p0_flat ∈ N₂` witnessing `HasFlatOneExtTargetM φ N₂ ∅ (succ ∅) H (vRank (succ H)) κ`:
  let p0_flat := sep (vRank (succ H)) (fun z =>
    ∃ x, x ∈ vRank (succ κ) ∧ z = flatPair x (app p₀ x))
  have dp0f : D₁ (fun z => ∃ x, x ∈ vRank (succ κ) ∧ z = flatPair x (app p₀ x)) := by
    unfold p₀ flatPair; definable
  have hp0f_N₂ : p0_flat ∈ N₂ :=
    (mem_vRank_succ_iff oH.succ).mpr fun _ hz => ((mem_sep dp0f).mp hz).1
  have hv1κ_sub_v1H : vRank (succ κ) ⊆ vRank (succ H) :=
    vRank_mono_sub oκ.succ oH.succ fun α hα => by
      rcases mem_succ.mp hα with hlt | rfl
      · exact oH.succ.mem_trans (self_mem_succ H) (oH.mem_trans hκH hlt)
      · exact oH.succ.mem_trans (self_mem_succ H) hκH
  have hpair_p0f : ∀ x, x ∈ vRank (succ κ) → flatPair x (app p₀ x) ∈ p0_flat := fun x hx =>
    (mem_sep dp0f).mpr ⟨hflat_v1H x (app p₀ x) (hv1κ_sub_v1H x hx) (ep₀.1.app hx), x, hx, rfl⟩
  have hdecode_p0f : ∀ z x y, z ∈ p0_flat →
      IsFlatPairM N₂ (∅ : V) (succ (∅ : V)) z x y → x ∈ vRank (succ κ) ∧ y = app p₀ x := by
    intro z x y hz hfp
    rw [isFlatPairM_iff.mp hfp] at hz
    obtain ⟨_, x', hx', heq⟩ := (mem_sep dp0f).mp hz
    obtain ⟨rfl, hy⟩ := flatPair_inj heq
    exact ⟨hx', hy⟩
  have hHas_top :
      HasFlatOneExtTargetM φ N₂ (∅ : V) (succ (∅ : V)) H (vRank (succ H)) κ := by
    refine ⟨oκ, hκH, vRank κ, hv0κ_N₂, vRank (succ κ), hv1κ_N₂, Tfκ, hTfκ_N₂, hFlat_κ,
      p0_flat, hp0f_N₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨app p₀ x, ep₀.1.app hx, flatPair x (app p₀ x), hpair_p0f x hx, isFlatPairM_iff.mpr rfl⟩
    · intro x _ y1 _ y2 _ z1 hz1 hfp1 z2 hz2 hfp2
      rw [(hdecode_p0f z1 x y1 hz1 hfp1).2, (hdecode_p0f z2 x y2 hz2 hfp2).2]
    · have hκ_v1 : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
      exact ⟨flatPair κ H, hp₀κ ▸ hpair_p0f κ hκ_v1, isFlatPairM_iff.mpr rfl⟩
    · intro ξ hξ
      have hξ_v1 : ξ ∈ vRank (succ κ) :=
        ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hξ)
      have hpξ : app p₀ ξ = ξ := cp₀.2.2 ξ hξ
      have hpair_ξ : flatPair ξ ξ ∈ p0_flat := by
        have h1 := hpair_p0f ξ hξ_v1
        rwa [hpξ] at h1
      exact ⟨flatPair ξ ξ, hpair_ξ, isFlatPairM_iff.mpr rfl⟩
    · intro x1 hx1 x2 hx2 y1 _ y2 _ ⟨z1, hz1, hfp1⟩ ⟨z2, hz2, hfp2⟩
      rw [(hdecode_p0f z1 x1 y1 hz1 hfp1).2, (hdecode_p0f z2 x2 y2 hz2 hfp2).2]
      exact ep₀.preserves hx1 hx2
    · intro x0 hx0 x1 hx1 x2 hx2 x3 hx3 y0 _ y1 _ y2 _ y3 _
        ⟨z0, hz0, hfp0⟩ ⟨z1, hz1, hfp1⟩ ⟨z2, hz2, hfp2⟩ ⟨z3, hz3, hfp3⟩
      rw [(hdecode_p0f z0 x0 y0 hz0 hfp0).2, (hdecode_p0f z1 x1 y1 hz1 hfp1).2,
          (hdecode_p0f z2 x2 y2 hz2 hfp2).2, (hdecode_p0f z3 x3 y3 hz3 hfp3).2]
      have hsat := ep₀.2 φ (env4 x0 x1 x2 x3) (fun a => match a with
        | none => hx3 | some none => hx2
        | some (some none) => hx1 | some (some (some ())) => hx0)
      have hmap : (fun a => app p₀ (env4 x0 x1 x2 x3 a)) =
          env4 (app p₀ x0) (app p₀ x1) (app p₀ x2) (app p₀ x3) := by
        funext a; cases a with
        | none => rfl
        | some a1 => cases a1 with
          | none => rfl
          | some a2 => cases a2 with | none => rfl | some u => cases u; rfl
      rwa [hmap] at hsat
  -- Pull `HasFlatOneExtTargetM φ` back across `ep : M₂ ≺ N₂`:
  let B_φ := sep κ (HasFlatOneExtTargetM φ M₂ (∅ : V) (succ (∅ : V)) κ (vRank (succ κ)))
  have dBφ : D₁ (HasFlatOneExtTargetM φ M₂ (∅ : V) (succ (∅ : V)) κ (vRank (succ κ))) := by
    unfold HasFlatOneExtTargetM IsFlatVRankSuccM IsFlatPairM; definable
  have hBφ_sub : B_φ ⊆ κ := fun _ hi => ((mem_sep dBφ).mp hi).1
  have hBφ_M₂ : B_φ ∈ M₂ := vRank_mono_mem oκ.succ.succ (self_mem_succ _) _
    ((mem_vRank_succ_iff oκ).mpr fun i hi => ord_mem_vRank oκ (hBφ_sub i hi))
  have hκ_M₂ : κ ∈ M₂ :=
    ord_mem_vRank oκ.succ.succ (oκ.succ.succ.mem_trans (self_mem_succ _) (self_mem_succ κ))
  have hv1κ_M₂ : vRank (succ κ) ∈ M₂ := vRank_mem_vRank_succ oκ.succ
  have h0_κ : (∅ : V) ∈ κ := oκ.mem_trans cκ.omega_mem empty_mem_omega
  have h1_κ : succ (∅ : V) ∈ κ := oκ.mem_trans cκ.omega_mem (succ_mem_omega empty_mem_omega)
  have h0_M₂ : (∅ : V) ∈ M₂ := vRank_mono_mem oκ.succ.succ (self_mem_succ _) _
    (vRank_mono_mem oκ.succ (self_mem_succ κ) _ (ord_mem_vRank oκ h0_κ))
  have h1_M₂ : succ (∅ : V) ∈ M₂ := vRank_mono_mem oκ.succ.succ (self_mem_succ _) _
    (vRank_mono_mem oκ.succ (self_mem_succ κ) _ (ord_mem_vRank oκ h1_κ))
  have hp_0 : app p (∅ : V) = (∅ : V) := cp.2.2 _ h0_κ
  have hp_1 : app p (succ (∅ : V)) = succ (∅ : V) := cp.2.2 _ h1_κ
  have hp_κ : app p κ = H := by
    have hκ_v1 : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
    rw [← app_graph (show T₁ (app p) by definable) hκ_v1]
    exact hp₀κ
  have hspec_κ : ∀ i, i ∈ κ →
      (i ∈ B_φ ↔ HasFlatOneExtTargetM φ M₂ (∅ : V) (succ (∅ : V)) κ (vRank (succ κ)) i) :=
    fun i hi => ⟨fun h => ((mem_sep dBφ).mp h).2, fun h => (mem_sep dBφ).mpr ⟨hi, h⟩⟩
  have hspec_H := (UP.emb5_st162
    (p := fun M B k V1k t0 t1 =>
      ∀ i, i ∈ k → (i ∈ B ↔ HasFlatOneExtTargetM φ M t0 t1 k V1k i))
    (UP.ball subTr_tr162 UT.last.old.old.old
      (.iff (.mem .last UT.last.old.old.old.old.old)
        (UP.hasFlatOneExtTargetM φ UT.last.old.old UT.last.old
          UT.last.old.old.old.old UT.last.old.old.old .last)))
    hM₂_st hN₂_st ep hBφ_M₂ hκ_M₂ hv1κ_M₂ h0_M₂ h1_M₂).mp hspec_κ
  rw [hp_κ, hp_v1, hp_0, hp_1] at hspec_H
  have hBφ_D0 : B_φ ∈ trace p κ κ :=
    mem_trace.mpr ⟨hBφ_sub, (hspec_H κ hκH).mpr hHas_top⟩
  -- Decode every `i ∈ B_φ` into `ReflectedOneExtFor φ κ i`:
  have hD0_kw : trace p κ κ ∈ KW κ κ := by
    rw [htr_eq]
    obtain ⟨_, hb0, _, hs_eq, _, hs_kw, _, _⟩ := oneExtSeries_spec oκ oH ep₀ cp₀
    have heq := hs_eq ∅ empty_mem_omega
    rw [hb0] at heq
    exact heq ▸ hs_kw ∅ empty_mem_omega
  have hu_D0 : Ultra κ (trace p κ κ) := ultra_of_mem_KW hD0_kw
  have dRefl : D₁ (ReflectedOneExtFor φ κ) := by
    unfold ReflectedOneExtFor CriticalAt; definable
  refine hu_D0.mono hBφ_D0 ?_ (fun _ hi => ((mem_sep dRefl).mp hi).1)
  intro i hiB
  obtain ⟨hiκ, oi, _, V0i, hV0i, V1i, hV1i, Tfi, _, hFlati,
    qf, _, hq_tot, hq_uniq, ⟨z_ih, hz_ih, hfp_ih⟩, hq_fix, hq_mem, hq_sat⟩ :=
      (mem_sep dBφ).mp hiB
  obtain ⟨_, hV1i_eq⟩ := isFlatVRankSuccM_sound hM₂_st (hM₂_st.1 _ hκ_M₂ _ hiκ) hV0i hV1i hFlati
  rw [hV1i_eq] at hq_tot hq_uniq hq_mem hq_sat
  let qval : V → V := fun x =>
    desc (fun y => y ∈ vRank (succ κ) ∧ flatPair x y ∈ qf)
  have dqval : T₁ qval := by unfold qval flatPair; definable
  have hqval_spec : ∀ x, x ∈ vRank (succ i) →
      qval x ∈ vRank (succ κ) ∧ flatPair x (qval x) ∈ qf := by
    intro x hx
    obtain ⟨y, hy, z, hz, hfp⟩ := hq_tot x hx
    have hz_eq := isFlatPairM_iff.mp hfp
    rw [hz_eq] at hz
    have heq : qval x = y := desc_eq ⟨hy, hz⟩ fun y' ⟨hy', hz'⟩ =>
      hq_uniq x hx y' hy' y hy (flatPair x y') hz' (isFlatPairM_iff.mpr rfl)
        (flatPair x y) hz (isFlatPairM_iff.mpr rfl)
    rw [heq]; exact ⟨hy, hz⟩
  have hqval_of_pair : ∀ x y, x ∈ vRank (succ i) → y ∈ vRank (succ κ) →
      flatPair x y ∈ qf → qval x = y := by
    intro x y hx hy hfp
    obtain ⟨hqy, hqfp⟩ := hqval_spec x hx
    exact hq_uniq x hx (qval x) hqy y hy
      (flatPair x (qval x)) hqfp (isFlatPairM_iff.mpr rfl)
      (flatPair x y) hfp (isFlatPairM_iff.mpr rfl)
  let q := graph (vRank (succ i)) qval
  have hq_fun : IsFun q (vRank (succ i)) (vRank (succ κ)) :=
    isFun_graph dqval fun x hx => (hqval_spec x hx).1
  have hi_v1i : i ∈ vRank (succ i) := ord_mem_vRank oi.succ (self_mem_succ i)
  have hκ_v1κ : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hqi_eq : app q i = κ := by
    rw [app_graph dqval hi_v1i]
    rw [isFlatPairM_iff.mp hfp_ih] at hz_ih
    exact hqval_of_pair i κ hi_v1i hκ_v1κ hz_ih
  have hq_crit : CriticalAt q i := by
    refine ⟨oi, ?_, fun ξ hξ => ?_⟩
    · rw [hqi_eq]; exact fun heq => mem_not_self i (heq ▸ hiκ)
    · have hξ_v1i : ξ ∈ vRank (succ i) :=
        ord_mem_vRank oi.succ (oi.succ.mem_trans (self_mem_succ i) hξ)
      have hξ_v1κ : ξ ∈ vRank (succ κ) :=
        ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hiκ hξ))
      rw [app_graph dqval hξ_v1i]
      obtain ⟨z_ξ, hz_ξ, hfp_ξ⟩ := hq_fix ξ hξ
      rw [isFlatPairM_iff.mp hfp_ξ] at hz_ξ
      exact hqval_of_pair ξ ξ hξ_v1i hξ_v1κ hz_ξ
  refine (mem_sep dRefl).mpr ⟨hiκ, oi, hiκ, q, hq_fun, hq_crit, hqi_eq, ?_, ?_⟩
  · intro x1 y1 hx1 hy1
    rw [app_graph dqval hx1, app_graph dqval hy1]
    exact hq_mem x1 hx1 y1 hy1 (qval x1) (hqval_spec x1 hx1).1 (qval y1) (hqval_spec y1 hy1).1
      ⟨flatPair x1 (qval x1), (hqval_spec x1 hx1).2, isFlatPairM_iff.mpr rfl⟩
      ⟨flatPair y1 (qval y1), (hqval_spec y1 hy1).2, isFlatPairM_iff.mpr rfl⟩
  · intro x0 x1 x2 x3 hx0 hx1 hx2 hx3
    rw [app_graph dqval hx0, app_graph dqval hx1, app_graph dqval hx2, app_graph dqval hx3]
    exact hq_sat x0 hx0 x1 hx1 x2 hx2 x3 hx3
      (qval x0) (hqval_spec x0 hx0).1 (qval x1) (hqval_spec x1 hx1).1
      (qval x2) (hqval_spec x2 hx2).1 (qval x3) (hqval_spec x3 hx3).1
      ⟨flatPair x0 (qval x0), (hqval_spec x0 hx0).2, isFlatPairM_iff.mpr rfl⟩
      ⟨flatPair x1 (qval x1), (hqval_spec x1 hx1).2, isFlatPairM_iff.mpr rfl⟩
      ⟨flatPair x2 (qval x2), (hqval_spec x2 hx2).2, isFlatPairM_iff.mpr rfl⟩
      ⟨flatPair x3 (qval x3), (hqval_spec x3 hx3).2, isFlatPairM_iff.mpr rfl⟩

/-! ## 5. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.kw_omega_complete
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ h a u : V, Ord a → a ⊆ h → u ∈ KW h a → OmegaComplete a u := by
  letI := m.modelsZF.interface
  intro h a u oa hsub hu
  exact _root_.Bk.kw_omega_complete oa hsub hu

theorem ModelsZFAxioms.oneExtendible_target_kw_absolute
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      KW κ κ ∈ vRank H ∧ IsKWM (vRank H) κ (pow (pow κ)) (funcs κ κ) (KW κ κ) := by
  letI := m.modelsZF.interface
  intro κ H p oκ oH ep cp
  exact _root_.Bk.oneExtendible_target_kw_absolute oκ oH ep cp

theorem ModelsZFAxioms.oneExtendible_wo_vRankSucc_first_step_ge_theta_vRank
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p Z₀ f₀ γ : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      WellOrderable (vRank (succ κ)) →
      Z₀ ⊆ vRank κ → Ord γ → Onto f₀ Z₀ γ →
      γ ∈ app (kRank κ κ) (trace p κ κ) ∧ γ ∈ app (oneExtSeed κ p) (succ ∅) := by
  letI := m.modelsZF.interface
  intro κ H p Z₀ f₀ γ oκ oH ep cp hWO1 hZ₀ oγ honto
  exact _root_.Bk.oneExtendible_wo_vRankSucc_first_step_ge_theta_vRank
    oκ oH ep cp hWO1 hZ₀ oγ honto

theorem ModelsZFAxioms.zfc_oneExtendible_first_step_ge_theta_vRank
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    (∀ X : V, WellOrderable X) →
    ∀ κ H p Z₀ f₀ γ : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Z₀ ⊆ vRank κ → Ord γ → Onto f₀ Z₀ γ →
      γ ∈ app (kRank κ κ) (trace p κ κ) ∧ γ ∈ app (oneExtSeed κ p) (succ ∅) := by
  letI := m.modelsZF.interface
  intro hAC κ H p Z₀ f₀ γ oκ oH ep cp hZ₀ oγ honto
  exact _root_.Bk.zfc_oneExtendible_first_step_ge_theta_vRank hAC oκ oH ep cp hZ₀ oγ honto

theorem ModelsZFAxioms.twoExtendible_reflects_oneExtendible_measure_one
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V, TwoExtendible κ H p →
      ∀ φ : Formula Var4, sep κ (ReflectedOneExtFor φ κ) ∈ trace p κ κ := by
  letI := m.modelsZF.interface
  intro κ H p h2 φ
  exact _root_.Bk.twoExtendible_reflects_oneExtendible_measure_one h2 φ

end
end Bk
