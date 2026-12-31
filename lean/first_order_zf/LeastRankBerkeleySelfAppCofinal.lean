import LeastRankBerkeleyFirstCrossing

/-!
# End-to-End First-Order `ZF` Choice-Free Cofinal-Critical-Point Synthesis via `k_*`-Fold Self-Application

Built directly over `LeastRankBerkeleyFirstCrossing.lean` (`[ZF V]` and `Bk.ModelsZFAxioms V`),
formalizing Wave 37 Gen-13 (`LW-49`) **100% end-to-end across all first-order models of `ZF`**
(including externally nonstandard models with nonstandard `omega V`, **zero `AC`**, **zero `DC`**):

1. **`selfAppTower` & `selfAppTower_spec`:**
   For any `ClosedLimit χ` and internal elementary embedding `d` (`IntElementary (vRank χ) d`)
   with `CriticalAt d c` (`c ∈ χ`), the internal left self-application power tower
   `selfAppTower χ d := omegaRec d (applyEmb2 χ d)` produces at **every** `r ∈ omega V`
   an internal `∈`-preserving rank endomorphism `f_r := app (selfAppTower χ d) r` of `vRank χ`
   with **`CriticalAt f_r (app (iterCritSeq d c) r)`** (`crit(d^{[r]}) = d^r(c)`).

2. **`least_rBC_self_app_cofinal_crit_chain` &
   `ModelsZFAxioms.least_rBC_self_app_cofinal_crit_chain`:**
   Under `LeastRankBerkeley lam`, from **one single** outer `j : V_τ ≺ V_τ` (`CriticalAt j κ`,
   `κ ∈ lam`, `app j lam = lam`, `app j χ = χ`, `ClosedLimit χ ∈ τ`, `betaStar lam ∈ χ`, `lam ∈ χ`)
   and **one single** low-critical-point internal witness `d ∈ vRank τ`
   (`IntElementary (vRank χ) d`, `CriticalAt d c`, `c ∈ κ`, `app d lam = lam`), evaluating
   `fstar := app (selfAppTower χ d) (firstCrossingIdx d c κ)` and pushing forward via
   `eSeq := iterCritSeq j fstar` constructs **without `AC` or `DC`** a single explicit set
   `eSeq ∈ V` (`omega V → funcs (vRank χ) (vRank χ)`) such that for all `m ∈ omega V`:
   - `IsFun (app eSeq m) (vRank χ) (vRank χ)` and
     `∀ x y ∈ vRank χ, x ∈ y ↔ app (app eSeq m) x ∈ app (app eSeq m) y`,
   - **`CriticalAt (app eSeq m) (app (iterCritSeq j θstar) m)`** (`θstar = d^{k_*}(c) ∈ [κ, lam)`),
   - **`∀ m n ∈ omega V, m ∈ n → app (iterCritSeq j θstar) m ∈ app (iterCritSeq j θstar) n`**,
   - **`un (repl (omega V) (app (iterCritSeq j θstar))) = lam`** (critical points strictly
     increase and are cofinal in `λ_min`, so `∀ m ≠ n ∈ omega V, app eSeq m ≠ app eSeq n`).
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. First-Order `ZF` Left Self-Application Power Tower `d^{[r]}` on `V_χ` -/

/-- Internal `ω^V`-indexed left self-application tower `d^{[0]} = d`, `d^{[r+1]} = d^+(d^{[r]})`. -/
def selfAppTower (χ d : V) : V :=
  omegaRec d (applyEmb2 χ d)

/-- Structural invariant preserved across all `r ∈ omega V` by `applyEmb2 χ d`. -/
def SelfAppStruct (χ f c : V) : Prop :=
  IsFun f (vRank χ) (vRank χ) ∧
  (∀ x y, x ∈ vRank χ → y ∈ vRank χ → (x ∈ y ↔ app f x ∈ app f y)) ∧
  (∀ β, Ord β → β ∈ χ → Ord (app f β)) ∧
  (∀ β, Ord β → β ∈ χ → app f (vRank β) = vRank (app f β)) ∧
  CriticalAt f c ∧
  c ∈ χ ∧
  Thin c ∧
  c ∈ app f c ∧
  app f c ∈ χ

theorem SelfAppStruct_df {Γ : Ctx V} {χ' f' c' : Γ.I → V}
    (dχ : DT Γ χ') (df : DT Γ f') (dc : DT Γ c') :
    DP Γ (fun i => SelfAppStruct (χ' i) (f' i) (c' i)) := by
  have d1 : DP Γ (fun i => IsFun (f' i) (vRank (χ' i)) (vRank (χ' i))) := by definable
  have d2 : DP Γ (fun i => ∀ x y, x ∈ vRank (χ' i) → y ∈ vRank (χ' i) →
      (x ∈ y ↔ app (f' i) x ∈ app (f' i) y)) := by definable
  have d3 : DP Γ (fun i => ∀ β, Ord β → β ∈ χ' i → Ord (app (f' i) β)) := by definable
  have d4 : DP Γ (fun i => ∀ β, Ord β → β ∈ χ' i →
      app (f' i) (vRank β) = vRank (app (f' i) β)) := by
    apply DP.all
    refine .imp (Ord_df .last) (.imp (.mem .last dχ.old) ?_)
    exact .eq (app_df df.old (vRank_df .last)) (vRank_df (app_df df.old .last))
  have d5 : DP Γ (fun i => CriticalAt (f' i) (c' i)) := CriticalAt_df df dc
  have d6 : DP Γ (fun i => c' i ∈ χ' i) := .mem dc dχ
  have d7 : DP Γ (fun i => Thin (c' i)) := Thin_df dc
  have d8 : DP Γ (fun i => c' i ∈ app (f' i) (c' i)) := .mem dc (app_df df dc)
  have d9 : DP Γ (fun i => app (f' i) (c' i) ∈ χ' i) := .mem (app_df df dc) dχ
  exact d1.and (d2.and (d3.and (d4.and (d5.and (d6.and (d7.and (d8.and d9)))))))

theorem SelfAppStruct.step {χ d f c : V}
    (cχ : ClosedLimit χ) (ed : Elementary (vRank χ) d)
    (hg : SelfAppStruct χ f c) :
    SelfAppStruct χ (applyEmb2 χ d f) (app d c) := by
  obtain ⟨hfun, hmem, hord, hvr, cp, hcχ, thc, hc_lt, hfc_χ⟩ := hg
  obtain ⟨hfun', happ_f'⟩ := applyEmb2_eval cχ ed hfun hmem hord hvr
  obtain ⟨hmem', hord', hvr'⟩ := applyEmb2_struct cχ ed hfun hmem hord hvr happ_f'
  obtain ⟨hcrit', hjcχ, th', hc_lt', hfc_χ'⟩ :=
    applyEmb2_crit cχ ed hfun hmem hvr cp hcχ thc hc_lt hfc_χ happ_f'
  exact ⟨hfun', hmem', hord', hvr', hcrit', hjcχ, th', hc_lt', hfc_χ'⟩

theorem selfAppTower_spec {χ d c : V}
    (cχ : ClosedLimit χ) (hd : IntElementary (vRank χ) d)
    (cpd : CriticalAt d c) (hcχ : c ∈ χ) :
    ∀ r, r ∈ omega V →
      SelfAppStruct χ (app (selfAppTower χ d) r) (app (iterCritSeq d c) r) := by
  have ed : Elementary (vRank χ) d := hd.toElementary
  have dF : T₁ (applyEmb2 χ d) := by unfold applyEmb2 restrictV; definable
  have dC : T₁ (app d) := by definable
  have hbase : SelfAppStruct χ d c := by
    have hcM := ord_mem_vRank cχ.ord hcχ
    have thc := ed.thin_crit cχ cpd hcχ
    have hc_lt := ed.ord_lt_of_crit cχ cpd hcχ
    have hdc_χ : app d c ∈ χ :=
      (cχ.ord_mem_iff ((ed.preserves_MP1 (MP.Ord_mp cχ) hcM).mp cpd.1)).mp (ed.1.app hcM)
    exact ⟨ed.1, fun _ _ hx hy => ed.mem_iff hx hy,
      fun β oβ hβ => (ed.preserves_MP1 (MP.Ord_mp cχ) (ord_mem_vRank cχ.ord hβ)).mp oβ,
      fun β oβ hβ => ed.vRank_map cχ oβ hβ,
      cpd, hcχ, thc, hc_lt, hdc_χ⟩
  have dInv : D₁ (fun r =>
      SelfAppStruct χ (app (selfAppTower χ d) r) (app (iterCritSeq d c) r)) := by
    intro _ _ dr
    exact SelfAppStruct_df (.par χ)
      (app_df (.par (selfAppTower χ d)) dr)
      (app_df (.par (iterCritSeq d c)) dr)
  refine omega_induction _ dInv ?_ ?_
  · unfold selfAppTower iterCritSeq
    rw [omegaRec_zero dF, omegaRec_zero dC]
    exact hbase
  · intro r hr ih
    unfold selfAppTower iterCritSeq
    rw [omegaRec_succ dF hr, omegaRec_succ dC hr]
    exact ih.step cχ ed

/-! ## 2. Pushforward of `∈`-Preserving Rank Endomorphisms & Choice-Free Cofinal Synthesis -/

/-- Internal `∈`-preserving rank endomorphism predicate on a set `M`. -/
def RankElemEndo (M f : V) : Prop :=
  IsFun f M M ∧ ∀ x, x ∈ M → ∀ y, y ∈ M → (x ∈ y ↔ app f x ∈ app f y)

theorem RankElemEndo_df {Γ : Ctx V} {M' f' : Γ.I → V}
    (dM : DT Γ M') (df : DT Γ f') :
    DP Γ (fun i => RankElemEndo (M' i) (f' i)) := by
  unfold RankElemEndo; definable

theorem MP.RankElemEndo_mp {τ : V} (cτ : ClosedLimit τ) :
    MP2 (vRank τ) (RankElemEndo (V := V)) := by
  have hM := trans_vRank cτ.ord
  intro _ _ _ dM df
  refine .and (MP.IsFun_mp cτ df dM dM) ?_
  exact MP.ball hM dM (MP.ball hM dM.old
    (.iff (.mem MT.last.old .last)
      (.mem (MT.app_mt cτ df.old.old MT.last.old) (MT.app_mt cτ df.old.old .last))))

theorem least_rBC_self_app_cofinal_crit_chain {lam τ j κ χ d c : V}
    (hl : LeastRankBerkeley lam)
    (cτ : ClosedLimit τ) (hχτ : χ ∈ τ)
    (ej : Elementary (vRank τ) j) (cpj : CriticalAt j κ) (hκlam : κ ∈ lam)
    (hfixlam : app j lam = lam)
    (cχ : ClosedLimit χ) (hbsχ : betaStar lam ∈ χ) (hlamχ : lam ∈ χ)
    (hfixχ : app j χ = χ)
    (hdInt : IntElementary (vRank χ) d) (cpd : CriticalAt d c)
    (hcκ : c ∈ κ) (hfixd_lam : app d lam = lam) :
    let kstar := firstCrossingIdx d c κ
    let θstar := app (iterCritSeq d c) kstar
    let fstar := app (selfAppTower χ d) kstar
    let eSeq := iterCritSeq j fstar
    kstar ∈ omega V ∧
    κ ⊆ θstar ∧ θstar ∈ lam ∧
    (∀ m, m ∈ omega V →
      RankElemEndo (vRank χ) (app eSeq m) ∧
      CriticalAt (app eSeq m) (app (iterCritSeq j θstar) m)) ∧
    (∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
      app (iterCritSeq j θstar) m ∈ app (iterCritSeq j θstar) n) ∧
    un (repl (omega V) (app (iterCritSeq j θstar))) = lam ∧
    (∀ m n, m ∈ omega V → n ∈ omega V → m ≠ n → app eSeq m ≠ app eSeq n) := by
  intro kstar θstar fstar eSeq
  have dj : T₁ (app j) := by definable
  have ed : Elementary (vRank χ) d := hd.toElementary
  have hM := trans_vRank cτ.ord
  have hbsτ : betaStar lam ∈ τ := cτ.ord.mem_trans hχτ hbsχ
  have hlamτ : lam ∈ τ := cτ.ord.mem_trans hχτ hlamχ
  have hclam : c ∈ lam := hl.1.1.mem_trans hκlam hcκ
  have hcχ : c ∈ χ := cχ.ord.mem_trans hlamχ hclam
  -- 1. `d`'s critical sequence is strictly in `lam` with supremum `lam` (by P4(a) on `V_χ`):
  obtain ⟨_, hSeqFunD, _, hSeqCofD⟩ :=
    least_rBC_cofinality_omega_of_fixing hl cχ hbsχ hlamχ ed cpd hclam hfixd_lam
  have hSeqOrdD : ∀ k, k ∈ omega V →
      Ord (app (iterCritSeq d c) k) ∧ app (iterCritSeq d c) k ∈ lam := by
    intro k hk
    have hmem : app (iterCritSeq d c) k ∈ lam := hSeqFunD.app hk
    exact ⟨hl.1.1.mem hmem, hmem⟩
  -- 2. First-crossing index `k_* ∈ omega V` & `fstar = d^{[k_*]}` on `vRank χ`:
  obtain ⟨hkstarω, _, hκsub_θ, hθlam, _⟩ :=
    firstCrossingIdx_spec cpj.1 hκlam hcκ hSeqOrdD hSeqCofD
  have oθ : Ord θstar := (hSeqOrdD kstar hkstarω).1
  obtain ⟨hfstarFun, hfstarMem, _, _, cpfstar, _, _, _, _⟩ :=
    selfAppTower_spec cχ hdInt cpd hcχ kstar hkstarω
  have hVχM : vRank χ ∈ vRank τ := vRank_mem_vRank cτ cχ.ord hχτ
  have hfixVχ : app j (vRank χ) = vRank χ := by
    rw [ej.vRank_map cτ cχ.ord hχτ, hfixχ]
  have hfstarM : fstar ∈ vRank τ :=
    hM _ (cτ.funcs_mem hVχM hVχM) _ (mem_funcs.mpr hfstarFun)
  -- 3. P4(a) strict movement & cofinality of `j^m(θ_*)`:
  obtain ⟨_, hθSeqFun, hMonoθ, hCofθ⟩ :=
    least_rBC_p4a_strict_band_cofinal hl cτ hbsτ hlamτ ej cpj hκlam hfixlam oθ hκsub_θ hθlam
  -- 4. Pushforward of `(fstar, θstar)` along `j^m` (`m ∈ omega V`):
  have dInvE : D₁ (fun m =>
      app eSeq m ∈ vRank τ ∧
      RankElemEndo (vRank χ) (app eSeq m) ∧
      CriticalAt (app eSeq m) (app (iterCritSeq j θstar) m)) := by
    intro _ _ dm
    have dem := app_df (.par eSeq) dm
    have dθm := app_df (.par (iterCritSeq j θstar)) dm
    exact .and (.mem dem (.par (vRank τ)))
      (.and (RankElemEndo_df (.par (vRank χ)) dem) (CriticalAt_df dem dθm))
  have hChainE : ∀ m, m ∈ omega V →
      app eSeq m ∈ vRank τ ∧
      RankElemEndo (vRank χ) (app eSeq m) ∧
      CriticalAt (app eSeq m) (app (iterCritSeq j θstar) m) := by
    refine omega_induction _ dInvE ?_ ?_
    · unfold eSeq iterCritSeq
      rw [omegaRec_zero dj, omegaRec_zero dj]
      exact ⟨hfstarM, ⟨hfstarFun, fun x hx y hy => hfstarMem x y hx hy⟩, cpfstar⟩
    · intro m hm ⟨hemM, hemEndo, hcp_m⟩
      have hsne : app eSeq (succ m) = app j (app eSeq m) := omegaRec_succ dj hm
      have hsnθ : app (iterCritSeq j θstar) (succ m) = app j (app (iterCritSeq j θstar) m) :=
        omegaRec_succ dj hm
      have hθm_lam : app (iterCritSeq j θstar) m ∈ lam := hθSeqFun.app hm
      have hθm_M : app (iterCritSeq j θstar) m ∈ vRank τ :=
        ord_mem_vRank cτ.ord (cτ.ord.mem_trans hlamτ hθm_lam)
      have hjEndo : RankElemEndo (vRank χ) (app j (app eSeq m)) := by
        have h1 := (ej.preserves_MP2 (MP.RankElemEndo_mp cτ) hVχM hemM).mp hemEndo
        rwa [hfixVχ] at h1
      have hjCp : CriticalAt (app j (app eSeq m)) (app j (app (iterCritSeq j θstar) m)) :=
        (ej.preserves_MP2 (MP.CriticalAt_mp cτ) hemM hθm_M).mp hcp_m
      rw [hsne, hsnθ]
      exact ⟨ej.1.app hemM, hjEndo, hjCp⟩
  refine ⟨hkstarω, hκsub_θ, hθlam,
    fun m hm => ⟨(hChainE m hm).2.1, (hChainE m hm).2.2⟩,
    hMonoθ, hCofθ, ?_⟩
  -- 5. Pairwise distinctness via distinct critical points:
  intro m n hm hn hne heqE
  have cpm := (hChainE m hm).2.2
  have cpn := (hChainE n hn).2.2
  rw [← heqE] at cpn
  rcases (ord_of_mem_omega hm).trichotomy (ord_of_mem_omega hn) with hlt | hEq | hgt
  · exact cpm.2.1 (cpn.2.2 _ (hMonoθ m n hm hn hlt))
  · exact hne hEq
  · exact cpn.2.1 (cpm.2.2 _ (hMonoθ n m hn hm hgt))
where
  hd := hdInt

end

/-! ## 3. End-to-End `ModelsZFAxioms` First-Order `ZF` Lift -/

theorem ModelsZFAxioms.least_rBC_self_app_cofinal_crit_chain {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam τ j κ χ d c : V, LeastRankBerkeley lam →
      ClosedLimit τ → χ ∈ τ →
      Elementary (vRank τ) j → CriticalAt j κ → κ ∈ lam → app j lam = lam →
      ClosedLimit χ → betaStar lam ∈ χ → lam ∈ χ → app j χ = χ →
      IntElementary (vRank χ) d → CriticalAt d c → c ∈ κ → app d lam = lam →
      let kstar := firstCrossingIdx d c κ
      let θstar := app (iterCritSeq d c) kstar
      let fstar := app (selfAppTower χ d) kstar
      let eSeq := iterCritSeq j fstar
      kstar ∈ omega V ∧
      κ ⊆ θstar ∧ θstar ∈ lam ∧
      (∀ m, m ∈ omega V →
        RankElemEndo (vRank χ) (app eSeq m) ∧
        CriticalAt (app eSeq m) (app (iterCritSeq j θstar) m)) ∧
      (∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
        app (iterCritSeq j θstar) m ∈ app (iterCritSeq j θstar) n) ∧
      un (repl (omega V) (app (iterCritSeq j θstar))) = lam ∧
      (∀ m n, m ∈ omega V → n ∈ omega V → m ≠ n → app eSeq m ≠ app eSeq n) := by
  letI := m.modelsZF.interface
  intro lam τ j κ χ d c hl cτ hχτ ej cpj hκlam hfixlam cχ hbsχ hlamχ hfixχ hdInt cpd hcκ hfixd_lam
  exact Bk.least_rBC_self_app_cofinal_crit_chain
    hl cτ hχτ ej cpj hκlam hfixlam cχ hbsχ hlamχ hfixχ hdInt cpd hcκ hfixd_lam

end Bk
