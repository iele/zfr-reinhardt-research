import OneExtendibleAperiodicOrbitAndDedekindInfinitude

/-!
# Witness-Free Canonical Ketonen Filter `canonicalKetonenFilter κ ∈ V_{κ+2}`, Corona-vs.-Avoidance Dichotomy, & Rung 4 Transfinite Hartogs-`DC` Choice Cliff (`Wave 59 Gen-169`, `LW-515`)

23rd `extendible_cliff/` End-to-End First-Order `ZF` Module.
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless
`ZF` (**zero `AC`, zero `DC`** unless explicitly hypothesized in Rung 4):

1. **Breakthrough Discovery I — Witness-Free Canonical Ketonen Filter `canonicalKetonenFilter κ ∈ V_{κ+2}`**:
   - Note on `KW κ κ`: `KW κ κ` contains principal ultrafilters `prin κ α` (`α ∈ κ`), so we
     restrict to the cobounded (non-principal) Ketonen ultrafilters
     `nonprincipalKW κ := sep (KW κ κ) (fun u => ∀ α, α ∈ κ → diff κ (succ α) ∈ u)`,
     which always contains `trace p κ κ` for any 1-extendible witness `(κ, H, p)`.
   - Defines `minKetonenRank κ`, `minKetonenFiber κ`, `canonicalKetonenFilter κ`, and
     `canonicalKetonenIdeal κ`.
   - Proves `oneExtendible_minKetonenFiber_nonempty`, `canonicalKetonenFilter_mem_vRank_succ_succ`,
     `oneExtendible_canonicalKetonenFilter_proper_omegaComplete_cobounded`,
     universal witness-free `Elementary` invariance `closedRank_elem_fixes_canonicalKetonenFilter`,
     `selfLiftFixed` filter-preservation & the sharp corona-vs.-avoidance dichotomy
     `twoTargetOneExtendible_selfLiftFixed_flipSet_corona_or_movedSet_ideal`.
2. **Rung 4 — Exact Hartogs Number `hartogs X`, Transfinite Injective-Tree `DC`, & Choice Cliffs**:
   - Proves `mem_hartogs_iff`, `ord_hartogs`, `not_injFun_hartogs`, `ord_mem_hartogs_vRank`,
     `hartogs_limit_of_not_wellOrderable`, `transfiniteTreeDC_wellOrderable_or_inj`,
     `transfiniteTreeDC_hartogs_imp_wellOrderable`, `no_i1_rankSup_transfiniteTreeDC_hartogs`,
     `no_1extendible_firstOrderTR0_transfiniteTreeDC_hartogs`, and their `ModelsZFAxioms` lifts.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleCanonicalFilterAndTransfiniteDCCliff

variable {V : Type} [ZF V]

private theorem isVM_tr169 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem ex_mem_of_ne_empty169 {a : V} (h : a ≠ ∅) : ∃ x, x ∈ a := by
  apply Classical.byContradiction
  intro hno
  apply h
  exact ext fun x =>
    ⟨fun hx => (hno ⟨x, hx⟩).elim, fun hx => (not_mem_empty x hx).elim⟩

private theorem ord_un_of_all_ord169 {S : V} (hS : ∀ ρ, ρ ∈ S → Ord ρ) : Ord (un S) := by
  refine ⟨fun z hz w hw => ?_, fun z hz => ?_⟩
  · obtain ⟨ρ, hρ, hzρ⟩ := mem_un.mp hz
    exact mem_un.mpr ⟨ρ, hρ, (hS ρ hρ).1 z hzρ w hw⟩
  · obtain ⟨ρ, hρ, hzρ⟩ := mem_un.mp hz
    exact (hS ρ hρ).2 z hzρ

private theorem first_spec169 {h a : V} (oh : Ord h) (sub : a ⊆ h) (hn : a ≠ ∅) :
    first a ∈ a ∧ ∀ y, y ∈ a → first a ⊆ y := by
  obtain ⟨z, hz, hmin⟩ := oh.minimal sub hn
  have eq : first a = z := by
    apply desc_eq (p := fun x => x ∈ a ∧ ∀ y, y ∈ a → x ⊆ y) ⟨hz, hmin⟩
    intro w hw
    exact ext fun u => ⟨hw.2 z hz u, hmin w hw.1 u⟩
  rw [eq]
  exact ⟨hz, hmin⟩

private theorem oneExtendible_thin169 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    Thin κ := by
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  intro a ha s hs g hg
  have ha_v : a ∈ vRank κ := ord_mem_vRank oκ ha
  have hcl := vRank_limit_closed oκ cκ.omega_mem cκ.limit
  have hppa_v : pow (pow a) ∈ vRank κ := hcl.2.2.2.1 (hcl.2.2.2.1 ha_v)
  have hs_v : s ∈ vRank κ := hcl.2.2.2.2 hppa_v hs
  exact cκ.no_surj_vRank s hs_v s (fun _ h => h) g hg

private theorem ord_bound169 (X : V) : Ord (Height.bound X) := by
  unfold Height.bound
  apply ord_un_of_all_ord169
  intro ρ hρ
  obtain ⟨r, _, rfl⟩ := (mem_repl (show T₁ (Height.onRel X) by
    intro Γ x dx; exact Height.onRel_df (by definable) dx)).mp hρ
  unfold Height.onRel
  apply ord_un_of_all_ord169
  intro σ hσ
  obtain ⟨x, _, rfl⟩ := (mem_repl (show T₁ (fun x => Height.cover (Height.pointRank X r x)) by
    intro Γ z dz; exact Height.cover_df (Height.pointRank_df (by definable) (by definable) dz))).mp hσ
  unfold Height.cover
  by_cases ho : Ord (Height.pointRank X r x)
  · rw [ifSet_pos ho]; exact ho.succ
  · rw [ifSet_neg ho]; exact ord_empty

private theorem app_eq_of_uniq169 {f x y : V}
    (hmem : op x y ∈ f) (huniq : ∀ y₁ y₂, op x y₁ ∈ f → op x y₂ ∈ f → y₁ = y₂) :
    app f x = y := by
  unfold app
  exact desc_eq hmem fun y' hy' => huniq y' y hy' hmem

private theorem UP.emb4_169 {C : V → Prop} {p : V → V → V → V → V → Prop}
    (hp : UP C (Ctx.nil V).more.more.more.more
      (fun M i => p M i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {M N e x₁ x₂ x₃ x₄ : V} (hCM : C M) (hCN : C N) (ee : ElemEmb M N e)
    (h1 : x₁ ∈ M) (h2 : x₂ ∈ M) (h3 : x₃ ∈ M) (h4 : x₄ ∈ M) :
    p M x₁ x₂ x₃ x₄ ↔ p N (app e x₁) (app e x₂) (app e x₃) (app e x₄) := by
  let v : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
    match k with
    | ⟨0, _⟩ => i.1.1.1.2 | ⟨1, _⟩ => i.1.1.2 | ⟨2, _⟩ => i.1.2 | ⟨3, _⟩ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more.more.more.more) v := by
    constructor
    rintro _ (rfl | ⟨_, a1, rfl⟩)
    · exact ⟨⟨3, by omega⟩, fun _ => rfl⟩
    · rcases a1 with rfl | ⟨_, a2, rfl⟩
      · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
      · rcases a2 with rfl | ⟨_, a3, rfl⟩
        · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
        · rcases a3 with rfl | ⟨_, a4, _⟩
          · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
          · exact a4.elim
  obtain ⟨φ, hφ⟩ := hp.compile hn
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more.more) (((((), x₁), x₂), x₃), x₄) :=
    ((((InM.nil M ()).more h1).more h2).more h3).more h4
  have hiN : InM N (Γ := (Ctx.nil V).more.more.more.more)
      (((((), app e x₁), app e x₂), app e x₃), app e x₄) :=
    ((((InM.nil N ()).more (ee.1.app h1)).more (ee.1.app h2)).more
      (ee.1.app h3)).more (ee.1.app h4)
  have hvM : ∀ k, v (((((), x₁), x₂), x₃), x₄) k ∈ M := fun k => match k with
    | ⟨0, _⟩ => h1 | ⟨1, _⟩ => h2 | ⟨2, _⟩ => h3 | ⟨3, _⟩ => h4
  have hs := ee.2 φ _ hvM
  have hf : (fun k => app e (v (((((), x₁), x₂), x₃), x₄) k)) =
      v (((((), app e x₁), app e x₂), app e x₃), app e x₄) := by
    funext k; match k with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [hf] at hs
  exact (hφ M hCM _ hiM).symm.trans (hs.trans (hφ N hCN _ hiN))

/-! ## Section 1: Breakthrough Discovery I — Witness-Free Canonical Ketonen Filter `canonicalKetonenFilter κ ∈ V_{κ+2}` -/

/-- Cobounded (non-principal) Ketonen ultrafilters on `κ`. Excluding principal ultrafilters
    `prin κ α ∈ KW κ κ` guarantees coboundedness of `canonicalKetonenFilter κ`. -/
def nonprincipalKW (κ : V) : V :=
  sep (KW κ κ) (fun u => ∀ α, α ∈ κ → diff κ (succ α) ∈ u)

theorem mem_nonprincipalKW {κ u : V} :
    u ∈ nonprincipalKW κ ↔ u ∈ KW κ κ ∧ ∀ α, α ∈ κ → diff κ (succ α) ∈ u :=
  mem_sep (by definable)

/-- Minimum Ketonen rank among all cobounded (non-principal) Ketonen ultrafilters on `κ`. -/
def minKetonenRank (κ : V) : V :=
  first (repl (nonprincipalKW κ) (app (kRank κ κ)))

/-- Minimal-rank fiber of cobounded (non-principal) Ketonen ultrafilters on `κ`. -/
def minKetonenFiber (κ : V) : V :=
  sep (nonprincipalKW κ) (fun u => app (kRank κ κ) u = minKetonenRank κ)

theorem mem_minKetonenFiber {κ u : V} :
    u ∈ minKetonenFiber κ ↔ u ∈ nonprincipalKW κ ∧ app (kRank κ κ) u = minKetonenRank κ :=
  mem_sep (by unfold minKetonenRank nonprincipalKW; definable)

/-- Witness-free canonical Ketonen filter on `κ` (`∈ V_{κ+2}`). -/
def canonicalKetonenFilter (κ : V) : V :=
  sep (pow κ) (fun A => ∀ u, u ∈ minKetonenFiber κ → A ∈ u)

theorem mem_canonicalKetonenFilter {κ A : V} :
    A ∈ canonicalKetonenFilter κ ↔ A ⊆ κ ∧ ∀ u, u ∈ minKetonenFiber κ → A ∈ u := by
  unfold canonicalKetonenFilter
  rw [mem_sep (by unfold minKetonenFiber minKetonenRank nonprincipalKW; definable), mem_pow]

/-- Dual witness-free canonical Ketonen ideal on `κ` (`∈ V_{κ+2}`). -/
def canonicalKetonenIdeal (κ : V) : V :=
  sep (pow κ) (fun A => diff κ A ∈ canonicalKetonenFilter κ)

theorem mem_canonicalKetonenIdeal {κ A : V} :
    A ∈ canonicalKetonenIdeal κ ↔ A ⊆ κ ∧ diff κ A ∈ canonicalKetonenFilter κ := by
  unfold canonicalKetonenIdeal
  rw [mem_sep (by unfold canonicalKetonenFilter minKetonenFiber minKetonenRank nonprincipalKW; definable),
      mem_pow]

/-- Under any 1-extendible witness `(κ, H, p)`, `trace p κ κ ∈ nonprincipalKW κ`. -/
theorem oneExtendible_trace_mem_nonprincipalKW {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    trace p κ κ ∈ nonprincipalKW κ := by
  obtain ⟨hpκ, hκH, hfixV, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have htr_kw : trace p κ κ ∈ KW κ κ := oneExtendible_trace_mem_KW oκ oH ep cp hκH
  refine mem_nonprincipalKW.mpr ⟨htr_kw, fun α hα => ?_⟩
  have hdiff_sub : diff κ (succ α) ⊆ κ := fun _ hz => (mem_diff.mp hz).1
  refine mem_trace.mpr ⟨hdiff_sub, ?_⟩
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hsα_κ : succ α ∈ κ := cκ.limit α hα
  have hsαM : succ α ∈ vRank (succ κ) :=
    ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hsα_κ)
  have hdsαM : diff κ (succ α) ∈ vRank (succ κ) :=
    (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (hdiff_sub z hz)
  have hfix_sα : app p (succ α) = succ α := hfixV _ (ord_mem_vRank oκ hsα_κ)
  have hdiff_p : app p (diff κ (succ α)) = diff H (succ α) := by
    have h1 := (UP.emb3 (p := fun _ x y z => z = diff x y)
      (UP.isDiff isVM_tr169 UT.last.old.old UT.last.old .last)
      hMκ hMH ep hκM hsαM hdsαM).mp rfl
    rw [hpκ, hfix_sα] at h1
    exact h1
  rw [hdiff_p]
  refine mem_diff.mpr ⟨hκH, fun hκ_in => ?_⟩
  exact mem_not_self κ (oκ.mem_trans hsα_κ hκ_in)

/-- **Theorem 1.1 (`oneExtendible_minKetonenFiber_nonempty`)**:
    Under `OneExtendible`, `minKetonenRank κ` is an ordinal minimizing `app (kRank κ κ)` on
    `nonprincipalKW κ`, and `minKetonenFiber κ` is nonempty. -/
theorem oneExtendible_minKetonenFiber_nonempty {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    Ord (minKetonenRank κ) ∧
    (∀ u, u ∈ nonprincipalKW κ → minKetonenRank κ ⊆ app (kRank κ κ) u) ∧
    (∃ u, u ∈ minKetonenFiber κ) := by
  have th : Thin κ := oneExtendible_thin169 oκ oH ep cp
  have hwf : WFOn (KW κ κ) (KRel κ κ) := th.kwf oκ
  have htr_np : trace p κ κ ∈ nonprincipalKW κ :=
    oneExtendible_trace_mem_nonprincipalKW oκ oH ep cp
  let S := repl (nonprincipalKW κ) (app (kRank κ κ))
  have dRk : T₁ (app (kRank κ κ)) := by definable
  have hS_ord : ∀ ρ, ρ ∈ S → Ord ρ := by
    intro ρ hρ
    obtain ⟨u, hu, rfl⟩ := (mem_repl dRk).mp hρ
    exact hwf.rankOrd (KRel_def κ κ) (mem_nonprincipalKW.mp hu).1
  have hS_ne : S ≠ ∅ := by
    intro h0
    have hm : app (kRank κ κ) (trace p κ κ) ∈ S :=
      (mem_repl dRk).mpr ⟨trace p κ κ, htr_np, rfl⟩
    rw [h0] at hm
    exact not_mem_empty _ hm
  let γ := un S
  have oγ : Ord γ := ord_un_of_all_ord169 hS_ord
  have hsub_sγ : S ⊆ succ γ := fun ρ hρ => by
    have oρ : Ord ρ := hS_ord ρ hρ
    have hρ_sub : ρ ⊆ γ := fun z hz => mem_un.mpr ⟨ρ, hρ, hz⟩
    rcases (oρ.subset_iff oγ).mp hρ_sub with hlt | heq
    · exact mem_succ.mpr (.inl hlt)
    · exact mem_succ.mpr (.inr heq)
  obtain ⟨hmin_mem, hmin_le⟩ := first_spec169 oγ.succ hsub_sγ hS_ne
  have omin : Ord (minKetonenRank κ) := hS_ord _ hmin_mem
  obtain ⟨u₀, hu₀_np, hu₀_rk⟩ := (mem_repl dRk).mp hmin_mem
  refine ⟨omin, fun u hu => hmin_le _ ((mem_repl dRk).mpr ⟨u, hu, rfl⟩),
    ⟨u₀, mem_minKetonenFiber.mpr ⟨hu₀_np, hu₀_rk.symm⟩⟩⟩

/-- **Theorem 1.2 (`canonicalKetonenFilter_mem_vRank_succ_succ`)**:
    `canonicalKetonenFilter κ ∈ V_{κ+2}` and `canonicalKetonenIdeal κ ∈ V_{κ+2}`. -/
theorem canonicalKetonenFilter_mem_vRank_succ_succ {κ : V} (oκ : Ord κ) :
    canonicalKetonenFilter κ ∈ vRank (succ (succ κ)) ∧
    canonicalKetonenIdeal κ ∈ vRank (succ (succ κ)) := by
  have hpow_sub : pow κ ⊆ vRank (succ κ) := by
    rw [vRank_succ oκ]
    intro A hA
    exact mem_pow.mpr fun z hz => ord_mem_vRank oκ (mem_pow.mp hA z hz)
  have hfilt : canonicalKetonenFilter κ ∈ vRank (succ (succ κ)) := by
    rw [vRank_succ oκ.succ, mem_pow]
    intro A hA
    exact hpow_sub A (mem_pow.mpr (mem_canonicalKetonenFilter.mp hA).1)
  have hideal : canonicalKetonenIdeal κ ∈ vRank (succ (succ κ)) := by
    rw [vRank_succ oκ.succ, mem_pow]
    intro A hA
    exact hpow_sub A (mem_pow.mpr (mem_canonicalKetonenIdeal.mp hA).1)
  exact ⟨hfilt, hideal⟩

/-- **Theorem 1.3 (`oneExtendible_canonicalKetonenFilter_proper_omegaComplete_cobounded`)**:
    Under `OneExtendible`, `canonicalKetonenFilter κ` is a proper, `ω^V`-complete,
    cobounded (non-principal) filter on `κ`. -/
theorem oneExtendible_canonicalKetonenFilter_proper_omegaComplete_cobounded {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    (∅ : V) ∉ canonicalKetonenFilter κ ∧
    κ ∈ canonicalKetonenFilter κ ∧
    (∀ A B, A ∈ canonicalKetonenFilter κ → B ∈ canonicalKetonenFilter κ →
      cap A B ∈ canonicalKetonenFilter κ) ∧
    (∀ A B, A ∈ canonicalKetonenFilter κ → B ⊆ κ → A ⊆ B →
      B ∈ canonicalKetonenFilter κ) ∧
    OmegaComplete κ (canonicalKetonenFilter κ) ∧
    (∀ α, α ∈ κ → diff κ (succ α) ∈ canonicalKetonenFilter κ) := by
  obtain ⟨_, _, ⟨u₀, hu₀⟩⟩ := oneExtendible_minKetonenFiber_nonempty oκ oH ep cp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hmem := (mem_canonicalKetonenFilter.mp h0).2 u₀ hu₀
    have hu₀_u : Ultra κ u₀ :=
      ultra_of_mem_KW (mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu₀).1).1
    exact empty_not_mem_ultra hu₀_u hmem
  · refine mem_canonicalKetonenFilter.mpr ⟨fun _ h => h, fun u hu => ?_⟩
    exact (ultra_of_mem_KW (mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu).1).1).full
  · intro A B hA hB
    obtain ⟨hAs, hAm⟩ := mem_canonicalKetonenFilter.mp hA
    obtain ⟨hBs, hBm⟩ := mem_canonicalKetonenFilter.mp hB
    refine mem_canonicalKetonenFilter.mpr ⟨fun _ hz => hAs _ (mem_cap.mp hz).1, fun u hu => ?_⟩
    exact (ultra_of_mem_KW (mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu).1).1).cap_mem
      (hAm u hu) (hBm u hu)
  · intro A B hA hBs hAB
    obtain ⟨hAs, hAm⟩ := mem_canonicalKetonenFilter.mp hA
    refine mem_canonicalKetonenFilter.mpr ⟨hBs, fun u hu => ?_⟩
    have hu_u : Ultra κ u :=
      ultra_of_mem_KW (mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu).1).1
    have hcap : cap A B = A := ext fun z =>
      ⟨fun h => (mem_cap.mp h).1, fun h => mem_cap.mpr ⟨h, hAB z h⟩⟩
    exact ((hu_u.cap_iff hAs hBs).mp (hcap.symm ▸ hAm u hu)).2
  · intro F hF_fun hF_in
    refine mem_canonicalKetonenFilter.mpr
      ⟨fun _ hx => ((mem_sep (by definable)).mp hx).1, fun u hu => ?_⟩
    have hu_kw : u ∈ KW κ κ := (mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu).1).1
    exact kw_omega_complete oκ (fun _ h => h) hu_kw F hF_fun
      (fun n hn => (mem_canonicalKetonenFilter.mp (hF_in n hn)).2 u hu)
  · intro α hα
    refine mem_canonicalKetonenFilter.mpr ⟨fun _ hz => (mem_diff.mp hz).1, fun u hu => ?_⟩
    exact (mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu).1).2 α hα

/-! ### Universal Witness-Free `Elementary` Invariance of `canonicalKetonenFilter κ` -/

/-- `UP IsVModel` predicate for `K = nonprincipalKW a`. -/
def IsNonprincipalKWM (M a K : V) : Prop :=
  (∀ u, u ∈ K → InKWM M a a u ∧
    ∀ α, α ∈ a → ∃ s, s ∈ M ∧ s = succ α ∧ ∃ d, d ∈ M ∧ d = diff a s ∧ d ∈ u) ∧
  (∀ u, u ∈ M → (InKWM M a a u ∧
    ∀ α, α ∈ a → ∃ s, s ∈ M ∧ s = succ α ∧ ∃ d, d ∈ M ∧ d = diff a s ∧ d ∈ u) → u ∈ K)

theorem UP.isNonprincipalKWM {Γ : Ctx V} {a K : V → Γ.I → V}
    (da : UT IsVModel Γ a) (dK : UT IsVModel Γ K) :
    UP IsVModel Γ (fun M i => IsNonprincipalKWM M (a M i) (K M i)) := by
  have dCob : UP IsVModel Γ.more (fun M i =>
      ∀ α, α ∈ a M i.1 → ∃ s, s ∈ M ∧ s = succ α ∧ ∃ d, d ∈ M ∧ d = diff (a M i.1) s ∧ d ∈ i.2) :=
    UP.ball isVM_tr169 da.old
      (.ex (.and (UP.isSucc isVM_tr169 UT.last.old .last)
        (.ex (.and (UP.isDiff isVM_tr169 da.old.old.old.old UT.last.old .last)
          (.mem .last UT.last.old.old.old)))))
  have dNP : UP IsVModel Γ.more (fun M i =>
      InKWM M (a M i.1) (a M i.1) i.2 ∧
      ∀ α, α ∈ a M i.1 → ∃ s, s ∈ M ∧ s = succ α ∧ ∃ d, d ∈ M ∧ d = diff (a M i.1) s ∧ d ∈ i.2) :=
    .and (UP.inKWM da.old da.old .last) dCob
  exact .and (UP.ball isVM_tr169 dK dNP) (.all (.imp dNP (.mem .last dK.old)))

theorem isNonprincipalKWM_iff {M a K : V} (hM : IsVModel M) (haB : InBase M a)
    (hKM : K ∈ M) :
    IsNonprincipalKWM M a K ↔ K = nonprincipalKW a := by
  have hKWB : InBase M (KW a a) := haB.pow.pow.sub (KW_sub a a)
  have hiff : ∀ u, u ∈ M →
      ((InKWM M a a u ∧ ∀ α, α ∈ a → ∃ s, s ∈ M ∧ s = succ α ∧
        ∃ d, d ∈ M ∧ d = diff a s ∧ d ∈ u) ↔
        u ∈ nonprincipalKW a) := by
    intro u _
    rw [inKWM_iff hM haB haB, mem_nonprincipalKW]
    constructor
    · rintro ⟨huk, hcob⟩
      refine ⟨huk, fun α hα => ?_⟩
      obtain ⟨s, _, rfl, d, _, rfl, hdu⟩ := hcob α hα
      exact hdu
    · rintro ⟨huk, hcob⟩
      refine ⟨huk, fun α hα => ?_⟩
      exact ⟨succ α, (InBase.of_mem hM haB.mem hα).succ.mem, rfl,
        diff a (succ α), haB.diff.mem, rfl, hcob α hα⟩
  constructor
  · rintro ⟨h1, h2⟩
    apply ext; intro u
    constructor
    · intro huK
      exact (hiff u (hM.trans _ hKM u huK)).mp (h1 u huK)
    · intro huNP
      have huM : u ∈ M := hM.trans _ hKWB.mem u (mem_nonprincipalKW.mp huNP).1
      exact h2 u huM ((hiff u huM).mpr huNP)
  · rintro rfl
    refine ⟨fun u hu => (hiff u (hM.trans _ hKWB.mem u (mem_nonprincipalKW.mp hu).1)).mpr hu,
      fun u huM h => (hiff u huM).mp h⟩

/-- `UP IsVModel` predicate for `ρ = minKetonenRank a` given `NP = nonprincipalKW a` and `kr = kRank a a`. -/
def IsMinRankM (M NP kr ρ : V) : Prop :=
  Ord ρ ∧ (∃ u, u ∈ NP ∧ op u ρ ∈ kr) ∧
  (∀ u, u ∈ NP → ∀ σ, σ ∈ M → op u σ ∈ kr → ρ ⊆ σ)

theorem UP.isMinRankM {Γ : Ctx V} {NP kr ρ : V → Γ.I → V}
    (dNP : UT IsVModel Γ NP) (dkr : UT IsVModel Γ kr) (dρ : UT IsVModel Γ ρ) :
    UP IsVModel Γ (fun M i => IsMinRankM M (NP M i) (kr M i) (ρ M i)) :=
  .and (UP.ord isVM_tr169 dρ)
    (.and (UP.bex isVM_tr169 dNP (UP.opMem isVM_tr169 .last dρ.old dkr.old))
      (UP.ball isVM_tr169 dNP (.all (.imp (UP.opMem isVM_tr169 UT.last.old .last dkr.old.old)
        (UP.ball isVM_tr169 dρ.old.old (.mem .last UT.last.old))))))

/-- `UP IsVModel` predicate for `F = canonicalKetonenFilter a` given `pa = pow a` and `Fib = minKetonenFiber a`. -/
def IsCanFilterM (pa Fib F : V) : Prop :=
  (∀ A, A ∈ F → A ∈ pa) ∧
  (∀ A, A ∈ pa → (A ∈ F ↔ ∀ u, u ∈ Fib → A ∈ u))

theorem UP.isCanFilterM {Γ : Ctx V} {pa Fib F : V → Γ.I → V}
    (dpa : UT IsVModel Γ pa) (dFib : UT IsVModel Γ Fib) (dF : UT IsVModel Γ F) :
    UP IsVModel Γ (fun M i => IsCanFilterM (pa M i) (Fib M i) (F M i)) :=
  .and (UP.ball isVM_tr169 dF (.mem .last dpa.old))
    (UP.ball isVM_tr169 dpa (.iff (.mem .last dF.old) (UP.ball isVM_tr169 dFib.old (.mem UT.last.old .last))))

/-- **Theorem 1.4 (`closedRank_elem_fixes_canonicalKetonenFilter`)**:
    Universal witness-free `Elementary` invariance: for ANY `OneExtendible` witness `(κ, H, p)`
    and ANY `es : Elementary (vRank H) s` with `app s κ = κ`, `s` fixes `KW κ κ`, `kRank κ κ`,
    `nonprincipalKW κ`, `minKetonenRank κ`, `minKetonenFiber κ`, `canonicalKetonenFilter κ`,
    and `canonicalKetonenIdeal κ`! -/
theorem closedRank_elem_fixes_canonicalKetonenFilter {κ H p s : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (es : Elementary (vRank H) s) (hsκ : app s κ = κ) :
    app s (KW κ κ) = KW κ κ ∧
    app s (kRank κ κ) = kRank κ κ ∧
    app s (nonprincipalKW κ) = nonprincipalKW κ ∧
    app s (minKetonenRank κ) = minKetonenRank κ ∧
    app s (minKetonenFiber κ) = minKetonenFiber κ ∧
    app s (canonicalKetonenFilter κ) = canonicalKetonenFilter κ ∧
    app s (canonicalKetonenIdeal κ) = canonicalKetonenIdeal κ := by
  obtain ⟨_, hκH, _, _, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have ee : ElemEmb (vRank H) (vRank H) s := es.toElemEmb
  have hκB : InBase (vRank H) κ := ⟨H, cH, .inl rfl, ord_mem_vRank oH hκH⟩
  have thκ : Thin κ := oneExtendible_thin169 oκ oH ep cp
  have hwfκ : WFOn (KW κ κ) (KRel κ κ) := thκ.kwf oκ
  have hKWB : InBase (vRank H) (KW κ κ) := hκB.pow.pow.sub (KW_sub κ κ)
  have hkrM : kRank κ κ ∈ vRank H := (hKWB.rank_of_wf (KRel_def κ κ) hwfκ).mem
  have hNPB : InBase (vRank H) (nonprincipalKW κ) :=
    hKWB.sub (fun _ h => (mem_nonprincipalKW.mp h).1)
  have hFibB : InBase (vRank H) (minKetonenFiber κ) :=
    hNPB.sub (fun _ h => (mem_minKetonenFiber.mp h).1)
  obtain ⟨omin, hmin_le, ⟨u₀, hu₀⟩⟩ := oneExtendible_minKetonenFiber_nonempty oκ oH ep cp
  have hmin_eq_u₀ : app (kRank κ κ) u₀ = minKetonenRank κ :=
    (mem_minKetonenFiber.mp hu₀).2
  have hkr_fun : IsFun (kRank κ κ) (KW κ κ) (repl (KW κ κ) (app (kRank κ κ))) :=
    isFun_rank (KRel_def κ κ) fun u hu => (mem_repl (by definable)).mpr ⟨u, hu, rfl⟩
  have hminM : minKetonenRank κ ∈ vRank H := by
    have hu₀_kw : u₀ ∈ KW κ κ := (mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu₀).1).1
    rw [← hmin_eq_u₀]
    exact hMH.val_mem hkrM (hkr_fun.op_mem.mpr ⟨hu₀_kw, rfl⟩)
  have hpaM : pow κ ∈ vRank H := hκB.pow.mem
  have hFB : InBase (vRank H) (canonicalKetonenFilter κ) :=
    hκB.pow.sub (fun _ h => mem_pow.mpr (mem_canonicalKetonenFilter.mp h).1)
  have hIB : InBase (vRank H) (canonicalKetonenIdeal κ) :=
    hκB.pow.sub (fun _ h => mem_pow.mpr (mem_canonicalKetonenIdeal.mp h).1)
  -- 1. `app s (KW κ κ) = KW κ κ`
  have hsKW : app s (KW κ κ) = KW κ κ := by
    let pKW : V → V → V → Prop := fun M a K =>
      (∀ u, u ∈ K → InKWM M a a u) ∧ (∀ u, u ∈ M → InKWM M a a u → u ∈ K)
    have dpKW : UP IsVModel (Ctx.nil V).more.more (fun M i => pKW M i.1.2 i.2) :=
      .and (UP.ball isVM_tr169 .last (UP.inKWM UT.last.old.old UT.last.old.old .last))
        (.all (.imp (UP.inKWM UT.last.old.old UT.last.old.old .last) (.mem .last UT.last.old)))
    have h1 := (UP.emb2 dpKW hMH hMH ee hκB.mem hKWB.mem).mp
      ⟨fun u hu => (inKWM_iff hMH hκB hκB).mpr hu,
       fun u _ h => (inKWM_iff hMH hκB hκB).mp h⟩
    rw [hsκ] at h1
    apply ext; intro u
    constructor
    · intro hu; exact (inKWM_iff hMH hκB hκB).mp (h1.1 u hu)
    · intro hu; exact h1.2 u (hMH.trans _ hKWB.mem u hu) ((inKWM_iff hMH hκB hκB).mpr hu)
  -- 2. `app s (kRank κ κ) = kRank κ κ`
  have hskr : app s (kRank κ κ) = kRank κ κ := by
    have h1 := (UP.emb2 (UP.isKRankM UT.last.old .last) hMH hMH ee hκB.mem hkrM).mp
      ((isKRankM_iff hMH hκB oκ thκ hkrM).mpr rfl)
    rw [hsκ] at h1
    exact (isKRankM_iff hMH hκB oκ thκ (ee.1.app hkrM)).mp h1
  -- 3. `app s (nonprincipalKW κ) = nonprincipalKW κ`
  have hsNP : app s (nonprincipalKW κ) = nonprincipalKW κ := by
    have h1 := (UP.emb2 (UP.isNonprincipalKWM UT.last.old .last) hMH hMH ee hκB.mem hNPB.mem).mp
      ((isNonprincipalKWM_iff hMH hκB hNPB.mem).mpr rfl)
    rw [hsκ] at h1
    exact (isNonprincipalKWM_iff hMH hκB (ee.1.app hNPB.mem)).mp h1
  -- 4. `app s (minKetonenRank κ) = minKetonenRank κ`
  have hsMin : app s (minKetonenRank κ) = minKetonenRank κ := by
    have hsrc : IsMinRankM (vRank H) (nonprincipalKW κ) (kRank κ κ) (minKetonenRank κ) := by
      refine ⟨omin,
        ⟨u₀, (mem_minKetonenFiber.mp hu₀).1,
          hkr_fun.op_mem.mpr ⟨(mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu₀).1).1,
            hmin_eq_u₀.symm⟩⟩,
        fun u hu σ _ hop => ?_⟩
      exact (hkr_fun.op_mem.mp hop).2 ▸ hmin_le u hu
    have h1 := (UP.emb3 (UP.isMinRankM UT.last.old.old UT.last.old .last)
      hMH hMH ee hNPB.mem hkrM hminM).mp hsrc
    rw [hsNP, hskr] at h1
    obtain ⟨_, ⟨u₁, hu₁NP, hu₁op⟩, hsle⟩ := h1
    have hle1 : minKetonenRank κ ⊆ app s (minKetonenRank κ) :=
      (hkr_fun.op_mem.mp hu₁op).2 ▸ hmin_le u₁ hu₁NP
    have hle2 : app s (minKetonenRank κ) ⊆ minKetonenRank κ :=
      hsle u₀ (mem_minKetonenFiber.mp hu₀).1 (minKetonenRank κ) hminM
        (hkr_fun.op_mem.mpr ⟨(mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu₀).1).1,
          hmin_eq_u₀.symm⟩)
    exact ext fun z => ⟨fun h => hle2 z h, fun h => hle1 z h⟩
  -- 5. `app s (minKetonenFiber κ) = minKetonenFiber κ`
  have hsFib : app s (minKetonenFiber κ) = minKetonenFiber κ := by
    let pFib : V → V → V → V → V → Prop := fun _ NP kr ρ Fib =>
      (∀ u, u ∈ Fib → u ∈ NP ∧ op u ρ ∈ kr) ∧
      (∀ u, u ∈ NP → op u ρ ∈ kr → u ∈ Fib)
    have dFibP : UP IsVModel (Ctx.nil V).more.more.more.more
        (fun M idx => pFib M idx.1.1.1.2 idx.1.1.2 idx.1.2 idx.2) :=
      .and (UP.ball isVM_tr169 .last
            (.and (.mem .last UT.last.old.old.old.old)
              (UP.opMem isVM_tr169 .last UT.last.old.old UT.last.old.old.old)))
        (UP.ball isVM_tr169 UT.last.old.old.old
          (.imp (UP.opMem isVM_tr169 .last UT.last.old.old UT.last.old.old.old)
            (.mem .last UT.last.old)))
    have hsrc : pFib (vRank H) (nonprincipalKW κ) (kRank κ κ) (minKetonenRank κ)
        (minKetonenFiber κ) :=
      ⟨fun u hu => ⟨(mem_minKetonenFiber.mp hu).1,
          hkr_fun.op_mem.mpr ⟨(mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu).1).1,
            (mem_minKetonenFiber.mp hu).2.symm⟩⟩,
       fun u hu hop => mem_minKetonenFiber.mpr ⟨hu, (hkr_fun.op_mem.mp hop).2.symm⟩⟩
    have h1 := (UP.emb4_169 dFibP hMH hMH ee hNPB.mem hkrM hminM hFibB.mem).mp hsrc
    rw [hsNP, hskr, hsMin] at h1
    apply ext; intro u
    constructor
    · intro hu
      obtain ⟨huNP, hop⟩ := h1.1 u hu
      exact mem_minKetonenFiber.mpr ⟨huNP, (hkr_fun.op_mem.mp hop).2.symm⟩
    · intro hu
      obtain ⟨huNP, hrk⟩ := mem_minKetonenFiber.mp hu
      exact h1.2 u huNP (hkr_fun.op_mem.mpr ⟨(mem_nonprincipalKW.mp huNP).1, hrk.symm⟩)
  -- 6. `app s (pow κ) = pow κ`
  have hspow : app s (pow κ) = pow κ := by
    have h1 := (UP.emb2 (p := fun _ x y => y = pow x)
      (UP.isPow isVM_tr169 (fun _ m _ _ => m.sub_closed) UT.last.old .last)
      hMH hMH ee hκB.mem hpaM).mp rfl
    rw [hsκ] at h1
    exact h1
  -- 7. `app s (canonicalKetonenFilter κ) = canonicalKetonenFilter κ`
  have hsFilt : app s (canonicalKetonenFilter κ) = canonicalKetonenFilter κ := by
    have hsrc : IsCanFilterM (pow κ) (minKetonenFiber κ) (canonicalKetonenFilter κ) :=
      ⟨fun A hA => mem_pow.mpr (mem_canonicalKetonenFilter.mp hA).1,
       fun A hA => by
         rw [mem_canonicalKetonenFilter]
         exact ⟨fun h => h.2, fun h => ⟨mem_pow.mp hA, h⟩⟩⟩
    have h1 := (UP.emb3 (p := fun _ pa Fib F => IsCanFilterM pa Fib F)
      (UP.isCanFilterM UT.last.old.old UT.last.old .last)
      hMH hMH ee hpaM hFibB.mem hFB.mem).mp hsrc
    rw [hspow, hsFib] at h1
    apply ext; intro A
    constructor
    · intro hA
      have hAp : A ∈ pow κ := h1.1 A hA
      exact mem_canonicalKetonenFilter.mpr ⟨mem_pow.mp hAp, (h1.2 A hAp).mp hA⟩
    · intro hA
      have hAp : A ∈ pow κ := mem_pow.mpr (mem_canonicalKetonenFilter.mp hA).1
      exact (h1.2 A hAp).mpr (mem_canonicalKetonenFilter.mp hA).2
  -- 8. `app s (canonicalKetonenIdeal κ) = canonicalKetonenIdeal κ`
  have hsIdeal : app s (canonicalKetonenIdeal κ) = canonicalKetonenIdeal κ := by
    let pId : V → V → V → V → V → Prop := fun M a pa F I =>
      (∀ A, A ∈ I → A ∈ pa ∧ ∃ d, d ∈ M ∧ d = diff a A ∧ d ∈ F) ∧
      (∀ A, A ∈ pa → (∃ d, d ∈ M ∧ d = diff a A ∧ d ∈ F) → A ∈ I)
    have dId : UP IsVModel (Ctx.nil V).more.more.more.more
        (fun M idx => pId M idx.1.1.1.2 idx.1.1.2 idx.1.2 idx.2) :=
      .and (UP.ball isVM_tr169 .last
            (.and (.mem .last UT.last.old.old.old)
              (.ex (.and (UP.isDiff isVM_tr169 UT.last.old.old.old.old.old UT.last.old .last)
                (.mem .last UT.last.old.old.old)))))
        (UP.ball isVM_tr169 UT.last.old.old
          (.imp (.ex (.and (UP.isDiff isVM_tr169 UT.last.old.old.old.old.old UT.last.old .last)
            (.mem .last UT.last.old.old.old)))
            (.mem .last UT.last.old)))
    have hsrc : pId (vRank H) κ (pow κ) (canonicalKetonenFilter κ) (canonicalKetonenIdeal κ) :=
      ⟨fun A hA => by
          obtain ⟨hAs, hdF⟩ := mem_canonicalKetonenIdeal.mp hA
          exact ⟨mem_pow.mpr hAs, diff κ A, hκB.diff.mem, rfl, hdF⟩,
       fun A hAp ⟨d, _, hd, hdF⟩ =>
          mem_canonicalKetonenIdeal.mpr ⟨mem_pow.mp hAp, hd ▸ hdF⟩⟩
    have h1 := (UP.emb4_169 dId hMH hMH ee hκB.mem hpaM hFB.mem hIB.mem).mp hsrc
    rw [hsκ, hspow, hsFilt] at h1
    apply ext; intro A
    constructor
    · intro hA
      obtain ⟨hAp, d, _, hd, hdF⟩ := h1.1 A hA
      exact mem_canonicalKetonenIdeal.mpr ⟨mem_pow.mp hAp, hd ▸ hdF⟩
    · intro hA
      obtain ⟨hAs, hdF⟩ := mem_canonicalKetonenIdeal.mp hA
      exact h1.2 A (mem_pow.mpr hAs) ⟨diff κ A, hκB.diff.mem, rfl, hdF⟩
  exact ⟨hsKW, hskr, hsNP, hsMin, hsFib, hsFilt, hsIdeal⟩

/-- **Theorem 1.5a (`twoTargetOneExtendible_liftFun_selfLiftFixed_preserves_canonicalKetonenFilter`)**:
    For any `ElemEmb` witness `p₁ : V_{κ+1} ≺ V_{H₁+1}`, `q : V_κ ≺ V_κ` with `crit(q) = c ∈ κ`,
    and `N ∈ omega V` where `s := app p₁ (selfLiftFixed κ q N)` fixes `κ` and
    `canonicalKetonenFilter κ` (in particular, for ANY `Elementary (vRank H₁) s` fixing `κ` via
    `closedRank_elem_fixes_canonicalKetonenFilter`), `liftFun κ (selfLiftFixed κ q N)` preserves
    `canonicalKetonenFilter κ` on all subsets `Z ⊆ κ`! -/
theorem twoTargetOneExtendible_liftFun_selfLiftFixed_preserves_canonicalKetonenFilter
    {κ H₁ p₁ q c N : V}
    (oκ : Ord κ) (oH₁ : Ord H₁)
    (ep₁ : ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁) (cp₁ : CriticalAt p₁ κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hN : N ∈ omega V)
    (hfixκ : app (app p₁ (selfLiftFixed κ q N)) κ = κ)
    (hfixF : app (app p₁ (selfLiftFixed κ q N)) (canonicalKetonenFilter κ) =
      canonicalKetonenFilter κ)
    (hpresMem : ∀ Z, Z ∈ vRank H₁ →
      (Z ∈ canonicalKetonenFilter κ ↔
        app (app p₁ (selfLiftFixed κ q N)) Z ∈
          app (app p₁ (selfLiftFixed κ q N)) (canonicalKetonenFilter κ))) :
    ∀ Z, Z ⊆ κ →
      (Z ∈ canonicalKetonenFilter κ ↔
        liftFun κ (selfLiftFixed κ q N) Z ∈ canonicalKetonenFilter κ) := by
  obtain ⟨_, hκH₁, _, _, cH₁⟩ := OneExtendible.props oκ oH₁ ep₁ cp₁
  have hpush := pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa oκ oH₁ ep₁ cp₁ eq cqc hcκ hN hfixκ
  intro Z hZ
  have hsκ_H₁ : succ κ ∈ H₁ := cH₁.limit κ hκH₁
  have hZ_vH₁ : Z ∈ vRank H₁ :=
    trans_vRank oH₁ _ (vRank_mem_vRank oH₁ hsκ_H₁) _ (by
      rw [vRank_succ oκ]
      exact mem_pow.mpr fun z hz => ord_mem_vRank oκ (hZ z hz))
  have h := hpresMem Z hZ_vH₁
  rw [hfixF, hpush.2.2.2.2 Z hZ] at h
  exact h

/-- **Theorem 1.5b (`twoTargetOneExtendible_selfLiftFixed_flipSet_corona_or_movedSet_ideal`)**:
    Sharp Corona-vs.-Avoidance Dichotomy for `q_N := selfLiftFixed κ q N`:
    Whenever `liftFun κ q_N` preserves `canonicalKetonenFilter κ` on subsets of `κ`,
    **EITHER** `flipSet κ q_N` splits the minimal Ketonen fiber into its indeterminate corona
    (`flipSet κ q_N ∉ canonicalKetonenFilter κ ∧ flipSet κ q_N ∉ canonicalKetonenIdeal κ`,
    forcing `∃ u₁ u₂ ∈ minKetonenFiber κ, u₁ ≠ u₂`),
    **OR** `movedSet q_N κ ∈ canonicalKetonenIdeal κ` (`diff κ (movedSet q_N κ) ∈ canonicalKetonenFilter κ`)! -/
theorem twoTargetOneExtendible_selfLiftFixed_flipSet_corona_or_movedSet_ideal
    {κ H p q c N : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hN : N ∈ omega V)
    (hpres : ∀ Z, Z ⊆ κ →
      (Z ∈ canonicalKetonenFilter κ ↔
        liftFun κ (selfLiftFixed κ q N) Z ∈ canonicalKetonenFilter κ))
    (hpresDiff : ∀ Z, Z ⊆ κ →
      liftFun κ (selfLiftFixed κ q N) (diff κ Z) =
        diff κ (liftFun κ (selfLiftFixed κ q N) Z)) :
    let qN := selfLiftFixed κ q N
    (flipSet κ qN ∉ canonicalKetonenFilter κ ∧
      flipSet κ qN ∉ canonicalKetonenIdeal κ ∧
      ∃ u₁ u₂, u₁ ∈ minKetonenFiber κ ∧ u₂ ∈ minKetonenFiber κ ∧ u₁ ≠ u₂) ∨
    movedSet qN κ ∈ canonicalKetonenIdeal κ := by
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.2⟩
  let qN := selfLiftFixed κ q N
  obtain ⟨_, hSD_eq⟩ := flipSet_symDiff_eq_movedSet_selfLiftFixed cκ hωReg eq cqc hcκ hN
  let A := flipSet κ qN
  let B := liftFun κ qN A
  have hA_sub : A ⊆ κ := flipSet_sub κ qN
  have hM_sub : movedSet qN κ ⊆ κ := fun _ hx => (mem_movedSet.mp hx).1
  obtain ⟨_, _, hcap, hup, _, _⟩ :=
    oneExtendible_canonicalKetonenFilter_proper_omegaComplete_cobounded oκ oH ep cp
  by_cases hAF : A ∈ canonicalKetonenFilter κ
  · right
    have hBF : B ∈ canonicalKetonenFilter κ := (hpres A hA_sub).mp hAF
    have hAB_F : cap A B ∈ canonicalKetonenFilter κ := hcap A B hAF hBF
    have hAB_sub : cap A B ⊆ diff κ (movedSet qN κ) := by
      intro x hx
      obtain ⟨hxA, hxB⟩ := mem_cap.mp hx
      refine mem_diff.mpr ⟨hA_sub x hxA, fun hMx => ?_⟩
      rw [← hSD_eq] at hMx
      rcases mem_symDiff.mp hMx with ⟨_, hnotB⟩ | ⟨_, hnotA⟩
      · exact hnotB hxB
      · exact hnotA hxA
    exact mem_canonicalKetonenIdeal.mpr
      ⟨hM_sub, hup _ _ hAB_F (fun _ h => (mem_diff.mp h).1) hAB_sub⟩
  · by_cases hAI : A ∈ canonicalKetonenIdeal κ
    · right
      have hdAF : diff κ A ∈ canonicalKetonenFilter κ := (mem_canonicalKetonenIdeal.mp hAI).2
      have hdA_sub : diff κ A ⊆ κ := fun _ h => (mem_diff.mp h).1
      have hdBF : diff κ B ∈ canonicalKetonenFilter κ := by
        have h1 := (hpres (diff κ A) hdA_sub).mp hdAF
        rwa [hpresDiff A hA_sub] at h1
      have hAB_F : cap (diff κ A) (diff κ B) ∈ canonicalKetonenFilter κ := hcap _ _ hdAF hdBF
      have hAB_sub : cap (diff κ A) (diff κ B) ⊆ diff κ (movedSet qN κ) := by
        intro x hx
        obtain ⟨hxdA, hxdB⟩ := mem_cap.mp hx
        refine mem_diff.mpr ⟨(mem_diff.mp hxdA).1, fun hMx => ?_⟩
        rw [← hSD_eq] at hMx
        rcases mem_symDiff.mp hMx with ⟨hxA, _⟩ | ⟨hxB, _⟩
        · exact (mem_diff.mp hxdA).2 hxA
        · exact (mem_diff.mp hxdB).2 hxB
      exact mem_canonicalKetonenIdeal.mpr
        ⟨hM_sub, hup _ _ hAB_F (fun _ h => (mem_diff.mp h).1) hAB_sub⟩
    · left
      have hex_not : ∃ u₂, u₂ ∈ minKetonenFiber κ ∧ A ∉ u₂ := by
        apply Classical.byContradiction; intro hno
        exact hAF (mem_canonicalKetonenFilter.mpr
          ⟨hA_sub, fun u hu => Classical.byContradiction fun hna => hno ⟨u, hu, hna⟩⟩)
      have hex_in : ∃ u₁, u₁ ∈ minKetonenFiber κ ∧ A ∈ u₁ := by
        apply Classical.byContradiction; intro hno
        exact hAI (mem_canonicalKetonenIdeal.mpr ⟨hA_sub,
          mem_canonicalKetonenFilter.mpr ⟨fun _ h => (mem_diff.mp h).1, fun u hu => by
            have hu_u : Ultra κ u :=
              ultra_of_mem_KW (mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu).1).1
            exact (hu_u.diff_iff hA_sub).mpr (fun hA => hno ⟨u, hu, hA⟩)⟩⟩)
      obtain ⟨u₁, hu₁, hmem₁⟩ := hex_in
      obtain ⟨u₂, hu₂, hnmem₂⟩ := hex_not
      refine ⟨hAF, hAI, u₁, u₂, hu₁, hu₂, ?_⟩
      intro heq
      subst heq
      exact hnmem₂ hmem₁


/-! ### Section 1.6: Unconditional Single-Witness `selfLiftFixed` Auto-Invariance & Corona Dichotomy -/

/-- Minimal-rank fiber nonemptiness from `(Ord a, Thin a, ∃ u ∈ nonprincipalKW a)` alone. -/
theorem thin_minKetonenFiber_nonempty {a : V}
    (oa : Ord a) (tha : Thin a) (hne : ∃ u, u ∈ nonprincipalKW a) :
    Ord (minKetonenRank a) ∧
    (∀ u, u ∈ nonprincipalKW a → minKetonenRank a ⊆ app (kRank a a) u) ∧
    (∃ u, u ∈ minKetonenFiber a) := by
  have hwf : WFOn (KW a a) (KRel a a) := tha.kwf oa
  obtain ⟨u_w, hu_w⟩ := hne
  let S := repl (nonprincipalKW a) (app (kRank a a))
  have dRk : T₁ (app (kRank a a)) := by definable
  have hS_ord : ∀ ρ, ρ ∈ S → Ord ρ := by
    intro ρ hρ
    obtain ⟨u, hu, rfl⟩ := (mem_repl dRk).mp hρ
    exact hwf.rankOrd (KRel_def a a) (mem_nonprincipalKW.mp hu).1
  have hS_ne : S ≠ ∅ := by
    intro h0
    have hm : app (kRank a a) u_w ∈ S := (mem_repl dRk).mpr ⟨u_w, hu_w, rfl⟩
    rw [h0] at hm
    exact not_mem_empty _ hm
  let γ := un S
  have oγ : Ord γ := ord_un_of_all_ord169 hS_ord
  have hsub_sγ : S ⊆ succ γ := fun ρ hρ => by
    have oρ : Ord ρ := hS_ord ρ hρ
    have hρ_sub : ρ ⊆ γ := fun z hz => mem_un.mpr ⟨ρ, hρ, hz⟩
    rcases (oρ.subset_iff oγ).mp hρ_sub with hlt | heq
    · exact mem_succ.mpr (.inl hlt)
    · exact mem_succ.mpr (.inr heq)
  obtain ⟨hmin_mem, hmin_le⟩ := first_spec169 oγ.succ hsub_sγ hS_ne
  have omin : Ord (minKetonenRank a) := hS_ord _ hmin_mem
  obtain ⟨u₀, hu₀_np, hu₀_rk⟩ := (mem_repl dRk).mp hmin_mem
  refine ⟨omin, fun u hu => hmin_le _ ((mem_repl dRk).mpr ⟨u, hu, rfl⟩),
    ⟨u₀, mem_minKetonenFiber.mpr ⟨hu₀_np, hu₀_rk.symm⟩⟩⟩

/-- Uniform two-variable `UP IsVModel` characterization of `F = canonicalKetonenFilter a`
    at any `ClosedRank a` with `nonprincipalKW a ≠ ∅`. -/
def IsCanonicalFilterRelM (M a F : V) : Prop :=
  Ord a ∧ ClosedRankM M a ∧
  ∃ pa, pa ∈ M ∧ pa = pow a ∧
  ∃ NP, NP ∈ M ∧ IsNonprincipalKWM M a NP ∧
  ∃ kr, kr ∈ M ∧ IsKRankM M a kr ∧
  ∃ ρ, ρ ∈ M ∧ IsMinRankM M NP kr ρ ∧
  ∃ Fib, Fib ∈ M ∧
    ((∀ u, u ∈ Fib → u ∈ NP ∧ op u ρ ∈ kr) ∧ (∀ u, u ∈ NP → op u ρ ∈ kr → u ∈ Fib)) ∧
  IsCanFilterM pa Fib F

theorem UP.isCanonicalFilterRelM {Γ : Ctx V} {a F : V → Γ.I → V}
    (da : UT IsVModel Γ a) (dF : UT IsVModel Γ F) :
    UP IsVModel Γ (fun M i => IsCanonicalFilterRelM M (a M i) (F M i)) :=
  .and (UP.ord isVM_tr169 da)
    (.and (UP.closedRankM da)
      (.ex (.and (UP.isPow isVM_tr169 (fun _ m _ _ => m.sub_closed) da.old .last)
        (.ex (.and (UP.isNonprincipalKWM da.old.old .last)
          (.ex (.and (UP.isKRankM da.old.old.old .last)
            (.ex (.and (UP.isMinRankM UT.last.old.old UT.last.old .last)
              (.ex (.and
                (.and
                  (UP.ball isVM_tr169 .last
                    (.and (.mem .last UT.last.old.old.old.old)
                      (UP.opMem isVM_tr169 .last UT.last.old.old UT.last.old.old.old)))
                  (UP.ball isVM_tr169 UT.last.old.old.old
                    (.imp (UP.opMem isVM_tr169 .last UT.last.old.old UT.last.old.old.old)
                      (.mem .last UT.last.old))))
                (UP.isCanFilterM UT.last.old.old.old.old .last
                  dF.old.old.old.old.old))))))))))))

theorem isCanonicalFilterRelM_iff {M a F : V}
    (hM : IsVModel M) (haB : InBase M a) (hFM : F ∈ M) :
    IsCanonicalFilterRelM M a F ↔
      Ord a ∧ ClosedRank a ∧ (∃ u, u ∈ nonprincipalKW a) ∧ F = canonicalKetonenFilter a := by
  constructor
  · rintro ⟨oa, caM, pa, _, rfl, NP, hNPM, hNP, kr, hkrM, hkr, ρ, _, hmin, Fib, _, hFib, hCF⟩
    have ca : ClosedRank a := (closedRankM_iff hM haB.mem).mp caM
    have tha : Thin a := ca.thin
    have hNP_eq : NP = nonprincipalKW a := (isNonprincipalKWM_iff hM haB hNPM).mp hNP
    subst hNP_eq
    have hkr_eq : kr = kRank a a := (isKRankM_iff hM haB oa tha hkrM).mp hkr
    subst hkr_eq
    obtain ⟨_, ⟨u₁, hu₁NP, hu₁op⟩, hρ_le⟩ := hmin
    have hne : ∃ u, u ∈ nonprincipalKW a := ⟨u₁, hu₁NP⟩
    obtain ⟨omin, hmin_le, ⟨u₀, hu₀⟩⟩ := thin_minKetonenFiber_nonempty oa tha hne
    have hwf : WFOn (KW a a) (KRel a a) := tha.kwf oa
    have hKWB : InBase M (KW a a) := haB.pow.pow.sub (KW_sub a a)
    have hkrM' : kRank a a ∈ M := (hKWB.rank_of_wf (KRel_def a a) hwf).mem
    have hkr_fun : IsFun (kRank a a) (KW a a) (repl (KW a a) (app (kRank a a))) :=
      isFun_rank (KRel_def a a) fun u hu => (mem_repl (by definable)).mpr ⟨u, hu, rfl⟩
    have hmin_eq_u₀ : app (kRank a a) u₀ = minKetonenRank a := (mem_minKetonenFiber.mp hu₀).2
    have hminM : minKetonenRank a ∈ M := by
      rw [← hmin_eq_u₀]
      exact hM.val_mem hkrM'
        (hkr_fun.op_mem.mpr ⟨(mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu₀).1).1, rfl⟩)
    have hle1 : minKetonenRank a ⊆ ρ := (hkr_fun.op_mem.mp hu₁op).2 ▸ hmin_le u₁ hu₁NP
    have hle2 : ρ ⊆ minKetonenRank a :=
      hρ_le u₀ (mem_minKetonenFiber.mp hu₀).1 (minKetonenRank a) hminM
        (hkr_fun.op_mem.mpr ⟨(mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu₀).1).1,
          hmin_eq_u₀.symm⟩)
    have hρ_eq : ρ = minKetonenRank a := ext fun z => ⟨fun h => hle2 z h, fun h => hle1 z h⟩
    subst hρ_eq
    have hFib_eq : Fib = minKetonenFiber a := by
      apply ext; intro u
      constructor
      · intro hu
        obtain ⟨huNP, hop⟩ := hFib.1 u hu
        exact mem_minKetonenFiber.mpr ⟨huNP, (hkr_fun.op_mem.mp hop).2.symm⟩
      · intro hu
        obtain ⟨huNP, hrk⟩ := mem_minKetonenFiber.mp hu
        exact hFib.2 u huNP (hkr_fun.op_mem.mpr ⟨(mem_nonprincipalKW.mp huNP).1, hrk.symm⟩)
    subst hFib_eq
    refine ⟨oa, ca, hne, ?_⟩
    apply ext; intro A
    constructor
    · intro hA
      have hAp : A ∈ pow a := hCF.1 A hA
      exact mem_canonicalKetonenFilter.mpr ⟨mem_pow.mp hAp, (hCF.2 A hAp).mp hA⟩
    · intro hA
      have hAp : A ∈ pow a := mem_pow.mpr (mem_canonicalKetonenFilter.mp hA).1
      exact (hCF.2 A hAp).mpr (mem_canonicalKetonenFilter.mp hA).2
  · rintro ⟨oa, ca, hne, rfl⟩
    have tha : Thin a := ca.thin
    have hwf : WFOn (KW a a) (KRel a a) := tha.kwf oa
    have hKWB : InBase M (KW a a) := haB.pow.pow.sub (KW_sub a a)
    have hkrM : kRank a a ∈ M := (hKWB.rank_of_wf (KRel_def a a) hwf).mem
    have hNPB : InBase M (nonprincipalKW a) :=
      hKWB.sub (fun _ h => (mem_nonprincipalKW.mp h).1)
    have hFibB : InBase M (minKetonenFiber a) :=
      hNPB.sub (fun _ h => (mem_minKetonenFiber.mp h).1)
    obtain ⟨omin, hmin_le, ⟨u₀, hu₀⟩⟩ := thin_minKetonenFiber_nonempty oa tha hne
    have hmin_eq_u₀ : app (kRank a a) u₀ = minKetonenRank a := (mem_minKetonenFiber.mp hu₀).2
    have hkr_fun : IsFun (kRank a a) (KW a a) (repl (KW a a) (app (kRank a a))) :=
      isFun_rank (KRel_def a a) fun u hu => (mem_repl (by definable)).mpr ⟨u, hu, rfl⟩
    have hminM : minKetonenRank a ∈ M := by
      rw [← hmin_eq_u₀]
      exact hM.val_mem hkrM
        (hkr_fun.op_mem.mpr ⟨(mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu₀).1).1, rfl⟩)
    refine ⟨oa, (closedRankM_iff hM haB.mem).mpr ca,
      pow a, haB.pow.mem, rfl,
      nonprincipalKW a, hNPB.mem, (isNonprincipalKWM_iff hM haB hNPB.mem).mpr rfl,
      kRank a a, hkrM, (isKRankM_iff hM haB oa tha hkrM).mpr rfl,
      minKetonenRank a, hminM,
      ⟨omin, ⟨u₀, (mem_minKetonenFiber.mp hu₀).1,
        hkr_fun.op_mem.mpr ⟨(mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu₀).1).1,
          hmin_eq_u₀.symm⟩⟩,
       fun u hu σ _ hop => (hkr_fun.op_mem.mp hop).2 ▸ hmin_le u hu⟩,
      minKetonenFiber a, hFibB.mem,
      ⟨fun u hu => ⟨(mem_minKetonenFiber.mp hu).1,
        hkr_fun.op_mem.mpr ⟨(mem_nonprincipalKW.mp (mem_minKetonenFiber.mp hu).1).1,
          (mem_minKetonenFiber.mp hu).2.symm⟩⟩,
       fun u hu hop => mem_minKetonenFiber.mpr ⟨hu, (hkr_fun.op_mem.mp hop).2.symm⟩⟩,
      ⟨fun A hA => mem_pow.mpr (mem_canonicalKetonenFilter.mp hA).1,
       fun A hAp => by
         rw [mem_canonicalKetonenFilter]
         exact ⟨fun h => h.2, fun h => ⟨mem_pow.mp hAp, h⟩⟩⟩⟩

/-- `f` preserves set difference `diff` across all elements of `V₀`. -/
def DiffHomMapM (M V₀ f : V) : Prop :=
  ∀ u, u ∈ V₀ → ∀ v, v ∈ V₀ → ∀ w, w ∈ V₀ → w = diff u v →
    ∀ fu, fu ∈ M → op u fu ∈ f →
    ∀ fv, fv ∈ M → op v fv ∈ f →
    ∀ fw, fw ∈ M → op w fw ∈ f →
      fw = diff fu fv

theorem UP.diffHomMapM {Γ : Ctx V} {V₀ f : V → Γ.I → V}
    (dV : UT IsVModel Γ V₀) (df : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => DiffHomMapM M (V₀ M i) (f M i)) :=
  UP.ball isVM_tr169 dV
    (UP.ball isVM_tr169 dV.old
      (UP.ball isVM_tr169 dV.old.old
        (.imp (UP.isDiff isVM_tr169 UT.last.old.old UT.last.old .last)
          (.all (.imp (UP.opMem isVM_tr169 UT.last.old.old.old .last df.old.old.old.old)
            (.all (.imp (UP.opMem isVM_tr169 UT.last.old.old.old .last df.old.old.old.old.old)
              (.all (.imp (UP.opMem isVM_tr169 UT.last.old.old.old .last df.old.old.old.old.old.old)
                (UP.isDiff isVM_tr169 UT.last.old.old UT.last.old .last))))))))))

/-- `f` preserves `IsCanonicalFilterRelM` across all pairs `(a, F) ∈ V₀²`. -/
def CanFilterRelMapM (M V₀ f : V) : Prop :=
  ∀ a, a ∈ V₀ → ∀ F, F ∈ V₀ →
    IsCanonicalFilterRelM M a F →
    ∀ fa, fa ∈ M → op a fa ∈ f →
    ∀ fF, fF ∈ M → op F fF ∈ f →
      IsCanonicalFilterRelM M fa fF

theorem UP.canFilterRelMapM {Γ : Ctx V} {V₀ f : V → Γ.I → V}
    (dV : UT IsVModel Γ V₀) (df : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => CanFilterRelMapM M (V₀ M i) (f M i)) :=
  UP.ball isVM_tr169 dV
    (UP.ball isVM_tr169 dV.old
      (.imp (UP.isCanonicalFilterRelM UT.last.old .last)
        (.all (.imp (UP.opMem isVM_tr169 UT.last.old.old .last df.old.old.old)
          (.all (.imp (UP.opMem isVM_tr169 UT.last.old.old .last df.old.old.old.old)
            (UP.isCanonicalFilterRelM UT.last.old .last)))))))

/-- Every `qn := selfLiftFixed κ q n` (`n ∈ omega V`) preserves both `DiffHomMapM` and
    `CanFilterRelMapM` on `vRank κ` inside `vRank (succ κ)`. -/
theorem selfLiftFixed_diff_and_canFilter_hom {κ q : V}
    (cκ : ClosedRank κ)
    (hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ)
    (eq : Elementary (vRank κ) q) :
    ∀ n, n ∈ omega V →
      let qn := selfLiftFixed κ q n
      DiffHomMapM (vRank (succ κ)) (vRank κ) qn ∧
      CanFilterRelMapM (vRank (succ κ)) (vRank κ) qn := by
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have hMs : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  have dq : T₁ (app q) := by definable
  obtain ⟨hendo, _⟩ := fixedCutIterTower_endo_and_mono cκ eq
  have heval_all := selfLiftFixed_isFun_and_eval cκ hωReg eq
  have hcommon3 : ∀ a₁ a₂ a₃,
      a₁ ∈ vRank κ → a₂ ∈ vRank κ → a₃ ∈ vRank κ →
      ∃ η, η ∈ qFixedCuts κ q ∧ Ord η ∧ η ∈ κ ∧
        a₁ ∈ vRank η ∧ a₂ ∈ vRank η ∧ a₃ ∈ vRank η := by
    intro a₁ a₂ a₃ h₁ h₂ h₃
    obtain ⟨ξ₁, hξ₁, hs₁⟩ := (mem_vRank_iff cκ.ord).mp h₁
    obtain ⟨ξ₂, hξ₂, hs₂⟩ := (mem_vRank_iff cκ.ord).mp h₂
    obtain ⟨ξ₃, hξ₃, hs₃⟩ := (mem_vRank_iff cκ.ord).mp h₃
    obtain ⟨_, h12, h1_12, h2_12⟩ := ord_bin_in_of_mem cκ.ord hξ₁ hξ₂
    obtain ⟨oξ, hξκ, h12_ξ, h3_ξ⟩ := ord_bin_in_of_mem cκ.ord h12 hξ₃
    let ξ := bin (bin ξ₁ ξ₂) ξ₃
    have hsξκ : succ ξ ∈ κ := cκ.limit ξ hξκ
    obtain ⟨oη, hηκ, hsξη, _, _, hqη⟩ := limitOrbitCeiling_props cκ hωReg eq hsξκ
    let η := limitOrbitCeiling q (succ ξ)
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
    exact ⟨η, mem_qFixedCuts.mpr ⟨hηκ, hqη⟩, oη, hηκ,
      hto_η hξ₁ (fun z hz => h12_ξ z (h1_12 z hz)) hs₁,
      hto_η hξ₂ (fun z hz => h12_ξ z (h2_12 z hz)) hs₂,
      hto_η hξ₃ h3_ξ hs₃⟩
  let CutCan169M : V → V → V → V → Prop := fun M _ Vη w =>
    DiffHomMapM M Vη w ∧ CanFilterRelMapM M Vη w
  have dCutCan169M : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => CutCan169M M idx.1.1.2 idx.1.2 idx.2) :=
    .and (UP.diffHomMapM UT.last.old .last) (UP.canFilterRelMapM UT.last.old .last)
  have hCut : ∀ η, η ∈ qFixedCuts κ q → Ord η → η ∈ κ →
      ∀ n, n ∈ omega V → CutCan169M (vRank κ) η (vRank η) (app (fixedCutIterTower q η) n) := by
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
    have hbase : CutCan169M (vRank κ) η (vRank η) (graph (vRank η) (app q)) := by
      constructor
      · intro u hu v hv w hw hdiff fu _ hfu fv _ hfv fw _ hfw
        rw [hu0_eq hu hfu, hu0_eq hv hfv, hu0_eq hw hfw]
        exact (UP.emb3 (p := fun _ x y z => z = diff x y)
          (UP.isDiff isVM_tr169 UT.last.old.old UT.last.old .last)
          hM hM ee (hsub hu) (hsub hv) (hsub hw)).mp hdiff
      · intro a ha F hF hrel fa _ hfa fF _ hfF
        rw [hu0_eq ha hfa, hu0_eq hF hfF]
        exact (UP.emb2 (UP.isCanonicalFilterRelM UT.last.old .last)
          hM hM ee (hsub ha) (hsub hF)).mp hrel
    exact fun n hn => by
      have h := up3_step_iter_holds cκ eq dCutCan169M
        (fun m hm => by rw [ha_η m hm]; exact hηM)
        (fun m hm => by rw [hb_vη m hm]; exact hvηM)
        (fun m hm => ((hendo η hηC).2 m hm).2)
        hbase n hn
      rwa [ha_η n hn, hb_vη n hn] at h
  intro n hn
  obtain ⟨hqn_fun, heval_n⟩ := heval_all n hn
  have hsub_Ms : ∀ {u : V}, u ∈ vRank κ → u ∈ vRank (succ κ) :=
    fun {u} hu => vRank_mono_mem cκ.ord.succ (self_mem_succ κ) u hu
  have hcan_eq : ∀ {a F : V}, a ∈ vRank κ → F ∈ vRank κ →
      (IsCanonicalFilterRelM (vRank (succ κ)) a F ↔ IsCanonicalFilterRelM (vRank κ) a F) := by
    intro a F ha hF
    exact (isCanonicalFilterRelM_iff hMs ⟨κ, cκ, .inr rfl, ha⟩ (hsub_Ms hF)).trans
      (isCanonicalFilterRelM_iff hM ⟨κ, cκ, .inl rfl, ha⟩ hF).symm
  constructor
  · intro u hu v hv w hw hdiff fu _ hfu fv _ hfv fw _ hfw
    obtain ⟨η, hηC, oη, hηκ, huη, hvη, hwη⟩ := hcommon3 u v w hu hv hw
    have hwn := ((hendo η hηC).2 n hn).1
    have hfu_eq : fu = app (app (fixedCutIterTower q η) n) u :=
      (hqn_fun.op_mem.mp hfu).2.trans (heval_n η hηC u huη)
    have hfv_eq : fv = app (app (fixedCutIterTower q η) n) v :=
      (hqn_fun.op_mem.mp hfv).2.trans (heval_n η hηC v hvη)
    have hfw_eq : fw = app (app (fixedCutIterTower q η) n) w :=
      (hqn_fun.op_mem.mp hfw).2.trans (heval_n η hηC w hwη)
    have hfu_κ : fu ∈ vRank κ := (hqn_fun.op_mem.mp hfu).2 ▸ hqn_fun.app hu
    have hfv_κ : fv ∈ vRank κ := (hqn_fun.op_mem.mp hfv).2 ▸ hqn_fun.app hv
    have hfw_κ : fw ∈ vRank κ := (hqn_fun.op_mem.mp hfw).2 ▸ hqn_fun.app hw
    exact (hCut η hηC oη hηκ n hn).1 u huη v hvη w hwη hdiff
      fu hfu_κ (hwn.op_mem.mpr ⟨huη, hfu_eq⟩)
      fv hfv_κ (hwn.op_mem.mpr ⟨hvη, hfv_eq⟩)
      fw hfw_κ (hwn.op_mem.mpr ⟨hwη, hfw_eq⟩)
  · intro a ha F hF hrel fa _ hfa fF _ hfF
    obtain ⟨η, hηC, oη, hηκ, haη, hFη, _⟩ := hcommon3 a F F ha hF hF
    have hwn := ((hendo η hηC).2 n hn).1
    have hfa_eq : fa = app (app (fixedCutIterTower q η) n) a :=
      (hqn_fun.op_mem.mp hfa).2.trans (heval_n η hηC a haη)
    have hfF_eq : fF = app (app (fixedCutIterTower q η) n) F :=
      (hqn_fun.op_mem.mp hfF).2.trans (heval_n η hηC F hFη)
    have hfa_κ : fa ∈ vRank κ := (hqn_fun.op_mem.mp hfa).2 ▸ hqn_fun.app ha
    have hfF_κ : fF ∈ vRank κ := (hqn_fun.op_mem.mp hfF).2 ▸ hqn_fun.app hF
    exact (hcan_eq hfa_κ hfF_κ).mpr
      ((hCut η hηC oη hηκ n hn).2 a haη F hFη ((hcan_eq ha hF).mp hrel)
        fa hfa_κ (hwn.op_mem.mpr ⟨haη, hfa_eq⟩)
        fF hfF_κ (hwn.op_mem.mpr ⟨hFη, hfF_eq⟩))

/-- **Theorem 1.6 (`oneExtendible_unconditional_selfLiftFixed_preserves_canonicalKetonenFilter_and_dichotomy`)**:
    **100% Unconditional Single-Witness `OneExtendible` Canonical Ketonen Filter Auto-Invariance &
    Corona-vs.-Avoidance Dichotomy (Zero `AC`, Zero `DC`, Zero Extra Hypotheses!)**:
    Given **any single** 1-extendible witness `(κ, H₁, p₁)` and **any** `Elementary (vRank κ) q`
    with `CriticalAt q c` (`c ∈ κ`), there exists `M ∈ omega V` such that for **every**
    `N ∈ omega V` with `M ⊆ N`, setting `q_N := selfLiftFixed κ q N` and `s := app p₁ q_N`:
    1. `app s κ = κ` and `app s (canonicalKetonenFilter κ) = canonicalKetonenFilter κ`;
    2. `∀ Z, Z ⊆ κ → (Z ∈ canonicalKetonenFilter κ ↔ liftFun κ q_N Z ∈ canonicalKetonenFilter κ)`;
    3. `∀ Z, Z ⊆ κ → (Z ∈ canonicalKetonenIdeal κ ↔ liftFun κ q_N Z ∈ canonicalKetonenIdeal κ)`;
    4. **Sharp Corona-vs.-Avoidance Dichotomy**:
       `(flipSet κ q_N ∉ canonicalKetonenFilter κ ∧ flipSet κ q_N ∉ canonicalKetonenIdeal κ ∧
         ∃ u₁ u₂, u₁ ∈ minKetonenFiber κ ∧ u₂ ∈ minKetonenFiber κ ∧ u₁ ≠ u₂) ∨
        movedSet q_N κ ∈ canonicalKetonenIdeal κ`! -/
theorem oneExtendible_unconditional_selfLiftFixed_preserves_canonicalKetonenFilter_and_dichotomy
    {κ H₁ p₁ q c : V}
    (oκ : Ord κ) (oH₁ : Ord H₁)
    (ep₁ : ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁) (cp₁ : CriticalAt p₁ κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ M, M ∈ omega V ∧ ∀ N, N ∈ omega V → M ⊆ N →
      let qN := selfLiftFixed κ q N
      let s := app p₁ qN
      app s κ = κ ∧
      app s (canonicalKetonenFilter κ) = canonicalKetonenFilter κ ∧
      (∀ Z, Z ⊆ κ →
        (Z ∈ canonicalKetonenFilter κ ↔ liftFun κ qN Z ∈ canonicalKetonenFilter κ)) ∧
      (∀ Z, Z ⊆ κ →
        (Z ∈ canonicalKetonenIdeal κ ↔ liftFun κ qN Z ∈ canonicalKetonenIdeal κ)) ∧
      ((flipSet κ qN ∉ canonicalKetonenFilter κ ∧
        flipSet κ qN ∉ canonicalKetonenIdeal κ ∧
        ∃ u₁ u₂, u₁ ∈ minKetonenFiber κ ∧ u₂ ∈ minKetonenFiber κ ∧ u₁ ≠ u₂) ∨
       movedSet qN κ ∈ canonicalKetonenIdeal κ) := by
  obtain ⟨hp₁κ, hκH₁, _, cκ, cH₁⟩ := OneExtendible.props oκ oH₁ ep₁ cp₁
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH₁ ep₁ cp₁ cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH₁ ep₁ cp₁ cκ.omega_mem hg).2.2⟩
  obtain ⟨M, hMω, hM_fixκ⟩ :=
    oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH₁ ep₁ cp₁ eq κ hκH₁
  refine ⟨M, hMω, fun N hNω hMN => ?_⟩
  let qN := selfLiftFixed κ q N
  let s := app p₁ qN
  have hs_κ : app s κ = κ := hM_fixκ N hNω hMN
  obtain ⟨_, _, hgood_all⟩ := selfLiftFixed_smallRowGood_and_crit cκ hωReg eq cqc hcκ
  obtain ⟨hqN_fun, _, _, _⟩ := hgood_all N hNω
  obtain ⟨hs_fun, _, _, _, hs_lift⟩ :=
    pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa oκ oH₁ ep₁ cp₁ eq cqc hcκ hNω hs_κ
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH₁ : IsVModel (vRank (succ H₁)) := Or.inr ⟨H₁, cH₁, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hvκM : vRank κ ∈ vRank (succ κ) := vRank_mem_vRank_succ oκ
  have hqN_M : qN ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hqN_fun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hx (hqN_fun.app hx)
  have hp_vκ : app p₁ (vRank κ) = vRank H₁ := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hMκ hMH₁ ep₁ hκM hvκM).mp
      ((isVRankM_iff hMκ oκ hκM hvκM).mpr rfl)
    rw [hp₁κ] at h1
    exact (isVRankM_iff hMH₁ oH₁ (ord_mem_vRank oH₁.succ (self_mem_succ H₁))
      (ep₁.1.app hvκM)).mp h1
  have hBasicH₁ : BasicHomMapM (vRank (succ H₁)) (vRank H₁) s := by
    have h1 := (UP.emb2 (p := fun M a b => BasicHomMapM M a b)
      (UP.basicHomMapM UT.last.old .last) hMκ hMH₁ ep₁ hvκM hqN_M).mp
      (selfLiftFixed_structural_hom cκ hωReg eq N hNω).2.1
    rwa [hp_vκ] at h1
  obtain ⟨hDiffκ, hCanκ⟩ := selfLiftFixed_diff_and_canFilter_hom cκ hωReg eq N hNω
  have hDiffH₁ : DiffHomMapM (vRank (succ H₁)) (vRank H₁) s := by
    have h1 := (UP.emb2 (p := fun M a b => DiffHomMapM M a b)
      (UP.diffHomMapM UT.last.old .last) hMκ hMH₁ ep₁ hvκM hqN_M).mp hDiffκ
    rwa [hp_vκ] at h1
  have hCanH₁ : CanFilterRelMapM (vRank (succ H₁)) (vRank H₁) s := by
    have h1 := (UP.emb2 (p := fun M a b => CanFilterRelMapM M a b)
      (UP.canFilterRelMapM UT.last.old .last) hMκ hMH₁ ep₁ hvκM hqN_M).mp hCanκ
    rwa [hp_vκ] at h1
  have hsub_MH₁ : ∀ {u : V}, u ∈ vRank H₁ → u ∈ vRank (succ H₁) :=
    fun {u} hu => vRank_mono_mem oH₁.succ (self_mem_succ H₁) u hu
  have hκ_H₁ : κ ∈ vRank H₁ := ord_mem_vRank oH₁ hκH₁
  have hκB₁ : InBase (vRank (succ H₁)) κ := ⟨H₁, cH₁, .inr rfl, hκ_H₁⟩
  have hsκ_H₁ : succ κ ∈ H₁ := cH₁.limit κ hκH₁
  have hs2κ_H₁ : succ (succ κ) ∈ H₁ := cH₁.limit (succ κ) hsκ_H₁
  have hF_H₁ : canonicalKetonenFilter κ ∈ vRank H₁ :=
    vRank_mono_mem oH₁ hs2κ_H₁ _ (canonicalKetonenFilter_mem_vRank_succ_succ oκ).1
  have hs_F : app s (canonicalKetonenFilter κ) = canonicalKetonenFilter κ := by
    have hIn : IsCanonicalFilterRelM (vRank (succ H₁)) κ (canonicalKetonenFilter κ) :=
      (isCanonicalFilterRelM_iff hMH₁ hκB₁ (hsub_MH₁ hF_H₁)).mpr
        ⟨oκ, cκ, ⟨trace p₁ κ κ, oneExtendible_trace_mem_nonprincipalKW oκ oH₁ ep₁ cp₁⟩, rfl⟩
    have hOut := hCanH₁ κ hκ_H₁ (canonicalKetonenFilter κ) hF_H₁ hIn
      κ (hsub_MH₁ hκ_H₁) (hs_fun.op_mem.mpr ⟨hκ_H₁, hs_κ.symm⟩)
      (app s (canonicalKetonenFilter κ)) (hsub_MH₁ (hs_fun.app hF_H₁))
      (hs_fun.op_mem.mpr ⟨hF_H₁, rfl⟩)
    exact ((isCanonicalFilterRelM_iff hMH₁ hκB₁
      (hsub_MH₁ (hs_fun.app hF_H₁))).mp hOut).2.2.2
  have hpresMem : ∀ Z, Z ∈ vRank H₁ →
      (Z ∈ canonicalKetonenFilter κ ↔ app s Z ∈ app s (canonicalKetonenFilter κ)) :=
    fun Z hZ => hBasicH₁.2.2 Z hZ (canonicalKetonenFilter κ) hF_H₁
      (app s Z) (hsub_MH₁ (hs_fun.app hZ)) (hs_fun.op_mem.mpr ⟨hZ, rfl⟩)
      (app s (canonicalKetonenFilter κ)) (hsub_MH₁ (hs_fun.app hF_H₁))
      (hs_fun.op_mem.mpr ⟨hF_H₁, rfl⟩)
  have hpresF : ∀ Z, Z ⊆ κ →
      (Z ∈ canonicalKetonenFilter κ ↔ liftFun κ qN Z ∈ canonicalKetonenFilter κ) :=
    twoTargetOneExtendible_liftFun_selfLiftFixed_preserves_canonicalKetonenFilter
      oκ oH₁ ep₁ cp₁ eq cqc hcκ hNω hs_κ hs_F hpresMem
  have hsub_to_vH₁ : ∀ {W : V}, W ⊆ κ → W ∈ vRank H₁ := fun {W} hW =>
    trans_vRank oH₁ _ (vRank_mem_vRank oH₁ hsκ_H₁) _ (by
      rw [vRank_succ oκ]
      exact mem_pow.mpr fun z hz => ord_mem_vRank oκ (hW z hz))
  have hpresDiff : ∀ Z, Z ⊆ κ →
      liftFun κ qN (diff κ Z) = diff κ (liftFun κ qN Z) := by
    intro Z hZ
    have hdZ_sub : diff κ Z ⊆ κ := fun _ h => (mem_diff.mp h).1
    have hZ_H₁ : Z ∈ vRank H₁ := hsub_to_vH₁ hZ
    have hdZ_H₁ : diff κ Z ∈ vRank H₁ := hsub_to_vH₁ hdZ_sub
    have h1 := hDiffH₁ κ hκ_H₁ Z hZ_H₁ (diff κ Z) hdZ_H₁ rfl
      κ (hsub_MH₁ hκ_H₁) (hs_fun.op_mem.mpr ⟨hκ_H₁, hs_κ.symm⟩)
      (app s Z) (hsub_MH₁ (hs_fun.app hZ_H₁)) (hs_fun.op_mem.mpr ⟨hZ_H₁, rfl⟩)
      (app s (diff κ Z)) (hsub_MH₁ (hs_fun.app hdZ_H₁)) (hs_fun.op_mem.mpr ⟨hdZ_H₁, rfl⟩)
    rwa [hs_lift (diff κ Z) hdZ_sub, hs_lift Z hZ] at h1
  have hpresI : ∀ Z, Z ⊆ κ →
      (Z ∈ canonicalKetonenIdeal κ ↔ liftFun κ qN Z ∈ canonicalKetonenIdeal κ) := by
    intro Z hZ
    have hdZ_sub : diff κ Z ⊆ κ := fun _ h => (mem_diff.mp h).1
    have hZ_to : Z ∈ vRank H₁ := hsub_to_vH₁ hZ
    have hlZ_sub : liftFun κ qN Z ⊆ κ := by
      rw [← hs_lift Z hZ]
      intro x hx
      exact (pushed_selfLiftFixed_eq_liftFun_at_fixed_kappa
        oκ oH₁ ep₁ cp₁ eq cqc hcκ hNω hs_κ).2.1.1 Z hZ_to κ hκ_H₁ hZ
        (app s Z) (hsub_MH₁ (hs_fun.app hZ_to)) (hs_fun.op_mem.mpr ⟨hZ_to, rfl⟩)
        κ (hsub_MH₁ hκ_H₁) (hs_fun.op_mem.mpr ⟨hκ_H₁, hs_κ.symm⟩) x hx
    rw [mem_canonicalKetonenIdeal, mem_canonicalKetonenIdeal]
    refine ⟨fun ⟨_, hdF⟩ => ⟨hlZ_sub, ?_⟩, fun ⟨_, hdlF⟩ => ⟨hZ, ?_⟩⟩
    · have h := (hpresF (diff κ Z) hdZ_sub).mp hdF
      rwa [hpresDiff Z hZ] at h
    · apply (hpresF (diff κ Z) hdZ_sub).mpr
      rwa [hpresDiff Z hZ]
  exact ⟨hs_κ, hs_F, hpresF, hpresI,
    twoTargetOneExtendible_selfLiftFixed_flipSet_corona_or_movedSet_ideal
      oκ oH₁ ep₁ cp₁ eq cqc hcκ hNω hpresF hpresDiff⟩

/-! ## Section 2: Rung 4 — Exact Hartogs Number `hartogs X`, Transfinite Injective-Tree `DC`, & Choice Cliffs -/

/-- `IsInjFun f A B`: `f` is an injective function from `A` into `B`. -/
def IsInjFun (f A B : V) : Prop :=
  IsFun f A B ∧ ∀ x y, x ∈ A → y ∈ A → app f x = app f y → x = y

/-- Exact Hartogs number of a set `X` in pure `ZF`: the least ordinal not injecting into `X`. -/
def hartogs (X : V) : V :=
  sep (succ (Height.bound X)) (fun β => Ord β ∧ ∃ f, IsInjFun f β X)

/-- Pure-`ZF` membership characterization of `hartogs X` (zero `AC`, zero `DC`). -/
theorem mem_hartogs_iff {X β : V} :
    β ∈ hartogs X ↔ Ord β ∧ ∃ f, IsInjFun f β X := by
  unfold hartogs
  rw [mem_sep (by unfold IsInjFun; definable)]
  constructor
  · exact fun h => h.2
  · rintro ⟨oβ, f, hfun, hinj⟩
    refine ⟨?_, oβ, f, hfun, hinj⟩
    let ranF := repl β (app f)
    have hran_sub : ranF ⊆ X := by
      intro x hx
      obtain ⟨ξ, hξ, rfl⟩ := (mem_repl (by definable)).mp hx
      exact hfun.app hξ
    let invF := graph ranF (fun x => first (sep β (fun ξ => app f ξ = x)))
    have dinv : T₁ (fun x => first (sep β (fun ξ => app f ξ = x))) := by definable
    have hinv_onto : Onto invF ranF β := by
      refine ⟨isFun_graph dinv fun x hx => ?_, fun ξ hξ => ?_⟩
      · obtain ⟨ξ₀, hξ₀, hfx₀⟩ := (mem_repl (by definable)).mp hx
        have hne : sep β (fun ξ => app f ξ = x) ≠ ∅ :=
          neEmpty_of_mem ((mem_sep (by definable)).mpr ⟨hξ₀, hfx₀.symm⟩)
        have hsub : sep β (fun ξ => app f ξ = x) ⊆ β :=
          fun _ h => ((mem_sep (by definable)).mp h).1
        exact ((mem_sep (by definable)).mp (first_mem oβ hsub hne)).1
      · have hfx_in : app f ξ ∈ ranF := (mem_repl (by definable)).mpr ⟨ξ, hξ, rfl⟩
        refine ⟨app f ξ, hfx_in, ?_⟩
        rw [app_graph dinv hfx_in]
        have hne : sep β (fun η => app f η = app f ξ) ≠ ∅ :=
          neEmpty_of_mem ((mem_sep (by definable)).mpr ⟨hξ, rfl⟩)
        have hsub : sep β (fun η => app f η = app f ξ) ⊆ β :=
          fun _ h => ((mem_sep (by definable)).mp h).1
        obtain ⟨hξ', hfξ'⟩ := (mem_sep (by definable)).mp (first_mem oβ hsub hne)
        exact hinj _ _ hξ' hξ hfξ'
    have hβ_sub : β ⊆ Height.bound X := Height.onto_bound hran_sub oβ hinv_onto
    have obd : Ord (Height.bound X) := ord_bound169 X
    rcases (oβ.subset_iff obd).mp hβ_sub with hlt | heq
    · exact mem_succ.mpr (.inl hlt)
    · exact mem_succ.mpr (.inr heq)

/-- `hartogs X` is an ordinal in pure `ZF`. -/
theorem ord_hartogs (X : V) : Ord (hartogs X) := by
  refine ⟨?_, fun β hβ => (mem_hartogs_iff.mp hβ).1.1⟩
  intro β hβ α hα
  obtain ⟨oβ, f, hfun, hinj⟩ := mem_hartogs_iff.mp hβ
  have oα : Ord α := oβ.mem hα
  have hαβ : α ⊆ β := oβ.mem_subset hα
  refine mem_hartogs_iff.mpr ⟨oα, graph α (app f),
    isFun_graph (by definable) fun ξ hξ => hfun.app (hαβ ξ hξ),
    fun x y hx hy hxy => by
      rw [app_graph (by definable) hx, app_graph (by definable) hy] at hxy
      exact hinj x y (hαβ x hx) (hαβ y hy) hxy⟩

/-- No ordinal `hartogs X` injects into `X` (`¬ ∃ f, IsInjFun f (hartogs X) X`). -/
theorem not_injFun_hartogs (X : V) : ¬ ∃ f, IsInjFun f (hartogs X) X := by
  intro hex
  exact mem_not_self (hartogs X) (mem_hartogs_iff.mpr ⟨ord_hartogs X, hex⟩)

/-- Every ordinal `κ` lies in `hartogs (vRank κ)` unconditionally in pure `ZF`. -/
theorem ord_mem_hartogs_vRank {κ : V} (oκ : Ord κ) : κ ∈ hartogs (vRank κ) := by
  refine mem_hartogs_iff.mpr ⟨oκ, graph κ (fun ξ => ξ),
    isFun_graph (by definable) fun ξ hξ => ord_mem_vRank oκ hξ,
    fun x y hx hy hxy => by
      rw [app_graph (by definable) hx, app_graph (by definable) hy] at hxy
      exact hxy⟩

/-- **Key Fact (`hartogs_limit_of_not_wellOrderable`)**:
    Whenever `¬ WellOrderable X`, `hartogs X` is automatically a **nonzero limit ordinal**:
    `∅ ∈ hartogs X` and `∀ δ ∈ hartogs X, succ δ ∈ hartogs X`! -/
theorem hartogs_limit_of_not_wellOrderable {X : V} (hnotWO : ¬ WellOrderable X) :
    (∅ : V) ∈ hartogs X ∧ ∀ δ, δ ∈ hartogs X → succ δ ∈ hartogs X := by
  have hXne : X ≠ ∅ := by
    intro h0; subst h0
    apply hnotWO
    refine ⟨∅, ∅, ord_empty, ?_, fun _ h => (not_mem_empty _ h).elim⟩
    refine ⟨?_, fun _ h => (not_mem_empty _ h).elim⟩
    apply ext; intro z
    rw [mem_graph (by definable)]
    exact ⟨fun h => (not_mem_empty _ h).elim, fun ⟨_, h, _⟩ => (not_mem_empty _ h).elim⟩
  refine ⟨mem_hartogs_iff.mpr ⟨ord_empty, ∅,
    ⟨by apply ext; intro z; rw [mem_graph (by definable)]
        exact ⟨fun h => (not_mem_empty _ h).elim, fun ⟨_, h, _⟩ => (not_mem_empty _ h).elim⟩,
     fun _ h => (not_mem_empty _ h).elim⟩,
    fun x _ hx => (not_mem_empty x hx).elim⟩, ?_⟩
  intro δ hδ
  obtain ⟨oδ, f, hfun, hinj⟩ := mem_hartogs_iff.mp hδ
  have hne : diff X (repl δ (app f)) ≠ ∅ := by
    intro h0
    apply hnotWO
    refine ⟨δ, f, oδ, hfun, fun x hx => ?_⟩
    apply Classical.byContradiction; intro hno
    have hx_in : x ∈ diff X (repl δ (app f)) := mem_diff.mpr ⟨hx, fun hr => by
      obtain ⟨ξ, hξ, hfx⟩ := (mem_repl (by definable)).mp hr
      exact hno ⟨ξ, hξ, hfx.symm⟩⟩
    rw [h0] at hx_in
    exact not_mem_empty x hx_in
  obtain ⟨y₀, hy₀⟩ := ex_mem_of_ne_empty169 hne
  obtain ⟨hy₀X, hy₀_not⟩ := mem_diff.mp hy₀
  let f' := graph (succ δ) (fun ξ => ifSet (ξ ∈ δ) (app f ξ) y₀)
  have df' : T₁ (fun ξ => ifSet (ξ ∈ δ) (app f ξ) y₀) := by definable
  refine mem_hartogs_iff.mpr ⟨oδ.succ, f',
    isFun_graph df' fun ξ _ => by
      by_cases h : ξ ∈ δ
      · rw [ifSet_pos h]; exact hfun.app h
      · rw [ifSet_neg h]; exact hy₀X,
    fun x y hx hy hxy => by
      rw [app_graph df' hx, app_graph df' hy] at hxy
      rcases mem_succ.mp hx with hxδ | hxδ
      · rcases mem_succ.mp hy with hyδ | hyδ
        · rw [ifSet_pos hxδ, ifSet_pos hyδ] at hxy
          exact hinj x y hxδ hyδ hxy
        · rw [hyδ] at hxy ⊢
          rw [ifSet_pos hxδ, ifSet_neg (mem_not_self δ)] at hxy
          exact (hy₀_not ((mem_repl (by definable)).mpr ⟨x, hxδ, hxy.symm⟩)).elim
      · rcases mem_succ.mp hy with hyδ | hyδ
        · rw [hxδ] at hxy ⊢
          rw [ifSet_neg (mem_not_self δ), ifSet_pos hyδ] at hxy
          exact (hy₀_not ((mem_repl (by definable)).mpr ⟨y, hyδ, hxy⟩)).elim
        · exact hxδ.trans hyδ.symm⟩

/-- Transfinite `α`-sequence tree Dependent Choice (`TransfiniteTreeDC α`):
    every pruned, limit-`< α`-chain-union-closed tree `T` of `< α`-sequences into `B` containing
    the empty sequence admits a full `α`-branch `F : α → B` with all proper prefixes `F ↾ ξ ∈ T`. -/
def TransfiniteTreeDC (α : V) : Prop :=
  ∀ B T,
    T ⊆ un (repl α (fun ξ => funcs ξ B)) →
    graph (∅ : V) (fun _ => (∅ : V)) ∈ T →
    (∀ ξ s, ξ ∈ α → s ∈ T → IsFun s ξ B →
      ∃ t, t ∈ T ∧ IsFun t (succ ξ) B ∧ s ⊆ t) →
    (∀ η C, η ∈ α → (∅ : V) ∈ η → (∀ δ, δ ∈ η → succ δ ∈ η) →
      (∀ ξ, ξ ∈ η → ∃ s, s ∈ C ∧ s ∈ T ∧ IsFun s ξ B) →
      (∀ s, s ∈ C → s ∈ T ∧ ∃ ξ, ξ ∈ η ∧ IsFun s ξ B) →
      (∀ s₁ s₂, s₁ ∈ C → s₂ ∈ C → s₁ ⊆ s₂ ∨ s₂ ⊆ s₁) →
      un C ∈ T) →
    ∃ F, IsFun F α B ∧ ∀ ξ, ξ ∈ α → graph ξ (app F) ∈ T

private theorem isFun_dom_unique169 {s A₁ A₂ B : V}
    (h1 : IsFun s A₁ B) (h2 : IsFun s A₂ B) : A₁ = A₂ := by
  apply ext; intro x
  exact ⟨fun hx => (h2.op_mem.mp (h1.op_mem.mpr ⟨hx, rfl⟩)).1,
    fun hx => (h1.op_mem.mp (h2.op_mem.mpr ⟨hx, rfl⟩)).1⟩

/-- **Theorem 2.1 (`transfiniteTreeDC_wellOrderable_or_inj`)**:
    For any nonzero limit ordinal `α` (`∅ ∈ α ∧ ∀ δ ∈ α, succ δ ∈ α`), `TransfiniteTreeDC α`
    implies `WellOrderable X ∨ ∃ f, IsInjFun f α X` for every set `X`! -/
theorem transfiniteTreeDC_wellOrderable_or_inj {α X : V}
    (oα : Ord α) (h0α : (∅ : V) ∈ α) (hlim : ∀ δ, δ ∈ α → succ δ ∈ α)
    (hDC : TransfiniteTreeDC α) :
    WellOrderable X ∨ ∃ f, IsInjFun f α X := by
  by_cases hWO : WellOrderable X
  · exact .inl hWO
  · right
    let U := un (repl α (fun ξ => funcs ξ X))
    let T := sep U (fun s => ∃ ξ, ξ ∈ α ∧ IsInjFun s ξ X)
    have dT : D₁ (fun s => ∃ ξ, ξ ∈ α ∧ IsInjFun s ξ X) := by unfold IsInjFun; definable
    have hT_sub : T ⊆ U := fun _ h => ((mem_sep dT).mp h).1
    have h0_mem : graph (∅ : V) (fun _ => (∅ : V)) ∈ T := by
      have h0f : IsFun (graph (∅ : V) (fun _ => (∅ : V))) (∅ : V) X :=
        isFun_graph (by definable) fun _ h => (not_mem_empty _ h).elim
      have h0U : graph (∅ : V) (fun _ => (∅ : V)) ∈ U :=
        mem_un.mpr ⟨funcs ∅ X, (mem_repl (by definable)).mpr ⟨∅, h0α, rfl⟩, mem_funcs.mpr h0f⟩
      exact (mem_sep dT).mpr ⟨h0U, ∅, h0α, h0f, fun x _ hx => (not_mem_empty x hx).elim⟩
    have hext : ∀ ξ s, ξ ∈ α → s ∈ T → IsFun s ξ X →
        ∃ t, t ∈ T ∧ IsFun t (succ ξ) X ∧ s ⊆ t := by
      intro ξ s hξ hsT hfun
      obtain ⟨_, ξ', _, hfun', hinj'⟩ := (mem_sep dT).mp hsT
      have hξ_eq : ξ = ξ' := isFun_dom_unique169 hfun hfun'
      subst hξ_eq
      have hne : diff X (repl ξ (app s)) ≠ ∅ := by
        intro h0
        apply hWO
        refine ⟨ξ, s, oα.mem hξ, hfun, fun x hx => ?_⟩
        apply Classical.byContradiction; intro hno
        have hx_in : x ∈ diff X (repl ξ (app s)) := mem_diff.mpr ⟨hx, fun hr => by
          obtain ⟨ζ, hζ, hsζ⟩ := (mem_repl (by definable)).mp hr
          exact hno ⟨ζ, hζ, hsζ.symm⟩⟩
        rw [h0] at hx_in
        exact not_mem_empty x hx_in
      obtain ⟨y₀, hy₀⟩ := ex_mem_of_ne_empty169 hne
      obtain ⟨hy₀X, hy₀_not⟩ := mem_diff.mp hy₀
      let t := graph (succ ξ) (fun ζ => ifSet (ζ ∈ ξ) (app s ζ) y₀)
      have dt : T₁ (fun ζ => ifSet (ζ ∈ ξ) (app s ζ) y₀) := by definable
      have ht_fun : IsFun t (succ ξ) X := isFun_graph dt fun ζ _ => by
        by_cases h : ζ ∈ ξ
        · rw [ifSet_pos h]; exact hfun.app h
        · rw [ifSet_neg h]; exact hy₀X
      have ht_inj : ∀ x y, x ∈ succ ξ → y ∈ succ ξ → app t x = app t y → x = y := by
        intro x y hx hy hxy
        rw [app_graph dt hx, app_graph dt hy] at hxy
        rcases mem_succ.mp hx with hxξ | hxξ
        · rcases mem_succ.mp hy with hyξ | hyξ
          · rw [ifSet_pos hxξ, ifSet_pos hyξ] at hxy
            exact hinj' x y hxξ hyξ hxy
          · rw [hyξ] at hxy ⊢
            rw [ifSet_pos hxξ, ifSet_neg (mem_not_self ξ)] at hxy
            exact (hy₀_not ((mem_repl (by definable)).mpr ⟨x, hxξ, hxy.symm⟩)).elim
        · rcases mem_succ.mp hy with hyξ | hyξ
          · rw [hxξ] at hxy ⊢
            rw [ifSet_neg (mem_not_self ξ), ifSet_pos hyξ] at hxy
            exact (hy₀_not ((mem_repl (by definable)).mpr ⟨y, hyξ, hxy⟩)).elim
          · exact hxξ.trans hyξ.symm
      have hs_sub_t : s ⊆ t := by
        intro z hz
        obtain ⟨ζ, hζ, rfl⟩ := hfun.mem.mp hz
        refine ht_fun.op_mem.mpr ⟨mem_succ.mpr (.inl hζ), ?_⟩
        rw [app_graph dt (mem_succ.mpr (.inl hζ)), ifSet_pos hζ]
      have htU : t ∈ U :=
        mem_un.mpr ⟨funcs (succ ξ) X, (mem_repl (by definable)).mpr ⟨succ ξ, hlim ξ hξ, rfl⟩,
          mem_funcs.mpr ht_fun⟩
      exact ⟨t, (mem_sep dT).mpr ⟨htU, succ ξ, hlim ξ hξ, ht_fun, ht_inj⟩, ht_fun, hs_sub_t⟩
    have hchain : ∀ η C, η ∈ α → (∅ : V) ∈ η → (∀ δ, δ ∈ η → succ δ ∈ η) →
        (∀ ξ, ξ ∈ η → ∃ s, s ∈ C ∧ s ∈ T ∧ IsFun s ξ X) →
        (∀ s, s ∈ C → s ∈ T ∧ ∃ ξ, ξ ∈ η ∧ IsFun s ξ X) →
        (∀ s₁ s₂, s₁ ∈ C → s₂ ∈ C → s₁ ⊆ s₂ ∨ s₂ ⊆ s₁) →
        un C ∈ T := by
      intro η C hη _ hηlim hcov hmemC htot
      have hu_uniq : ∀ x y₁ y₂, op x y₁ ∈ un C → op x y₂ ∈ un C → y₁ = y₂ := by
        intro x y₁ y₂ h1 h2
        obtain ⟨s₁, hs₁C, hxy₁⟩ := mem_un.mp h1
        obtain ⟨s₂, hs₂C, hxy₂⟩ := mem_un.mp h2
        obtain ⟨_, ξ₁, _, hfs₁⟩ := hmemC s₁ hs₁C
        obtain ⟨_, ξ₂, _, hfs₂⟩ := hmemC s₂ hs₂C
        rcases htot s₁ s₂ hs₁C hs₂C with hsub | hsub
        · exact (hfs₂.op_mem.mp (hsub _ hxy₁)).2.trans (hfs₂.op_mem.mp hxy₂).2.symm
        · exact (hfs₁.op_mem.mp hxy₁).2.trans (hfs₁.op_mem.mp (hsub _ hxy₂)).2.symm
      have hu_fun : IsFun (un C) η X := by
        refine ⟨?_, ?_⟩
        · apply ext; intro z
          rw [mem_graph (by definable)]
          constructor
          · intro hz
            obtain ⟨s, hsC, hzs⟩ := mem_un.mp hz
            obtain ⟨_, ξ, hξη, hfs⟩ := hmemC s hsC
            obtain ⟨x, hxξ, rfl⟩ := hfs.mem.mp hzs
            have hxη : x ∈ η := (oα.mem hη).mem_trans hξη hxξ
            have happ_eq : app (un C) x = app s x :=
              app_eq_of_uniq169 hz (fun y₁ y₂ h1 h2 => hu_uniq x y₁ y₂ h1 h2)
            exact ⟨x, hxη, by rw [happ_eq]⟩
          · rintro ⟨x, hxη, rfl⟩
            have hsx_η : succ x ∈ η := hηlim x hxη
            obtain ⟨s, hsC, _, hfs⟩ := hcov (succ x) hsx_η
            have hmem_op : op x (app s x) ∈ un C :=
              mem_un.mpr ⟨s, hsC, hfs.op_mem.mpr ⟨self_mem_succ x, rfl⟩⟩
            have happ_eq : app (un C) x = app s x :=
              app_eq_of_uniq169 hmem_op (fun y₁ y₂ h1 h2 => hu_uniq x y₁ y₂ h1 h2)
            rw [happ_eq]
            exact hmem_op
        · intro x hxη
          have hsx_η : succ x ∈ η := hηlim x hxη
          obtain ⟨s, hsC, _, hfs⟩ := hcov (succ x) hsx_η
          have hmem_op : op x (app s x) ∈ un C :=
            mem_un.mpr ⟨s, hsC, hfs.op_mem.mpr ⟨self_mem_succ x, rfl⟩⟩
          have happ_eq : app (un C) x = app s x :=
            app_eq_of_uniq169 hmem_op (fun y₁ y₂ h1 h2 => hu_uniq x y₁ y₂ h1 h2)
          rw [happ_eq]
          exact hfs.app (self_mem_succ x)
      have hu_inj : ∀ x y, x ∈ η → y ∈ η → app (un C) x = app (un C) y → x = y := by
        intro x y hxη hyη hxy
        obtain ⟨s₁, hs₁C, hs₁T, hfs₁⟩ := hcov (succ x) (hηlim x hxη)
        obtain ⟨s₂, hs₂C, hs₂T, hfs₂⟩ := hcov (succ y) (hηlim y hyη)
        have hx_s1 : op x (app s₁ x) ∈ s₁ := hfs₁.op_mem.mpr ⟨self_mem_succ x, rfl⟩
        have hy_s2 : op y (app s₂ y) ∈ s₂ := hfs₂.op_mem.mpr ⟨self_mem_succ y, rfl⟩
        have heq_x : app (un C) x = app s₁ x :=
          app_eq_of_uniq169 (mem_un.mpr ⟨s₁, hs₁C, hx_s1⟩) (fun a b ha hb => hu_uniq x a b ha hb)
        have heq_y : app (un C) y = app s₂ y :=
          app_eq_of_uniq169 (mem_un.mpr ⟨s₂, hs₂C, hy_s2⟩) (fun a b ha hb => hu_uniq y a b ha hb)
        rcases htot s₁ s₂ hs₁C hs₂C with hsub | hsub
        · obtain ⟨_, ξ₂, _, hfs₂', hinj₂⟩ := (mem_sep dT).mp hs₂T
          have hξ2_eq : succ y = ξ₂ := isFun_dom_unique169 hfs₂ hfs₂'
          subst hξ2_eq
          obtain ⟨hx_sy, hax⟩ := hfs₂.op_mem.mp (hsub _ hx_s1)
          exact hinj₂ x y hx_sy (self_mem_succ y) (hax.symm.trans (heq_x.symm.trans (hxy.trans heq_y)))
        · obtain ⟨_, ξ₁, _, hfs₁', hinj₁⟩ := (mem_sep dT).mp hs₁T
          have hξ1_eq : succ x = ξ₁ := isFun_dom_unique169 hfs₁ hfs₁'
          subst hξ1_eq
          obtain ⟨hy_sx, hay⟩ := hfs₁.op_mem.mp (hsub _ hy_s2)
          exact hinj₁ x y (self_mem_succ x) hy_sx (heq_x.symm.trans (hxy.trans (heq_y.trans hay)))
      have huU : un C ∈ U :=
        mem_un.mpr ⟨funcs η X, (mem_repl (by definable)).mpr ⟨η, hη, rfl⟩, mem_funcs.mpr hu_fun⟩
      exact (mem_sep dT).mpr ⟨huU, η, hη, hu_fun, hu_inj⟩
    obtain ⟨F, hFfun, hFpref⟩ := hDC X T hT_sub h0_mem hext hchain
    refine ⟨F, hFfun, fun x y hx hy hxy => ?_⟩
    have ox : Ord x := oα.mem hx
    have oy : Ord y := oα.mem hy
    have hstep : ∀ a b, a ∈ α → b ∈ α → (a ∈ b ∨ a = b) → app F a = app F b → a = b := by
      intro a b ha hb hle hab
      have hsb_α : succ b ∈ α := hlim b hb
      have ha_sb : a ∈ succ b := by
        rcases hle with h | rfl
        · exact mem_succ.mpr (.inl h)
        · exact self_mem_succ a
      have hb_sb : b ∈ succ b := self_mem_succ b
      obtain ⟨_, ξ, _, hpfun, hpinj⟩ := (mem_sep dT).mp (hFpref (succ b) hsb_α)
      have hgf : IsFun (graph (succ b) (app F)) (succ b) X :=
        isFun_graph (by definable) fun z hz => hFfun.app (oα.1 _ hsb_α _ hz)
      have hdom_eq : succ b = ξ := isFun_dom_unique169 hgf hpfun
      rw [← hdom_eq] at hpinj
      have h1 : app (graph (succ b) (app F)) a = app F a := app_graph (by definable) ha_sb
      have h2 : app (graph (succ b) (app F)) b = app F b := app_graph (by definable) hb_sb
      exact hpinj a b ha_sb hb_sb (h1.trans (hab.trans h2.symm))
    rcases ox.trichotomy oy with hlt | heq | hgt
    · exact hstep x y hx hy (.inl hlt) hxy
    · exact heq
    · exact (hstep y x hy hx (.inl hgt) hxy.symm).symm

/-- **Theorem 2.2 (`transfiniteTreeDC_hartogs_imp_wellOrderable`)**:
    In pure `ZF`, `TransfiniteTreeDC (hartogs X)` implies `WellOrderable X`. -/
theorem transfiniteTreeDC_hartogs_imp_wellOrderable {X : V}
    (hDC : TransfiniteTreeDC (hartogs X)) :
    WellOrderable X := by
  apply Classical.byContradiction
  intro hnotWO
  obtain ⟨h0, hlim⟩ := hartogs_limit_of_not_wellOrderable hnotWO
  rcases transfiniteTreeDC_wellOrderable_or_inj (ord_hartogs X) h0 hlim hDC with hWO | hinj
  · exact hnotWO hWO
  · exact not_injFun_hartogs X hinj

/-- **Theorem 2.3 (`no_i1_rankSup_transfiniteTreeDC_hartogs`)**:
    Refutes `I_1(λ) + TransfiniteTreeDC (hartogs (vRank (succ λ)))` directly in pure `ZF`! -/
theorem no_i1_rankSup_transfiniteTreeDC_hartogs {lam j κ₀ : V}
    (olam : Ord lam) (ej : Elementary (vRank (succ (succ lam))) j)
    (cjc : CriticalAt j κ₀) (hκ₀_lam : κ₀ ∈ lam) (hsup_eq : lam = rankSup j κ₀)
    (hDC : TransfiniteTreeDC (hartogs (vRank (succ lam)))) :
    False :=
  no_i1_rankSup_wellOrder_vRank_succ olam ej cjc hκ₀_lam hsup_eq
    (transfiniteTreeDC_hartogs_imp_wellOrderable hDC)

/-- **Theorem 2.4 (`no_1extendible_firstOrderTR0_transfiniteTreeDC_hartogs`)**:
    Refutes `OneExtendible κ + FirstOrderTR0 κ + TransfiniteTreeDC (hartogs (vRank κ))`
    directly in pure `ZF`! -/
theorem no_1extendible_firstOrderTR0_transfiniteTreeDC_hartogs {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hTR0 : FirstOrderTR0 κ)
    (hDC : TransfiniteTreeDC (hartogs (vRank κ))) :
    False :=
  no_1extendible_firstOrderTR0_wellOrder_vRank oκ oH ep cp hTR0
    (transfiniteTreeDC_hartogs_imp_wellOrderable hDC)

/-! ## Section 3: End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.no_i1_rankSup_transfiniteTreeDC_hartogs
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam j κ₀ : V,
      Ord lam → Elementary (vRank (succ (succ lam))) j →
      CriticalAt j κ₀ → κ₀ ∈ lam → lam = rankSup j κ₀ →
      TransfiniteTreeDC (hartogs (vRank (succ lam))) → False := by
  letI := m.modelsZF.interface
  intro lam j κ₀ olam ej cjc hκ₀ hsup hDC
  exact _root_.Bk.no_i1_rankSup_transfiniteTreeDC_hartogs olam ej cjc hκ₀ hsup hDC

theorem ModelsZFAxioms.no_1extendible_firstOrderTR0_transfiniteTreeDC_hartogs
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      FirstOrderTR0 κ → TransfiniteTreeDC (hartogs (vRank κ)) → False := by
  letI := m.modelsZF.interface
  intro κ H p oκ oH ep cp hTR0 hDC
  exact _root_.Bk.no_1extendible_firstOrderTR0_transfiniteTreeDC_hartogs oκ oH ep cp hTR0 hDC


theorem ModelsZFAxioms.closedRank_elem_fixes_canonicalKetonenFilter
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p s : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank H) s → app s κ = κ →
      app s (KW κ κ) = KW κ κ ∧
      app s (kRank κ κ) = kRank κ κ ∧
      app s (nonprincipalKW κ) = nonprincipalKW κ ∧
      app s (minKetonenRank κ) = minKetonenRank κ ∧
      app s (minKetonenFiber κ) = minKetonenFiber κ ∧
      app s (canonicalKetonenFilter κ) = canonicalKetonenFilter κ ∧
      app s (canonicalKetonenIdeal κ) = canonicalKetonenIdeal κ := by
  letI := m.modelsZF.interface
  intro κ H p s oκ oH ep cp es hsκ
  exact _root_.Bk.closedRank_elem_fixes_canonicalKetonenFilter oκ oH ep cp es hsκ

theorem ModelsZFAxioms.oneExtendible_unconditional_selfLiftFixed_preserves_canonicalKetonenFilter_and_dichotomy
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H₁ p₁ q c : V,
      Ord κ → Ord H₁ → ElemEmb (vRank (succ κ)) (vRank (succ H₁)) p₁ → CriticalAt p₁ κ →
      Elementary (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ M, M ∈ omega V ∧ ∀ N, N ∈ omega V → M ⊆ N →
        let qN := selfLiftFixed κ q N
        let s := app p₁ qN
        app s κ = κ ∧
        app s (canonicalKetonenFilter κ) = canonicalKetonenFilter κ ∧
        (∀ Z, Z ⊆ κ →
          (Z ∈ canonicalKetonenFilter κ ↔ liftFun κ qN Z ∈ canonicalKetonenFilter κ)) ∧
        (∀ Z, Z ⊆ κ →
          (Z ∈ canonicalKetonenIdeal κ ↔ liftFun κ qN Z ∈ canonicalKetonenIdeal κ)) ∧
        ((flipSet κ qN ∉ canonicalKetonenFilter κ ∧
          flipSet κ qN ∉ canonicalKetonenIdeal κ ∧
          ∃ u₁ u₂, u₁ ∈ minKetonenFiber κ ∧ u₂ ∈ minKetonenFiber κ ∧ u₁ ≠ u₂) ∨
         movedSet qN κ ∈ canonicalKetonenIdeal κ) := by
  letI := m.modelsZF.interface
  intro κ H₁ p₁ q c oκ oH₁ ep₁ cp₁ eq cqc hcκ
  exact _root_.Bk.oneExtendible_unconditional_selfLiftFixed_preserves_canonicalKetonenFilter_and_dichotomy
    oκ oH₁ ep₁ cp₁ eq cqc hcκ

end OneExtendibleCanonicalFilterAndTransfiniteDCCliff
end
end Bk
