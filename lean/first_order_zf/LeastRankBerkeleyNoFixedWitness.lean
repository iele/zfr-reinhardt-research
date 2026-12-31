import LeastRankBerkeleyP4Cofinal

/-!
# End-to-End First-Order `ZF` Universal Non-Fixity & Strict Aperiodicity of Internal Witnesses

Built directly over `LeastRankBerkeleyP4Cofinal.lean` and `CommutingEmbeddingsNoGo.lean`
(`[ZF V]` and `Bk.ModelsZFAxioms V`), synthesizing **Theorem P4(a)** (`LeastRankBerkeley`
universal floor `lam ⊆ critSup d c`) with **Corollary 6A-1b** (`crit_gt_sup_iterates_when_fixing`:
`FixesEmbedding χ k d → critSup d c ∈ crit(k)`) to eliminate the `κ ⊆ c` critical-point lower
bound completely across **every first-order model of `ZF`** (zero `AC`, zero `DC`):

1. **`least_rBC_no_fixed_internal_witness` &
   `ModelsZFAxioms.least_rBC_no_fixed_internal_witness`:**
   Under `LeastRankBerkeley lam`, for any `ClosedLimit τ`, `j : V_τ ≺ V_τ` (`CriticalAt j κ`,
   `κ ∈ lam`), `ClosedLimit χ` (`betaStar lam ∈ χ ∧ lam ∈ χ ∧ χ ∈ τ`, `app j χ = χ`), and
   **any** internal elementary embedding `d ∈ vRank τ` (`IntElementary (vRank χ) d`,
   `CriticalAt d c`, **`c ∈ lam` — NO `κ ⊆ c` assumption, covering `c ∈ κ`!**):
   **`app j d ≠ d` unconditionally!**

2. **`IntElementary.comp`:**
   Composition `compGraph M f g` of any two `IntElementary M` self-embeddings on a set `M`
   is again `IntElementary M`.

3. **`least_rBC_witness_orbit_aperiodic` &
   `ModelsZFAxioms.least_rBC_witness_orbit_aperiodic`
   (`LW-43` `Crack B6-3` Branch 1 End-to-End First-Order `ZF` Formalization):**
   Under the hypotheses of (1) with `app j lam = lam`, the `omega V`-orbit
   `d_n := app (iterCritSeq j d) n` (`n ∈ omega V`) is **strictly aperiodic across all `omega V`**:
   - **`∀ m n ∈ omega V, m ≠ n → app (iterCritSeq j d) m ≠ app (iterCritSeq j d) n`**
     (for **all** `c ∈ lam`, including `c ∈ κ`!), and
   - whenever **`c ∈ κ`** (`c < κ`, as in `Crack B6-3` Branch 1 where `κ*_{1,0} < κ₁ < λ_min`),
     **every `d_n` (`n ∈ omega V`) is an `IntElementary (vRank χ)` embedding sharing the exact
     same fixed critical point `c` (`CriticalAt (app (iterCritSeq j d) n) c`)** while being
     pairwise distinct across `omega V`!
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. Universal Non-Fixity of Internal Witnesses Across All `c ∈ λ_min` -/

/-- **First-Order `ZF` Theorem 1 (`least_rBC_no_fixed_internal_witness`):**
    Under `LeastRankBerkeley lam`, NO `j : V_τ ≺ V_τ` with `CriticalAt j κ` (`κ ∈ lam`) fixing a
    `ClosedLimit χ ∈ τ` (`betaStar lam ∈ χ ∧ lam ∈ χ`) can fix ANY internal elementary embedding
    `d ∈ vRank τ` on `vRank χ` with `CriticalAt d c` and `c ∈ lam` (even when `c ∈ κ`!). -/
theorem least_rBC_no_fixed_internal_witness {lam τ j κ χ d c : V}
    (hl : LeastRankBerkeley lam)
    (cτ : ClosedLimit τ) (ej : Elementary (vRank τ) j)
    (cpj : CriticalAt j κ) (hκlam : κ ∈ lam)
    (cχ : ClosedLimit χ) (hbsχ : betaStar lam ∈ χ) (hlamχ : lam ∈ χ)
    (hχτ : χ ∈ τ) (hfixχ : app j χ = χ)
    (hdM : d ∈ vRank τ) (hd : IntElementary (vRank χ) d)
    (cpd : CriticalAt d c) (hclam : c ∈ lam) :
    app j d ≠ d := by
  intro hfixd
  have dj : T₁ (app j) := by definable
  have hVχM : vRank χ ∈ vRank τ := vRank_mem_vRank cτ cχ.ord hχτ
  have hfixVχ : app j (vRank χ) = vRank χ := by
    rw [ej.vRank_map cτ cχ.ord hχτ, hfixχ]
  let k := graph (vRank χ) (app j)
  have ek : Elementary (vRank χ) k :=
    ej.restrict (trans_vRank cτ.ord) (trans_vRank cχ.ord) hVχM hfixVχ
  have hκχ : κ ∈ χ := cχ.ord.mem_trans hlamχ hκlam
  have cpk : CriticalAt k κ := by
    refine ⟨cpj.1, ?_, ?_⟩
    · rw [app_graph dj (ord_mem_vRank cχ.ord hκχ)]
      exact cpj.2.1
    · intro x hx
      rw [app_graph dj (ord_mem_vRank cχ.ord (cχ.ord.mem_trans hκχ hx))]
      exact cpj.2.2 x hx
  have ed : Elementary (vRank χ) d := hd.toElementary
  have hcχ : c ∈ χ := cχ.ord.mem_trans hlamχ hclam
  have hkd : FixesEmbedding χ k d := by
    intro α oα hαχ
    have hατ : α ∈ τ := cτ.ord.mem_trans hχτ hαχ
    have hVαM_τ : vRank α ∈ vRank τ := vRank_mem_vRank cτ oα hατ
    have hresM_χ : restrictV d α ∈ vRank χ := ed.restrictV_mem_vRank cχ oα hαχ
    have hkα : app k α = app j α := app_graph dj (ord_mem_vRank cχ.ord hαχ)
    rw [app_graph dj hresM_χ, hkα]
    change app j (resMap (vRank α) d) = resMap (vRank (app j α)) d
    rw [ej.preserves_MT2 (MT.resMap_mt cτ) hVαM_τ hdM, ej.vRank_map cτ oα hατ, hfixd]
  have hlt : critSup d c ∈ κ :=
    crit_gt_sup_iterates_when_fixing cχ ed cpd hcχ ek cpk hκχ hkd
  have hfloor : lam ⊆ critSup d c :=
    (least_rBC_universal_floor_at_betaStar hl cχ hbsχ hlamχ ed cpd hclam).1
  exact mem_asymm hlt (hfloor κ hκlam)

/-! ## 2. Internal Composition `IntElementary.comp` & Strictly Aperiodic `ω^V`-Orbits -/

/-- Composition `compGraph M f g` preserves `IntElementary M` in first-order `ZF`. -/
theorem IntElementary.comp {M f g : V}
    (hf : IntElementary M f) (hg : IntElementary M g) :
    IntElementary M (compGraph M f g) := by
  have hfgFun : IsFun (compGraph M f g) M M := isFun_compGraph hg.1 hf.1
  refine ⟨hfgFun, fun k φ R hk hmem s hs => ?_⟩
  have hsFun : IsFun s k M := mem_funcs.mp hs
  have hgsFun : IsFun (compGraph k g s) k M := isFun_compGraph hsFun hg.1
  have hgsMem : compGraph k g s ∈ funcs k M := mem_funcs.mpr hgsFun
  have hfgsFun : IsFun (compGraph k f (compGraph k g s)) k M := isFun_compGraph hgsFun hf.1
  have hcompFun : IsFun (compGraph k (compGraph M f g) s) k M := isFun_compGraph hsFun hfgFun
  have hAssoc : compGraph k f (compGraph k g s) = compGraph k (compGraph M f g) s := by
    apply hfgsFun.ext hcompFun
    intro i hi
    have hsiM : app s i ∈ M := hsFun.app hi
    unfold compGraph
    rw [app_graph (by definable) hi, app_graph (by definable) hi,
      app_graph (by definable) hi, app_graph (by definable) hsiM]
  have h1 := hg.2 k φ R hk hmem s hs
  have h2 := hf.2 k φ R hk hmem (compGraph k g s) hgsMem
  rw [hAssoc] at h2
  exact h1.trans h2

/-- Positive `omega V`-iterates `k^{(p)} = k^{p+1}` of an internal map `k` on `M`. -/
def iterCompPos (M k : V) : V :=
  omegaRec k (fun g => compGraph M k g)

/-- **First-Order `ZF` Theorem 2 (`least_rBC_witness_orbit_aperiodic`):**
    Under `LeastRankBerkeley lam` (`app j lam = lam`, `app j χ = χ`), the entire `omega V`-orbit
    `d_n := app (iterCritSeq j d) n` (`n ∈ omega V`) is pairwise distinct across `omega V` for
    ALL `c ∈ lam` (zero `κ ⊆ c` assumption), and when `c ∈ κ` every `d_n` shares the exact same
    fixed critical point `c`! -/
theorem least_rBC_witness_orbit_aperiodic {lam τ j κ χ d c : V}
    (hl : LeastRankBerkeley lam)
    (cτ : ClosedLimit τ) (ej : Elementary (vRank τ) j)
    (cpj : CriticalAt j κ) (hκlam : κ ∈ lam) (hfixlam : app j lam = lam)
    (cχ : ClosedLimit χ) (hbsχ : betaStar lam ∈ χ) (hlamχ : lam ∈ χ)
    (hχτ : χ ∈ τ) (hfixχ : app j χ = χ)
    (hdM : d ∈ vRank τ) (hd : IntElementary (vRank χ) d)
    (cpd : CriticalAt d c) (hclam : c ∈ lam) :
    (∀ n, n ∈ omega V →
      IntElementary (vRank χ) (app (iterCritSeq j d) n) ∧
      CriticalAt (app (iterCritSeq j d) n) (app (iterCritSeq j c) n)) ∧
    (c ∈ κ → ∀ n, n ∈ omega V → CriticalAt (app (iterCritSeq j d) n) c) ∧
    (∀ m n, m ∈ omega V → n ∈ omega V → m ≠ n →
      app (iterCritSeq j d) m ≠ app (iterCritSeq j d) n) := by
  have dj : T₁ (app j) := by definable
  have olam : Ord lam := hl.1.1
  have hlamτ : lam ∈ τ := cτ.ord.mem_trans hχτ hlamχ
  have hlamM : lam ∈ vRank τ := ord_mem_vRank cτ.ord hlamτ
  have hκτ : κ ∈ τ := cτ.ord.mem_trans hlamτ hκlam
  have hκχ : κ ∈ χ := cχ.ord.mem_trans hlamχ hκlam
  -- 1. Every `d_n` (`n ∈ omega V`) is `IntElementary (vRank χ)` with `CriticalAt d_n c_n` (`c_n ∈ lam`)
  --    and `app k (restrictV d_n α) = restrictV d_{succ n} (app k α)`.
  let k := restrictV j χ
  have hkInt : IntElementary (vRank χ) k :=
    ej.restrictV_intElementary cτ cpj hκτ cχ.ord hχτ hfixχ
  have cpk : CriticalAt k κ := by
    refine ⟨cpj.1, ?_, ?_⟩
    · unfold k restrictV
      rw [app_graph dj (ord_mem_vRank cχ.ord hκχ)]
      exact cpj.2.1
    · intro x hx
      unfold k restrictV
      rw [app_graph dj (ord_mem_vRank cχ.ord (cχ.ord.mem_trans hκχ hx))]
      exact cpj.2.2 x hx
  have dOrb : D₁ (fun n =>
      app (iterCritSeq j d) n ∈ vRank τ ∧
      app (iterCritSeq j c) n ∈ lam ∧
      IntElementary (vRank χ) (app (iterCritSeq j d) n) ∧
      CriticalAt (app (iterCritSeq j d) n) (app (iterCritSeq j c) n)) := by
    intro Γ n dn
    unfold iterCritSeq
    refine .and (.mem (app_df (omegaRec_df (.par d) (app_df (.par j) DT.last)) dn) (.par (vRank τ)))
      (.and (.mem (app_df (omegaRec_df (.par c) (app_df (.par j) DT.last)) dn) (.par lam))
        (.and (IntElementary_df (.par (vRank χ))
            (app_df (omegaRec_df (.par d) (app_df (.par j) DT.last)) dn))
          (CriticalAt_df
            (app_df (omegaRec_df (.par d) (app_df (.par j) DT.last)) dn)
            (app_df (omegaRec_df (.par c) (app_df (.par j) DT.last)) dn))))
  have hOrb : ∀ n, n ∈ omega V →
      app (iterCritSeq j d) n ∈ vRank τ ∧
      app (iterCritSeq j c) n ∈ lam ∧
      IntElementary (vRank χ) (app (iterCritSeq j d) n) ∧
      CriticalAt (app (iterCritSeq j d) n) (app (iterCritSeq j c) n) := by
    refine omega_induction _ dOrb ?_ ?_
    · unfold iterCritSeq
      rw [omegaRec_zero dj, omegaRec_zero dj]
      exact ⟨hdM, hclam, hd, cpd⟩
    · intro n hn ⟨hdnM, hcnlam, hdnInt, hcpn⟩
      have hsnd : app (iterCritSeq j d) (succ n) = app j (app (iterCritSeq j d) n) :=
        omegaRec_succ dj hn
      have hsnc : app (iterCritSeq j c) (succ n) = app j (app (iterCritSeq j c) n) :=
        omegaRec_succ dj hn
      have hcnτ : app (iterCritSeq j c) n ∈ τ := cτ.ord.mem_trans hlamτ hcnlam
      have hcnM : app (iterCritSeq j c) n ∈ vRank τ := ord_mem_vRank cτ.ord hcnτ
      obtain ⟨hjInt, hjcp, _⟩ :=
        pushforward_intElementary_criticalAt cτ ej cχ.ord hχτ hdnM hdnInt hcpn hcnτ
      rw [hfixχ] at hjInt
      have hsnlam : app j (app (iterCritSeq j c) n) ∈ lam := by
        have h1 := (ej.mem_iff hcnM hlamM).mp hcnlam
        rwa [hfixlam] at h1
      rw [hsnd, hsnc]
      exact ⟨ej.1.app hdnM, hsnlam, hjInt, hjcp⟩
  -- 2. One-step restriction shift on `vRank χ`:
  have hStepRes : ∀ n, n ∈ omega V → ∀ α, Ord α → α ∈ χ →
      app k (restrictV (app (iterCritSeq j d) n) α) =
      restrictV (app (iterCritSeq j d) (succ n)) (app k α) := by
    intro n hn α oα hαχ
    obtain ⟨hdnM, _, hdnInt, _⟩ := hOrb n hn
    have hατ : α ∈ τ := cτ.ord.mem_trans hχτ hαχ
    have hVαM_τ : vRank α ∈ vRank τ := vRank_mem_vRank cτ oα hατ
    have hresM_χ : restrictV (app (iterCritSeq j d) n) α ∈ vRank χ :=
      hdnInt.toElementary.restrictV_mem_vRank cχ oα hαχ
    have hkα : app k α = app j α := app_graph dj (ord_mem_vRank cχ.ord hαχ)
    have hkRes : app k (restrictV (app (iterCritSeq j d) n) α) =
        app j (restrictV (app (iterCritSeq j d) n) α) :=
      app_graph dj hresM_χ
    rw [hkRes, hkα]
    change app j (resMap (vRank α) (app (iterCritSeq j d) n)) =
      resMap (vRank (app j α)) (app (iterCritSeq j d) (succ n))
    have hsnd : app (iterCritSeq j d) (succ n) = app j (app (iterCritSeq j d) n) :=
      omegaRec_succ dj hn
    rw [hsnd, ej.preserves_MT2 (MT.resMap_mt cτ) hVαM_τ hdnM, ej.vRank_map cτ oα hατ]
  -- 3. When `c ∈ κ`, `app (iterCritSeq j c) n = c` for all `n ∈ omega V`:
  have hSameCrit : c ∈ κ → ∀ n, n ∈ omega V → app (iterCritSeq j c) n = c := by
    intro hcκ
    refine omega_induction (fun n => app (iterCritSeq j c) n = c)
      (by unfold iterCritSeq; definable) ?_ ?_
    · unfold iterCritSeq; exact omegaRec_zero dj
    · intro n hn ih
      have hsnc : app (iterCritSeq j c) (succ n) = app j (app (iterCritSeq j c) n) :=
        omegaRec_succ dj hn
      rw [hsnc, ih, cpj.2.2 c hcκ]
  -- 4. Multi-step `k^{(p)}` (`p ∈ omega V`) on `vRank χ`:
  have dCompStep : T₁ (fun g : V => compGraph (vRank χ) k g) := by
    intro Γ g dg
    unfold compGraph
    exact graph_df (.par (vRank χ)) (app_df (.par k) (app_df dg.old DT.last))
  have dPow : D₁ (fun p =>
      IntElementary (vRank χ) (app (iterCompPos (vRank χ) k) p) ∧
      CriticalAt (app (iterCompPos (vRank χ) k) p) κ ∧
      (∀ m, m ∈ omega V → ∀ α, Ord α → α ∈ χ →
        app (app (iterCompPos (vRank χ) k) p) (restrictV (app (iterCritSeq j d) m) α) =
        restrictV (app (iterCritSeq j d) (ordAdd m (succ p)))
          (app (app (iterCompPos (vRank χ) k) p) α))) := by
    intro Γ p dp
    have dkp := app_df (.par (iterCompPos (vRank χ) k)) dp
    refine .and (IntElementary_df (.par (vRank χ)) dkp)
      (.and (CriticalAt_df dkp (.par κ)) ?_)
    apply DP.all
    refine .imp (.mem DT.last (.par (omega V))) ?_
    apply DP.all
    refine .imp (Ord_df DT.last) (.imp (.mem DT.last (.par χ)) ?_)
    have dm : DT Γ.more.more _ := (DT.last (V := V)).old
    have dα : DT Γ.more.more _ := DT.last (V := V)
    have dkp2 := app_df (.par (iterCompPos (vRank χ) k)) dp.old.old
    exact .eq
      (app_df dkp2 (restrictV_df (app_df (.par (iterCritSeq j d)) dm) dα))
      (restrictV_df
        (app_df (.par (iterCritSeq j d)) (ordAdd_df dm (succ_df dp.old.old)))
        (app_df dkp2 dα))
  have hPow : ∀ p, p ∈ omega V →
      IntElementary (vRank χ) (app (iterCompPos (vRank χ) k) p) ∧
      CriticalAt (app (iterCompPos (vRank χ) k) p) κ ∧
      (∀ m, m ∈ omega V → ∀ α, Ord α → α ∈ χ →
        app (app (iterCompPos (vRank χ) k) p) (restrictV (app (iterCritSeq j d) m) α) =
        restrictV (app (iterCritSeq j d) (ordAdd m (succ p)))
          (app (app (iterCompPos (vRank χ) k) p) α)) := by
    refine omega_induction _ dPow ?_ ?_
    · unfold iterCompPos
      rw [omegaRec_zero dCompStep]
      refine ⟨hkInt, cpk, fun m hm α oα hαχ => ?_⟩
      have om := ord_of_mem_omega hm
      rw [ordAdd_succ om ord_empty, ordAdd_zero]
      exact hStepRes m hm α oα hαχ
    · intro p hp ⟨hkpInt, hcpkp, hkpRes⟩
      have hsnp : app (iterCompPos (vRank χ) k) (succ p) =
          compGraph (vRank χ) k (app (iterCompPos (vRank χ) k) p) :=
        omegaRec_succ dCompStep hp
      have hspInt : IntElementary (vRank χ) (app (iterCompPos (vRank χ) k) (succ p)) := by
        rw [hsnp]; exact hkInt.comp hkpInt
      have ekp : Elementary (vRank χ) (app (iterCompPos (vRank χ) k) p) := hkpInt.toElementary
      have ek0 : Elementary (vRank χ) k := hkInt.toElementary
      have hκM_χ : κ ∈ vRank χ := ord_mem_vRank cχ.ord hκχ
      have hspCrit : CriticalAt (app (iterCompPos (vRank χ) k) (succ p)) κ := by
        refine ⟨cpj.1, ?_, ?_⟩
        · rw [hsnp]
          unfold compGraph
          rw [app_graph (by definable) hκM_χ]
          have h1 : κ ∈ app (app (iterCompPos (vRank χ) k) p) κ :=
            ekp.ord_lt_of_crit cχ hcpkp hκχ
          have hkpκ_ord : Ord (app (app (iterCompPos (vRank χ) k) p) κ) :=
            (ekp.preserves_MP1 (MP.Ord_mp cχ) hκM_χ).mp cpj.1
          have hkpκ_χ : app (app (iterCompPos (vRank χ) k) p) κ ∈ χ :=
            (ord_mem_vRank_iff cχ.ord hkpκ_ord).mp (ekp.1.app hκM_χ)
          have h2 : app (app (iterCompPos (vRank χ) k) p) κ ⊆
              app k (app (app (iterCompPos (vRank χ) k) p) κ) :=
            ek0.ord_le_map cχ hkpκ_χ
          intro heq
          have h3 : κ ∈ app k (app (app (iterCompPos (vRank χ) k) p) κ) := h2 κ h1
          rw [heq] at h3
          exact mem_not_self κ h3
        · intro x hx
          have hxχ : x ∈ χ := cχ.ord.mem_trans hκχ hx
          have hxM_χ : x ∈ vRank χ := ord_mem_vRank cχ.ord hxχ
          rw [hsnp]
          unfold compGraph
          rw [app_graph (by definable) hxM_χ, hcpkp.2.2 x hx, cpk.2.2 x hx]
      refine ⟨hspInt, hspCrit, fun m hm α oα hαχ => ?_⟩
      have om := ord_of_mem_omega hm
      have op_ord := ord_of_mem_omega hp
      have hmsp_ω : ordAdd m (succ p) ∈ omega V := by
        -- `ordAdd` of two finite ordinals in `omega V` lies in `omega V`:
        have hAddω : ∀ q, q ∈ omega V → ordAdd m q ∈ omega V := by
          refine omega_induction (fun q => ordAdd m q ∈ omega V) (by definable) ?_ ?_
          · rw [ordAdd_zero]; exact hm
          · intro q hq ihq
            rw [ordAdd_succ om (ord_of_mem_omega hq)]
            exact succ_mem_omega ihq
        exact hAddω (succ p) (succ_mem_omega hp)
      have hαM_χ : α ∈ vRank χ := ord_mem_vRank cχ.ord hαχ
      have hres_m_M : restrictV (app (iterCritSeq j d) m) α ∈ vRank χ :=
        (hOrb m hm).2.2.1.toElementary.restrictV_mem_vRank cχ oα hαχ
      have hkpα_ord : Ord (app (app (iterCompPos (vRank χ) k) p) α) :=
        (ekp.preserves_MP1 (MP.Ord_mp cχ) hαM_χ).mp oα
      have hkpα_χ : app (app (iterCompPos (vRank χ) k) p) α ∈ χ :=
        (ord_mem_vRank_iff cχ.ord hkpα_ord).mp (ekp.1.app hαM_χ)
      rw [hsnp]
      unfold compGraph
      rw [app_graph (by definable) hres_m_M, app_graph (by definable) hαM_χ,
        hkpRes m hm α oα hαχ,
        hStepRes (ordAdd m (succ p)) hmsp_ω _ hkpα_ord hkpα_χ,
        ordAdd_succ om op_ord.succ]
  -- 5. Assemble the three claims and refute `d_m = d_n` for `m ≠ n`!
  have hDiff : ∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
      app (iterCritSeq j d) m ≠ app (iterCritSeq j d) n := by
    intro m n hm hn hmn heqD
    -- Find `p ∈ omega V` with `n = ordAdd m (succ p)` by `omega_induction` on `n`:
    have dSub : D₁ (fun u => m ∈ u → ∃ p, p ∈ omega V ∧ u = ordAdd m (succ p)) := by
      intro Γ u du
      refine .imp (.mem (.par m) du) ?_
      apply DP.ex
      exact .and (.mem DT.last (.par (omega V)))
        (.eq du.old (ordAdd_df (.par m) (succ_df DT.last)))
    have hFindP : ∃ p, p ∈ omega V ∧ n = ordAdd m (succ p) := by
      revert hmn
      refine omega_induction (fun u => m ∈ u → ∃ p, p ∈ omega V ∧ u = ordAdd m (succ p))
        dSub ?_ ?_ n hn
      · intro h; exact (not_mem_empty m h).elim
      · intro u hu ih hmsu
        have om := ord_of_mem_omega hm
        rcases mem_succ.mp hmsu with hmu | rfl
        · obtain ⟨p, hp, rfl⟩ := ih hmu
          exact ⟨succ p, succ_mem_omega hp,
            (ordAdd_succ om (ord_of_mem_omega hp).succ).symm⟩
        · refine ⟨∅, empty_mem_omega, ?_⟩
          rw [ordAdd_succ om ord_empty, ordAdd_zero]
    obtain ⟨p, hp, rfl⟩ := hFindP
    obtain ⟨hkpInt, hcpkp, hkpRes⟩ := hPow p hp
    obtain ⟨_, hcm_lam, hdmInt, hcpm⟩ := hOrb m hm
    have ekp : Elementary (vRank χ) (app (iterCompPos (vRank χ) k) p) := hkpInt.toElementary
    have edm : Elementary (vRank χ) (app (iterCritSeq j d) m) := hdmInt.toElementary
    have hcm_χ : app (iterCritSeq j c) m ∈ χ := cχ.ord.mem_trans hlamχ hcm_lam
    have hFixes : FixesEmbedding χ (app (iterCompPos (vRank χ) k) p) (app (iterCritSeq j d) m) := by
      intro α oα hαχ
      rw [hkpRes m hm α oα hαχ, ← heqD]
    have hlt : critSup (app (iterCritSeq j d) m) (app (iterCritSeq j c) m) ∈ κ :=
      crit_gt_sup_iterates_when_fixing cχ edm hcpm hcm_χ ekp hcpkp hκχ hFixes
    have hfloor : lam ⊆ critSup (app (iterCritSeq j d) m) (app (iterCritSeq j c) m) :=
      (least_rBC_universal_floor_at_betaStar hl cχ hbsχ hlamχ edm hcpm hcm_lam).1
    exact mem_asymm hlt (hfloor κ hκlam)
  refine ⟨fun n hn => ⟨(hOrb n hn).2.2.1, (hOrb n hn).2.2.2⟩, ?_, ?_⟩
  · intro hcκ n hn
    have hcn := (hOrb n hn).2.2.2
    rwa [hSameCrit hcκ n hn] at hcn
  · intro m n hm hn hne heq
    rcases (ord_of_mem_omega hm).trichotomy (ord_of_mem_omega hn) with hlt | hEq | hgt
    · exact hDiff m n hm hn hlt heq
    · exact hne hEq
    · exact hDiff n m hn hm hgt heq.symm

end

/-! ## 3. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.least_rBC_no_fixed_internal_witness {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam τ j κ χ d c : V, LeastRankBerkeley lam →
      ClosedLimit τ → Elementary (vRank τ) j → CriticalAt j κ → κ ∈ lam →
      ClosedLimit χ → betaStar lam ∈ χ → lam ∈ χ → χ ∈ τ → app j χ = χ →
      d ∈ vRank τ → IntElementary (vRank χ) d → CriticalAt d c → c ∈ lam →
      app j d ≠ d := by
  letI := m.modelsZF.interface
  intro lam τ j κ χ d c hl cτ ej cpj hκlam cχ hbsχ hlamχ hχτ hfixχ hdM hd cpd hclam
  exact Bk.least_rBC_no_fixed_internal_witness
    hl cτ ej cpj hκlam cχ hbsχ hlamχ hχτ hfixχ hdM hd cpd hclam

theorem ModelsZFAxioms.least_rBC_witness_orbit_aperiodic {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam τ j κ χ d c : V, LeastRankBerkeley lam →
      ClosedLimit τ → Elementary (vRank τ) j → CriticalAt j κ → κ ∈ lam → app j lam = lam →
      ClosedLimit χ → betaStar lam ∈ χ → lam ∈ χ → χ ∈ τ → app j χ = χ →
      d ∈ vRank τ → IntElementary (vRank χ) d → CriticalAt d c → c ∈ lam →
      (∀ n, n ∈ omega V →
        IntElementary (vRank χ) (app (iterCritSeq j d) n) ∧
        CriticalAt (app (iterCritSeq j d) n) (app (iterCritSeq j c) n)) ∧
      (c ∈ κ → ∀ n, n ∈ omega V → CriticalAt (app (iterCritSeq j d) n) c) ∧
      (∀ m n, m ∈ omega V → n ∈ omega V → m ≠ n →
        app (iterCritSeq j d) m ≠ app (iterCritSeq j d) n) := by
  letI := m.modelsZF.interface
  intro lam τ j κ χ d c hl cτ ej cpj hκlam hfixlam cχ hbsχ hlamχ hχτ hfixχ hdM hd cpd hclam
  exact Bk.least_rBC_witness_orbit_aperiodic
    hl cτ ej cpj hκlam hfixlam cχ hbsχ hlamχ hχτ hfixχ hdM hd cpd hclam

end Bk
