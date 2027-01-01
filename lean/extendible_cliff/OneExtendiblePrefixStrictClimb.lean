import OneExtendibleSingleSeqCliff

/-!
# End-to-End First-Order `ZF` Zero-Choice Strict Climb $x_1 < x_2 < \dots < x_\infty < \kappa$ via `D_0`-Padded Prefix Lists Inside `smallRecord`

Built directly on top of `OneExtendibleSingleSeqCliff.lean` (`[ZF V]` and `Bk.ModelsZFAxioms V`),
closing the `Wave 49 Gen-149` (`LW-455`) finite-prefix row-protection & strict-climb theorem
**100% end-to-end across every first-order model of `ZF`** (including externally nonstandard
models with nonstandard `omega V`, **zero `AC`**, **zero `DC`**, and **zero modification** to
`OneExtendibleCliff.lean`'s `smallRecord`!):

1. **The `D_0`-Padded Prefix Embedding (`padPrefixList m s`):**
   For any `s` and `m ∈ omega V` with `∅ ∈ m` (`m ≥ 1`), define
   `padPrefixList m s := graph (omega V) (fun i => ifSet (i ∈ m) (app s i) (app s ∅))`.
   Because `∅ ∈ m`, avoiding `padPrefixList m s` across all `i ∈ omega V` is **identically
   equivalent** to `PassPrefix h s m t` (`∀ i ∈ m, movedSet t h ∉ app s i`), so:
   **`smallRowMoves κ (smallRecord κ) (padPrefixList m s) = prefixSmallRowMoves κ (smallRecord κ) s m`**
   and **`prefixLeastMove κ p m`** is **already recorded** at `padPrefixList m (oneExtSeries κ p)`
   inside `OneExtendibleCliff.lean`'s original `smallRecord κ`!

2. **`oneExtendible_prefix_witness_fixes_earlier_moves`:**
   For any `m, N ∈ omega V` with `∅ ∈ m` and `m ∈ N` (`1 ≤ m < N`), any `SmallRowGood` map `t`
   on `vRank κ` satisfying `PassPrefix κ (oneExtSeries κ p) N t` lifts to `r := app p t` fixing
   `b_0 = κ` (`app r κ = κ`) and `b_{succ j} = kRank(s(j))` for every `j ∈ m` (since `j ∈ m ∈ N`
   implies `succ j ∈ N`!), hence fixing `app s j` for all `j ∈ m` (including `app s ∅`!), hence
   fixing the entire padded list `padPrefixList m s`, and therefore by `SmallRespects` fixing
   `x_m := prefixLeastMove κ p m` (`app t x_m = app r x_m = x_m`)!

3. **`oneExtendible_prefix_least_move_strict_climb` & `ModelsZFAxioms` Lift:**
   Whenever all finite prefixes `N ∈ omega V` are inhabited (as holds in pure `ZF` under
   `1-ext(κ) + TR(κ)`):
   - **`∀ m N ∈ omega V, ∅ ∈ m → m ∈ N → prefixLeastMove κ p m ∈ prefixLeastMove κ p N`**
     ($x_1 < x_2 < x_3 < \dots$ strictly climbs across all positive `m < N` in `omega V`!),
   - **`∀ m ∈ omega V, ∅ ∈ m → prefixLeastMove κ p m ∈ prefixLeastMoveSup κ p`**
     ($x_m < x_\infty < \kappa$ for every $m \ge 1$; $x_\infty$ is never attained at any finite $m$),
   - **`∅ ∈ prefixLeastMoveSup κ p`** and **`∀ ξ ∈ prefixLeastMoveSup κ p, ¬ (prefixLeastMoveSup κ p = succ ξ)`**
     ($x_\infty < \kappa$ is a genuine **non-zero limit ordinal** of cofinality $\omega^V$!).
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. `D_0`-Padded Prefix Lists `padPrefixList m s` & Exact Equivalence with `PassPrefix` -/

/-- `D_0`-padded countable sequence agreeing with `s` on `i ∈ m` and repeating `app s ∅` on `i ∉ m`. -/
def padPrefixList (m s : V) : V :=
  graph (omega V) (fun i => ifSet (i ∈ m) (app s i) (app s ∅))

theorem app_padPrefixList {m s i : V} (hi : i ∈ omega V) :
    app (padPrefixList m s) i = ifSet (i ∈ m) (app s i) (app s ∅) :=
  app_graph (by definable) hi

theorem padPrefixList_each_KW {h m s : V}
    (heach : ∀ n, n ∈ omega V → app s n ∈ KW h h) :
    ∀ i, i ∈ omega V → app (padPrefixList m s) i ∈ KW h h := by
  intro i hi
  rw [app_padPrefixList hi]
  by_cases him : i ∈ m
  · rw [ifSet_pos him]
    -- Wait: we only need `i ∈ omega V`, which we ALREADY have as `hi`!
    exact heach i hi
  · rw [ifSet_neg him]
    exact heach ∅ empty_mem_omega

theorem padPrefixList_listAt {h m s : V}
    (heach : ∀ n, n ∈ omega V → app s n ∈ KW h h) :
    ListAt h (padPrefixList m s) :=
  isFun_graph (by definable) fun i hi => by
    rw [← app_padPrefixList (m := m) (s := s) hi]
    exact KW_sub h h _ (padPrefixList_each_KW heach i hi)

/-- Whenever `∅ ∈ m` and `m ⊆ omega V`, `Pass h (padPrefixList m s) t ↔ PassPrefix h s m t`. -/
theorem pass_padPrefixList_iff {h m s t : V}
    (hm0 : ∅ ∈ m) (hmsub : m ⊆ omega V) :
    Pass h (padPrefixList m s) t ↔ PassPrefix h s m t := by
  constructor
  · intro hp i him
    have hiω : i ∈ omega V := hmsub i him
    have h1 := hp i hiω
    rwa [app_padPrefixList hiω, ifSet_pos him] at h1
  · intro hpp i hiω
    rw [app_padPrefixList hiω]
    by_cases him : i ∈ m
    · rw [ifSet_pos him]; exact hpp i him
    · rw [ifSet_neg him]; exact hpp ∅ hm0

/-- Exact set equality `smallRowMoves h G (padPrefixList m s) = prefixSmallRowMoves h G s m`
    for every `m ∈ omega V` with `∅ ∈ m`. -/
theorem smallRowMoves_padPrefixList_eq {h G m s : V}
    (hmω : m ∈ omega V) (hm0 : ∅ ∈ m) :
    smallRowMoves h G (padPrefixList m s) = prefixSmallRowMoves h G s m := by
  have hmsub : m ⊆ omega V := ord_omega.mem_subset hmω
  apply ext; intro x
  rw [mem_smallRowMoves, mem_prefixSmallRowMoves]
  exact and_congr_right fun _ => exists_congr fun t =>
    and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_left fun _ => pass_padPrefixList_iff hm0 hmsub

/-! ## 2. Arithmetic Order Helper on `omega V` & Strict Earlier-Row Protection -/

/-- For ordinals `j, m, N ∈ omega V`, `j ∈ m` and `m ∈ N` imply `succ j ∈ N`. -/
theorem succ_mem_of_mem_of_mem_omega {j m N : V}
    (hmω : m ∈ omega V) (hNω : N ∈ omega V) (hjm : j ∈ m) (hmN : m ∈ N) :
    succ j ∈ N := by
  have om : Ord m := ord_of_mem_omega hmω
  have oN : Ord N := ord_of_mem_omega hNω
  have oj : Ord j := om.mem hjm
  have hsj_sub_m : succ j ⊆ m := by
    intro z hz
    rcases mem_succ.mp hz with hzj | rfl
    · exact om.mem_trans hjm hzj
    · exact hjm
  rcases (oj.succ.subset_iff om).mp hsj_sub_m with hlt | heq
  · exact oN.mem_trans hmN hlt
  · rwa [heq]

/-- Local `ElemEmb.v_opMem` helper for `IsVModel`. -/
private theorem ElemEmb.v_opMem' {M N e f x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    op x y ∈ f ↔ op (app e x) (app e y) ∈ app e f :=
  UP.emb3 (p := fun _ a b g => op a b ∈ g)
    (UP.opMem (fun _ m => m.trans) UT.last.old.old UT.last.old .last) hM hN ee hx hy hf

/-- **First-Order `ZF` Earlier-Row Fixity Theorem (`oneExtendible_prefix_witness_fixes_earlier_moves`):**
    At any 1-extendible witness `(κ, H, p)`, for any `m, N ∈ omega V` with `∅ ∈ m` and `m ∈ N`
    (`1 ≤ m < N`) such that `prefixSmallRowMoves κ (smallRecord κ) (oneExtSeries κ p) m ≠ ∅`,
    **every** `SmallRowGood` map `t` on `vRank κ` passing prefix `N` of `oneExtSeries κ p`
    must fix `prefixLeastMove κ p m` (`app t x_m = x_m`)! -/
theorem oneExtendible_prefix_witness_fixes_earlier_moves {κ H p m N t : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hmω : m ∈ omega V) (hNω : N ∈ omega V) (hm0 : ∅ ∈ m) (hmN : m ∈ N)
    (hInhab_m : prefixSmallRowMoves κ (smallRecord κ) (oneExtSeries κ p) m ≠ ∅)
    (htF : t ∈ funcs (vRank κ) (vRank κ))
    (htGood : SmallRowGood κ (smallRecord κ) t)
    (htPassN : PassPrefix κ (oneExtSeries κ p) N t) :
    app t (prefixLeastMove κ p m) = prefixLeastMove κ p m := by
  obtain ⟨hpκ, hκH, hfixV, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hHM : H ∈ vRank (succ H) := ord_mem_vRank oH.succ (self_mem_succ H)
  obtain ⟨_, hb0, hb_in, hs_app, hb_step, hs_each, _, _⟩ :=
    oneExtSeries_spec oκ oH ep cp
  let b := oneExtSeed κ p
  let s := oneExtSeries κ p
  let sm := padPrefixList m s
  let xm := prefixLeastMove κ p m
  have hsm_list : ListAt κ sm := padPrefixList_listAt hs_each
  have hmv_eq : smallRowMoves κ (smallRecord κ) sm = prefixSmallRowMoves κ (smallRecord κ) s m :=
    smallRowMoves_padPrefixList_eq hmω hm0
  have hmv_ne : smallRowMoves κ (smallRecord κ) sm ≠ ∅ := by
    rw [hmv_eq]; exact hInhab_m
  have hxm_eq : xm = first (smallRowMoves κ (smallRecord κ) sm) := by
    unfold xm prefixLeastMove
    rw [hmv_eq]
  have hxm_mem : xm ∈ prefixSmallRowMoves κ (smallRecord κ) s m := by
    unfold xm prefixLeastMove
    exact first_mem oκ (fun _ h => (mem_prefixSmallRowMoves.mp h).1) hInhab_m
  have hxm_κ : xm ∈ κ := (mem_prefixSmallRowMoves.mp hxm_mem).1
  -- 1. Lift `t` along `p : V_{κ+1} ≺ V_{H+1}` to `r := app p t`:
  have htFun : IsFun t (vRank κ) (vRank κ) := mem_funcs.mp htF
  have htM : t ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨u, hu, rfl⟩ := htFun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (htFun.app hu)
  have hsrκM : smallRecord κ ∈ vRank (succ κ) := smallRecord_mem_vRank_succ cκ
  have hsrHM : smallRecord H ∈ vRank (succ H) := smallRecord_mem_vRank_succ cH
  have hp_sr : app p (smallRecord κ) = smallRecord H := by
    have h1 := (UP.emb2 (UP.isSmallRecordM UT.last.old .last) hMκ hMH ep hκM hsrκM).mp
      ((isSmallRecordM_iff hMκ oκ hκM hsrκM hsrκM).mpr rfl)
    rw [hpκ] at h1
    exact (isSmallRecordM_iff hMH oH hHM (ep.1.app hsrκM) hsrHM).mp h1
  let r := app p t
  have hrM : r ∈ vRank (succ H) := ep.1.app htM
  have hrGood : SmallRowGood H (smallRecord H) r := by
    have h1 := (UP.emb3 (UP.smallRowGoodM UT.last.old.old UT.last.old .last)
      hMκ hMH ep hκM hsrκM htM).mp
      ((smallRowGoodM_iff hMκ oκ hκM hsrκM htM).mpr htGood)
    rw [hpκ, hp_sr] at h1
    exact (smallRowGoodM_iff hMH oH hHM hsrHM hrM).mp h1
  have hrFun : IsFun r (vRank H) (vRank H) := hrGood.1
  have hmvM : movedSet t κ ∈ vRank (succ κ) :=
    (mem_vRank_succ_iff oκ).mpr fun z hz => ord_mem_vRank oκ (movedSet_sub t κ z hz)
  have hp_moved : app p (movedSet t κ) = movedSet r H := by
    have h1 := (UP.emb3 (UP.isMovedSetM UT.last.old.old UT.last.old .last)
      hMκ hMH ep htM hκM hmvM).mp
      ((isMovedSetM_iff hMκ htM hκM hmvM htFun (fun _ h => ord_mem_vRank oκ h)).mpr rfl)
    rw [hpκ] at h1
    exact (isMovedSetM_iff hMH hrM hHM (ep.1.app hmvM) hrFun
      (fun _ h => ord_mem_vRank oH h)).mp h1
  -- 2. `r` fixes `app b n` for every `n ∈ N`:
  have hr_seedsN : ∀ n, n ∈ N → app r (app b n) = app b n := by
    intro n hnN
    have hnω : n ∈ omega V := ord_omega.mem_trans hNω hnN
    have hbn := hb_in n hnω
    rcases (hrGood.2.1 (app b n) hbn).2 with heq | hlt
    · exact heq.symm
    · apply False.elim
      apply htPassN n hnN
      rw [hs_app n hnω, mem_trace, hp_moved]
      exact ⟨movedSet_sub t κ, mem_movedSet.mpr ⟨hbn, hlt⟩⟩
  -- 3. `∅ ∈ m ∈ N` implies `∅ ∈ N`, so `app r κ = κ` (paying the `D_0`-tax!):
  have h0N : ∅ ∈ N := (ord_of_mem_omega hNω).mem_trans hmN hm0
  have hrκ : app r κ = κ := by
    have h0 := hr_seedsN ∅ h0N
    rwa [hb0] at h0
  obtain ⟨hrTests, hrResp⟩ := hrGood.2.2 cH κ hκH hrκ
  obtain ⟨hrD, hrList⟩ := hrTests cκ.thin
  -- 4. For every `j ∈ m`, `succ j ∈ N`, so `r` fixes `b_{succ j} = kRank(s(j))`, hence `app r (s(j)) = s(j)`:
  have hr_sj : ∀ j, j ∈ m → app r (app s j) = app s j := by
    intro j hjm
    have hjω : j ∈ omega V := ord_omega.mem_trans hmω hjm
    have hsjN : succ j ∈ N := succ_mem_of_mem_of_mem_omega hmω hNω hjm hmN
    obtain ⟨hml, hrDkw, hkrEq⟩ := hrD (app s j) (hs_each j hjω)
    have hrk_fix : app (kRank κ κ) (app r (app s j)) = app (kRank κ κ) (app s j) := by
      rw [← hkrEq, ← hb_step j hjω]
      exact hr_seedsN (succ j) hsjN
    exact fixed_of_rank_eq oκ (cκ.thin.kwf oκ) hml (hs_each j hjω) hrDkw hrk_fix
  -- 5. Hence `r` fixes `app sm i` for ALL `i ∈ omega V` (both `i ∈ m` and `i ∉ m`, since `∅ ∈ m`!),
  --    so `app r sm = sm`:
  have hr_sm_each : ∀ i, i ∈ omega V → app r (app sm i) = app sm i := by
    intro i hiω
    dsimp only [sm]
    rw [app_padPrefixList hiω]
    by_cases him : i ∈ m
    · rw [ifSet_pos him]; exact hr_sj i him
    · rw [ifSet_neg him]; exact hr_sj ∅ hm0
  have hr_sm : app r sm = sm := hrList sm hsm_list hr_sm_each
  -- 6. Apply `SmallRespects` of `r` at `(κ, sm, xm)` in `smallRecord H`:
  have hop_row : op κ (smallMakeRow κ (smallRecord H)) ∈ smallRecord H :=
    (op_mem_smallRecord oH).mpr ⟨hκH, rfl⟩
  have hrow_eq : smallMakeRow κ (smallRecord H) = smallMakeRow κ (smallRecord κ) := by
    refine smallMakeRow_agree fun k hk R => ?_
    have hkH := oH.mem_trans hκH hk
    rw [op_mem_smallRecord oH, op_mem_smallRecord oκ]
    have hagr := smallRecord_agree oH oκ k hkH hk
    rw [smallRecord_eq oH hkH, smallRecord_eq oκ hk] at hagr
    rw [hagr]
    exact ⟨fun ⟨_, e⟩ => ⟨hk, e⟩, fun ⟨_, e⟩ => ⟨hkH, e⟩⟩
  have hop_xm : op sm xm ∈ smallMakeRow κ (smallRecord H) := by
    rw [hrow_eq]
    have hfunR := smallMakeRow_isFun (h := κ) (G := smallRecord κ) oκ
    refine hfunR.op_mem.mpr ⟨mem_funcs.mpr hsm_list, ?_⟩
    have df : T₁ (fun u => ifSet (smallRowMoves κ (smallRecord κ) u ≠ ∅)
        (first (smallRowMoves κ (smallRecord κ) u)) κ) := by definable
    rw [smallMakeRow, app_graph df (mem_funcs.mpr hsm_list), ifSet_pos hmv_ne, hxm_eq]
  have hr_fix_xm : app r xm = xm := hrResp sm hsm_list hr_sm _ hop_row xm hop_xm hxm_κ
  -- 7. Transfer `app r xm = xm` back to `app t xm = xm` since `xm ∈ κ`:
  have hxmV : xm ∈ vRank κ := ord_mem_vRank oκ hxm_κ
  have htxmV : app t xm ∈ vRank κ := ord_mem_vRank oκ (htGood.2.1 xm hxm_κ).1
  have hxmM : xm ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) xm hxmV
  have htxmM : app t xm ∈ vRank (succ κ) :=
    vRank_mono_mem oκ.succ (self_mem_succ κ) _ htxmV
  have hop1 := (ep.v_opMem' hMκ hMH htM hxmM htxmM).mp (htFun.op_mem.mpr ⟨hxmV, rfl⟩)
  rw [hfixV xm hxmV, hfixV (app t xm) htxmV] at hop1
  have hrx_eq : app r xm = app t xm := (hrFun.op_mem.mp hop1).2.symm
  exact hrx_eq.symm.trans hr_fix_xm

/-! ## 3. Strict Climb $x_1 \in x_2 \in \dots \in x_\infty \in \kappa$ & Non-Zero Limit Ceiling -/

/-- **First-Order `ZF` Strict Climb Theorem (`oneExtendible_prefix_least_move_strict_climb`):**
    Closes `Wave 49 Gen-149` (`LW-455`) end-to-end across all models of first-order `ZF`
    (**zero `AC`, zero `DC`**): whenever all finite prefixes `N ∈ omega V` are inhabited:
    1. `∀ m N ∈ omega V, ∅ ∈ m → m ∈ N → prefixLeastMove κ p m ∈ prefixLeastMove κ p N`
       (strict climb $x_1 < x_2 < x_3 < \dots$ across all positive $m < N$ in $\omega^V$!),
    2. `∀ m ∈ omega V, ∅ ∈ m → prefixLeastMove κ p m ∈ prefixLeastMoveSup κ p`
       ($x_m < x_\infty$ for all $m \ge 1$; $x_\infty$ is never attained at any finite stage!),
    3. `∅ ∈ prefixLeastMoveSup κ p` and `∀ ξ, prefixLeastMoveSup κ p ≠ succ ξ`
       ($x_\infty < \kappa$ is a genuine **non-zero limit ordinal**!). -/
theorem oneExtendible_prefix_least_move_strict_climb {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hInhab : ∀ N, N ∈ omega V →
      prefixSmallRowMoves κ (smallRecord κ) (oneExtSeries κ p) N ≠ ∅) :
    (∀ m N, m ∈ omega V → N ∈ omega V → ∅ ∈ m → m ∈ N →
      prefixLeastMove κ p m ∈ prefixLeastMove κ p N) ∧
    (∀ m, m ∈ omega V → ∅ ∈ m →
      prefixLeastMove κ p m ∈ prefixLeastMoveSup κ p) ∧
    Ord (prefixLeastMoveSup κ p) ∧
    prefixLeastMoveSup κ p ∈ κ ∧
    ∅ ∈ prefixLeastMoveSup κ p ∧
    (∀ ξ, prefixLeastMoveSup κ p ≠ succ ξ) := by
  obtain ⟨hx_in_κ, hx_mono, oSup, hSupκ, _, _, _⟩ :=
    oneExtendible_prefix_least_move_sub_kappa_ceiling oκ oH ep cp hInhab
  let G := smallRecord κ
  let s := oneExtSeries κ p
  -- 1. Strict inequality `x_m ∈ x_N` for all `1 ≤ m < N` in `omega V`:
  have hStrict : ∀ m N, m ∈ omega V → N ∈ omega V → ∅ ∈ m → m ∈ N →
      prefixLeastMove κ p m ∈ prefixLeastMove κ p N := by
    intro m N hmω hNω hm0 hmN
    have hm_sub_N : m ⊆ N := (ord_of_mem_omega hNω).mem_subset hmN
    have hle : prefixLeastMove κ p m ⊆ prefixLeastMove κ p N :=
      hx_mono m N hmω hNω hm_sub_N
    have oxm : Ord (prefixLeastMove κ p m) := oκ.mem (hx_in_κ m hmω)
    have oxN : Ord (prefixLeastMove κ p N) := oκ.mem (hx_in_κ N hNω)
    rcases (oxm.subset_iff oxN).mp hle with hlt | heq
    · exact hlt
    · exfalso
      -- Witness `t_N` for `x_N` moves `x_N`, yet must fix `x_m = x_N`!
      have hxN_mem : prefixLeastMove κ p N ∈ prefixSmallRowMoves κ G s N :=
        first_mem oκ (fun _ h => (mem_prefixSmallRowMoves.mp h).1) (hInhab N hNω)
      obtain ⟨_, tN, htF, htGood, htPassN, htMovedN⟩ :=
        mem_prefixSmallRowMoves.mp hxN_mem
      have hfix_xm : app tN (prefixLeastMove κ p m) = prefixLeastMove κ p m :=
        oneExtendible_prefix_witness_fixes_earlier_moves
          oκ oH ep cp hmω hNω hm0 hmN (hInhab m hmω) htF htGood htPassN
      rw [heq] at hfix_xm
      exact htMovedN hfix_xm
  -- 2. Every `x_m` (`∅ ∈ m`) lies strictly below `x_∞ := prefixLeastMoveSup κ p`:
  have dx : T₁ (prefixLeastMove κ p) := by
    unfold prefixLeastMove prefixSmallRowMoves PassPrefix oneExtSeries oneExtSeed
    definable
  have hBelowSup : ∀ m, m ∈ omega V → ∅ ∈ m →
      prefixLeastMove κ p m ∈ prefixLeastMoveSup κ p := by
    intro m hmω hm0
    have hsmω : succ m ∈ omega V := succ_mem_omega hmω
    have hlt : prefixLeastMove κ p m ∈ prefixLeastMove κ p (succ m) :=
      hStrict m (succ m) hmω hsmω hm0 (self_mem_succ m)
    exact mem_un.mpr ⟨prefixLeastMove κ p (succ m),
      (mem_repl dx).mpr ⟨succ m, hsmω, rfl⟩, hlt⟩
  -- 3. `∅ ∈ x_∞` (using `m = succ ∅` and `N = succ (succ ∅)` so `x_1 ∈ x_2 ⊆ x_∞` gives `∅ ∈ x_2 ⊆ x_∞`!):
  have h1ω : succ ∅ ∈ omega V := succ_mem_omega empty_mem_omega
  have h2ω : succ (succ ∅) ∈ omega V := succ_mem_omega h1ω
  have hx1_lt_x2 : prefixLeastMove κ p (succ ∅) ∈ prefixLeastMove κ p (succ (succ ∅)) :=
    hStrict (succ ∅) (succ (succ ∅)) h1ω h2ω (self_mem_succ ∅) (self_mem_succ (succ ∅))
  have hx2_lt_sup : prefixLeastMove κ p (succ (succ ∅)) ∈ prefixLeastMoveSup κ p :=
    hBelowSup (succ (succ ∅)) h2ω (mem_succ.mpr (.inl (self_mem_succ ∅)))
  have ox2 : Ord (prefixLeastMove κ p (succ (succ ∅))) := oκ.mem (hx_in_κ _ h2ω)
  have h0_in_x2 : ∅ ∈ prefixLeastMove κ p (succ (succ ∅)) := by
    have h0sub : (∅ : V) ⊆ prefixLeastMove κ p (succ (succ ∅)) :=
      fun z hz => (not_mem_empty z hz).elim
    rcases (ord_empty.subset_iff ox2).mp h0sub with h0lt | h0eq
    · exact h0lt
    · rw [← h0eq] at hx1_lt_x2
      exact (not_mem_empty _ hx1_lt_x2).elim
  have h0_in_sup : ∅ ∈ prefixLeastMoveSup κ p :=
    oSup.mem_trans hx2_lt_sup h0_in_x2
  -- 4. `x_∞` is not a successor ordinal (`∀ ξ, x_∞ ≠ succ ξ`):
  have hLimit : ∀ ξ, prefixLeastMoveSup κ p ≠ succ ξ := by
    intro ξ heq
    have hξ_in_sup : ξ ∈ prefixLeastMoveSup κ p := by
      rw [heq]; exact self_mem_succ ξ
    obtain ⟨y, hy, hξy⟩ := mem_un.mp hξ_in_sup
    obtain ⟨N, hNω, rfl⟩ := (mem_repl dx).mp hy
    -- Set `M := succ N` (so `∅ ∈ M` and `N ⊆ M`), hence `ξ ∈ x_N ⊆ x_M ∈ x_∞ = succ ξ`:
    let M := succ N
    have hMω : M ∈ omega V := succ_mem_omega hNω
    have hM0 : ∅ ∈ M := by
      rcases omega_zero_or_succ hNω with rfl | ⟨k, hkω, rfl⟩
      · exact self_mem_succ ∅
      · have ok : Ord (succ k) := (ord_of_mem_omega hkω).succ
        have h0_sk : ∅ ∈ succ k := by
          have hsub : (∅ : V) ⊆ succ k := fun z hz => (not_mem_empty z hz).elim
          rcases (ord_empty.subset_iff ok).mp hsub with hlt | h0eq
          · exact hlt
          · exact (not_mem_empty k (h0eq ▸ self_mem_succ k)).elim
        exact mem_succ.mpr (.inl h0_sk)
    have hN_sub_M : N ⊆ M := fun z hz => mem_succ.mpr (.inl hz)
    have hξ_in_xM : ξ ∈ prefixLeastMove κ p M :=
      hx_mono N M hNω hMω hN_sub_M ξ hξy
    have hxM_in_sup : prefixLeastMove κ p M ∈ succ ξ := by
      rw [← heq]; exact hBelowSup M hMω hM0
    rcases mem_succ.mp hxM_in_sup with hxM_lt_ξ | hxM_eq_ξ
    · exact mem_not_self ξ (oSup.mem (heq ▸ self_mem_succ ξ) |>.mem_trans hxM_lt_ξ hξ_in_xM)
    · rw [hxM_eq_ξ] at hξ_in_xM
      exact mem_not_self ξ hξ_in_xM
  exact ⟨hStrict, hBelowSup, oSup, hSupκ, h0_in_sup, hLimit⟩

end

/-! ## 4. End-to-End `ModelsZFAxioms` First-Order `ZF` Lift -/

theorem ModelsZFAxioms.oneExtendible_prefix_least_move_strict_climb
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      (∀ N, N ∈ omega V →
        prefixSmallRowMoves κ (smallRecord κ) (oneExtSeries κ p) N ≠ ∅) →
      (∀ j N, j ∈ omega V → N ∈ omega V → ∅ ∈ j → j ∈ N →
        prefixLeastMove κ p j ∈ prefixLeastMove κ p N) ∧
      (∀ j, j ∈ omega V → ∅ ∈ j →
        prefixLeastMove κ p j ∈ prefixLeastMoveSup κ p) ∧
      Ord (prefixLeastMoveSup κ p) ∧
      prefixLeastMoveSup κ p ∈ κ ∧
      ∅ ∈ prefixLeastMoveSup κ p ∧
      (∀ ξ, prefixLeastMoveSup κ p ≠ succ ξ) := by
  letI := m.modelsZF.interface
  intro κ H p oκ oH ep cp hInhab
  exact _root_.Bk.oneExtendible_prefix_least_move_strict_climb oκ oH ep cp hInhab

end Bk
