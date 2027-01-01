import OneExtendibleKetonenRigidityAndSecondCritCliff

/-!
# Closing the 1-Powerset-Step Gap: `1-ext(κ) + TR(κ)` vs `1-ext(κ) + TR_2(κ) ⊢ ⊥`
(`Wave 89 Gen-199`, `Track XXVII`, `LW-605`)

40th `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRPowTwoBridgeCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`**):

1. **`oneExtendible_intI3_forces_strict_pow2_omega_chain`**:
   Under any 1-extendible witness `(κ, H, p)` and any internal `I_3` embedding
   `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), there exist `t₀, x₀ ∈ κ`
   such that for `r₀ := app p t₀`, `u := trace p κ κ`, and `uSeq := iterOrdSeq r₀ u`:
   - `Elementary (vRank κ) t₀`, `app t₀ x₀ ≠ x₀`, `app r₀ κ = κ`,
   - `∀ n ∈ ω, app uSeq n ∈ KW κ κ ∧ app uSeq n ∈ pow (pow κ) ∧ app uSeq n ∈ vRank (succ (succ κ))`,
   - `∀ n ∈ ω, KRel κ κ (app uSeq n) (app uSeq (succ n))`,
   - `∀ n ∈ ω, app (kRank κ κ) (app uSeq n) ∈ app (kRank κ κ) (app uSeq (succ n))`,
   - `∀ m, n ∈ ω, m ∈ n → app (kRank κ κ) (app uSeq m) ∈ app (kRank κ κ) (app uSeq n)`,
   - `∀ m, n ∈ ω, m ≠ n → app uSeq m ≠ app uSeq n` (an injective `ω`-chain of distinct
     ultrafilters on `κ` strictly ascending in Ketonen rank inside `P²(κ) ∩ V_{κ+2}`!).
2. **`no_1extendible_intI3_with_fixed_kRankMin_KW_family`** (`⊢ False`):
   `r₀ := app p t₀` cannot fix any `F ∈ vRank H` with `F ⊆ KW κ κ`, `trace p κ κ ∈ F`,
   and `trace p κ κ` `KRel`-minimal in `F` (finite OR infinite!).
3. **`no_1extendible_intI3_with_finite_r0_closed_set`** (`⊢ False`):
   No finite set `F` (surjectively covered by some `k ∈ omega V`) containing
   `trace p κ κ` is closed under `app (app p t₀)`.
4. **`no_1extendible_p2_extension_fixing_trace_or_seed`** (`⊢ False`):
   Any extension `p' : V_{κ+2} ≺ V_{H+2}` of `p` with `CriticalAt p' κ` moves
   `trace p κ κ` (`app p' (trace p κ κ) ≠ trace p κ κ`) and moves every
   `Elementary (vRank κ) t₀` (`app p' t₀ ≠ t₀`).
5. **`no_1extendible_intI3_with_TR_pow2_bridge`** (`⊢ False`):
   Unified pure-`ZF` bridge contradiction combining fixed trace, fixed `kRank` of trace
   (when `∈ H`), and fixed `KRel`-minimal `P²(κ)` family containing `trace p κ κ`.
6. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section OneExtendibleTRPowTwoBridgeCliff

variable {V : Type} [ZF V]

private theorem isVM_tr199 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem UP_emb4_199 {p : V → V → V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M i => p M i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {M N j x y z w : V} (hM : IsVModel M) (hN : IsVModel N) (ej : ElemEmb M N j)
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) (hw : w ∈ M) :
    p M x y z w ↔ p N (app j x) (app j y) (app j z) (app j w) := by
  let v : (Ctx.nil V).more.more.more.more.I → Fin 4 → V := fun i k =>
    match k with | ⟨0, _⟩ => i.1.1.1.2 | ⟨1, _⟩ => i.1.1.2 | ⟨2, _⟩ => i.1.2 | ⟨3, _⟩ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more.more.more.more) v := by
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
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more.more) (((((), x), y), z), w) :=
    ((((InM.nil M ()).more hx).more hy).more hz).more hw
  have hiN : InM N (Γ := (Ctx.nil V).more.more.more.more)
      (((((), app j x), app j y), app j z), app j w) :=
    ((((InM.nil N ()).more (ej.1.app hx)).more (ej.1.app hy)).more (ej.1.app hz)).more (ej.1.app hw)
  have h1 := hφ M hM (((((), x), y), z), w) hiM
  have h2 := hφ N hN (((((), app j x), app j y), app j z), app j w) hiN
  have hvM : ∀ k, v (((((), x), y), z), w) k ∈ M := fun k => match k with
    | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy | ⟨2, _⟩ => hz | ⟨3, _⟩ => hw
  have h3 := ej.2 φ (v (((((), x), y), z), w)) hvM
  have hfun : (fun k => app j (v (((((), x), y), z), w) k)) =
      v (((((), app j x), app j y), app j z), app j w) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [hfun] at h3
  exact h1.symm.trans (h3.trans h2)

private theorem kw_mem_vRank_succ_succ {κ D : V} (oκ : Ord κ) (hD : D ∈ KW κ κ) :
    D ∈ pow (pow κ) ∧ D ∈ vRank (succ (succ κ)) := by
  have hPP : D ∈ pow (pow κ) := KW_sub κ κ D hD
  have hV : D ∈ vRank (succ (succ κ)) := by
    refine (mem_vRank_succ_iff oκ.succ).mpr fun A hA => ?_
    exact (mem_vRank_succ_iff oκ).mpr fun ξ hξ => ord_mem_vRank oκ ((mem_pow.mp (mem_pow.mp hPP A hA)) ξ hξ)
  exact ⟨hPP, hV⟩

private theorem kw_mem_vRankH {κ H D : V} (cH : ClosedRank H) (hκH : κ ∈ H)
    (hD : D ∈ KW κ κ) : D ∈ vRank H := by
  have oκ : Ord κ := cH.ord.mem hκH
  exact vRank_mono_mem cH.ord (cH.limit (succ κ) (cH.limit κ hκH)) D (kw_mem_vRank_succ_succ oκ hD).2

/-- Preservation of `KRel κ κ` under any `Elementary (vRank H) r` fixing `κ`. -/
private theorem elementary_preserves_KRel {κ H r D E : V}
    (cκ : ClosedRank κ) (cH : ClosedRank H) (hκH : κ ∈ H)
    (er : Elementary (vRank H) r) (hfixκ : app r κ = κ)
    (hD : D ∈ KW κ κ) (hE : E ∈ KW κ κ) :
    KRel κ κ D E ↔ KRel κ κ (app r D) (app r E) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank H := ord_mem_vRank cH.ord hκH
  have hDM : D ∈ vRank H := kw_mem_vRankH cH hκH hD
  have hEM : E ∈ vRank H := kw_mem_vRankH cH hκH hE
  have hrE_kw : app r E ∈ KW κ κ :=
    (elementary_moveLaws_of_fix_kappa cκ cH hκH er hfixκ hE).2
  have h1 := UP_emb4_199 (UP.isKRelM UT.last.old.old.old UT.last.old.old UT.last.old .last)
    hMH hMH er.toElemEmb hκM hκM hDM hEM
  rw [hfixκ] at h1
  exact (isKRelM_iff cH hκH (ultra_of_mem_KW hE) hDM hEM).symm.trans
    (h1.trans (isKRelM_iff cH hκH (ultra_of_mem_KW hrE_kw) (er.1.app hDM) (er.1.app hEM)))

/-! ## Section 1: Strict `ω`-Chain of Distinct Ultrafilters Inside `P²(κ) ∩ V_{κ+2}` -/

/-- **Theorem 1 (`oneExtendible_intI3_forces_strict_pow2_omega_chain`)**:
    Under any 1-extendible witness `(κ, H, p)` and any `IsIntElem (vRank κ) q` with
    `CriticalAt q c`, `c ∈ κ`, there exist `t₀, x₀ ∈ κ` such that for `r₀ := app p t₀`,
    `u := trace p κ κ`, and `uSeq := iterOrdSeq r₀ u`:
    - `uSeq` stays strictly inside `KW κ κ ⊆ P(P(κ)) ∩ V_{κ+2}` for all `n ∈ ω^V`,
    - `uSeq` strictly ascends in both `KRel κ κ` and `kRank κ κ` at every step,
    - `m ∈ n → app (kRank κ κ) (app uSeq m) ∈ app (kRank κ κ) (app uSeq n)`, and
    - `uSeq` is injective on `omega V` (witnessing an infinite `ω`-chain of distinct
      ultrafilters on `κ` inside `P²(κ) ∩ V_{κ+2}`). -/
theorem oneExtendible_intI3_forces_strict_pow2_omega_chain {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      app uSeq ∅ = trace p κ κ ∧
      (∀ n, n ∈ omega V → app uSeq (succ n) = app r₀ (app uSeq n)) ∧
      (∀ n, n ∈ omega V →
        app uSeq n ∈ KW κ κ ∧ app uSeq n ∈ pow (pow κ) ∧ app uSeq n ∈ vRank (succ (succ κ))) ∧
      (∀ n, n ∈ omega V → KRel κ κ (app uSeq n) (app uSeq (succ n))) ∧
      (∀ n, n ∈ omega V →
        app (kRank κ κ) (app uSeq n) ∈ app (kRank κ κ) (app uSeq (succ n))) ∧
      (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n →
        app (kRank κ κ) (app uSeq m) ∈ app (kRank κ κ) (app uSeq n)) ∧
      (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ≠ n → app uSeq m ≠ app uSeq n) := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hu_kw, _, hKRel0, _⟩ :=
    oneExtendible_intI3_forces_strict_ketonen_ascent oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let u := trace p κ κ
  let uSeq := iterOrdSeq r₀ u
  have dr₀ : T₁ (app r₀) := by definable
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have hwf : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf oκ
  have hu0 : app uSeq ∅ = u := by unfold uSeq iterOrdSeq; exact omegaRec_zero dr₀
  have hstep : ∀ n, n ∈ omega V → app uSeq (succ n) = app r₀ (app uSeq n) := by
    intro n hn; unfold uSeq iterOrdSeq; exact omegaRec_succ dr₀ hn
  have hkw_all : ∀ n, n ∈ omega V → app uSeq n ∈ KW κ κ := by
    have d1 : D₁ (fun n => app uSeq n ∈ KW κ κ) := by unfold uSeq iterOrdSeq; definable
    refine omega_induction _ d1 (by rw [hu0]; exact hu_kw) ?_
    intro n hn ihn
    rw [hstep n hn]
    exact (elementary_moveLaws_of_fix_kappa cκ cH hκH er₀ hfixκ ihn).2
  have hmem_all : ∀ n, n ∈ omega V →
      app uSeq n ∈ KW κ κ ∧ app uSeq n ∈ pow (pow κ) ∧ app uSeq n ∈ vRank (succ (succ κ)) :=
    fun n hn => ⟨hkw_all n hn, kw_mem_vRank_succ_succ oκ (hkw_all n hn)⟩
  have hkrel_step : ∀ n, n ∈ omega V → KRel κ κ (app uSeq n) (app uSeq (succ n)) := by
    have d1 : D₁ (fun n => KRel κ κ (app uSeq n) (app uSeq (succ n))) := by
      unfold uSeq iterOrdSeq; definable
    refine omega_induction _ d1 (by rw [hu0, hstep ∅ empty_mem_omega, hu0]; exact hKRel0) ?_
    intro n hn ihn
    have hs1 : app uSeq (succ n) = app r₀ (app uSeq n) := hstep n hn
    have hs2 : app uSeq (succ (succ n)) = app r₀ (app uSeq (succ n)) :=
      hstep (succ n) (succ_mem_omega hn)
    rw [hs1, hs2]
    exact (elementary_preserves_KRel cκ cH hκH er₀ hfixκ
      (hkw_all n hn) (hkw_all (succ n) (succ_mem_omega hn))).mp ihn
  have hrk_step : ∀ n, n ∈ omega V →
      app (kRank κ κ) (app uSeq n) ∈ app (kRank κ κ) (app uSeq (succ n)) :=
    fun n hn => kRank_lt hwf (hkw_all n hn) (hkw_all (succ n) (succ_mem_omega hn)) (hkrel_step n hn)
  have hrk_mono : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n →
      app (kRank κ κ) (app uSeq m) ∈ app (kRank κ κ) (app uSeq n) := by
    intro m hm
    have d1 : D₁ (fun n => m ∈ n →
        app (kRank κ κ) (app uSeq m) ∈ app (kRank κ κ) (app uSeq n)) := by
      unfold uSeq iterOrdSeq; definable
    refine omega_induction _ d1 (fun h => (not_mem_empty m h).elim) ?_
    intro n hn ihn hmn
    rcases mem_succ.mp hmn with hlt | rfl
    · have h1 := ihn hlt
      have h2 := hrk_step n hn
      have on1 : Ord (app (kRank κ κ) (app uSeq (succ n))) :=
        hwf.rankOrd (KRel_def κ κ) (hkw_all (succ n) (succ_mem_omega hn))
      exact on1.mem_trans h2 h1
    · exact hrk_step m hm
  have hinj : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ≠ n → app uSeq m ≠ app uSeq n := by
    intro m hm n hn hne heq
    rcases (ord_of_mem_omega hm).trichotomy (ord_of_mem_omega hn) with hlt | rfl | hgt
    · have h := hrk_mono m hm n hn hlt
      rw [heq] at h; exact mem_not_self _ h
    · exact hne rfl
    · have h := hrk_mono n hn m hm hgt
      rw [heq] at h; exact mem_not_self _ h
  exact ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, hu0, hstep, hmem_all, hkrel_step, hrk_step, hrk_mono, hinj⟩

/-! ## Section 2: Pure-`ZF` Obstructions Bridging `TR(κ) → TR_2(κ)` (`⊢ False`) -/

/-- **Theorem 2 (`no_1extendible_intI3_with_fixed_kRankMin_KW_family`)**:
    Under `1-ext(κ, H, p)` and `IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`),
    no `F ∈ vRank H` with `F ⊆ KW κ κ` in which `trace p κ κ` is `KRel`-minimal
    (finite OR infinite!) can be fixed by every `r₀ := app p t₀` fixing `κ`. -/
theorem no_1extendible_intI3_with_fixed_kRankMin_KW_family {κ H p q c F : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hFM : F ∈ vRank H) (hFsub : F ⊆ KW κ κ)
    (huF : trace p κ κ ∈ F)
    (hmin : ∀ E, E ∈ F → E ≠ trace p κ κ → KRel κ κ (trace p κ κ) E)
    (hfixF : ∀ t₀, Elementary (vRank κ) t₀ → app (app p t₀) κ = κ →
      app (app p t₀) F = F) :
    False := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨t₀, _, et₀, _, _, hfixκ, hu_kw, hru_kw, _, hrk0⟩ :=
    oneExtendible_intI3_forces_strict_ketonen_ascent oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let u := trace p κ κ
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have huM : u ∈ vRank H := kw_mem_vRankH cH hκH hu_kw
  have hfixF₀ : app r₀ F = F := hfixF t₀ et₀ hfixκ
  have hru_ne_u : app r₀ u ≠ u := fun heq => by
    rw [heq] at hrk0; exact mem_not_self _ hrk0
  let MinPred : V → V → V → V → Prop := fun M a F₀ u₀ =>
    ∀ E, E ∈ F₀ → E ≠ u₀ → IsKRelM M a a u₀ E
  have dMin : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => MinPred M i.1.1.2 i.1.2 i.2) :=
    UP.ball isVM_tr199 UT.last.old
      (.imp (.neg (.eq .last UT.last.old))
        (UP.isKRelM UT.last.old.old.old UT.last.old.old.old UT.last.old .last))
  have hsrc : MinPred (vRank H) κ F u := fun E hEF hEne =>
    (isKRelM_iff cH hκH (ultra_of_mem_KW (hFsub E hEF)) huM (kw_mem_vRankH cH hκH (hFsub E hEF))).mpr
      (hmin E hEF hEne)
  have himg := (UP.emb3 dMin hMH hMH er₀.toElemEmb hκM hFM huM).mp hsrc
  rw [hfixκ, hfixF₀] at himg
  have hback : KRel κ κ (app r₀ u) u :=
    (isKRelM_iff cH hκH (ultra_of_mem_KW hu_kw) (er₀.1.app huM) huM).mp
      (himg u huF hru_ne_u.symm)
  have hwf : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf oκ
  have hrk_back : app (kRank κ κ) (app r₀ u) ∈ app (kRank κ κ) u :=
    kRank_lt hwf hru_kw hu_kw hback
  exact mem_not_self _ ((hwf.rankOrd (KRel_def κ κ) hu_kw).mem_trans hrk_back hrk0)

/-- **Theorem 2b (`no_1extendible_intI3_with_finite_r0_closed_set`)**:
    No finite set `F` (surjectively enumerated by some `k ∈ omega V`) containing
    `trace p κ κ` is closed under `r₀ := app p t₀`. -/
theorem no_1extendible_intI3_with_finite_r0_closed_set {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀,
      Elementary (vRank κ) t₀ ∧
      app (app p t₀) κ = κ ∧
      ∀ F k f, k ∈ omega V → IsFun f k F →
        (∀ y, y ∈ F → ∃ i, i ∈ k ∧ app f i = y) →
        trace p κ κ ∈ F →
        (∀ D, D ∈ F → app (app p t₀) D ∈ F) →
        False := by
  obtain ⟨t₀, _, et₀, _, _, hfixκ, hu0, hstep, _, _, _, _, hinj⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  refine ⟨t₀, et₀, hfixκ, fun F k f hk hf honto huF hclosed => ?_⟩
  have hinF : ∀ n, n ∈ omega V → app uSeq n ∈ F := by
    have d1 : D₁ (fun n => app uSeq n ∈ F) := by unfold uSeq iterOrdSeq; definable
    refine omega_induction _ d1 (by rw [hu0]; exact huF) ?_
    intro n hn ihn
    rw [hstep n hn]; exact hclosed _ ihn
  -- Pure-`ZF` finite pigeonhole: no injection from `omega V` into a set covered by `k ∈ omega V`.
  have hpig : ∀ k', k' ∈ omega V → ∀ g, IsFun g (omega V) k' →
      ∃ m n, m ∈ omega V ∧ n ∈ omega V ∧ m ≠ n ∧ app g m = app g n := by
    have dP : D₁ (fun k' => ∀ g, IsFun g (omega V) k' →
        ∃ m n, m ∈ omega V ∧ n ∈ omega V ∧ m ≠ n ∧ app g m = app g n) := by definable
    refine omega_induction _ dP (fun g hg => (not_mem_empty _ (hg.app empty_mem_omega)).elim) ?_
    intro k' hk' ih g hg
    by_cases hhit : ∃ m, m ∈ omega V ∧ app g m = k'
    · obtain ⟨m₀, hm₀, hgm₀⟩ := hhit
      by_cases hhit2 : ∃ m₁, m₁ ∈ omega V ∧ m₁ ≠ m₀ ∧ app g m₁ = k'
      · obtain ⟨m₁, hm₁, hne, hgm₁⟩ := hhit2
        exact ⟨m₀, m₁, hm₀, hm₁, hne.symm, hgm₀.trans hgm₁.symm⟩
      · let g' : V := graph (omega V) (fun n =>
          ifSet (n ∈ m₀) (app g n) (app g (succ n)))
        have dg' : T₁ (fun n => ifSet (n ∈ m₀) (app g n) (app g (succ n))) := by definable
        have hg'_fun : IsFun g' (omega V) k' := by
          refine isFun_graph dg' fun n hn => ?_
          by_cases hlt : n ∈ m₀
          · rw [ifSet_pos hlt]
            rcases mem_succ.mp (hg.app hn) with h | rfl
            · exact h
            · exact (hhit2 ⟨n, hn, fun e => mem_not_self n (e ▸ hlt), rfl⟩).elim
          · rw [ifSet_neg hlt]
            rcases mem_succ.mp (hg.app (succ_mem_omega hn)) with h | rfl
            · exact h
            · have hne : succ n ≠ m₀ := fun e => by
                rcases (ord_of_mem_omega hm₀).trichotomy (ord_of_mem_omega hn) with h1 | h1 | h1
                · have hsn : n ∈ m₀ := e ▸ self_mem_succ n
                  exact mem_not_self m₀ ((ord_of_mem_omega hm₀).mem_trans hsn h1)
                · subst h1
                  have hsm : m₀ ∈ succ m₀ := self_mem_succ m₀
                  rw [e] at hsm
                  exact mem_not_self m₀ hsm
                · exact hlt h1
              exact (hhit2 ⟨succ n, succ_mem_omega hn, hne, rfl⟩).elim
        obtain ⟨a, b, ha, hb, hab, heq⟩ := ih g' hg'_fun
        rw [app_graph dg' ha, app_graph dg' hb] at heq
        have hnot_sm : ∀ x y, x ∈ omega V → y ∈ omega V → ¬ (y ∈ x) → ¬ (succ y ∈ x) := by
          intro x y hx hy hny hsy
          rcases (ord_of_mem_omega hx).trichotomy (ord_of_mem_omega hy) with h1 | h1 | h1
          · exact hny ((ord_of_mem_omega hx).mem_trans hsy (self_mem_succ y))
          · subst h1; exact mem_not_self _ ((ord_of_mem_omega hx).mem_trans hsy (self_mem_succ _))
          · exact hny h1
        by_cases ha0 : a ∈ m₀ <;> by_cases hb0 : b ∈ m₀
        · rw [ifSet_pos ha0, ifSet_pos hb0] at heq
          exact ⟨a, b, ha, hb, hab, heq⟩
        · rw [ifSet_pos ha0, ifSet_neg hb0] at heq
          have hne : a ≠ succ b := fun e => hnot_sm m₀ b hm₀ hb hb0 (e ▸ ha0)
          exact ⟨a, succ b, ha, succ_mem_omega hb, hne, heq⟩
        · rw [ifSet_neg ha0, ifSet_pos hb0] at heq
          have hne : succ a ≠ b := fun e => hnot_sm m₀ a hm₀ ha ha0 (e.symm ▸ hb0)
          exact ⟨succ a, b, succ_mem_omega ha, hb, hne, heq⟩
        · rw [ifSet_neg ha0, ifSet_neg hb0] at heq
          have hne : succ a ≠ succ b := fun e => hab (by
            have h1 : a ∈ succ b := e ▸ self_mem_succ a
            have h2 : b ∈ succ a := e.symm ▸ self_mem_succ b
            rcases mem_succ.mp h1 with ha' | h
            · rcases mem_succ.mp h2 with hb' | h'
              · exact (mem_not_self b ((ord_of_mem_omega hb).mem_trans ha' hb')).elim
              · exact h'.symm
            · exact h)
          exact ⟨succ a, succ b, succ_mem_omega ha, succ_mem_omega hb, hne, heq⟩
    · have hg' : IsFun g (omega V) k' :=
        ⟨hg.1, fun n hn => by
          rcases mem_succ.mp (hg.app hn) with h | h
          · exact h
          · exact (hhit ⟨n, hn, h⟩).elim⟩
      exact ih g hg'
  -- Pull back `uSeq` along `f` using `first` (zero `AC`!).
  let pick : V → V := fun n => first (sep k (fun i => app f i = app uSeq n))
  have dpick : T₁ pick := by unfold pick uSeq iterOrdSeq; definable
  have hpick_spec : ∀ n, n ∈ omega V → pick n ∈ k ∧ app f (pick n) = app uSeq n := by
    intro n hn
    obtain ⟨i, hi, heq⟩ := honto (app uSeq n) (hinF n hn)
    have dS : D₁ (fun j => app f j = app uSeq n) := by definable
    have hne : sep k (fun j => app f j = app uSeq n) ≠ ∅ :=
      neEmpty_of_mem ((mem_sep dS).mpr ⟨hi, heq⟩)
    exact (mem_sep dS).mp (first_mem (ord_of_mem_omega hk) (fun _ h => ((mem_sep dS).mp h).1) hne)
  let g : V := graph (omega V) pick
  have hg_fun : IsFun g (omega V) k := isFun_graph dpick (fun n hn => (hpick_spec n hn).1)
  obtain ⟨m, n, hm, hn, hne, heq⟩ := hpig k hk g hg_fun
  rw [app_graph dpick hm, app_graph dpick hn] at heq
  have hfeq : app uSeq m = app uSeq n :=
    (hpick_spec m hm).2.symm.trans ((congrArg (app f) heq).trans (hpick_spec n hn).2)
  exact hinj m hm n hn hne hfeq

/-! ## Section 3: Extension `p' : V_{κ+2} ≺ V_{H+2}` Obstructions -/

/-- **Theorem 3 (`no_1extendible_p2_extension_fixing_trace_or_seed`)**:
    For any 1-extendible witness `(κ, H, p)` and any `p'` extending `p` to
    `ElemEmb (vRank (succ (succ κ))) (vRank (succ (succ H))) p'` with `CriticalAt p' κ`:
    1. `app p' (trace p κ κ) ≠ trace p κ κ`, and
    2. for every `t₀` with `Elementary (vRank κ) t₀`, `app p' t₀ ≠ t₀`. -/
theorem no_1extendible_p2_extension_fixing_trace_or_seed {κ H p p' : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (ep' : ElemEmb (vRank (succ (succ κ))) (vRank (succ (succ H))) p')
    (_cp' : CriticalAt p' κ)
    (hext : ∀ x, x ∈ vRank (succ κ) → app p' x = app p x) :
    app p' (trace p κ κ) ≠ trace p κ κ ∧
    (∀ t₀, Elementary (vRank κ) t₀ → app p' t₀ ≠ t₀) := by
  obtain ⟨hpκ, hκH, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  constructor
  · intro hfixu
    let u := trace p κ κ
    have hu_kw : u ∈ KW κ κ := oneExtendible_trace_mem_KW oκ oH ep cp hκH
    have hu : Ultra κ u := ultra_of_mem_KW hu_kw
    have hκ_in_Vsκ : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
    have hκ_in_Vs2κ : κ ∈ vRank (succ (succ κ)) :=
      vRank_mono_mem oκ.succ.succ (self_mem_succ _) κ hκ_in_Vsκ
    have hu_in_Vs2κ : u ∈ vRank (succ (succ κ)) := (kw_mem_vRank_succ_succ oκ hu_kw).2
    have hmem_src : (Formula.mem (0 : Fin 2) 1).sat (vRank (succ (succ κ)))
        (fun i => if i = 0 then κ else u) := hu.full
    have hmem_img := (ep'.2 (Formula.mem (0 : Fin 2) 1)
      (fun i => if i = 0 then κ else u)
      (fun i => by by_cases h : i = 0 <;> simp [h, hκ_in_Vs2κ, hu_in_Vs2κ])).mp hmem_src
    change app p' κ ∈ app p' u at hmem_img
    rw [hext κ hκ_in_Vsκ, hpκ, hfixu] at hmem_img
    have hH_sub_κ : H ⊆ κ := hu.sub_of_mem hmem_img
    exact mem_not_self κ (hH_sub_κ κ hκH)
  · intro t₀ et₀ hfixt
    have ht₀M : t₀ ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
      obtain ⟨w, hw, rfl⟩ := et₀.1.mem.mp hz
      exact vRank_limit_op oκ cκ.omega_mem cκ.limit hw (et₀.1.app hw)
    have heq : app p t₀ = t₀ := (hext t₀ ht₀M).symm.trans hfixt
    have er₀ : Elementary (vRank H) (app p t₀) := oneExtendible_push_elementary oκ oH ep cp et₀
    have hκ_in_H : κ ∈ vRank H := ord_mem_vRank oH hκH
    have hmem : op κ (app (app p t₀) κ) ∈ app p t₀ := er₀.1.op_mem.mpr ⟨hκ_in_H, rfl⟩
    rw [heq] at hmem
    have hκ_in_κ : κ ∈ vRank κ := (et₀.1.op_mem.mp hmem).1
    obtain ⟨β, hβκ, hsub⟩ := (mem_vRank_iff oκ).mp hκ_in_κ
    have hβ_in_β : β ∈ vRank β := hsub β hβκ
    exact mem_not_self β (by
      have hbad : ∀ α : V, Ord α → α ∉ vRank α := by
        intro α oα
        exact oα.succ.induction (fun ξ => ξ ∉ vRank ξ) (by definable) (fun ξ hξ ih hmem' => by
          obtain ⟨γ, hγξ, hs⟩ := (mem_vRank_iff (oα.succ.mem hξ)).mp hmem'
          exact ih γ hγξ (hs γ hγξ)) α (self_mem_succ α)
      exact (hbad β (oκ.mem hβκ) hβ_in_β).elim)

/-! ## Section 4: Unified `TR(κ) → TR_2(κ)` Bridge Refutation (`⊢ False`) -/

/-- **Theorem 4 (`no_1extendible_intI3_with_TR_pow2_bridge`)**:
    Unified pure-`ZF` bridge theorem: under `1-ext(κ, H, p)` and `IsIntElem (vRank κ) q`
    (`CriticalAt q c`, `c ∈ κ`), if ANY of the following holds:
    (a) every `r` (`Elementary (vRank H) r`, `app r κ = κ`) fixes `trace p κ κ`,
    (b) `app (kRank κ κ) (trace p κ κ) ∈ H` and every such `r` fixes it, or
    (c) some `F ∈ vRank H` with `F ⊆ KW κ κ` in which `trace p κ κ` is `KRel`-minimal
        is fixed by every such `r`,
    then `False`. -/
theorem no_1extendible_intI3_with_TR_pow2_bridge {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (hbridge :
      (∀ r, Elementary (vRank H) r → app r κ = κ → app r (trace p κ κ) = trace p κ κ) ∨
      (app (kRank κ κ) (trace p κ κ) ∈ H ∧
        ∀ r, Elementary (vRank H) r → app r κ = κ →
          app r (app (kRank κ κ) (trace p κ κ)) = app (kRank κ κ) (trace p κ κ)) ∨
      (∃ F, F ∈ vRank H ∧ F ⊆ KW κ κ ∧ trace p κ κ ∈ F ∧
        (∀ E, E ∈ F → E ≠ trace p κ κ → KRel κ κ (trace p κ κ) E) ∧
        ∀ r, Elementary (vRank H) r → app r κ = κ → app r F = F)) :
    False := by
  rcases hbridge with ha | ⟨hρH, hb⟩ | ⟨F, hFM, hFsub, huF, hmin, hfixF⟩
  · exact no_1extendible_intI3_with_elemFixed_trace oκ oH ep cp hq cqc hcκ ha
  · exact no_1extendible_intI3_with_fixed_trace_kRank oκ oH ep cp hq cqc hcκ hρH hb
  · exact no_1extendible_intI3_with_fixed_kRankMin_KW_family oκ oH ep cp hq cqc hcκ hFM hFsub huF
      hmin (fun t₀ et₀ hfixκ => hfixF (app p t₀) (oneExtendible_push_elementary oκ oH ep cp et₀) hfixκ)

/-! ## Section 5: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_forces_strict_pow2_omega_chain
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        app uSeq ∅ = trace p κ κ ∧
        (∀ n, n ∈ omega V → app uSeq (succ n) = app r₀ (app uSeq n)) ∧
        (∀ n, n ∈ omega V →
          app uSeq n ∈ KW κ κ ∧ app uSeq n ∈ pow (pow κ) ∧ app uSeq n ∈ vRank (succ (succ κ))) ∧
        (∀ n, n ∈ omega V → KRel κ κ (app uSeq n) (app uSeq (succ n))) ∧
        (∀ n, n ∈ omega V →
          app (kRank κ κ) (app uSeq n) ∈ app (kRank κ κ) (app uSeq (succ n))) ∧
        (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n →
          app (kRank κ κ) (app uSeq m) ∈ app (kRank κ κ) (app uSeq n)) ∧
        (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ≠ n → app uSeq m ≠ app uSeq n) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_fixed_kRankMin_KW_family
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c F : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      F ∈ vRank H → F ⊆ KW κ κ →
      trace p κ κ ∈ F →
      (∀ E, E ∈ F → E ≠ trace p κ κ → KRel κ κ (trace p κ κ) E) →
      (∀ t₀, Elementary (vRank κ) t₀ → app (app p t₀) κ = κ →
        app (app p t₀) F = F) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ _ oκ oH ep cp hq cqc hcκ hFM hFsub huF hmin hfixF =>
    Bk.no_1extendible_intI3_with_fixed_kRankMin_KW_family oκ oH ep cp hq cqc hcκ hFM hFsub huF hmin hfixF

theorem ModelsZFAxioms.no_1extendible_intI3_with_finite_r0_closed_set
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀,
        Elementary (vRank κ) t₀ ∧
        app (app p t₀) κ = κ ∧
        ∀ F k f, k ∈ omega V → IsFun f k F →
          (∀ y, y ∈ F → ∃ i, i ∈ k ∧ app f i = y) →
          trace p κ κ ∈ F →
          (∀ D, D ∈ F → app (app p t₀) D ∈ F) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_finite_r0_closed_set oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_p2_extension_fixing_trace_or_seed
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p p' : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      ElemEmb (vRank (succ (succ κ))) (vRank (succ (succ H))) p' →
      CriticalAt p' κ →
      (∀ x, x ∈ vRank (succ κ) → app p' x = app p x) →
      app p' (trace p κ κ) ≠ trace p κ κ ∧
      (∀ t₀, Elementary (vRank κ) t₀ → app p' t₀ ≠ t₀) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ oκ oH ep cp ep' cp' hext =>
    Bk.no_1extendible_p2_extension_fixing_trace_or_seed oκ oH ep cp ep' cp' hext

theorem ModelsZFAxioms.no_1extendible_intI3_with_TR_pow2_bridge
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ((∀ r, Elementary (vRank H) r → app r κ = κ → app r (trace p κ κ) = trace p κ κ) ∨
        (app (kRank κ κ) (trace p κ κ) ∈ H ∧
          ∀ r, Elementary (vRank H) r → app r κ = κ →
            app r (app (kRank κ κ) (trace p κ κ)) = app (kRank κ κ) (trace p κ κ)) ∨
        (∃ F, F ∈ vRank H ∧ F ⊆ KW κ κ ∧ trace p κ κ ∈ F ∧
          (∀ E, E ∈ F → E ≠ trace p κ κ → KRel κ κ (trace p κ κ) E) ∧
          ∀ r, Elementary (vRank H) r → app r κ = κ → app r F = F)) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ hbridge =>
    Bk.no_1extendible_intI3_with_TR_pow2_bridge oκ oH ep cp hq cqc hcκ hbridge

end OneExtendibleTRPowTwoBridgeCliff
end
end Bk
