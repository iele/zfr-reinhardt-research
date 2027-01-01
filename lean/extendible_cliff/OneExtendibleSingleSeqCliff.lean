import OneExtendibleCliff

/-!
# End-to-End First-Order `ZF` Zero-Choice 1-Extendible Regularity, Downward Single-Sequence `KW(κ, κ)` / `OD({κ, p})-TR_2^-` Refutation Cliffs, & Sub-`κ` Prefix-Witness Dichotomy

Built directly on top of `OneExtendibleCliff.lean` (`[ZF V]` and `Bk.ModelsZFAxioms V`),
pushing the first-order `ZF` inconsistency cliff at a 1-extendible cardinal `κ` strictly
below full 3rd-order `TR2Minus κ` (`∀ S ⊆ P(κ), ...`) and closing the `Wave 49 Gen-148`
(`LW-452`) set-theoretic abstraction boundary **100% end-to-end across all models of `ZF`**
(including externally nonstandard models with nonstandard `omega V`, **zero `AC`**, **zero `DC`**):

1. **`oneExtendible_regular` & `ModelsZFAxioms.oneExtendible_regular`
   (Pure-`ZF` Zero-Choice Full Regularity of Every 1-Extendible Cardinal `κ`):**
   For any 1-extendible witness `p : V_{κ+1} ≺ V_{H+1}` (`CriticalAt p κ`), every `a ∈ κ` and
   every `g : a → κ` satisfies `g ∈ V_{κ+1}` and `app p g = g` (since `p` fixes every pair
   `(i, g(i)) ∈ V_κ` pointwise!), whence `un (repl a (app g)) ∈ κ` (`cf(κ) = κ > ω^V` in pure `ZF`
   with **zero `AC_ω`**!).

2. **`oneExtendible_smallRowMoves_empty` & Three Strictly Weaker Downward `⊢ False` Cliffs:**
   Extracting the canonical `{κ, p}`-definable (`OD({κ, p})`) sequences `oneExtSeed κ p`,
   `oneExtSeries κ p : ω^V → KW κ κ`, and `oneExtCodedSubset κ p ⊆ pow κ` proves unconditionally
   in pure `ZF` that **`smallRowMoves κ (smallRecord κ) (oneExtSeries κ p) = ∅`**, refuting (`⊢ False`):
   - `SingleSeqSmallPass κ p` (`no_1extendible_singleSeq_pass`),
   - `CountableKWPass κ` (`no_1extendible_countable_KW_pass` — countable `KW(κ, κ)` avoidance
     with **zero** arbitrary subset `S ⊆ P(κ)` preservation and **zero** full `Elementary (vRank κ)`!),
   - `OD_p_TR2Minus κ p` (`no_1extendible_OD_p_TR2Minus` — preserving the single `OD({κ, p})`
     coded subset `oneExtCodedSubset κ p ⊆ P(κ)`).

3. **`oneExtendible_prefix_least_move_sub_kappa_ceiling` & `ModelsZFAxioms` Lift:**
   Whenever every finite prefix `N ∈ omega V` admits a `SmallRowGood` prefix-pass witness
   (`prefixSmallRowMoves κ (smallRecord κ) (oneExtSeries κ p) N ≠ ∅`, as holds in pure `ZF`
   under `1-ext(κ) + TR(κ)`), the least moved ordinals `x_N := prefixLeastMove κ p N ∈ κ` form a
   monotone sequence whose supremum **`x_∞ := prefixLeastMoveSup κ p` lies strictly below `κ`
   (`x_∞ ∈ κ`)** by `oneExtendible_regular`, and the sub-`x_∞`-bounded witness sets
   `boundedPrefixWitnesses κ p N` form a decreasing chain of non-empty sets with
   **empty intersection across `omega V` (`¬ ∃ t, ∀ N ∈ omega V, t ∈ boundedPrefixWitnesses κ p N`)**.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. Local `UP IsVModel` Preservation Helpers for `ElemEmb` -/

private theorem isVM_trans (M : V) (h : IsVModel M) : TransSet M := h.trans

private theorem ElemEmb.v_cap {M N e x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hx : x ∈ M) (hy : y ∈ M) (hc : cap x y ∈ M) :
    app e (cap x y) = cap (app e x) (app e y) :=
  (UP.emb3 (p := fun _ a b c => c = cap a b)
    (UP.isCap isVM_trans UT.last.old.old UT.last.old .last) hM hN ee hx hy hc).mp rfl

private theorem ElemEmb.v_diff {M N e x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hx : x ∈ M) (hy : y ∈ M) (hd : diff x y ∈ M) :
    app e (diff x y) = diff (app e x) (app e y) :=
  (UP.emb3 (p := fun _ a b c => c = diff a b)
    (UP.isDiff isVM_trans UT.last.old.old UT.last.old .last) hM hN ee hx hy hd).mp rfl

private theorem ElemEmb.v_fun {M N e f a b : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (ha : a ∈ M) (hb : b ∈ M) :
    IsFun f a b ↔ IsFun (app e f) (app e a) (app e b) :=
  UP.emb3 (p := fun _ u v w => IsFun u v w)
    (UP.isFun isVM_trans UT.last.old.old UT.last.old .last) hM hN ee hf ha hb

private theorem ElemEmb.v_opMem {M N e f x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    op x y ∈ f ↔ op (app e x) (app e y) ∈ app e f :=
  UP.emb3 (p := fun _ a b g => op a b ∈ g)
    (UP.opMem isVM_trans UT.last.old.old UT.last.old .last) hM hN ee hx hy hf

/-! ## 2. Pure-`ZF` Zero-Choice Regularity of Every 1-Extendible Cardinal `κ` -/

/-- **First-Order `ZF` Theorem 1 (`oneExtendible_regular`):**
    Every 1-extendible cardinal `κ` (`p : V_{κ+1} ≺ V_{H+1}`, `crit(p) = κ`) is **regular** in
    pure `ZF` (**zero `AC`, zero `DC`**): for every `a ∈ κ` and `g : a → κ`, `app p g = g` and
    `un (repl a (app g)) ∈ κ` (in particular, every `ω^V`-sequence in `κ` is strictly bounded
    below `κ`!). -/
theorem oneExtendible_regular {κ H p a g : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (ha : a ∈ κ) (hg : IsFun g a κ) :
    app p g = g ∧ Ord (un (repl a (app g))) ∧ un (repl a (app g)) ∈ κ := by
  obtain ⟨hpκ, hκH, hfixV, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have haV : a ∈ vRank κ := ord_mem_vRank oκ ha
  have haM : a ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) a haV
  have hgM : g ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨i, hi, rfl⟩ := hg.mem.mp hz
    have hiκ : i ∈ κ := oκ.mem_trans ha hi
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit
      (ord_mem_vRank oκ hiκ) (ord_mem_vRank oκ (hg.app hi))
  -- 1. `p` fixes `g` because every ordered pair `(i, g(i))` lies in `V_κ`:
  have hpa : app p a = a := hfixV a haV
  have hpg_fun : IsFun (app p g) a H := by
    have h1 := (ep.v_fun hMκ hMH hgM haM hκM).mp hg
    rwa [hpa, hpκ] at h1
  have hpg_eq : app p g = g := by
    apply hpg_fun.ext hg
    intro i hi
    have hiκ : i ∈ κ := oκ.mem_trans ha hi
    have hiV : i ∈ vRank κ := ord_mem_vRank oκ hiκ
    have hgiV : app g i ∈ vRank κ := ord_mem_vRank oκ (hg.app hi)
    have hiM : i ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) i hiV
    have hgiM : app g i ∈ vRank (succ κ) :=
      vRank_mono_mem oκ.succ (self_mem_succ κ) (app g i) hgiV
    have hop1 := (ep.v_opMem hMκ hMH hgM hiM hgiM).mp (hg.op_mem.mpr ⟨hi, rfl⟩)
    rw [hfixV i hiV, hfixV (app g i) hgiV] at hop1
    exact (hpg_fun.op_mem.mp hop1).2.symm
  -- 2. `σ := un (repl a (app g))` is an ordinal `⊆ κ`:
  let σ := un (repl a (app g))
  have dg : T₁ (app g) := by definable
  have hall_ord : ∀ y, y ∈ repl a (app g) → Ord y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := (mem_repl dg).mp hy
    exact oκ.mem (hg.app hi)
  have oσ : Ord σ := by
    refine ⟨fun z hz w hw => ?_, fun z hz w hw v hv => ?_⟩
    · obtain ⟨y, hy, hzy⟩ := mem_un.mp hz
      exact mem_un.mpr ⟨y, hy, (hall_ord y hy).1 z hzy w hw⟩
    · obtain ⟨y, hy, hzy⟩ := mem_un.mp hz
      exact ((hall_ord y hy).2 z hzy) w hw v hv
  have hσ_sub : σ ⊆ κ := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_un.mp hz
    obtain ⟨i, hi, rfl⟩ := (mem_repl dg).mp hy
    exact oκ.mem_trans (hg.app hi) hzy
  -- 3. Rule out `σ = κ` by pushing cofinality along `p : V_{κ+1} ≺ V_{H+1}`:
  refine ⟨hpg_eq, oσ, ?_⟩
  rcases (oσ.subset_iff oκ).mp hσ_sub with hlt | heq
  · exact hlt
  · exfalso
    let CofP : V → V → V → V → Prop := fun M u dom fn =>
      ∀ ξ, ξ ∈ u → ∃ i, i ∈ dom ∧ ∃ y, y ∈ M ∧ op i y ∈ fn ∧ ξ ∈ y
    have dCofP : UP IsVModel (Ctx.nil V).more.more.more
        (fun M idx => CofP M idx.1.1.2 idx.1.2 idx.2) :=
      UP.ball isVM_trans UT.last.old.old
        (UP.bex isVM_trans UT.last.old.old
          (.ex (.and (UP.opMem isVM_trans UT.last.old .last UT.last.old.old.old)
            (.mem UT.last.old.old .last))))
    have hCofκ : CofP (vRank (succ κ)) κ a g := by
      intro ξ hξ
      have hξσ : ξ ∈ σ := heq ▸ hξ
      obtain ⟨y, hy, hξy⟩ := mem_un.mp hξσ
      obtain ⟨i, hi, rfl⟩ := (mem_repl dg).mp hy
      have hgiM : app g i ∈ vRank (succ κ) :=
        vRank_mono_mem oκ.succ (self_mem_succ κ) _ (ord_mem_vRank oκ (hg.app hi))
      exact ⟨i, hi, app g i, hgiM, hg.op_mem.mpr ⟨hi, rfl⟩, hξy⟩
    have hCofH : CofP (vRank (succ H)) (app p κ) (app p a) (app p g) :=
      (UP.emb3 dCofP hMκ hMH ep hκM haM hgM).mp hCofκ
    rw [hpκ, hpa, hpg_eq] at hCofH
    obtain ⟨i, _, y, _, hiy, hκy⟩ := hCofH κ hκH
    have hyeq : y = app g i := (hg.op_mem.mp hiy).2
    rw [hyeq] at hκy
    exact mem_not_self κ (oκ.mem_trans (hg.app (hg.op_mem.mp hiy).1) hκy)

/-! ## 3. Canonical `OD({κ, p})` Seed/Ultrafilter Tower & Master Empty-`smallRowMoves` Theorem -/

/-- Canonical `{κ, p}`-definable Ketonen seed sequence `b_0 = κ`, `b_{n+1} = kRank(trace(p, κ, b_n))`. -/
def oneExtSeed (κ p : V) : V :=
  omegaRec κ (fun y => app (kRank κ κ) (trace p κ y))

/-- Canonical `{κ, p}`-definable `KW(κ, κ)` ultrafilter sequence `s(n) = trace(p, κ, b_n)`. -/
def oneExtSeries (κ p : V) : V :=
  graph (omega V) (fun n => trace p κ (app (oneExtSeed κ p) n))

/-- Canonical single `{κ, p}`-definable subset `S^*(κ, p) ⊆ P(κ)` coding `oneExtSeries κ p`. -/
def oneExtCodedSubset (κ p : V) : V :=
  sep (pow κ) (fun X => ∃ n, n ∈ omega V ∧ ∃ A, A ∈ app (oneExtSeries κ p) n ∧ X = codeSubset n A)

/-- Countable `KW(κ, κ)` avoidance principle at `κ` (strictly weaker than `TR2Minus κ`:
    requires no arbitrary subset `S ⊆ P(κ)` preservation and no full `Elementary (vRank κ)`). -/
def CountableKWPass (κ : V) : Prop :=
  ∀ s, ListAt κ s → (∀ n, n ∈ omega V → app s n ∈ KW κ κ) →
    ∃ t x, t ∈ funcs (vRank κ) (vRank κ) ∧
      SmallRowGood κ (smallRecord κ) t ∧ Pass κ s t ∧ x ∈ κ ∧ app t x ≠ x

/-- Single-parameter `{κ, p}`-restricted `TR_2^-(κ)` preserving only `oneExtCodedSubset κ p`. -/
def ODpTR2Minus (κ p : V) : Prop :=
  ∃ q c, Elementary (vRank κ) q ∧ CriticalAt q c ∧ c ∈ κ ∧
    ∀ A, A ∈ pow κ → (A ∈ oneExtCodedSubset κ p ↔ liftFun κ q A ∈ oneExtCodedSubset κ p)

/-- Specification of `oneExtSeed` and `oneExtSeries` at any 1-extendible witness `(κ, H, p)`. -/
theorem oneExtSeries_spec {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    TraceLaws p κ κ ∧
    app (oneExtSeed κ p) ∅ = κ ∧
    (∀ n, n ∈ omega V → app (oneExtSeed κ p) n ∈ H) ∧
    (∀ n, n ∈ omega V → app (oneExtSeries κ p) n = trace p κ (app (oneExtSeed κ p) n)) ∧
    (∀ n, n ∈ omega V → app (oneExtSeed κ p) (succ n) = app (kRank κ κ) (app (oneExtSeries κ p) n)) ∧
    (∀ n, n ∈ omega V → app (oneExtSeries κ p) n ∈ KW κ κ) ∧
    ListAt κ (oneExtSeries κ p) ∧
    oneExtCodedSubset κ p ⊆ pow κ := by
  obtain ⟨hpκ, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have htr_laws : TraceLaws p κ κ := by
    have hA_M : ∀ A, A ⊆ κ → A ∈ vRank (succ κ) := fun A hA =>
      (mem_vRank_succ_iff oκ).mpr fun x hx => ord_mem_vRank oκ (hA x hx)
    have hf_M : ∀ f, IsFun f κ κ → f ∈ vRank (succ κ) := fun f hf =>
      (mem_vRank_succ_iff oκ).mpr fun z hz => by
        obtain ⟨x, hx, rfl⟩ := hf.mem.mp hz
        exact vRank_limit_op oκ cκ.omega_mem cκ.limit
          (ord_mem_vRank oκ hx) (ord_mem_vRank oκ (hf.app hx))
    refine ⟨hpκ.symm ▸ oH, ?_, ?_, ?_, ?_⟩
    · intro A B hA hB
      exact ep.v_cap hMκ hMH (hA_M A hA) (hA_M B hB)
        (hA_M _ (fun _ h => hA _ (mem_cap.mp h).1))
    · intro A hA
      exact ep.v_diff hMκ hMH hκM (hA_M A hA)
        (hA_M _ (fun _ h => (mem_diff.mp h).1))
    · intro f hf
      exact (ep.v_fun hMκ hMH (hf_M f hf) hκM hκM).mp hf
    · intro f g hf hg
      have hLM : less κ f g ∈ vRank (succ κ) := hA_M _ (fun _ h => (mem_less.mp h).1)
      have hpf : IsFun (app p f) (app p κ) (app p κ) :=
        (ep.v_fun hMκ hMH (hf_M f hf) hκM hκM).mp hf
      have hpg : IsFun (app p g) (app p κ) (app p κ) :=
        (ep.v_fun hMκ hMH (hf_M g hg) hκM hκM).mp hg
      let dL : UP IsVModel (Ctx.nil V).more.more.more.more
          (fun M i => IsLessRel M i.1.1.1.2 i.1.1.2 i.1.2 i.2) :=
        UP.isLessRel isVM_trans UT.last.old.old.old UT.last.old.old UT.last.old .last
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
  have hkrFun : IsFun (kRank κ κ) (KW κ κ) H := cκ.thin.bound oκ cH.thin oH hκH
  have htr_kw : ∀ y, y ∈ H → trace p κ y ∈ KW κ κ := fun y hy =>
    trace_mem_KW htr_laws (hpκ.symm ▸ hy) (fun bad => (mem_not_self κ bad).elim)
  let F : V → V := fun y => app (kRank κ κ) (trace p κ y)
  have dF : T₁ F := by unfold F; definable
  have hb0 : app (oneExtSeed κ p) ∅ = κ := omegaRec_zero dF
  have hb_in : ∀ n, n ∈ omega V → app (oneExtSeed κ p) n ∈ H :=
    omegaRec_closed dF hκH (fun y hy => hkrFun.app (htr_kw y hy))
  have hs_app : ∀ n, n ∈ omega V →
      app (oneExtSeries κ p) n = trace p κ (app (oneExtSeed κ p) n) :=
    fun _ hn => app_graph (by unfold oneExtSeed; definable) hn
  have hb_step : ∀ n, n ∈ omega V →
      app (oneExtSeed κ p) (succ n) = app (kRank κ κ) (app (oneExtSeries κ p) n) :=
    fun n hn => by
      rw [hs_app n hn]; exact omegaRec_succ dF hn
  have hs_each : ∀ n, n ∈ omega V → app (oneExtSeries κ p) n ∈ KW κ κ := fun n hn => by
    rw [hs_app n hn]; exact htr_kw _ (hb_in n hn)
  have hs_list : ListAt κ (oneExtSeries κ p) :=
    isFun_graph (by unfold oneExtSeed; definable)
      fun n hn => KW_sub κ κ _ (htr_kw _ (hb_in n hn))
  have dS : D₁ (fun X => ∃ n, n ∈ omega V ∧
      ∃ A, A ∈ app (oneExtSeries κ p) n ∧ X = codeSubset n A) := by
    unfold oneExtSeries oneExtSeed codeSubset embedBase double doubleFn odd; definable
  have hSsub : oneExtCodedSubset κ p ⊆ pow κ := fun _ h => ((mem_sep dS).mp h).1
  exact ⟨htr_laws, hb0, hb_in, hs_app, hb_step, hs_each, hs_list, hSsub⟩

/-- **First-Order `ZF` Master Empty-Moves Theorem (`oneExtendible_smallRowMoves_empty`):**
    At **every** 1-extendible witness `(κ, H, p)`, `smallRowMoves κ (smallRecord κ) (oneExtSeries κ p)`
    is **unconditionally empty (`= ∅`)** in pure `ZF` (**zero `TR2Minus`, zero `AC`, zero `DC`**)! -/
theorem oneExtendible_smallRowMoves_empty {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    smallRowMoves κ (smallRecord κ) (oneExtSeries κ p) = ∅ := by
  apply Classical.byContradiction
  intro hmv_ne
  obtain ⟨hpκ, hκH, hfixV, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hHM : H ∈ vRank (succ H) := ord_mem_vRank oH.succ (self_mem_succ H)
  obtain ⟨_, hb0, hb_in, hs_app, hb_step, hs_each, hs_list, _⟩ :=
    oneExtSeries_spec oκ oH ep cp
  let b := oneExtSeed κ p
  let s := oneExtSeries κ p
  let x := first (smallRowMoves κ (smallRecord κ) s)
  have hx_mem : x ∈ smallRowMoves κ (smallRecord κ) s :=
    first_mem oκ (fun _ h => (mem_smallRowMoves.mp h).1) hmv_ne
  obtain ⟨hxκ, t, htF, htGood, htPass, htMoved⟩ := mem_smallRowMoves.mp hx_mem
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
  have hr_moves_x : app r x ≠ x := by
    have hxV : x ∈ vRank κ := ord_mem_vRank oκ hxκ
    have htxV : app t x ∈ vRank κ := ord_mem_vRank oκ (htGood.2.1 x hxκ).1
    have hxM : x ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) x hxV
    have htxM : app t x ∈ vRank (succ κ) :=
      vRank_mono_mem oκ.succ (self_mem_succ κ) _ htxV
    have hop1 := (ep.v_opMem hMκ hMH htM hxM htxM).mp (htFun.op_mem.mpr ⟨hxV, rfl⟩)
    rw [hfixV x hxV, hfixV (app t x) htxV] at hop1
    have hrx_eq : app r x = app t x := (hrFun.op_mem.mp hop1).2.symm
    rw [hrx_eq]; exact htMoved
  have hr_seeds : ∀ n, n ∈ omega V → app r (app b n) = app b n := by
    intro n hn
    have hbn := hb_in n hn
    rcases (hrGood.2.1 (app b n) hbn).2 with heq | hlt
    · exact heq.symm
    · apply False.elim
      apply htPass n hn
      rw [hs_app n hn, mem_trace, hp_moved]
      exact ⟨movedSet_sub t κ, mem_movedSet.mpr ⟨hbn, hlt⟩⟩
  have hrκ : app r κ = κ := by
    have h0 := hr_seeds ∅ empty_mem_omega
    rwa [hb0] at h0
  obtain ⟨hrTests, hrResp⟩ := hrGood.2.2 cH κ hκH hrκ
  obtain ⟨hrD, hrList⟩ := hrTests cκ.thin
  have hr_sn : ∀ n, n ∈ omega V → app r (app s n) = app s n := fun n hn => by
    obtain ⟨hml, hrDkw, hkrEq⟩ := hrD (app s n) (hs_each n hn)
    have hrk_fix : app (kRank κ κ) (app r (app s n)) = app (kRank κ κ) (app s n) := by
      rw [← hkrEq, ← hb_step n hn]
      exact hr_seeds (succ n) (succ_mem_omega hn)
    exact fixed_of_rank_eq oκ (cκ.thin.kwf oκ) hml (hs_each n hn) hrDkw hrk_fix
  have hr_s : app r s = s := hrList s hs_list hr_sn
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
  have hop_x : op s x ∈ smallMakeRow κ (smallRecord H) := by
    rw [hrow_eq]
    have hfunR := smallMakeRow_isFun (h := κ) (G := smallRecord κ) oκ
    refine hfunR.op_mem.mpr ⟨mem_funcs.mpr hs_list, ?_⟩
    have df : T₁ (fun u => ifSet (smallRowMoves κ (smallRecord κ) u ≠ ∅)
        (first (smallRowMoves κ (smallRecord κ) u)) κ) := by definable
    rw [smallMakeRow, app_graph df (mem_funcs.mpr hs_list), ifSet_pos hmv_ne]
  have hr_fix_x : app r x = x := hrResp s hs_list hr_s _ hop_row x hop_x hxκ
  exact hr_moves_x hr_fix_x

/-- **Downward Cliff 1 (`no_1extendible_singleSeq_pass`):**
    No 1-extendible witness `(κ, H, p)` admits any nontrivial `SmallRowGood` map passing
    the single `{κ, p}`-definable sequence `oneExtSeries κ p`. -/
theorem no_1extendible_singleSeq_pass {κ H p t x : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (ht : t ∈ funcs (vRank κ) (vRank κ))
    (hgood : SmallRowGood κ (smallRecord κ) t)
    (hpass : Pass κ (oneExtSeries κ p) t)
    (hxκ : x ∈ κ) (hmov : app t x ≠ x) : False := by
  have hemp := oneExtendible_smallRowMoves_empty oκ oH ep cp
  have hmem : x ∈ smallRowMoves κ (smallRecord κ) (oneExtSeries κ p) :=
    mem_smallRowMoves.mpr ⟨hxκ, t, ht, hgood, hpass, hmov⟩
  rw [hemp] at hmem
  exact not_mem_empty x hmem

/-- **Downward Cliff 2 (`no_1extendible_countable_KW_pass`):**
    In pure `ZF`, `OneExtendible κ ∧ CountableKWPass κ ⊢ False`! -/
theorem no_1extendible_countable_KW_pass (κ : V) :
    ¬ (OneExtendible κ ∧ CountableKWPass κ) := by
  rintro ⟨⟨oκ, H, p, oH, ep, cp⟩, hkw⟩
  obtain ⟨_, _, _, _, _, hs_each, hs_list, _⟩ := oneExtSeries_spec oκ oH ep cp
  obtain ⟨t, x, ht, hgood, hpass, hxκ, hmov⟩ := hkw (oneExtSeries κ p) hs_list hs_each
  exact no_1extendible_singleSeq_pass oκ oH ep cp ht hgood hpass hxκ hmov

/-- **Downward Cliff 3 (`no_1extendible_OD_p_TR2Minus`):**
    Preserving the single `{κ, p}`-definable subset `oneExtCodedSubset κ p ⊆ pow κ`
    under `liftFun κ q` is refuted in pure `ZF`! -/
theorem no_1extendible_OD_p_TR2Minus {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ¬ ODpTR2Minus κ p := by
  rintro ⟨q, c, eq, cqc, hcκ, hqpres⟩
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨_, _, _, _, _, hs_each, _, _⟩ := oneExtSeries_spec oκ oH ep cp
  let s := oneExtSeries κ p
  let Sstar := oneExtCodedSubset κ p
  have dSstar : D₁ (fun X => ∃ n, n ∈ omega V ∧ ∃ A, A ∈ app s n ∧ X = codeSubset n A) := by
    unfold s oneExtSeries oneExtSeed codeSubset embedBase double doubleFn odd; definable
  have hq_pass : Pass κ s q := by
    intro n hn
    apply Pass_of_lift_preserves cκ eq (hs_each n hn)
    intro A hAp
    have hA : A ⊆ κ := mem_pow.mp hAp
    have hcAp : codeSubset n A ∈ pow κ := mem_pow.mpr (codeSubset_sub cκ hn hA)
    have hiff1 : A ∈ app s n ↔ codeSubset n A ∈ Sstar := by
      unfold Sstar oneExtCodedSubset; rw [mem_sep dSstar]
      constructor
      · intro hAn; exact ⟨hcAp, n, hn, A, hAn, rfl⟩
      · rintro ⟨_, m, hm, B, hBm, heq⟩
        obtain ⟨rfl, rfl⟩ := codeSubset_inj hn hm heq
        exact hBm
    have hiff2 : liftFun κ q A ∈ app s n ↔ codeSubset n (liftFun κ q A) ∈ Sstar := by
      unfold Sstar oneExtCodedSubset; rw [mem_sep dSstar]
      constructor
      · intro hAn
        exact ⟨mem_pow.mpr (codeSubset_sub cκ hn (liftFun_sub cκ eq hA)),
          n, hn, liftFun κ q A, hAn, rfl⟩
      · rintro ⟨_, m, hm, B, hBm, heq⟩
        obtain ⟨rfl, rfl⟩ := codeSubset_inj hn hm heq
        exact hBm
    have h3 := hqpres (codeSubset n A) hcAp
    rw [liftFun_codeSubset cκ eq hn hA] at h3
    exact hiff1.trans (h3.trans hiff2.symm)
  exact no_1extendible_singleSeq_pass oκ oH ep cp
    (mem_funcs.mpr eq.1) (eq.smallRowGood cκ) hq_pass hcκ cqc.2.1

/-! ## 4. End-to-End First-Order `ZF` Sub-`κ` Finite-Prefix Least-Move Ceiling ($x_\infty \in \kappa$) & Empty-Intersection Dichotomy -/

/-- Finite-prefix pass predicate `∀ n ∈ N, movedSet t h ∉ app s n`. -/
def PassPrefix (h s N t : V) : Prop :=
  ∀ n, n ∈ N → movedSet t h ∉ app s n

/-- Ordinals `< h` moved by some `SmallRowGood` map passing the finite prefix `N` of `s`. -/
def prefixSmallRowMoves (h G s N : V) : V :=
  sep h (fun x => ∃ t, t ∈ funcs (vRank h) (vRank h) ∧
    SmallRowGood h G t ∧ PassPrefix h s N t ∧ app t x ≠ x)

/-- Least moved ordinal `x_N < κ` for prefix `N` of `oneExtSeries κ p`. -/
def prefixLeastMove (κ p N : V) : V :=
  first (prefixSmallRowMoves κ (smallRecord κ) (oneExtSeries κ p) N)

/-- Supremum `x_∞ := sup_{N ∈ ω^V} x_N` of all finite-prefix least moves. -/
def prefixLeastMoveSup (κ p : V) : V :=
  un (repl (omega V) (prefixLeastMove κ p))

/-- Sub-`x_∞`-bounded finite-prefix witness set `W_N ⊆ funcs (vRank κ) (vRank κ)`. -/
def boundedPrefixWitnesses (κ p N : V) : V :=
  sep (funcs (vRank κ) (vRank κ)) (fun t =>
    SmallRowGood κ (smallRecord κ) t ∧
    PassPrefix κ (oneExtSeries κ p) N t ∧
    ∃ x, x ∈ succ (prefixLeastMoveSup κ p) ∧ app t x ≠ x)

theorem mem_prefixSmallRowMoves {h G s N x : V} :
    x ∈ prefixSmallRowMoves h G s N ↔ x ∈ h ∧
      ∃ t, t ∈ funcs (vRank h) (vRank h) ∧
        SmallRowGood h G t ∧ PassPrefix h s N t ∧ app t x ≠ x :=
  mem_sep (by unfold PassPrefix; definable)

theorem mem_boundedPrefixWitnesses {κ p N t : V} :
    t ∈ boundedPrefixWitnesses κ p N ↔
      t ∈ funcs (vRank κ) (vRank κ) ∧
      SmallRowGood κ (smallRecord κ) t ∧
      PassPrefix κ (oneExtSeries κ p) N t ∧
      ∃ x, x ∈ succ (prefixLeastMoveSup κ p) ∧ app t x ≠ x :=
  mem_sep (by
    unfold PassPrefix prefixLeastMoveSup prefixLeastMove prefixSmallRowMoves
      oneExtSeries oneExtSeed
    definable)

/-- **First-Order `ZF` Theorem 4 (`oneExtendible_prefix_least_move_sub_kappa_ceiling`):**
    Closes `Wave 49 Gen-148` (`LW-452`) end-to-end in first-order `ZF` (**zero `AC`, zero `DC`**):
    whenever every finite prefix `N ∈ omega V` is inhabited (`prefixSmallRowMoves ... N ≠ ∅`),
    - `N ⊆ M → x_N ⊆ x_M` ($x_0 \le x_1 \le \dots < \kappa$),
    - `Ord x_∞ ∧ x_∞ ∈ κ` ($x_\infty < \kappa$ strictly below $\kappa$ via `oneExtendible_regular`!),
    - `∀ N ∈ omega V, W_N ≠ ∅` and `N ⊆ M → W_M ⊆ W_N`,
    - **yet `¬ ∃ t, ∀ N ∈ omega V, t ∈ W_N` ($\bigcap_{N \in \omega^V} \mathcal{W}_N = \emptyset$)**! -/
theorem oneExtendible_prefix_least_move_sub_kappa_ceiling {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hInhab : ∀ N, N ∈ omega V →
      prefixSmallRowMoves κ (smallRecord κ) (oneExtSeries κ p) N ≠ ∅) :
    (∀ N, N ∈ omega V → prefixLeastMove κ p N ∈ κ) ∧
    (∀ N M, N ∈ omega V → M ∈ omega V → N ⊆ M →
      prefixLeastMove κ p N ⊆ prefixLeastMove κ p M) ∧
    Ord (prefixLeastMoveSup κ p) ∧
    prefixLeastMoveSup κ p ∈ κ ∧
    (∀ N, N ∈ omega V → boundedPrefixWitnesses κ p N ≠ ∅) ∧
    (∀ N M, N ∈ omega V → M ∈ omega V → N ⊆ M →
      boundedPrefixWitnesses κ p M ⊆ boundedPrefixWitnesses κ p N) ∧
    ¬ ∃ t, ∀ N, N ∈ omega V → t ∈ boundedPrefixWitnesses κ p N := by
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  let G := smallRecord κ
  let s := oneExtSeries κ p
  -- 1. Every `x_N := prefixLeastMove κ p N` lies in `prefixSmallRowMoves` (hence `∈ κ`) and is minimal:
  have hx_spec : ∀ N, N ∈ omega V →
      prefixLeastMove κ p N ∈ prefixSmallRowMoves κ G s N ∧
      ∀ y, y ∈ prefixSmallRowMoves κ G s N → prefixLeastMove κ p N ⊆ y := by
    intro N hN
    let A := prefixSmallRowMoves κ G s N
    have hAsub : A ⊆ κ := fun _ hy => (mem_prefixSmallRowMoves.mp hy).1
    obtain ⟨z, hz, hmin⟩ := oκ.minimal hAsub (hInhab N hN)
    have hfirst : first A = z := by
      apply desc_eq (p := fun y => y ∈ A ∧ ∀ u, u ∈ A → y ⊆ u) ⟨hz, hmin⟩
      intro y hy
      exact ext fun u => ⟨hy.2 z hz u, hmin y hy.1 u⟩
    change first A ∈ A ∧ ∀ y, y ∈ A → first A ⊆ y
    rw [hfirst]
    exact ⟨hz, hmin⟩
  have hx_in_κ : ∀ N, N ∈ omega V → prefixLeastMove κ p N ∈ κ := fun N hN =>
    (mem_prefixSmallRowMoves.mp (hx_spec N hN).1).1
  -- 2. Monotonicity `N ⊆ M → x_N ⊆ x_M`:
  have hMoves_anti : ∀ N M, N ⊆ M →
      prefixSmallRowMoves κ G s M ⊆ prefixSmallRowMoves κ G s N := by
    intro N M hNM y hy
    obtain ⟨hyκ, t, htF, htG, htP, hmov⟩ := mem_prefixSmallRowMoves.mp hy
    exact mem_prefixSmallRowMoves.mpr
      ⟨hyκ, t, htF, htG, fun n hn => htP n (hNM n hn), hmov⟩
  have hx_mono : ∀ N M, N ∈ omega V → M ∈ omega V → N ⊆ M →
      prefixLeastMove κ p N ⊆ prefixLeastMove κ p M := fun N M hN hM hNM =>
    (hx_spec N hN).2 _ (hMoves_anti N M hNM _ (hx_spec M hM).1)
  -- 3. Strict sub-`κ` ceiling `x_∞ ∈ κ` via `oneExtendible_regular` at `a = omega V ∈ κ`:
  have dx : T₁ (prefixLeastMove κ p) := by
    unfold prefixLeastMove prefixSmallRowMoves PassPrefix oneExtSeries oneExtSeed
    definable
  let g := graph (omega V) (prefixLeastMove κ p)
  have hg_fun : IsFun g (omega V) κ := isFun_graph dx hx_in_κ
  have hrepl_eq : repl (omega V) (app g) = repl (omega V) (prefixLeastMove κ p) := by
    have dg : T₁ (app g) := by definable
    apply ext; intro y
    rw [mem_repl dg, mem_repl dx]
    exact exists_congr fun N => and_congr_right fun hN => by rw [app_graph dx hN]
  obtain ⟨_, oSup, hSupκ⟩ := oneExtendible_regular oκ oH ep cp cκ.omega_mem hg_fun
  rw [hrepl_eq] at oSup hSupκ
  change Ord (prefixLeastMoveSup κ p) at oSup
  change prefixLeastMoveSup κ p ∈ κ at hSupκ
  -- 4. `x_N ⊆ x_∞` (`x_N ∈ succ x_∞`) for every `N ∈ omega V`:
  have hx_le_sup : ∀ N, N ∈ omega V →
      prefixLeastMove κ p N ∈ succ (prefixLeastMoveSup κ p) := by
    intro N hN
    have hsub : prefixLeastMove κ p N ⊆ prefixLeastMoveSup κ p := fun z hz =>
      mem_un.mpr ⟨prefixLeastMove κ p N, (mem_repl dx).mpr ⟨N, hN, rfl⟩, hz⟩
    rcases ((oκ.mem (hx_in_κ N hN)).subset_iff oSup).mp hsub with hlt | heq
    · exact mem_succ.mpr (.inl hlt)
    · rw [heq]; exact self_mem_succ _
  -- 5. Each `W_N := boundedPrefixWitnesses κ p N` is non-empty and nested decreasing:
  have hW_ne : ∀ N, N ∈ omega V → boundedPrefixWitnesses κ p N ≠ ∅ := by
    intro N hN
    obtain ⟨_, t, htF, htG, htP, hmov⟩ := mem_prefixSmallRowMoves.mp (hx_spec N hN).1
    exact neEmpty_of_mem (mem_boundedPrefixWitnesses.mpr
      ⟨htF, htG, htP, prefixLeastMove κ p N, hx_le_sup N hN, hmov⟩)
  have hW_anti : ∀ N M, N ∈ omega V → M ∈ omega V → N ⊆ M →
      boundedPrefixWitnesses κ p M ⊆ boundedPrefixWitnesses κ p N := by
    intro N M _ _ hNM t ht
    obtain ⟨htF, htG, htP, hx⟩ := mem_boundedPrefixWitnesses.mp ht
    exact mem_boundedPrefixWitnesses.mpr ⟨htF, htG, fun n hn => htP n (hNM n hn), hx⟩
  -- 6. Empty intersection `⋂_{N ∈ ω^V} W_N = ∅`:
  have hW_empty : ¬ ∃ t, ∀ N, N ∈ omega V → t ∈ boundedPrefixWitnesses κ p N := by
    rintro ⟨t, hall⟩
    obtain ⟨htF, htG, _, x, hx_le, hmov⟩ :=
      mem_boundedPrefixWitnesses.mp (hall ∅ empty_mem_omega)
    have hxκ : x ∈ κ := by
      rcases mem_succ.mp hx_le with hlt | rfl
      · exact oκ.mem_trans hSupκ hlt
      · exact hSupκ
    have hfullPass : Pass κ s t := by
      intro n hn
      have hsn := mem_boundedPrefixWitnesses.mp (hall (succ n) (succ_mem_omega hn))
      exact hsn.2.2.1 n (self_mem_succ n)
    exact no_1extendible_singleSeq_pass oκ oH ep cp htF htG hfullPass hxκ hmov
  exact ⟨hx_in_κ, hx_mono, oSup, hSupκ, hW_ne, hW_anti, hW_empty⟩

end

/-! ## 5. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.oneExtendible_regular {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p a g : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      a ∈ κ → IsFun g a κ →
      app p g = g ∧ Ord (un (repl a (app g))) ∧ un (repl a (app g)) ∈ κ := by
  letI := m.modelsZF.interface
  intro κ H p a g oκ oH ep cp ha hg
  exact _root_.Bk.oneExtendible_regular oκ oH ep cp ha hg

theorem ModelsZFAxioms.no_1extendible_countable_KW_pass {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ : V, ¬ (OneExtendible κ ∧ CountableKWPass κ) := by
  letI := m.modelsZF.interface
  exact _root_.Bk.no_1extendible_countable_KW_pass

theorem ModelsZFAxioms.no_1extendible_OD_p_TR2Minus {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      ¬ ODpTR2Minus κ p := by
  letI := m.modelsZF.interface
  intro κ H p oκ oH ep cp
  exact _root_.Bk.no_1extendible_OD_p_TR2Minus oκ oH ep cp

theorem ModelsZFAxioms.oneExtendible_prefix_least_move_sub_kappa_ceiling
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      (∀ N, N ∈ omega V →
        prefixSmallRowMoves κ (smallRecord κ) (oneExtSeries κ p) N ≠ ∅) →
      (∀ N, N ∈ omega V → prefixLeastMove κ p N ∈ κ) ∧
      (∀ N M, N ∈ omega V → M ∈ omega V → N ⊆ M →
        prefixLeastMove κ p N ⊆ prefixLeastMove κ p M) ∧
      Ord (prefixLeastMoveSup κ p) ∧
      prefixLeastMoveSup κ p ∈ κ ∧
      (∀ N, N ∈ omega V → boundedPrefixWitnesses κ p N ≠ ∅) ∧
      (∀ N M, N ∈ omega V → M ∈ omega V → N ⊆ M →
        boundedPrefixWitnesses κ p M ⊆ boundedPrefixWitnesses κ p N) ∧
      ¬ ∃ t, ∀ N, N ∈ omega V → t ∈ boundedPrefixWitnesses κ p N := by
  letI := m.modelsZF.interface
  intro κ H p oκ oH ep cp hInhab
  exact _root_.Bk.oneExtendible_prefix_least_move_sub_kappa_ceiling oκ oH ep cp hInhab

end Bk
