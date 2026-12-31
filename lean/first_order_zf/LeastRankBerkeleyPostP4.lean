import LeastRankBerkeley

/-!
# End-to-End First-Order `ZF` Post-P4 Theorems on the Least Rank-Berkeley Cardinal

Built directly over `LeastRankBerkeley.lean` (`[ZF V]` and `Bk.ModelsZFAxioms V`),
upgrading the Wave 37 Gen-6 (`LW-28`) and Gen-8 (`LW-34`) preimage-core emptiness,
strict image-chain descent, and non-set-fixity theorems from abstract standalone cores to
**100% end-to-end first-order `ZF` theorems across all models of `ZF`** (including
externally nonstandard models with nonstandard `omega V`, zero `AC`, zero `DC`):

1. **`least_rBC_no_set_fixed_emb_family` & `ModelsZFAxioms.least_rBC_no_set_fixed_emb_family`
   (`LW-28` Theorem G6-3A(1)):**
   In every first-order model of `ZF`, for `LeastRankBerkeley lam`, `ClosedLimit τ`
   (`betaStar lam ∈ τ ∧ lam ∈ τ`), `j : V_τ ≺ V_τ` with `CriticalAt j κ` (`κ ∈ lam`), and
   `Ord h` (`h ∈ τ`, `app j h = h`), **no nonempty subset** `X ∈ V_τ` of internal elementary
   embeddings `t` on `V_h` whose critical points lie in `[κ, lam)` can be set-fixed by `j`
   (`app j X ≠ X`).

2. **`least_rBC_tail_preimage_core_empty` & `ModelsZFAxioms.least_rBC_tail_preimage_core_empty`
   (`LW-28` Theorem G6-3A(3) & `LW-34` Theorem G8-3A):**
   Define inside `V` the `omega V`-iterated pointwise-image chain
   `iterImageSeq j Z := omegaRec Z (fun X => repl X (app j))` on
   `Z = tailEmbFamily τ h κ lam` (`IntElementary (vRank h) t` with `crit(t) ∈ (κ, lam)`).
   Whenever `app j lam = lam` and `app j h = h`:
   - **Forward invariance:** `∀ n ∈ omega V, app (iterImageSeq j Z) (succ n) ⊆ app (iterImageSeq j Z) n`;
   - **Unconditional empty `ω`-intersection (`Y_∞ = ∅`):**
     `∀ t : V, ¬ (∀ n, n ∈ omega V → t ∈ app (iterImageSeq j Z) n)`;
   - **Strict infinite descent (`Y_{n+1} ⊂neq Y_n`):**
     Whenever `∃ t₀, t₀ ∈ Z`, for **every** `n ∈ omega V`,
     `app (iterImageSeq j Z) (succ n) ≠ app (iterImageSeq j Z) n`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. Uniqueness of `CriticalAt` & Tail Embedding Families in First-Order `ZF` -/

/-- Uniqueness of the critical point of any map `t` in `[ZF V]`. -/
theorem criticalAt_unique {t c₁ c₂ : V} (cp₁ : CriticalAt t c₁) (cp₂ : CriticalAt t c₂) :
    c₁ = c₂ := by
  rcases cp₁.1.trichotomy cp₂.1 with hlt | heq | hgt
  · exact False.elim (cp₁.2.1 (cp₂.2.2 c₁ hlt))
  · exact heq
  · exact False.elim (cp₂.2.1 (cp₁.2.2 c₂ hgt))

/-- Internal elementary embeddings `t ∈ V_τ` on `V_h` with critical point `c ∈ [κ, lam)`. -/
def geCritEmbFamily (τ h κ lam : V) : V :=
  sep (vRank τ) (fun t =>
    IntElementary (vRank h) t ∧ ∃ c, c ∈ lam ∧ κ ⊆ c ∧ CriticalAt t c)

/-- Internal elementary embeddings `t ∈ V_τ` on `V_h` with critical point `c ∈ (κ, lam)`
    (modeling `Z_ext^+(Γ)` where `LW-20`(2)(d) forces `crit(t) > κ₀`). -/
def tailEmbFamily (τ h κ lam : V) : V :=
  sep (vRank τ) (fun t =>
    IntElementary (vRank h) t ∧ ∃ c, c ∈ lam ∧ κ ∈ c ∧ CriticalAt t c)

/-- `omega V`-iterated pointwise-image sequence `Y_0 = Z`, `Y_{n+1} = j[Y_n]`. -/
def iterImageSeq (j Z : V) : V :=
  omegaRec Z (fun X => repl X (app j))

theorem iterImageStep_df (j : V) : T₁ (fun X : V => repl X (app j)) :=
  fun {_ _} dX => repl_df dX (app_df (.par j) DT.last)

theorem iterImageSeq_df (j Z : V) : T₁ (app (iterImageSeq j Z)) := by
  intro Γ n dn
  unfold iterImageSeq
  exact app_df (omegaRec_df (.par Z) (repl_df DT.last (app_df (.par j) DT.last))) dn

theorem iterImageSeq_zero (j Z : V) : app (iterImageSeq j Z) ∅ = Z :=
  omegaRec_zero (iterImageStep_df j)

theorem iterImageSeq_succ (j Z : V) {n : V} (hn : n ∈ omega V) :
    app (iterImageSeq j Z) (succ n) = repl (app (iterImageSeq j Z) n) (app j) :=
  omegaRec_succ (iterImageStep_df j) hn

/-! ## 2. Zero Set-Fixed Nonempty Subsets (`LW-28` Theorem G6-3A(1) in First-Order `ZF`) -/

/-- Auxiliary `MP2 (vRank τ)` predicate: `γ` is a critical point of some element of `X`. -/
def HasCritMember (X γ : V) : Prop :=
  Ord γ ∧ ∃ t, t ∈ X ∧ CriticalAt t γ

theorem HasCritMember_df (X : V) : D₁ (HasCritMember X) := by
  intro Γ γ dγ
  unfold HasCritMember
  refine .and (Ord_df dγ) ?_
  apply DP.ex
  exact .and (.mem DT.last (.par X)) (CriticalAt_df DT.last dγ.old)

theorem MP.HasCritMember_mp {τ : V} (cτ : ClosedLimit τ) :
    MP2 (vRank τ) (HasCritMember (V := V)) := by
  intro Γ X γ dX dγ
  have hM := trans_vRank cτ.ord
  exact .and (MP.Ord_mp cτ dγ)
    (MP.bex hM dX (MP.CriticalAt_mp cτ .last dγ.old))

/-- **First-Order `ZF` Theorem A (`least_rBC_no_set_fixed_emb_family`):**
    Under `LeastRankBerkeley lam`, for any `ClosedLimit τ` (`betaStar lam ∈ τ ∧ lam ∈ τ`),
    `j : V_τ ≺ V_τ` with `CriticalAt j κ` (`κ ∈ lam`), and any nonempty `X ∈ V_τ` with
    `X ⊆ geCritEmbFamily τ h κ lam`, `app j X ≠ X`. -/
theorem least_rBC_no_set_fixed_emb_family {lam τ j κ h X : V}
    (hl : LeastRankBerkeley lam)
    (cτ : ClosedLimit τ) (hbsτ : betaStar lam ∈ τ) (hlamτ : lam ∈ τ)
    (ej : Elementary (vRank τ) j) (cp : CriticalAt j κ) (hκlam : κ ∈ lam)
    (hXM : X ∈ vRank τ)
    (hXsub : X ⊆ geCritEmbFamily τ h κ lam)
    (hXne : ∃ t₀, t₀ ∈ X) :
    app j X ≠ X := by
  intro hfixX
  have dGe : D₁ (fun t => IntElementary (vRank h) t ∧ ∃ c, c ∈ lam ∧ κ ⊆ c ∧ CriticalAt t c) := by
    intro Γ t dt
    refine .and (IntElementary_df (.par (vRank h)) dt) ?_
    apply DP.ex
    exact .and (.mem DT.last (.par lam))
      (.and ((DT.par κ).sub DT.last) (CriticalAt_df dt.old DT.last))
  obtain ⟨t₀, ht₀X⟩ := hXne
  obtain ⟨_, _, c₀, hc₀lam, _, hcp₀⟩ := (mem_sep dGe).mp (hXsub t₀ ht₀X)
  have hex : ∃ γ, Ord γ ∧ HasCritMember X γ :=
    ⟨c₀, hcp₀.1, hcp₀.1, t₀, ht₀X, hcp₀⟩
  let γ₀ := leastOrd (HasCritMember X)
  obtain ⟨oγ₀, hγ₀Has, hγ₀Min⟩ := leastOrd_spec (HasCritMember_df X) hex
  have ⟨_, t₁, ht₁X, hcp₁⟩ := hγ₀Has
  obtain ⟨_, _, c₁, hc₁lam, hκsub₁, hcp₁'⟩ := (mem_sep dGe).mp (hXsub t₁ ht₁X)
  have hγ₀_eq : γ₀ = c₁ := criticalAt_unique hcp₁ hcp₁'
  have hγ₀lam : γ₀ ∈ lam := hγ₀_eq ▸ hc₁lam
  have hκsubγ₀ : κ ⊆ γ₀ := hγ₀_eq ▸ hκsub₁
  have hγ₀τ : γ₀ ∈ τ := cτ.ord.mem_trans hlamτ hγ₀lam
  have hγ₀M : γ₀ ∈ vRank τ := ord_mem_vRank cτ.ord hγ₀τ
  -- `j` preserves `HasCritMember X` and minimality of `γ₀`, forcing `app j γ₀ = γ₀`.
  have hjHas : HasCritMember X (app j γ₀) := by
    have h1 := (ej.preserves_MP2 (MP.HasCritMember_mp cτ) hXM hγ₀M).mp hγ₀Has
    rwa [hfixX] at h1
  have hNoBelow : ∀ δ, δ ∈ γ₀ → ¬ HasCritMember X δ :=
    fun δ hδ hH => mem_not_self δ (hγ₀Min δ hH.1 hH δ hδ)
  have hM := trans_vRank cτ.ord
  have dNoBelow : MP2 (vRank τ) (fun X' g => ∀ δ, δ ∈ g → ¬ HasCritMember X' δ) :=
    fun dX' dg => MP.ball hM dg (.neg (MP.HasCritMember_mp cτ dX'.old .last))
  have hjNoBelow : ∀ δ, δ ∈ app j γ₀ → ¬ HasCritMember X δ := by
    have h1 := (ej.preserves_MP2 (p := fun X' g => ∀ δ, δ ∈ g → ¬ HasCritMember X' δ)
      dNoBelow hXM hγ₀M).mp hNoBelow
    rwa [hfixX] at h1
  have hfixγ₀ : app j γ₀ = γ₀ := by
    rcases (oγ₀.subset_iff hjHas.1).mp (hγ₀Min (app j γ₀) hjHas.1 hjHas) with hlt | heq
    · exact False.elim (hjNoBelow γ₀ hlt hγ₀Has)
    · exact heq.symm
  -- Yet `γ₀ ∈ [κ, lam)` cannot be fixed by `j`!
  rcases (cp.1.subset_iff oγ₀).mp hκsubγ₀ with hκlt | rfl
  · have hFloor := least_rBC_universal_floor_at_betaStar hl cτ hbsτ hlamτ ej cp hκlam
    exact hFloor.2 γ₀ oγ₀ hκlt hγ₀lam hfixγ₀
  · exact cp.2.1 hfixγ₀

/-! ## 3. Unconditional Empty `ω`-Preimage Core & Strict Descent (`LW-34` Theorem G8-3A) -/

/-- **First-Order `ZF` Theorem B (`least_rBC_tail_preimage_core_empty`):**
    For `Z := tailEmbFamily τ h κ lam` under `LeastRankBerkeley lam` with `app j lam = lam`
    and `app j h = h` (`Ord h`, `h ∈ τ`):
    1. `∀ n ∈ omega V, app (iterImageSeq j Z) (succ n) ⊆ app (iterImageSeq j Z) n`;
    2. `∀ t : V, ¬ (∀ n, n ∈ omega V → t ∈ app (iterImageSeq j Z) n)` (`Y_∞ = ∅`);
    3. `(∃ t₀, t₀ ∈ Z) → ∀ n ∈ omega V, app (iterImageSeq j Z) (succ n) ≠ app (iterImageSeq j Z) n`. -/
theorem least_rBC_tail_preimage_core_empty {lam τ j κ h : V}
    (hl : LeastRankBerkeley lam)
    (cτ : ClosedLimit τ) (hbsτ : betaStar lam ∈ τ) (hlamτ : lam ∈ τ)
    (ej : Elementary (vRank τ) j) (cp : CriticalAt j κ) (hκlam : κ ∈ lam)
    (hfixlam : app j lam = lam)
    (oh : Ord h) (hhτ : h ∈ τ) (hfixh : app j h = h) :
    let Z := tailEmbFamily τ h κ lam
    (∀ n, n ∈ omega V → app (iterImageSeq j Z) (succ n) ⊆ app (iterImageSeq j Z) n) ∧
    (∀ t : V, ¬ (∀ n, n ∈ omega V → t ∈ app (iterImageSeq j Z) n)) ∧
    ((∃ t₀, t₀ ∈ Z) → ∀ n, n ∈ omega V →
      app (iterImageSeq j Z) (succ n) ≠ app (iterImageSeq j Z) n) := by
  intro Z
  have dTail : D₁ (fun t => IntElementary (vRank h) t ∧ ∃ c, c ∈ lam ∧ κ ∈ c ∧ CriticalAt t c) := by
    intro Γ t dt
    refine .and (IntElementary_df (.par (vRank h)) dt) ?_
    apply DP.ex
    exact .and (.mem DT.last (.par lam))
      (.and (.mem (.par κ) DT.last) (CriticalAt_df dt.old DT.last))
  have dj : T₁ (app j) := by definable
  have hVhM : vRank h ∈ vRank τ := vRank_mem_vRank cτ oh hhτ
  have hfixVh : app j (vRank h) = vRank h := by rw [ej.vRank_map cτ oh hhτ, hfixh]
  have hlamM : lam ∈ vRank τ := ord_mem_vRank cτ.ord hlamτ
  have hκM : κ ∈ vRank τ := ord_mem_vRank cτ.ord (cτ.ord.mem_trans hlamτ hκlam)
  have hκτ : κ ∈ τ := cτ.ord.mem_trans hlamτ hκlam
  obtain ⟨hCritProps, _, _, _⟩ := iterCritSeq_props cτ ej cp hκτ
  obtain ⟨_, _, _, hUnLam⟩ :=
    least_rBC_cofinality_omega_of_fixing hl cτ hbsτ hlamτ ej cp hκlam hfixlam
  -- 1. Forward invariance `j[Z] ⊆ Z` and inductive chain inclusion `Y_{n+1} ⊆ Y_n`.
  have hMapsZ : ∀ t, t ∈ Z → app j t ∈ Z := by
    intro t ht
    obtain ⟨htM, htInt, c, hclam, hκc, hcp⟩ := (mem_sep dTail).mp ht
    have hcτ : c ∈ τ := cτ.ord.mem_trans hlamτ hclam
    have hcM : c ∈ vRank τ := ord_mem_vRank cτ.ord hcτ
    have hjInt : IntElementary (vRank h) (app j t) := by
      have h1 := (ej.preserves_MP2 (MP.IntElementary_mp cτ) hVhM htM).mp htInt
      rwa [hfixVh] at h1
    have hjc_lam : app j c ∈ lam := by
      have h1 := (ej.mem_iff hcM hlamM).mp hclam
      rwa [hfixlam] at h1
    have hjc_gt : κ ∈ app j c := by
      have h1 : app j κ ∈ app j c := (ej.mem_iff hκM hcM).mp hκc
      have h2 : κ ∈ app j κ := ej.ord_lt_of_crit cτ cp hκτ
      exact ((ej.preserves_MP1 (MP.Ord_mp cτ) hcM).mp hcp.1).mem_trans h1 h2
    have hjcp : CriticalAt (app j t) (app j c) :=
      (ej.preserves_MP2 (MP.CriticalAt_mp cτ) htM hcM).mp hcp
    exact (mem_sep dTail).mpr ⟨ej.1.app htM, hjInt, app j c, hjc_lam, hjc_gt, hjcp⟩
  have hChainSub : ∀ n, n ∈ omega V →
      app (iterImageSeq j Z) (succ n) ⊆ app (iterImageSeq j Z) n := by
    have dSub : D₁ (fun n => app (iterImageSeq j Z) (succ n) ⊆ app (iterImageSeq j Z) n) := by
      intro Γ n dn
      exact (iterImageSeq_df j Z (succ_df dn)).sub (iterImageSeq_df j Z dn)
    refine omega_induction _ dSub ?_ ?_
    · rw [iterImageSeq_succ j Z empty_mem_omega, iterImageSeq_zero]
      intro y hy
      obtain ⟨t, ht, rfl⟩ := (mem_repl dj).mp hy
      exact hMapsZ t ht
    · intro n hn ih y hy
      rw [iterImageSeq_succ j Z (succ_mem_omega hn)] at hy
      obtain ⟨t, ht, rfl⟩ := (mem_repl dj).mp hy
      rw [iterImageSeq_succ j Z hn]
      exact (mem_repl dj).mpr ⟨t, ih t ht, rfl⟩
  -- 2. Track lower bound `app (iterCritSeq j κ) n ∈ c` for all `t ∈ Y_n` by `omega_induction`!
  have dStage : D₁ (fun n => ∀ t, t ∈ app (iterImageSeq j Z) n →
      t ∈ vRank τ ∧ IntElementary (vRank h) t ∧
      ∃ c, c ∈ lam ∧ app (iterCritSeq j κ) n ∈ c ∧ CriticalAt t c) := by
    intro Γ n dn
    apply DP.all
    refine .imp (.mem DT.last (iterImageSeq_df j Z dn.old)) ?_
    refine .and (.mem DT.last (.par (vRank τ)))
      (.and (IntElementary_df (.par (vRank h)) DT.last) ?_)
    apply DP.ex
    exact .and (.mem DT.last (.par lam))
      (.and (.mem (app_df (.par (iterCritSeq j κ)) dn.old.old) DT.last)
        (CriticalAt_df DT.last.old DT.last))
  have hStage : ∀ n, n ∈ omega V → ∀ t, t ∈ app (iterImageSeq j Z) n →
      t ∈ vRank τ ∧ IntElementary (vRank h) t ∧
      ∃ c, c ∈ lam ∧ app (iterCritSeq j κ) n ∈ c ∧ CriticalAt t c := by
    refine omega_induction _ dStage ?_ ?_
    · intro t ht
      rw [iterImageSeq_zero] at ht
      have hκ0 : app (iterCritSeq j κ) ∅ = κ := by
        unfold iterCritSeq
        exact omegaRec_zero dj
      rw [hκ0]
      exact (mem_sep dTail).mp ht
    · intro n hn ih t' ht'
      rw [iterImageSeq_succ j Z hn] at ht'
      obtain ⟨t, ht, rfl⟩ := (mem_repl dj).mp ht'
      obtain ⟨htM, htInt, c, hclam, hknc, hcp⟩ := ih t ht
      have hcτ : c ∈ τ := cτ.ord.mem_trans hlamτ hclam
      have hcM : c ∈ vRank τ := ord_mem_vRank cτ.ord hcτ
      have hknM : app (iterCritSeq j κ) n ∈ vRank τ :=
        ord_mem_vRank cτ.ord (hCritProps n hn).2.1
      have hjInt : IntElementary (vRank h) (app j t) := by
        have h1 := (ej.preserves_MP2 (MP.IntElementary_mp cτ) hVhM htM).mp htInt
        rwa [hfixVh] at h1
      have hjc_lam : app j c ∈ lam := by
        have h1 := (ej.mem_iff hcM hlamM).mp hclam
        rwa [hfixlam] at h1
      have hjc_kn : app (iterCritSeq j κ) (succ n) ∈ app j c := by
        have hsn : app (iterCritSeq j κ) (succ n) = app j (app (iterCritSeq j κ) n) :=
          omegaRec_succ dj hn
        rw [hsn]
        exact (ej.mem_iff hknM hcM).mp hknc
      have hjcp : CriticalAt (app j t) (app j c) :=
        (ej.preserves_MP2 (MP.CriticalAt_mp cτ) htM hcM).mp hcp
      exact ⟨ej.1.app htM, hjInt, app j c, hjc_lam, hjc_kn, hjcp⟩
  have hEmptyCore : ∀ t : V, ¬ (∀ n, n ∈ omega V → t ∈ app (iterImageSeq j Z) n) := by
    intro t hall
    obtain ⟨_, _, c₀, hc₀lam, _, hcp₀⟩ := hStage ∅ empty_mem_omega t (hall ∅ empty_mem_omega)
    rw [← hUnLam] at hc₀lam
    have dseq : T₁ (app (iterCritSeq j κ)) := by definable
    obtain ⟨y, hy, hc₀y⟩ := mem_un.mp hc₀lam
    obtain ⟨n₀, hn₀, rfl⟩ := (mem_repl dseq).mp hy
    obtain ⟨_, _, c₁, _, hkn₀c₁, hcp₁⟩ := hStage n₀ hn₀ t (hall n₀ hn₀)
    have heq : c₀ = c₁ := criticalAt_unique hcp₀ hcp₁
    rw [← heq] at hkn₀c₁
    exact mem_asymm hc₀y hkn₀c₁
  -- 3. Strict descent `Y_{n+1} ≠ Y_n` at every `n ∈ omega V` whenever `Z ≠ ∅`!
  refine ⟨hChainSub, hEmptyCore, fun ⟨t₀, ht₀⟩ n₀ hn₀ heq => ?_⟩
  have dNonempty : D₁ (fun n => ∃ t, t ∈ app (iterImageSeq j Z) n) := by
    intro Γ n dn
    apply DP.ex
    exact .mem DT.last (iterImageSeq_df j Z dn.old)
  have hAllNonempty : ∀ n, n ∈ omega V → ∃ t, t ∈ app (iterImageSeq j Z) n := by
    refine omega_induction _ dNonempty ?_ ?_
    · rw [iterImageSeq_zero]; exact ⟨t₀, ht₀⟩
    · intro n hn ⟨t, ht⟩
      rw [iterImageSeq_succ j Z hn]
      exact ⟨app j t, (mem_repl dj).mpr ⟨t, ht, rfl⟩⟩
  have dStab : D₁ (fun n => n₀ ⊆ n → app (iterImageSeq j Z) n = app (iterImageSeq j Z) n₀) := by
    intro Γ n dn
    exact .imp ((DT.par n₀).sub dn) (.eq (iterImageSeq_df j Z dn) (iterImageSeq_df j Z (.par n₀)))
  have hStab : ∀ n, n ∈ omega V → n₀ ⊆ n →
      app (iterImageSeq j Z) n = app (iterImageSeq j Z) n₀ := by
    refine omega_induction _ dStab ?_ ?_
    · intro hsub0
      have hn0_eq : n₀ = ∅ := by
        apply ext; intro x
        exact ⟨fun hx => hsub0 x hx, fun hx => False.elim (not_mem_empty x hx)⟩
      rw [hn0_eq]
    · intro n hn ih hsub_sn
      have on₀ := ord_of_mem_omega hn₀
      have on := ord_of_mem_omega hn
      rcases (on₀.subset_iff on.succ).mp hsub_sn with hlt_sn | heq_sn
      · have hle_n : n₀ ⊆ n := by
          rcases mem_succ.mp hlt_sn with hlt | rfl
          · exact on.mem_subset hlt
          · exact fun _ z => z
        rw [iterImageSeq_succ j Z hn, ih hle_n, ← iterImageSeq_succ j Z hn₀, heq]
      · rw [heq_sn]
  have dDown : D₁ (fun m => ∀ n, n ∈ omega V → n ⊆ m →
      app (iterImageSeq j Z) m ⊆ app (iterImageSeq j Z) n) := by
    intro Γ m dm
    apply DP.all
    exact .imp (.mem DT.last (.par (omega V)))
      (.imp (DT.last.sub dm.old)
        ((iterImageSeq_df j Z dm.old).sub (iterImageSeq_df j Z DT.last)))
  have hDown : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → n ⊆ m →
      app (iterImageSeq j Z) m ⊆ app (iterImageSeq j Z) n := by
    refine omega_induction _ dDown ?_ ?_
    · intro n _ hsub0
      have hn_eq : n = ∅ := by
        apply ext; intro x
        exact ⟨fun hx => hsub0 x hx, fun hx => False.elim (not_mem_empty x hx)⟩
      rw [hn_eq]; exact fun _ z => z
    · intro m hm ih n hn hsub_sm
      have on := ord_of_mem_omega hn
      have om := ord_of_mem_omega hm
      rcases (on.subset_iff om.succ).mp hsub_sm with hlt_sm | heq_sm
      · have hle_m : n ⊆ m := by
          rcases mem_succ.mp hlt_sm with hlt | rfl
          · exact om.mem_subset hlt
          · exact fun _ z => z
        exact fun y hy => ih n hn hle_m y (hChainSub m hm y hy)
      · rw [heq_sm]; exact fun _ z => z
  obtain ⟨t_star, ht_star⟩ := hAllNonempty n₀ hn₀
  refine hEmptyCore t_star (fun n hn => ?_)
  have on₀ := ord_of_mem_omega hn₀
  have on := ord_of_mem_omega hn
  rcases on.trichotomy on₀ with hlt | rfl | hgt
  · exact hDown n₀ hn₀ n hn (on₀.mem_subset hlt) t_star ht_star
  · exact ht_star
  · rw [hStab n hn (on.mem_subset hgt)]
    exact ht_star

end

/-! ## 4. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

/-- **End-to-End First-Order `ZF` Lift 1 (`ModelsZFAxioms.least_rBC_no_set_fixed_emb_family`):**
    Across every first-order model `m : ModelsZFAxioms V` of `ZF`, no nonempty subset
    `X ∈ vRank τ` of `geCritEmbFamily τ h κ lam` satisfies `app j X = X`. -/
theorem ModelsZFAxioms.least_rBC_no_set_fixed_emb_family {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam τ j κ h X : V, LeastRankBerkeley lam →
      ClosedLimit τ → betaStar lam ∈ τ → lam ∈ τ →
      Elementary (vRank τ) j → CriticalAt j κ → κ ∈ lam →
      X ∈ vRank τ → X ⊆ geCritEmbFamily τ h κ lam → (∃ t₀, t₀ ∈ X) →
      app j X ≠ X := by
  letI := m.modelsZF.interface
  intro lam τ j κ h X hl cτ hbsτ hlamτ ej cp hκlam hXM hXsub hXne
  exact Bk.least_rBC_no_set_fixed_emb_family hl cτ hbsτ hlamτ ej cp hκlam hXM hXsub hXne

/-- **End-to-End First-Order `ZF` Lift 2 (`ModelsZFAxioms.least_rBC_tail_preimage_core_empty`):**
    Across every first-order model `m : ModelsZFAxioms V` of `ZF`, the `omega V`-iterated
    pointwise-image chain `iterImageSeq j (tailEmbFamily τ h κ lam)` is decreasing, has empty
    intersection (`Y_∞ = ∅`), and strictly descends at every `n ∈ omega V` whenever nonempty. -/
theorem ModelsZFAxioms.least_rBC_tail_preimage_core_empty {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam τ j κ h : V, LeastRankBerkeley lam →
      ClosedLimit τ → betaStar lam ∈ τ → lam ∈ τ →
      Elementary (vRank τ) j → CriticalAt j κ → κ ∈ lam → app j lam = lam →
      Ord h → h ∈ τ → app j h = h →
      let Z := tailEmbFamily τ h κ lam
      (∀ n, n ∈ omega V → app (iterImageSeq j Z) (succ n) ⊆ app (iterImageSeq j Z) n) ∧
      (∀ t : V, ¬ (∀ n, n ∈ omega V → t ∈ app (iterImageSeq j Z) n)) ∧
      ((∃ t₀, t₀ ∈ Z) → ∀ n, n ∈ omega V →
        app (iterImageSeq j Z) (succ n) ≠ app (iterImageSeq j Z) n) := by
  letI := m.modelsZF.interface
  intro lam τ j κ h hl cτ hbsτ hlamτ ej cp hκlam hfixlam oh hhτ hfixh
  exact Bk.least_rBC_tail_preimage_core_empty hl cτ hbsτ hlamτ ej cp hκlam hfixlam oh hhτ hfixh

end Bk
