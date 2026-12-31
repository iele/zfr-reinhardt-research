import LeastRankBerkeleyPostP4

/-!
# End-to-End First-Order `ZF` P4(a) Band Cofinality & Mutual-Application Semigroup Chains

Built directly over `LeastRankBerkeleyPostP4.lean` (`[ZF V]` and `Bk.ModelsZFAxioms V`),
upgrading Wave 37 Gen-9/Gen-10 (`LW-37` / `LW-40` `Crack B6-3` Branch 1 & internal mutual
application) to **100% end-to-end first-order `ZF` theorems across all models of `ZF`**
(including externally nonstandard models with nonstandard `omega V`, zero `AC`, zero `DC`):

1. **`pushforward_intElementary_criticalAt` &
   `ModelsZFAxioms.pushforward_intElementary_criticalAt`:**
   In every first-order model of `ZF`, for `ClosedLimit τ`, `j : V_τ ≺ V_τ`, `Ord h` (`h ∈ τ`),
   and any internal elementary embedding `t ∈ V_τ` (`IntElementary (vRank h) t`) with
   `CriticalAt t c` (`c ∈ τ`):
   - `IntElementary (vRank (app j h)) (app j t)`,
   - `CriticalAt (app j t) (app j c)` (`crit(j(t)) = j(crit(t))`),
   - **First-order `ZF` left-distributivity**:
     `∀ x ∈ vRank h, app (app j t) (app j x) = app j (app t x)`.

2. **`least_rBC_p4a_strict_band_cofinal` &
   `ModelsZFAxioms.least_rBC_p4a_strict_band_cofinal`
   (First-Order `ZF` Theorem P4(a) Band Movement & Cofinality — `LW-37`/`LW-40` Branch 1):**
   Under `LeastRankBerkeley lam`, for any `ClosedLimit τ` (`betaStar lam ∈ τ ∧ lam ∈ τ`),
   `j : V_τ ≺ V_τ` with `CriticalAt j κ` (`κ ∈ lam`) and `app j lam = lam`, **every** ordinal
   `γ` in the half-open band `[κ, lam)` (`Ord γ`, `κ ⊆ γ`, `γ ∈ lam`) satisfies:
   - **`γ ∈ app j γ`** (strict upward movement across `[κ, lam)`, zero fixed ordinals),
   - `IsFun (iterCritSeq j γ) (omega V) lam`,
   - **`∀ m n ∈ omega V, m ∈ n → app (iterCritSeq j γ) m ∈ app (iterCritSeq j γ) n`**,
   - **`un (repl (omega V) (app (iterCritSeq j γ))) = lam`** (`sup_{n ∈ ω^V} j^n(γ) = λ_min`).

3. **`iter_pushforward_emb_chain` & `ModelsZFAxioms.iter_pushforward_emb_chain`:**
   Under `LeastRankBerkeley lam` (`app j lam = lam`, `app j h = h`), for any `t ∈ V_τ` with
   `IntElementary (vRank h) t` and `CriticalAt t c` (`κ ⊆ c`, `c ∈ lam`), the `omega V`-iterated
   mutual-application sequence `t_n := app (iterCritSeq j t) n` satisfies for all `n ∈ omega V`:
   - `IntElementary (vRank h) (app (iterCritSeq j t) n)` and
     `CriticalAt (app (iterCritSeq j t) n) (app (iterCritSeq j c) n)`,
   - `∀ m n ∈ omega V, m ≠ n → app (iterCritSeq j t) m ≠ app (iterCritSeq j t) n`,
   - `un (repl (omega V) (app (iterCritSeq j c))) = lam` (`sup_{n ∈ ω^V} crit(j^n(t)) = λ_min`).
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. First-Order `ZF` Mutual Application, Left-Distributivity, & Critical-Point Pushforward -/

/-- **First-Order `ZF` Theorem 1 (`pushforward_intElementary_criticalAt`):**
    Elementary `j : V_τ ≺ V_τ` pushes any internal elementary embedding `t : V_h ≺ V_h`
    with critical point `c ∈ τ` to `j(t) : V_{j(h)} ≺ V_{j(h)}` with critical point `j(c)`
    and left-distributive action `j(t)(j(x)) = j(t(x))` on `V_h`. -/
theorem pushforward_intElementary_criticalAt {τ j h t c : V}
    (cτ : ClosedLimit τ)
    (ej : Elementary (vRank τ) j)
    (oh : Ord h) (hhτ : h ∈ τ)
    (htM : t ∈ vRank τ)
    (htInt : IntElementary (vRank h) t)
    (hcp : CriticalAt t c) (hcτ : c ∈ τ) :
    IntElementary (vRank (app j h)) (app j t) ∧
    CriticalAt (app j t) (app j c) ∧
    (∀ x, x ∈ vRank h → app (app j t) (app j x) = app j (app t x)) := by
  have hM := trans_vRank cτ.ord
  have hVhM : vRank h ∈ vRank τ := vRank_mem_vRank cτ oh hhτ
  have hcM : c ∈ vRank τ := ord_mem_vRank cτ.ord hcτ
  have hjInt : IntElementary (vRank (app j h)) (app j t) := by
    have h1 := (ej.preserves_MP2 (MP.IntElementary_mp cτ) hVhM htM).mp htInt
    rwa [ej.vRank_map cτ oh hhτ] at h1
  have hjcp : CriticalAt (app j t) (app j c) :=
    (ej.preserves_MP2 (MP.CriticalAt_mp cτ) htM hcM).mp hcp
  refine ⟨hjInt, hjcp, fun x hx => ?_⟩
  have hxM : x ∈ vRank τ := hM _ hVhM x hx
  exact (ej.preserves_MT2 (MT.app_mt cτ) htM hxM).symm

/-! ## 2. First-Order `ZF` P4(a) Universal Strict Movement & Cofinality Across `[κ, λ_min)` -/

/-- **First-Order `ZF` Theorem 2 (`least_rBC_p4a_strict_band_cofinal`):**
    Under `LeastRankBerkeley lam` with `j : V_τ ≺ V_τ`, `CriticalAt j κ` (`κ ∈ lam`), and
    `app j lam = lam`, every ordinal `γ ∈ [κ, lam)` strictly moves (`γ ∈ app j γ`) and its
    `omega V`-orbit `iterCritSeq j γ` strictly increases and is cofinal in `lam`. -/
theorem least_rBC_p4a_strict_band_cofinal {lam τ j κ γ : V}
    (hl : LeastRankBerkeley lam)
    (cτ : ClosedLimit τ) (hbsτ : betaStar lam ∈ τ) (hlamτ : lam ∈ τ)
    (ej : Elementary (vRank τ) j) (cp : CriticalAt j κ) (hκlam : κ ∈ lam)
    (hfixlam : app j lam = lam)
    (oγ : Ord γ) (hκsub : κ ⊆ γ) (hγlam : γ ∈ lam) :
    γ ∈ app j γ ∧
    IsFun (iterCritSeq j γ) (omega V) lam ∧
    (∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
      app (iterCritSeq j γ) m ∈ app (iterCritSeq j γ) n) ∧
    un (repl (omega V) (app (iterCritSeq j γ))) = lam := by
  have dj : T₁ (app j) := by definable
  have olam : Ord lam := hl.1.1
  have hlamM : lam ∈ vRank τ := ord_mem_vRank cτ.ord hlamτ
  have hγτ : γ ∈ τ := cτ.ord.mem_trans hlamτ hγlam
  have hγM : γ ∈ vRank τ := ord_mem_vRank cτ.ord hγτ
  have hFloor := least_rBC_universal_floor_at_betaStar hl cτ hbsτ hlamτ ej cp hκlam
  -- 1. Strict upward movement `γ ∈ app j γ` across all `γ ∈ [κ, lam)`:
  have hMove : ∀ δ, Ord δ → κ ⊆ δ → δ ∈ lam → δ ∈ app j δ := by
    intro δ oδ hκδ hδlam
    have hδτ : δ ∈ τ := cτ.ord.mem_trans hlamτ hδlam
    have hδM : δ ∈ vRank τ := ord_mem_vRank cτ.ord hδτ
    have ojδ : Ord (app j δ) := (ej.preserves_MP1 (MP.Ord_mp cτ) hδM).mp oδ
    have hne : app j δ ≠ δ := by
      rcases (cp.1.subset_iff oδ).mp hκδ with hlt | rfl
      · exact hFloor.2 δ oδ hlt hδlam
      · exact cp.2.1
    rcases (oδ.subset_iff ojδ).mp (ej.ord_le_map cτ hδτ) with hlt | heq
    · exact hlt
    · exact False.elim (hne heq.symm)
  have hγMove : γ ∈ app j γ := hMove γ oγ hκsub hγlam
  -- 2. Inductive properties of `iterCritSeq j γ` on `omega V`:
  obtain ⟨_, _, _, hUnκ⟩ :=
    least_rBC_cofinality_omega_of_fixing hl cτ hbsτ hlamτ ej cp hκlam hfixlam
  have hκτ : κ ∈ τ := cτ.ord.mem_trans hlamτ hκlam
  have hCritProps := (iterCritSeq_props cτ ej cp hκτ).1
  have dProp : D₁ (fun n =>
      Ord (app (iterCritSeq j γ) n) ∧
      app (iterCritSeq j γ) n ∈ lam ∧
      app (iterCritSeq j κ) n ⊆ app (iterCritSeq j γ) n ∧
      app (iterCritSeq j γ) n ∈ app (iterCritSeq j γ) (succ n)) := by
    intro Γ n dn
    unfold iterCritSeq
    definable
  have hStage : ∀ n, n ∈ omega V →
      Ord (app (iterCritSeq j γ) n) ∧
      app (iterCritSeq j γ) n ∈ lam ∧
      app (iterCritSeq j κ) n ⊆ app (iterCritSeq j γ) n ∧
      app (iterCritSeq j γ) n ∈ app (iterCritSeq j γ) (succ n) := by
    refine omega_induction _ dProp ?_ ?_
    · unfold iterCritSeq
      rw [omegaRec_zero dj, omegaRec_zero dj, omegaRec_succ dj empty_mem_omega, omegaRec_zero dj]
      exact ⟨oγ, hγlam, hκsub, hγMove⟩
    · intro n hn ⟨on, hnlam, hsub_n, hstep_n⟩
      have hsnγ : app (iterCritSeq j γ) (succ n) = app j (app (iterCritSeq j γ) n) :=
        omegaRec_succ dj hn
      have hsnκ : app (iterCritSeq j κ) (succ n) = app j (app (iterCritSeq j κ) n) :=
        omegaRec_succ dj hn
      have hssnγ : app (iterCritSeq j γ) (succ (succ n)) =
          app j (app (iterCritSeq j γ) (succ n)) :=
        omegaRec_succ dj (succ_mem_omega hn)
      have hnτ : app (iterCritSeq j γ) n ∈ τ := cτ.ord.mem_trans hlamτ hnlam
      have hnM : app (iterCritSeq j γ) n ∈ vRank τ := ord_mem_vRank cτ.ord hnτ
      have hknM : app (iterCritSeq j κ) n ∈ vRank τ :=
        ord_mem_vRank cτ.ord (hCritProps n hn).2.1
      have osn : Ord (app (iterCritSeq j γ) (succ n)) := by
        rw [hsnγ]; exact (ej.preserves_MP1 (MP.Ord_mp cτ) hnM).mp on
      have hsnlam : app (iterCritSeq j γ) (succ n) ∈ lam := by
        rw [hsnγ]
        have h1 := (ej.mem_iff hnM hlamM).mp hnlam
        rwa [hfixlam] at h1
      have hsub_sn : app (iterCritSeq j κ) (succ n) ⊆ app (iterCritSeq j γ) (succ n) := by
        rw [hsnκ, hsnγ]
        have okn := (hCritProps n hn).1
        have oskn : Ord (app j (app (iterCritSeq j κ) n)) :=
          (ej.preserves_MP1 (MP.Ord_mp cτ) hknM).mp okn
        have osγn : Ord (app j (app (iterCritSeq j γ) n)) :=
          (ej.preserves_MP1 (MP.Ord_mp cτ) hnM).mp on
        rcases (okn.subset_iff on).mp hsub_n with hlt | heq
        · exact osγn.mem_subset ((ej.mem_iff hknM hnM).mp hlt)
        · rw [heq]; exact fun _ z => z
      have hsnM : app (iterCritSeq j γ) (succ n) ∈ vRank τ :=
        ord_mem_vRank cτ.ord (cτ.ord.mem_trans hlamτ hsnlam)
      have hstep_sn : app (iterCritSeq j γ) (succ n) ∈ app (iterCritSeq j γ) (succ (succ n)) := by
        rw [hsnγ, hssnγ]
        exact (ej.mem_iff hnM hsnM).mp hstep_n
      exact ⟨osn, hsnlam, hsub_sn, hstep_sn⟩
  -- 3. `IsFun`, strict monotonicity, and cofinality `un (repl ω ...) = lam`:
  have hFun : IsFun (iterCritSeq j γ) (omega V) lam := by
    refine ⟨?_, fun n hn => (hStage n hn).2.1⟩
    unfold iterCritSeq omegaRec recGraph
    apply ext; intro z
    rw [mem_graph (by definable), mem_graph (by definable)]
    exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph (by definable) hx]
  have hMono : ∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
      app (iterCritSeq j γ) m ∈ app (iterCritSeq j γ) n := by
    intro m n hm hn hmn
    revert hmn
    refine omega_induction
      (fun k => m ∈ k → app (iterCritSeq j γ) m ∈ app (iterCritSeq j γ) k)
      (by unfold iterCritSeq; definable) ?_ ?_ n hn
    · intro h; exact (not_mem_empty m h).elim
    · intro k hk ih hmsk
      rcases mem_succ.mp hmsk with hmk | rfl
      · exact (hStage (succ k) (succ_mem_omega hk)).1.mem_trans (hStage k hk).2.2.2 (ih hmk)
      · exact (hStage m hm).2.2.2
  have hCof : un (repl (omega V) (app (iterCritSeq j γ))) = lam := by
    have dseqγ : T₁ (app (iterCritSeq j γ)) := by definable
    have dseqκ : T₁ (app (iterCritSeq j κ)) := by definable
    apply ext; intro x
    rw [mem_un]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨n, hn, rfl⟩ := (mem_repl dseqγ).mp hy
      exact olam.mem_trans (hStage n hn).2.1 hxy
    · intro hxlam
      rw [← hUnκ] at hxlam
      obtain ⟨y, hy, hxy⟩ := mem_un.mp hxlam
      obtain ⟨n, hn, rfl⟩ := (mem_repl dseqκ).mp hy
      exact ⟨app (iterCritSeq j γ) n, (mem_repl dseqγ).mpr ⟨n, hn, rfl⟩,
        (hStage n hn).2.2.1 x hxy⟩
  exact ⟨hγMove, hFun, hMono, hCof⟩

/-! ## 3. First-Order `ZF` Iterated Mutual-Application Embedding Chain `t_n = j^n(t)` -/

/-- **First-Order `ZF` Theorem 3 (`iter_pushforward_emb_chain`):**
    Iterated mutual application `t_n := app (iterCritSeq j t) n` produces an `omega V`-indexed
    family of pairwise-distinct internal elementary embeddings on `V_h` whose critical points
    `c_n := app (iterCritSeq j c) n` strictly increase and are cofinal in `lam`. -/
theorem iter_pushforward_emb_chain {lam τ j κ h t c : V}
    (hl : LeastRankBerkeley lam)
    (cτ : ClosedLimit τ) (hbsτ : betaStar lam ∈ τ) (hlamτ : lam ∈ τ)
    (ej : Elementary (vRank τ) j) (cp : CriticalAt j κ) (hκlam : κ ∈ lam)
    (hfixlam : app j lam = lam)
    (oh : Ord h) (hhτ : h ∈ τ) (hfixh : app j h = h)
    (htM : t ∈ vRank τ) (htInt : IntElementary (vRank h) t)
    (hcp : CriticalAt t c) (hκsub : κ ⊆ c) (hclam : c ∈ lam) :
    (∀ n, n ∈ omega V →
      IntElementary (vRank h) (app (iterCritSeq j t) n) ∧
      CriticalAt (app (iterCritSeq j t) n) (app (iterCritSeq j c) n)) ∧
    (∀ m n, m ∈ omega V → n ∈ omega V → m ≠ n →
      app (iterCritSeq j t) m ≠ app (iterCritSeq j t) n) ∧
    un (repl (omega V) (app (iterCritSeq j c))) = lam := by
  have dj : T₁ (app j) := by definable
  obtain ⟨_, hFunC, hMonoC, hCofC⟩ :=
    least_rBC_p4a_strict_band_cofinal hl cτ hbsτ hlamτ ej cp hκlam hfixlam hcp.1 hκsub hclam
  have dChain : D₁ (fun n =>
      app (iterCritSeq j t) n ∈ vRank τ ∧
      IntElementary (vRank h) (app (iterCritSeq j t) n) ∧
      CriticalAt (app (iterCritSeq j t) n) (app (iterCritSeq j c) n)) := by
    intro Γ n dn
    unfold iterCritSeq
    refine .and (.mem (app_df (omegaRec_df (.par t) (app_df (.par j) DT.last)) dn) (.par (vRank τ)))
      (.and (IntElementary_df (.par (vRank h))
          (app_df (omegaRec_df (.par t) (app_df (.par j) DT.last)) dn))
        (CriticalAt_df
          (app_df (omegaRec_df (.par t) (app_df (.par j) DT.last)) dn)
          (app_df (omegaRec_df (.par c) (app_df (.par j) DT.last)) dn)))
  have hChain : ∀ n, n ∈ omega V →
      app (iterCritSeq j t) n ∈ vRank τ ∧
      IntElementary (vRank h) (app (iterCritSeq j t) n) ∧
      CriticalAt (app (iterCritSeq j t) n) (app (iterCritSeq j c) n) := by
    refine omega_induction _ dChain ?_ ?_
    · unfold iterCritSeq
      rw [omegaRec_zero dj, omegaRec_zero dj]
      exact ⟨htM, htInt, hcp⟩
    · intro n hn ⟨htnM, htnInt, hcpn⟩
      have hsnt : app (iterCritSeq j t) (succ n) = app j (app (iterCritSeq j t) n) :=
        omegaRec_succ dj hn
      have hsnc : app (iterCritSeq j c) (succ n) = app j (app (iterCritSeq j c) n) :=
        omegaRec_succ dj hn
      have hcnτ : app (iterCritSeq j c) n ∈ τ :=
        cτ.ord.mem_trans hlamτ (hFunC.app hn)
      obtain ⟨hjInt, hjcp, _⟩ :=
        pushforward_intElementary_criticalAt cτ ej oh hhτ htnM htnInt hcpn hcnτ
      rw [hfixh] at hjInt
      rw [hsnt, hsnc]
      exact ⟨ej.1.app htnM, hjInt, hjcp⟩
  refine ⟨fun n hn => ⟨(hChain n hn).2.1, (hChain n hn).2.2⟩, ?_, hCofC⟩
  intro m n hm hn hne heqT
  have hcpm := (hChain m hm).2.2
  have hcpn := (hChain n hn).2.2
  rw [heqT] at hcpm
  have heqC : app (iterCritSeq j c) m = app (iterCritSeq j c) n :=
    criticalAt_unique hcpm hcpn
  rcases (ord_of_mem_omega hm).trichotomy (ord_of_mem_omega hn) with hlt | heq | hgt
  · have hltC := hMonoC m n hm hn hlt
    rw [heqC] at hltC
    exact mem_not_self _ hltC
  · exact hne heq
  · have hgtC := hMonoC n m hn hm hgt
    rw [← heqC] at hgtC
    exact mem_not_self _ hgtC

end

/-! ## 4. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.pushforward_intElementary_criticalAt {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ τ j h t c : V, ClosedLimit τ → Elementary (vRank τ) j →
      Ord h → h ∈ τ → t ∈ vRank τ → IntElementary (vRank h) t →
      CriticalAt t c → c ∈ τ →
      IntElementary (vRank (app j h)) (app j t) ∧
      CriticalAt (app j t) (app j c) ∧
      (∀ x, x ∈ vRank h → app (app j t) (app j x) = app j (app t x)) := by
  letI := m.modelsZF.interface
  intro τ j h t c cτ ej oh hhτ htM htInt hcp hcτ
  exact Bk.pushforward_intElementary_criticalAt cτ ej oh hhτ htM htInt hcp hcτ

theorem ModelsZFAxioms.least_rBC_p4a_strict_band_cofinal {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam τ j κ γ : V, LeastRankBerkeley lam →
      ClosedLimit τ → betaStar lam ∈ τ → lam ∈ τ →
      Elementary (vRank τ) j → CriticalAt j κ → κ ∈ lam → app j lam = lam →
      Ord γ → κ ⊆ γ → γ ∈ lam →
      γ ∈ app j γ ∧
      IsFun (iterCritSeq j γ) (omega V) lam ∧
      (∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
        app (iterCritSeq j γ) m ∈ app (iterCritSeq j γ) n) ∧
      un (repl (omega V) (app (iterCritSeq j γ))) = lam := by
  letI := m.modelsZF.interface
  intro lam τ j κ γ hl cτ hbsτ hlamτ ej cp hκlam hfixlam oγ hκsub hγlam
  exact Bk.least_rBC_p4a_strict_band_cofinal hl cτ hbsτ hlamτ ej cp hκlam hfixlam oγ hκsub hγlam

theorem ModelsZFAxioms.iter_pushforward_emb_chain {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ lam τ j κ h t c : V, LeastRankBerkeley lam →
      ClosedLimit τ → betaStar lam ∈ τ → lam ∈ τ →
      Elementary (vRank τ) j → CriticalAt j κ → κ ∈ lam → app j lam = lam →
      Ord h → h ∈ τ → app j h = h →
      t ∈ vRank τ → IntElementary (vRank h) t →
      CriticalAt t c → κ ⊆ c → c ∈ lam →
      (∀ n, n ∈ omega V →
        IntElementary (vRank h) (app (iterCritSeq j t) n) ∧
        CriticalAt (app (iterCritSeq j t) n) (app (iterCritSeq j c) n)) ∧
      (∀ m n, m ∈ omega V → n ∈ omega V → m ≠ n →
        app (iterCritSeq j t) m ≠ app (iterCritSeq j t) n) ∧
      un (repl (omega V) (app (iterCritSeq j c))) = lam := by
  letI := m.modelsZF.interface
  intro lam τ j κ h t c hl cτ hbsτ hlamτ ej cp hκlam hfixlam oh hhτ hfixh htM htInt hcp hκsub hclam
  exact Bk.iter_pushforward_emb_chain
    hl cτ hbsτ hlamτ ej cp hκlam hfixlam oh hhτ hfixh htM htInt hcp hκsub hclam

end Bk
