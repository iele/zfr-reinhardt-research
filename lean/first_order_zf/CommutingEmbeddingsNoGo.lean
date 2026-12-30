import CoarseBerkeleyNoGo

/-!
# End-to-End First-Order ZF Formalization of the Commuting / Fixed-Embedding No-Go Theorems (Wave 6A)

Built directly on top of `CoarseBerkeley4B1.lean` and `TwoMaps.lean` (zero additional axioms,
zero `sorry`, `-DwarningAsError=true`, `leanchecker --fresh` verified).

Main theorems proved directly in `[ZF V]` and lifted to every first-order model
`m : ModelsZFAxioms V` of `ZF`:

1. **Theorem 6A-1** (`no_lower_crit_fixing_embedding` &
   `ModelsZFAxioms.no_lower_crit_fixing_embedding`):
   For any `ClosedLimit ζ`, if `j, k : V_ζ ≺ V_ζ` are elementary embeddings with
   `crit(k) = c < crit(j) = δ < ζ` and `k` fixes the bounded restriction `j ↾ V_α` for ANY
   ordinal `α ∈ ζ` with `succ (app j δ) ⊆ α` (i.e. `α ≥ j(δ) + 1`), then `False`.
   (Directly invokes `Bk.build_series`, `Bk.TwinSeries.fixes_move`, and `Bk.row_min` without
   any `WeakProto` hypothesis.)

2. **Corollary 6A-1a (No Mutual Self-Fixing)** (`no_mutually_fixing_embeddings`,
   `no_mutually_fixing_embeddings_global`, `ModelsZFAxioms.no_mutually_fixing_embeddings`,
   `ModelsZFAxioms.no_mutually_fixing_embeddings_global`):
   NO two nontrivial elementary embeddings `j, k : V_ζ ≺ V_ζ` (`ClosedLimit ζ`) can mutually
   fix each other's bounded restrictions (`k(j ↾ V_α) = j ↾ V_α` for `α ≥ j(crit(j)) + 1` and
   `j(k ↾ V_β) = k ↾ V_β` for `β ≥ k(crit(k)) + 1`), nor satisfy `FixesEmbedding ζ k j ∧
   FixesEmbedding ζ j k`.

3. **Corollary 6A-1b (Critical-Point Dominance Over All Iterates & `λ(j)`)**
   (`crit_gt_iterates_when_fixing`, `crit_gt_sup_iterates_when_fixing`,
   `ModelsZFAxioms.crit_gt_iterates_when_fixing`, `ModelsZFAxioms.crit_gt_sup_iterates_when_fixing`,
   `ModelsZFAxioms.no_fixing_embedding_at_sup`):
   If `j, k : V_ζ ≺ V_ζ` (`ClosedLimit ζ`) satisfy `FixesEmbedding ζ k j` (the exact set-sized
   predicate-fixing condition `k^+(j) = j`: `∀ α ∈ ζ, k(j ↾ V_α) = j ↾ V_{k(α)}`), then
   `j^n(crit(j)) < crit(k)` for EVERY `n ∈ ω` (even nonstandard `n` in nonstandard models of `ZF`),
   and strictly `sup_{n ∈ ω} j^n(crit(j)) < crit(k)`. In particular, when `ζ = sup_{n ∈ ω} j^n(δ)`
   (e.g. `I3` level `V_λ`), NO nontrivial `k : V_ζ ≺ V_ζ` can satisfy `FixesEmbedding ζ k j`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. Bounded restrictions, composition, `FixesEmbedding`, and `applyEmb2` -/

/-- The bounded restriction `j ↾ V_α` of a map `j` to `vRank α`. -/
def restrictV (j α : V) : V :=
  graph (vRank α) (app j)

/-- Composition of two maps on a domain `M`. -/
def compM (M f g : V) : V :=
  graph M (fun x => app f (app g x))

/-- Restriction of a map `g` to a set `A` (internalizable as `MT2`). -/
def resMap (A g : V) : V :=
  graph A (app g)

/-- Composition of two maps `g₁, g₂` on a set `A` (internalizable as `MT3`). -/
def compGraph (A g₁ g₂ : V) : V :=
  graph A (fun x => app g₁ (app g₂ x))

/-- The exact set-sized predicate-fixing condition `k^+(j) = j` on `V_ζ`:
for every ordinal `α < ζ`, `k(j ↾ V_α) = j ↾ V_{k(α)}`. -/
def FixesEmbedding (ζ k j : V) : Prop :=
  ∀ α, Ord α → α ∈ ζ → app k (restrictV j α) = restrictV j (app k α)

/-- Left-application `j^+(f) = ⋃_{α < ζ} j(f ↾ V_α)` of `j` to a map `f` on `V_ζ`. -/
def applyEmb2 (ζ j f : V) : V :=
  un (repl ζ (fun α => app j (restrictV f α)))

/-- The internal `ω`-sequence of critical-point iterates `n ↦ j^n(δ)`. -/
def iterCritSeq (j δ : V) : V :=
  omegaRec δ (app j)

/-- The supremum `λ(j) = sup_{n ∈ ω} j^n(δ)` of the critical sequence of `j`. -/
def critSup (j δ : V) : V :=
  un (repl (omega V) (app (iterCritSeq j δ)))

/-- Double trace `trace (f ∘ f) h y` expressed directly in terms of `f`. -/
def dblTrace (f h y : V) : V :=
  sep (pow h) (fun A => y ∈ app f (app f A))

/-- The finite-rank union of all objects queried by `Landing h j`, definable inside `vRank ζ`
purely from `h`. -/
def landingDomain (h : V) : V :=
  bin (bin (bin (bin (succ h) (up ∅ ∅)) (pow h)) (bin (funcs h h) (pow (pow h))))
    (bin (funcs (omega V) (pow (pow h))) (testMaps h))

section Definability
variable {Γ : Ctx V} {ζ j k f g M α δ : Γ.I → V}

theorem restrictV_df (dj : DT Γ j) (dα : DT Γ α) :
    DT Γ (fun i => restrictV (j i) (α i)) := by
  unfold restrictV; definable

theorem compM_df (dM : DT Γ M) (df : DT Γ f) (dg : DT Γ g) :
    DT Γ (fun i => compM (M i) (f i) (g i)) := by
  unfold compM; definable

theorem applyEmb2_df (dζ : DT Γ ζ) (dj : DT Γ j) (df : DT Γ f) :
    DT Γ (fun i => applyEmb2 (ζ i) (j i) (f i)) := by
  unfold applyEmb2 restrictV; definable

theorem FixesEmbedding_df (dζ : DT Γ ζ) (dk : DT Γ k) (dj : DT Γ j) :
    DP Γ (fun i => FixesEmbedding (ζ i) (k i) (j i)) := by
  unfold FixesEmbedding restrictV; definable

theorem CriticalAt_df (dj : DT Γ j) (dδ : DT Γ δ) :
    DP Γ (fun i => CriticalAt (j i) (δ i)) := by
  unfold CriticalAt; definable

end Definability

theorem app_restrictV {j α x : V} (hx : x ∈ vRank α) :
    app (restrictV j α) x = app j x :=
  app_graph (by definable) hx

theorem app_compM {M f g x : V} (hx : x ∈ M) :
    app (compM M f g) x = app f (app g x) :=
  app_graph (by definable) hx

theorem app_resMap {A g x : V} (hx : x ∈ A) :
    app (resMap A g) x = app g x :=
  app_graph (by definable) hx

theorem app_compGraph {A g₁ g₂ x : V} (hx : x ∈ A) :
    app (compGraph A g₁ g₂) x = app g₁ (app g₂ x) :=
  app_graph (by definable) hx

theorem CriticalAt.unique {f c₁ c₂ : V} (h₁ : CriticalAt f c₁) (h₂ : CriticalAt f c₂) :
    c₁ = c₂ := by
  rcases h₁.1.trichotomy h₂.1 with hlt | heq | hgt
  · exact (h₁.2.1 (h₂.2.2 c₁ hlt)).elim
  · exact heq
  · exact (h₂.2.1 (h₁.2.2 c₂ hgt)).elim

theorem Elementary.comp {M f g : V} (ef : Elementary M f) (eg : Elementary M g) :
    Elementary M (compM M f g) := by
  refine ⟨isFun_graph (by definable) (fun x hx => ef.1.app (eg.1.app hx)), ?_⟩
  intro ι φ v hv
  have hv_eq : (fun i => app (compM M f g) (v i)) = (fun i => app f (app g (v i))) :=
    funext fun i => app_compM (hv i)
  rw [hv_eq]
  exact (eg.2 φ v hv).trans (ef.2 φ (fun i => app g (v i)) (fun i => eg.1.app (hv i)))

theorem row_mem_or_empty {h s : V} (oh : Ord h) (ls : ListAt h s) :
    row h s ∈ h ∨ row h s = ∅ := by
  rw [row_eq oh ls]
  let a := rowMoves h (localRecord (succ h)) s
  have sub : a ⊆ h := fun _ hy => (mem_rowMoves.mp hy).1
  by_cases hne : a = ∅
  · right
    change first a = ∅
    rw [hne]
    unfold first desc
    rw [dif_neg]
    rintro ⟨y, hy⟩
    exact not_mem_empty y ((hy y).mpr rfl).1
  · left
    obtain ⟨z, hz, hmin⟩ := oh.minimal sub hne
    have eq : first a = z :=
      desc_eq (p := fun y => y ∈ a ∧ ∀ u, u ∈ a → y ⊆ u) ⟨hz, hmin⟩
        (fun y hy => ext fun u => ⟨hy.2 z hz u, hmin y hy.1 u⟩)
    rw [eq]
    exact sub z hz

theorem landing_of_agree_on_domain {h f g : V} (oh : Ord h)
    (hag : ∀ x, x ∈ landingDomain h → app f x = app g x) (hf : Landing h f) :
    Landing h g := by
  have h0 : app f ∅ = app g ∅ :=
    hag ∅ (mem_bin.mpr (.inl (mem_bin.mpr (.inl (mem_bin.mpr (.inl (mem_bin.mpr (.inr (mem_up.mpr (.inl rfl))))))))))
  have h1 : app f h = app g h :=
    hag h (mem_bin.mpr (.inl (mem_bin.mpr (.inl (mem_bin.mpr (.inl (mem_bin.mpr (.inl (self_mem_succ h)))))))))
  have hx_eq : ∀ x, x ∈ h → app f x = app g x := fun x hx =>
    hag x (mem_bin.mpr (.inl (mem_bin.mpr (.inl (mem_bin.mpr (.inl (mem_bin.mpr (.inl (mem_succ.mpr (.inl hx))))))))))
  have hA_eq : ∀ A, A ⊆ h → app f A = app g A := fun A hA =>
    hag A (mem_bin.mpr (.inl (mem_bin.mpr (.inl (mem_bin.mpr (.inr (mem_pow.mpr hA)))))))
  have hfn_eq : ∀ u, IsFun u h h → app f u = app g u := fun u hu =>
    hag u (mem_bin.mpr (.inl (mem_bin.mpr (.inr (mem_bin.mpr (.inl (mem_funcs.mpr hu)))))))
  have hpp_eq : ∀ D, D ∈ pow (pow h) → app f D = app g D := fun D hD =>
    hag D (mem_bin.mpr (.inl (mem_bin.mpr (.inr (mem_bin.mpr (.inr hD))))))
  have hls_eq : ∀ s, ListAt h s → app f s = app g s := fun s hs =>
    hag s (mem_bin.mpr (.inr (mem_bin.mpr (.inl (mem_funcs.mpr hs)))))
  have htm_eq : ∀ t, t ∈ testMaps h → app f t = app g t := fun t ht =>
    hag t (mem_bin.mpr (.inr (mem_bin.mpr (.inr ht))))
  refine ⟨h1 ▸ hf.1, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨h1 ▸ hf.2.1.1, ?_, ?_, ?_, ?_⟩
    · intro A B hA hB
      have hcap : cap A B ⊆ h := fun z hz => hA z (mem_cap.mp hz).1
      rw [← hA_eq _ hcap, ← hA_eq _ hA, ← hA_eq _ hB]; exact hf.2.1.2.1 A B hA hB
    · intro A hA
      have hdif : diff h A ⊆ h := fun z hz => (mem_diff.mp hz).1
      rw [← hA_eq _ hdif, ← h1, ← hA_eq _ hA]; exact hf.2.1.2.2.1 A hA
    · intro u hu
      rw [← hfn_eq _ hu, ← h1]; exact hf.2.1.2.2.2.1 u hu
    · intro u v hu hv
      have hless : less h u v ⊆ h := fun z hz => ((mem_sep (by definable)).mp hz).1
      rw [← hA_eq _ hless, ← h1, ← hfn_eq _ hu, ← hfn_eq _ hv]; exact hf.2.1.2.2.2.2 u v hu hv
  · intro x hx; rw [← hx_eq x hx, ← h1]; exact hf.2.2.1 x hx
  · intro x hx y hy hxy; rw [← hx_eq x hx, ← hx_eq y hy]; exact hf.2.2.2.1 x hx y hy hxy
  · refine ⟨fun D hD => ?_, fun s ls => ?_⟩
    · rw [← hpp_eq D (KW_sub h h D hD), ← h1]; exact hf.2.2.2.2.1.1 D hD
    · obtain ⟨hL, hV, hR⟩ := hf.2.2.2.2.1.2 s ls
      rw [← h1, ← hls_eq s ls]
      refine ⟨hL, fun n hn => ?_, ?_⟩
      · rw [← hpp_eq (app s n) (ls.app hn)]; exact hV n hn
      · rcases row_mem_or_empty oh ls with hrh | hr0
        · rw [← hx_eq _ hrh]; exact hR
        · rw [hr0, ← h0, ← hr0]; exact hR
  · intro t ht lg
    obtain ⟨hG, hM, hE⟩ := hf.2.2.2.2.2 t ht lg
    rw [← h1, ← htm_eq t ht]
    refine ⟨hG, ?_, fun x hx => ?_⟩
    · rw [← hA_eq (movedSet t h) (movedSet_sub t h)]; exact hM
    · rw [← hx_eq (app t x) (lg.1 x hx).1, ← hx_eq x hx]; exact hE x hx

/-! ## 2. `MT` / `MP` internalizability helpers over `vRank ζ` (`ClosedLimit ζ`) -/

section InternalHelpers
variable {ζ : V} (cζ : ClosedLimit ζ)
include cζ

theorem MP.CriticalAt_mp : MP2 (vRank ζ) (CriticalAt (V := V)) := by
  intro Γ f c df dc
  exact .and (MP.Ord_mp cζ dc)
    (.and (MT.ne (MT.app_mt cζ df dc) dc)
      (MP.ball (trans_vRank cζ.ord) dc (.eq (MT.app_mt cζ df.old .last) .last)))

theorem MT.resMap_mt : MT2 (vRank ζ) (resMap (V := V)) := by
  intro Γ A g dA dg
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ.more (fun j =>
      (∀ z, z ∈ j.2 → ∃ x, x ∈ A j.1 ∧ z = op x (app (g j.1) x)) ∧
      (∀ x, x ∈ A j.1 → op x (app (g j.1) x) ∈ j.2)) :=
    .and
      (MP.ball hM .last
        (MP.bex hM dA.old.old
          (.eq MT.last.old (MT.op_mt cζ .last (MT.app_mt cζ dg.old.old.old .last)))))
      (MP.ball hM dA.old
        (.mem (MT.op_mt cζ .last (MT.app_mt cζ dg.old.old .last)) MT.last.old))
  refine MT.unique (p := fun i w =>
      (∀ z, z ∈ w → ∃ x, x ∈ A i ∧ z = op x (app (g i) x)) ∧
      (∀ x, x ∈ A i → op x (app (g i) x) ∈ w)) dP ?_
  intro i hi
  have hAM := dA.inM hi
  have hgM := dg.inM hi
  let B := bin (un (un (g i))) (up ∅ ∅)
  have hBM : B ∈ vRank ζ :=
    cζ.bin_mem (cζ.un_mem (cζ.un_mem hgM)) (cζ.up_mem cζ.empty_mem cζ.empty_mem)
  have hfun : IsFun (resMap (A i) (g i)) (A i) B := by
    refine isFun_graph (by definable) (fun x _ => ?_)
    by_cases hex : ∃ v, ∀ t, op x t ∈ g i ↔ t = v
    · have hveq : app (g i) x = Classical.choose hex := by unfold app desc; rw [dif_pos hex]
      have hop : op x (app (g i) x) ∈ g i := by
        rw [hveq]; exact (Classical.choose_spec hex _).mpr rfl
      exact mem_bin.mpr (.inl (mem_un.mpr ⟨up x (app (g i) x),
        mem_un.mpr ⟨op x (app (g i) x), hop, mem_up.mpr (.inr rfl)⟩, mem_up.mpr (.inr rfl)⟩))
    · have h0 : app (g i) x = ∅ := by unfold app desc; rw [dif_neg hex]
      rw [h0]; exact mem_bin.mpr (.inr (mem_up.mpr (.inl rfl)))
  have hresM : resMap (A i) (g i) ∈ vRank ζ :=
    hM _ (cζ.funcs_mem hAM hBM) _ (mem_funcs.mpr hfun)
  refine ⟨hresM, fun w _ => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    apply ext; intro z; unfold resMap; rw [mem_graph (by definable)]
    exact ⟨h1 z, fun ⟨x, hx, e⟩ => e ▸ h2 x hx⟩
  · rintro rfl
    refine ⟨fun z hz => (mem_graph (by definable)).mp hz,
      fun x hx => (mem_graph (by definable)).mpr ⟨x, hx, rfl⟩⟩

theorem MT.compGraph_mt : MT3 (vRank ζ) (compGraph (V := V)) := by
  intro Γ A g₁ g₂ dA dg₁ dg₂
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ.more (fun j =>
      (∀ z, z ∈ j.2 → ∃ x, x ∈ A j.1 ∧ z = op x (app (g₁ j.1) (app (g₂ j.1) x))) ∧
      (∀ x, x ∈ A j.1 → op x (app (g₁ j.1) (app (g₂ j.1) x)) ∈ j.2)) :=
    .and
      (MP.ball hM .last
        (MP.bex hM dA.old.old
          (.eq MT.last.old (MT.op_mt cζ .last
            (MT.app_mt cζ dg₁.old.old.old (MT.app_mt cζ dg₂.old.old.old .last))))))
      (MP.ball hM dA.old
        (.mem (MT.op_mt cζ .last
          (MT.app_mt cζ dg₁.old.old (MT.app_mt cζ dg₂.old.old .last))) MT.last.old))
  refine MT.unique (p := fun i w =>
      (∀ z, z ∈ w → ∃ x, x ∈ A i ∧ z = op x (app (g₁ i) (app (g₂ i) x))) ∧
      (∀ x, x ∈ A i → op x (app (g₁ i) (app (g₂ i) x)) ∈ w)) dP ?_
  intro i hi
  have hAM := dA.inM hi
  have hg₁M := dg₁.inM hi
  let B := bin (un (un (g₁ i))) (up ∅ ∅)
  have hBM : B ∈ vRank ζ :=
    cζ.bin_mem (cζ.un_mem (cζ.un_mem hg₁M)) (cζ.up_mem cζ.empty_mem cζ.empty_mem)
  have hfun : IsFun (compGraph (A i) (g₁ i) (g₂ i)) (A i) B := by
    refine isFun_graph (by definable) (fun x _ => ?_)
    let y := app (g₂ i) x
    by_cases hex : ∃ v, ∀ t, op y t ∈ g₁ i ↔ t = v
    · have hveq : app (g₁ i) y = Classical.choose hex := by unfold app desc; rw [dif_pos hex]
      have hop : op y (app (g₁ i) y) ∈ g₁ i := by
        rw [hveq]; exact (Classical.choose_spec hex _).mpr rfl
      exact mem_bin.mpr (.inl (mem_un.mpr ⟨up y (app (g₁ i) y),
        mem_un.mpr ⟨op y (app (g₁ i) y), hop, mem_up.mpr (.inr rfl)⟩, mem_up.mpr (.inr rfl)⟩))
    · have h0 : app (g₁ i) y = ∅ := by unfold app desc; rw [dif_neg hex]
      rw [h0]; exact mem_bin.mpr (.inr (mem_up.mpr (.inl rfl)))
  have hcgM : compGraph (A i) (g₁ i) (g₂ i) ∈ vRank ζ :=
    hM _ (cζ.funcs_mem hAM hBM) _ (mem_funcs.mpr hfun)
  refine ⟨hcgM, fun w _ => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    apply ext; intro z; unfold compGraph; rw [mem_graph (by definable)]
    exact ⟨h1 z, fun ⟨x, hx, e⟩ => e ▸ h2 x hx⟩
  · rintro rfl
    refine ⟨fun z hz => (mem_graph (by definable)).mp hz,
      fun x hx => (mem_graph (by definable)).mpr ⟨x, hx, rfl⟩⟩

theorem MT.dblTrace_mt : MT3 (vRank ζ) (dblTrace (V := V)) := by
  intro Γ f h y df dh dy
  unfold dblTrace
  exact MT.sep_mt cζ (MT.pow_mt cζ dh)
    (.mem dy.old (MT.app_mt cζ df.old (MT.app_mt cζ df.old .last)))
    (fun _ => by definable)

theorem landingDomain_mem_vRank {h : V} (hh : h ∈ vRank ζ) :
    landingDomain h ∈ vRank ζ := by
  unfold landingDomain testMaps
  exact cζ.bin_mem
    (cζ.bin_mem
      (cζ.bin_mem (cζ.bin_mem (cζ.succ_mem hh) (cζ.up_mem cζ.empty_mem cζ.empty_mem)) (cζ.pow_mem hh))
      (cζ.bin_mem (cζ.funcs_mem hh hh) (cζ.pow_mem (cζ.pow_mem hh))))
    (cζ.bin_mem (cζ.funcs_mem cζ.omega_vRank (cζ.pow_mem (cζ.pow_mem hh)))
      (cζ.funcs_mem (cζ.arena_mem (cζ.succ_mem hh)) (cζ.arena_mem (cζ.succ_mem hh))))

theorem Elementary.landingDomain_map {j h : V} (ej : Elementary (vRank ζ) j)
    (hh : h ∈ vRank ζ) : app j (landingDomain h) = landingDomain (app j h) := by
  have hsh := cζ.succ_mem hh
  have he0 := cζ.up_mem cζ.empty_mem cζ.empty_mem
  have hp1 := cζ.pow_mem hh
  have hp2 := cζ.pow_mem hp1
  have hfn := cζ.funcs_mem hh hh
  have hls := cζ.funcs_mem cζ.omega_vRank hp2
  have htm : testMaps h ∈ vRank ζ :=
    cζ.funcs_mem (cζ.arena_mem hsh) (cζ.arena_mem hsh)
  have hA := cζ.bin_mem hsh he0
  have hB := cζ.bin_mem hA hp1
  have hC := cζ.bin_mem hfn hp2
  have hD := cζ.bin_mem hB hC
  have hE := cζ.bin_mem hls htm
  unfold landingDomain
  rw [ej.preserves_MT2 (MT.bin_mt cζ) hD hE,
    ej.preserves_MT2 (MT.bin_mt cζ) hB hC,
    ej.preserves_MT2 (MT.bin_mt cζ) hA hp1,
    ej.preserves_MT2 (MT.bin_mt cζ) hsh he0,
    ej.preserves_MT1 (MT.succ_mt cζ) hh,
    ej.preserves_MT2 (MT.up_mt cζ) cζ.empty_mem cζ.empty_mem,
    ej.preserves_MT0 (MT.empty_mt cζ),
    ej.preserves_MT1 (MT.pow_mt cζ) hh,
    ej.preserves_MT2 (MT.bin_mt cζ) hfn hp2,
    ej.preserves_MT2 (MT.funcs_mt cζ) hh hh,
    ej.preserves_MT1 (MT.pow_mt cζ) hp1,
    ej.preserves_MT1 (MT.pow_mt cζ) hh,
    ej.preserves_MT2 (MT.bin_mt cζ) hls htm,
    ej.preserves_MT2 (MT.funcs_mt cζ) cζ.omega_vRank hp2,
    ej.preserves_MT0 (MT.omega_mt cζ),
    ej.preserves_MT1 (MT.pow_mt cζ) hp1,
    ej.preserves_MT1 (MT.pow_mt cζ) hh,
    ej.preserves_MT1 (MT.testMaps_mt cζ) hh]

theorem Elementary.thin_crit {j δ : V} (ej : Elementary (vRank ζ) j)
    (cp : CriticalAt j δ) (hδ : δ ∈ ζ) : Thin δ := by
  intro a ha s hs g hg
  have oa := cp.1.mem ha
  have ha1 : succ a ∈ δ := ej.crit_limit cζ cp hδ a ha
  have ha2 : succ (succ a) ∈ δ := ej.crit_limit cζ cp hδ (succ a) ha1
  have ha_sub : a ⊆ vRank a := fun x hx => ord_mem_vRank oa hx
  have hpow1 : pow a ⊆ vRank (succ a) := by
    rw [vRank_succ oa]
    exact fun x hx => mem_pow.mpr (fun u hu => ha_sub u (mem_pow.mp hx u hu))
  have hpow2 : pow (pow a) ⊆ vRank (succ (succ a)) := by
    rw [vRank_succ oa.succ]
    exact fun x hx => mem_pow.mpr (fun u hu => hpow1 u (mem_pow.mp hx u hu))
  have hs_sub : s ⊆ vRank (succ (succ a)) := fun x hx => hpow2 x (hs x hx)
  have hlt : δ ∈ δ := ej.crit_gt_surj_ord cζ cp hδ oa.succ.succ ha2 hs_sub cp.1 hg
  exact mem_not_self δ hlt

theorem Elementary.ord_le_map {j α : V} (ej : Elementary (vRank ζ) j)
    (hα : α ∈ ζ) : α ⊆ app j α := by
  refine cζ.ord.induction (fun u => u ⊆ app j u) (by definable) ?_ α hα
  intro u hu ih x hx
  have huM := ord_mem_vRank cζ.ord hu
  have hxM := ord_mem_vRank cζ.ord (cζ.ord.mem_trans hu hx)
  have hxu : app j x ∈ app j u := (ej.mem_iff hxM huM).mp hx
  have oju : Ord (app j u) := (ej.preserves_MP1 (MP.Ord_mp cζ) huM).mp (cζ.ord.mem hu)
  have hle : x ⊆ app j x := ih x hx
  exact oju.subset_mem (cζ.ord.mem (cζ.ord.mem_trans hu hx)) hxu hle

theorem Elementary.ord_lt_of_crit {j δ : V} (ej : Elementary (vRank ζ) j)
    (cp : CriticalAt j δ) (hδ : δ ∈ ζ) : δ ∈ app j δ := by
  have hδM := ord_mem_vRank cζ.ord hδ
  have ojδ : Ord (app j δ) := (ej.preserves_MP1 (MP.Ord_mp cζ) hδM).mp cp.1
  rcases (cp.1.subset_iff ojδ).mp (ej.ord_le_map cζ hδ) with hlt | heq
  · exact hlt
  · exact (cp.2.1 heq.symm).elim

theorem restrictV_isFun_of_vRank_map {f α : V}
    (_hfun : IsFun f (vRank ζ) (vRank ζ))
    (hmem : ∀ x y, x ∈ vRank ζ → y ∈ vRank ζ → (x ∈ y ↔ app f x ∈ app f y))
    (hvr : ∀ β, Ord β → β ∈ ζ → app f (vRank β) = vRank (app f β))
    (oα : Ord α) (hα : α ∈ ζ) :
    IsFun (restrictV f α) (vRank α) (vRank (app f α)) := by
  have hVαM : vRank α ∈ vRank ζ := vRank_mem_vRank cζ oα hα
  refine isFun_graph (by definable) (fun x hx => ?_)
  have hxM : x ∈ vRank ζ := trans_vRank cζ.ord _ hVαM x hx
  rw [← hvr α oα hα]
  exact (hmem x (vRank α) hxM hVαM).mp hx

theorem restrictV_mem_vRank_of_vRank_map {f α : V}
    (hfun : IsFun f (vRank ζ) (vRank ζ))
    (hmem : ∀ x y, x ∈ vRank ζ → y ∈ vRank ζ → (x ∈ y ↔ app f x ∈ app f y))
    (hvr : ∀ β, Ord β → β ∈ ζ → app f (vRank β) = vRank (app f β))
    (oα : Ord α) (hα : α ∈ ζ) :
    restrictV f α ∈ vRank ζ := by
  have hVαM : vRank α ∈ vRank ζ := vRank_mem_vRank cζ oα hα
  have hVfαM : vRank (app f α) ∈ vRank ζ := by
    rw [← hvr α oα hα]; exact hfun.app hVαM
  exact trans_vRank cζ.ord _ (cζ.funcs_mem hVαM hVfαM) _
    (mem_funcs.mpr (restrictV_isFun_of_vRank_map cζ hfun hmem hvr oα hα))

theorem Elementary.restrictV_mem_vRank {j α : V} (ej : Elementary (vRank ζ) j)
    (oα : Ord α) (hα : α ∈ ζ) : restrictV j α ∈ vRank ζ :=
  restrictV_mem_vRank_of_vRank_map cζ ej.1 (fun _ _ hx hy => ej.mem_iff hx hy)
    (fun _ oβ hβ => ej.vRank_map cζ oβ hβ) oα hα

/-! ## 3. Theorem 6A-1: Exact Bounded-Restriction Fixed-Embedding No-Go Theorem -/

/-- Core engine (invoking `TwoMaps.build_series`, `TwinSeries.fixes_move`, and `LocalRows.row_min`
directly without `WeakProto`): if `d` and `e` are landings at a thin ordinal `δ ∈ ζ` with
`d(δ) ∈ e(δ)` and `d, e` fixing every `x ∈ δ`, then NO `k : V_ζ ≺ V_ζ` with `crit(k) < δ` can
fix `(δ, s)` where `s` is the countable ultrafilter sequence of `TwinSeries δ d e b s`. -/
theorem no_lower_crit_fixing_twinSeries {d e b s δ k c : V}
    (oδ : Ord δ) (hδ : δ ∈ ζ) (th : Thin δ)
    (md : Landing δ d) (me : Landing δ e) (kl : app d δ ∈ app e δ)
    (w : TwinSeries δ d e b s)
    (hagree : ∀ x, x ∈ δ → app d x = app e x)
    (ek : Elementary (vRank ζ) k) (cpk : CriticalAt k c) (hcδ : c ∈ δ)
    (hfixδ : app k δ = δ) (hfixs : app k s = s) : False := by
  have hδM : δ ∈ vRank ζ := ord_mem_vRank cζ.ord hδ
  have hfix_sδ : app k (succ δ) = succ δ := by
    rw [ek.preserves_MT1 (MT.succ_mt cζ) hδM, hfixδ]
  have m : LowerMap (succ δ) (localRecord (succ δ)) k :=
    ek.lowerMap_of_closedLimit cζ oδ.succ (cζ.succ_mem hδM) hfix_sδ
  let f := graph (arena (succ δ)) (app k)
  have df : T₁ (app k) := by definable
  have r : Agree (succ δ) k f := fun _ hi => app_graph df hi
  have ht : f ∈ testMaps δ := mem_funcs.mpr (isFun_graph df m.closed)
  have hh := self_mem_succ δ
  have live : LocalGood δ f := (m.good oδ.succ hh hfixδ r).toRowGood oδ
  have pass : Pass δ s f := m.passing oδ.succ hh hfixδ r (th.kwf oδ) w.list w.each hfixs
  have moved : app f c ≠ c := by
    rw [r c (arena_ord oδ.succ (oδ.succ.mem_trans hh hcδ))]
    exact cpk.2.1
  obtain ⟨mem, _⟩ := row_min oδ w.list (mem_rowMoves.mpr ⟨hcδ, f, ht, live, pass, moved⟩)
  obtain ⟨hr, t, ht', g, pass', moved'⟩ := mem_rowMoves.mp mem
  have keep := w.fixes_move md me kl ht' g pass' hr
  rw [hagree _ hr] at keep
  have val := (me.2.2.2.2.2 t ht' g).2.2 _ hr
  have l := g.1 _ hr
  have step := l.2.resolve_left (Ne.symm moved')
  have strict := me.2.2.2.1 _ hr _ l.1 step
  rw [val, keep] at strict
  exact mem_not_self _ strict

/-- General abstract version of Theorem 6A-1 (for any map `d` with `Landing δ d`,
`Landing δ (d ∘ d)`, `CriticalAt d δ`, `Thin δ`, and `k : V_ζ ≺ V_ζ` fixing `d ↾ V_α` for
some `α ∈ ζ` with `succ (d(δ)) ⊆ α`): used both for `Elementary` `j` and for every `D₁` iterate
`j_n` inside `omega_induction`! -/
theorem no_lower_crit_fixing_landing_map {d δ α k c : V}
    (hfun : IsFun d (vRank ζ) (vRank ζ))
    (hmem : ∀ x y, x ∈ vRank ζ → y ∈ vRank ζ → (x ∈ y ↔ app d x ∈ app d y))
    (hvr : ∀ β, Ord β → β ∈ ζ → app d (vRank β) = vRank (app d β))
    (cp : CriticalAt d δ) (hδ : δ ∈ ζ) (th : Thin δ) (hδ_lt : δ ∈ app d δ) (hdδ_ζ : app d δ ∈ ζ)
    (md : Landing δ d) (me : Landing δ (compM (vRank ζ) d d))
    (ek : Elementary (vRank ζ) k) (cpk : CriticalAt k c) (hcδ : c ∈ δ)
    (oα : Ord α) (hα : α ∈ ζ) (hα_ge : succ (app d δ) ⊆ α)
    (hfixf : app k (restrictV d α) = restrictV d α) : False := by
  have hM := trans_vRank cζ.ord
  have hδM : δ ∈ vRank ζ := ord_mem_vRank cζ.ord hδ
  have hdδ_o : Ord (app d δ) := cζ.ord.mem hdδ_ζ
  have hdδM : app d δ ∈ vRank ζ := ord_mem_vRank cζ.ord hdδ_ζ
  have hδα : δ ∈ α := hα_ge δ (mem_succ.mpr (.inl hδ_lt))
  have hsδ_sub_dδ : succ δ ⊆ app d δ := fun u hu => by
    rcases mem_succ.mp hu with h | rfl
    · exact hdδ_o.mem_trans hδ_lt h
    · exact hδ_lt
  have hssδ_sub_sdδ : succ (succ δ) ⊆ succ (app d δ) := fun u hu => by
    rcases mem_succ.mp hu with h | rfl
    · exact mem_succ.mpr (.inl (hsδ_sub_dδ u h))
    · rcases (cp.1.succ.subset_iff hdδ_o).mp hsδ_sub_dδ with hlt | heq
      · exact mem_succ.mpr (.inl hlt)
      · exact heq ▸ self_mem_succ _
  let f := restrictV d α
  have hfM : f ∈ vRank ζ := restrictV_mem_vRank_of_vRank_map cζ hfun hmem hvr oα hα
  -- 1. Deduce `app k δ = δ` from `app k f = f` via `MP.CriticalAt_mp`!
  have hcrit_f : CriticalAt f δ := by
    refine ⟨cp.1, ?_, ?_⟩
    · rw [app_restrictV (ord_mem_vRank oα hδα)]; exact cp.2.1
    · intro x hx
      rw [app_restrictV (ord_mem_vRank oα (oα.mem_trans hδα hx))]
      exact cp.2.2 x hx
  have hcrit_fk : CriticalAt f (app k δ) := by
    have h1 := (ek.preserves_MP2 (MP.CriticalAt_mp cζ) hfM hδM).mp hcrit_f
    rwa [hfixf] at h1
  have hfixδ : app k δ = δ := (hcrit_fk.unique hcrit_f)
  -- 2. Build `TwinSeries δ d (d ∘ d) b s`
  let e := compM (vRank ζ) d d
  have hkl : app d δ ∈ app e δ := by
    rw [app_compM hδM]
    exact (hmem δ (app d δ) hδM hdδM).mp hδ_lt
  obtain ⟨b, s, w⟩ := build_series md me hkl
  -- 3. Show `app k (app b n) = app b n ∧ app k (app s n) = app s n` for all `n ∈ ω`!
  have hddδ_ζ : app e δ ∈ ζ := by
    have heM : app e δ ∈ vRank ζ := by rw [app_compM hδM]; exact hfun.app hdδM
    exact (cζ.ord_mem_iff me.ord).mp heM
  have hb_in_ζ : ∀ n, n ∈ omega V → app b n ∈ vRank ζ := fun n hn =>
    ord_mem_vRank cζ.ord (cζ.ord.mem_trans hddδ_ζ (w.bounded n hn))
  have hs_in_Vα : ∀ n, n ∈ omega V → app s n ∈ vRank α := fun n hn => by
    have h1 : app s n ⊆ pow δ := mem_pow.mp (w.list.app hn)
    have h2 : δ ⊆ vRank δ := fun u hu => ord_mem_vRank cp.1 hu
    have h3 : pow δ ⊆ vRank (succ δ) := by
      rw [vRank_succ cp.1]
      exact fun A hA => mem_pow.mpr (fun u hu => h2 u (mem_pow.mp hA u hu))
    have h4 : app s n ∈ vRank (succ (succ δ)) := by
      rw [vRank_succ cp.1.succ]
      exact mem_pow.mpr (fun A hA => h3 A (h1 A hA))
    exact vRank_sub_of_sub cp.1.succ.succ oα
      (fun u hu => hα_ge u (hssδ_sub_sdδ u hu)) _ h4
  have hs_eq_dbl : ∀ n, n ∈ omega V → app s n = dblTrace f δ (app b n) := fun n hn => by
    rw [w.derived n hn]
    apply ext; intro A
    unfold dblTrace; rw [mem_trace, mem_sep (by definable), mem_pow]
    apply and_congr_right
    intro hA
    have hA_in_Vα : A ∈ vRank α :=
      vRank_sub_of_sub cp.1.succ oα
        (fun u hu => hα_ge u (mem_succ.mpr (.inl (hsδ_sub_dδ u hu))))
        A ((mem_vRank_iff cp.1.succ).mpr ⟨δ, self_mem_succ δ,
          fun u hu => ord_mem_vRank cp.1 (hA u hu)⟩)
    have hA_M : A ∈ vRank ζ := vRank_sub_of_mem cζ.ord hα A hA_in_Vα
    have hdA_sub : app d A ⊆ app d δ := fun u hu => by
      have hcap_eq : cap δ A = A := ext fun z => by
        rw [mem_cap]; exact ⟨And.right, fun hz => ⟨hA z hz, hz⟩⟩
      have hcap_d := md.2.1.2.1 δ A (fun _ z => z) hA
      rw [hcap_eq] at hcap_d
      rw [hcap_d] at hu
      exact (mem_cap.mp hu).1
    have hdA_in_Vα : app d A ∈ vRank α :=
      vRank_sub_of_sub hdδ_o.succ oα hα_ge (app d A)
        ((mem_vRank_iff hdδ_o.succ).mpr ⟨app d δ, self_mem_succ (app d δ),
          fun u hu => ord_mem_vRank hdδ_o (hdA_sub u hu)⟩)
    rw [app_compM hA_M, app_restrictV hA_in_Vα, app_restrictV hdA_in_Vα]
  have hfix_dδ : app k (app d δ) = app d δ := by
    have h1 : app d δ = app f δ := (app_restrictV (ord_mem_vRank oα hδα)).symm
    rw [h1, ek.preserves_MT2 (MT.app_mt cζ) hfM hδM, hfixf, hfixδ]
  have hfix_b : ∀ n, n ∈ omega V → app k (app b n) = app b n := by
    refine omega_induction (fun n => app k (app b n) = app b n) (by definable) ?_ ?_
    · rw [w.start]; exact hfix_dδ
    · intro n hn ih
      have hfix_sn : app k (app s n) = app s n := by
        rw [hs_eq_dbl n hn, ek.preserves_MT3 (MT.dblTrace_mt cζ) hfM hδM (hb_in_ζ n hn),
          hfixf, hfixδ, ih]
      have hsnM : app s n ∈ vRank ζ := vRank_sub_of_mem cζ.ord hα _ (hs_in_Vα n hn)
      have hkrM : kRank (app d δ) (app d δ) ∈ vRank ζ :=
        (MT.kRank_mt cζ (Γ := (Ctx.nil V).more) .last .last).inM ((InM.nil _ ()).more hdδM)
      have hf_sn_eq : app d (app s n) = app f (app s n) := (app_restrictV (hs_in_Vα n hn)).symm
      have hf_sn_M : app f (app s n) ∈ vRank ζ :=
        (MT.app_mt cζ (Γ := (Ctx.nil V).more.more) MT.last.old .last).inM
          (((InM.nil _ ()).more hfM).more hsnM)
      rw [w.step n hn, hf_sn_eq, ek.preserves_MT2 (MT.app_mt cζ) hkrM hf_sn_M,
        ek.preserves_MT2 (MT.kRank_mt cζ) hdδM hdδM, hfix_dδ,
        ek.preserves_MT2 (MT.app_mt cζ) hfM hsnM, hfixf, hfix_sn]
  have hfix_sn_all : ∀ n, n ∈ omega V → app k (app s n) = app s n := fun n hn => by
    rw [hs_eq_dbl n hn, ek.preserves_MT3 (MT.dblTrace_mt cζ) hfM hδM (hb_in_ζ n hn),
      hfixf, hfixδ, hfix_b n hn]
  -- 4. Deduce `app k s = s` from pointwise fixation on `ω`!
  have hsM : s ∈ vRank ζ :=
    hM _ (cζ.funcs_mem cζ.omega_vRank (cζ.pow_mem (cζ.pow_mem hδM))) _ (mem_funcs.mpr w.list)
  have hks_fun : IsFun (app k s) (omega V) (pow (pow δ)) := by
    have h1 := (ek.preserves_MP3 (MP.IsFun_mp cζ) hsM cζ.omega_vRank
      (cζ.pow_mem (cζ.pow_mem hδM))).mp w.list
    rwa [ek.preserves_MT0 (MT.omega_mt cζ),
      ek.preserves_MT1 (MT.pow_mt cζ) (cζ.pow_mem hδM),
      ek.preserves_MT1 (MT.pow_mt cζ) hδM, hfixδ] at h1
  have hfixs : app k s = s := by
    apply hks_fun.ext w.list
    intro n hn
    have hnM : n ∈ vRank ζ := hM _ cζ.omega_vRank n hn
    rw [← ek.fixes_omega cζ n hn, ← ek.preserves_MT2 (MT.app_mt cζ) hsM hnM,
      ek.fixes_omega cζ n hn, hfix_sn_all n hn]
  -- 5. Invoke the `TwoMaps` core!
  have hagree : ∀ x, x ∈ δ → app d x = app e x := fun x hx => by
    have hxM : x ∈ vRank ζ := ord_mem_vRank cζ.ord (cζ.ord.mem_trans hδ hx)
    rw [app_compM hxM, cp.2.2 x hx, cp.2.2 x hx]
  exact no_lower_crit_fixing_twinSeries cζ cp.1 hδ th md me hkl w hagree ek cpk hcδ hfixδ hfixs

/-- **Theorem 6A-1 (Sharp Bounded-Restriction Commuting/Fixed-Embedding No-Go Theorem)**:
For any `ClosedLimit ζ`, if `j, k : V_ζ ≺ V_ζ` are elementary embeddings with
`crit(k) = c < crit(j) = δ < ζ` and `k` fixes `j ↾ V_α` for ANY ordinal `α ∈ ζ` with
`succ (j(δ)) ⊆ α`, then `False`. -/
theorem no_lower_crit_fixing_embedding {j k δ c α : V}
    (ej : Elementary (vRank ζ) j) (cpj : CriticalAt j δ) (hδ : δ ∈ ζ)
    (ek : Elementary (vRank ζ) k) (cpk : CriticalAt k c) (hcδ : c ∈ δ)
    (oα : Ord α) (hα : α ∈ ζ) (hα_ge : succ (app j δ) ⊆ α)
    (hfixf : app k (restrictV j α) = restrictV j α) : False := by
  have hδM : δ ∈ vRank ζ := ord_mem_vRank cζ.ord hδ
  have th : Thin δ := ej.thin_crit cζ cpj hδ
  have hδ_lt : δ ∈ app j δ := ej.ord_lt_of_crit cζ cpj hδ
  have ojδ : Ord (app j δ) := (ej.preserves_MP1 (MP.Ord_mp cζ) hδM).mp cpj.1
  have hjδ_ζ : app j δ ∈ ζ := (cζ.ord_mem_iff ojδ).mp (ej.1.app hδM)
  have md : Landing δ j := ej.landing_of_closedLimit cζ cpj.1 hδM th
  have me : Landing δ (compM (vRank ζ) j j) :=
    (ej.comp ej).landing_of_closedLimit cζ cpj.1 hδM th
  exact no_lower_crit_fixing_landing_map cζ ej.1 (fun _ _ hx hy => ej.mem_iff hx hy)
    (fun _ oβ hβ => ej.vRank_map cζ oβ hβ) cpj hδ th hδ_lt hjδ_ζ md me ek cpk hcδ oα hα hα_ge hfixf

/-! ## 4. Corollary 6A-1a: 3-Line Pure-ZF Refutation of Mutual Self-Fixing -/

/-- Fixing `j ↾ V_α` (with `δ ∈ α`) forces `k(δ) = δ`. -/
theorem fixes_crit_of_fixes_restrictV {j k δ α : V}
    (ej : Elementary (vRank ζ) j) (cpj : CriticalAt j δ) (hδ : δ ∈ ζ)
    (ek : Elementary (vRank ζ) k)
    (oα : Ord α) (hα : α ∈ ζ) (hδα : δ ∈ α)
    (hfixf : app k (restrictV j α) = restrictV j α) : app k δ = δ := by
  have hδM : δ ∈ vRank ζ := ord_mem_vRank cζ.ord hδ
  have hfM : restrictV j α ∈ vRank ζ := ej.restrictV_mem_vRank cζ oα hα
  have hcrit_f : CriticalAt (restrictV j α) δ := by
    refine ⟨cpj.1, ?_, ?_⟩
    · rw [app_restrictV (ord_mem_vRank oα hδα)]; exact cpj.2.1
    · intro x hx
      rw [app_restrictV (ord_mem_vRank oα (oα.mem_trans hδα hx))]
      exact cpj.2.2 x hx
  have hcrit_fk : CriticalAt (restrictV j α) (app k δ) := by
    have h1 := (ek.preserves_MP2 (MP.CriticalAt_mp cζ) hfM hδM).mp hcrit_f
    rwa [hfixf] at h1
  exact hcrit_fk.unique hcrit_f

/-- **Corollary 6A-1a (No Mutual Self-Fixing — Bounded Version)**:
NO two nontrivial elementary embeddings `j, k : V_ζ ≺ V_ζ` (`ClosedLimit ζ`) can mutually fix
each other's bounded restrictions (`α ≥ j(crit(j)) + 1` and `β ≥ k(crit(k)) + 1`). -/
theorem no_mutually_fixing_embeddings {j k δ μ α β : V}
    (ej : Elementary (vRank ζ) j) (cpj : CriticalAt j δ) (hδ : δ ∈ ζ)
    (ek : Elementary (vRank ζ) k) (cpk : CriticalAt k μ) (hμ : μ ∈ ζ)
    (oα : Ord α) (hα : α ∈ ζ) (hα_ge : succ (app j δ) ⊆ α)
    (hk_fix_j : app k (restrictV j α) = restrictV j α)
    (oβ : Ord β) (hβ : β ∈ ζ) (hβ_ge : succ (app k μ) ⊆ β)
    (hj_fix_k : app j (restrictV k β) = restrictV k β) : False := by
  rcases cpk.1.trichotomy cpj.1 with hlt | rfl | hgt
  · exact no_lower_crit_fixing_embedding cζ ej cpj hδ ek cpk hlt oα hα hα_ge hk_fix_j
  · have hμ_lt : μ ∈ app j μ := ej.ord_lt_of_crit cζ cpj hδ
    have hμα : μ ∈ α := hα_ge μ (mem_succ.mpr (.inl hμ_lt))
    exact cpk.2.1 (fixes_crit_of_fixes_restrictV cζ ej cpj hδ ek oα hα hμα hk_fix_j)
  · exact no_lower_crit_fixing_embedding cζ ek cpk hμ ej cpj hgt oβ hβ hβ_ge hj_fix_k

/-- `FixesEmbedding ζ k f` implies `k` commutes pointwise with `f` on `V_ζ`. -/
theorem FixesEmbedding.commutes {f k x : V}
    (hfun : IsFun f (vRank ζ) (vRank ζ))
    (hmem : ∀ u v, u ∈ vRank ζ → v ∈ vRank ζ → (u ∈ v ↔ app f u ∈ app f v))
    (hvr : ∀ β, Ord β → β ∈ ζ → app f (vRank β) = vRank (app f β))
    (ek : Elementary (vRank ζ) k) (hfix : FixesEmbedding ζ k f) (hx : x ∈ vRank ζ) :
    app k (app f x) = app f (app k x) := by
  obtain ⟨α, hα, hsub⟩ := (mem_vRank_iff cζ.ord).mp hx
  have oα := cζ.ord.mem hα
  have hsα : succ α ∈ ζ := cζ.limit α hα
  have hx_in : x ∈ vRank (succ α) := (mem_vRank_iff oα.succ).mpr ⟨α, self_mem_succ α, hsub⟩
  have hfM : restrictV f (succ α) ∈ vRank ζ :=
    restrictV_mem_vRank_of_vRank_map cζ hfun hmem hvr oα.succ hsα
  have hksα_M : app k (vRank (succ α)) = vRank (app k (succ α)) :=
    ek.vRank_map cζ oα.succ hsα
  have hkx_in : app k x ∈ vRank (app k (succ α)) := by
    rw [← hksα_M]
    exact (ek.mem_iff hx (vRank_mem_vRank cζ oα.succ hsα)).mp hx_in
  rw [← app_restrictV hx_in, ek.preserves_MT2 (MT.app_mt cζ) hfM hx,
    hfix (succ α) oα.succ hsα, app_restrictV hkx_in]

/-- `FixesEmbedding ζ k f` implies `k` fixes `crit(f)` and `f(crit(f))` and `f ↾ V_{succ (f(crit(f)))}`. -/
theorem FixesEmbedding.fixes_bound {f k δ : V}
    (hfun : IsFun f (vRank ζ) (vRank ζ))
    (hmem : ∀ u v, u ∈ vRank ζ → v ∈ vRank ζ → (u ∈ v ↔ app f u ∈ app f v))
    (hvr : ∀ β, Ord β → β ∈ ζ → app f (vRank β) = vRank (app f β))
    (cp : CriticalAt f δ) (hδ : δ ∈ ζ) (hfδ_ζ : app f δ ∈ ζ)
    (ek : Elementary (vRank ζ) k) (hfix : FixesEmbedding ζ k f) :
    app k δ = δ ∧ app k (app f δ) = app f δ ∧
      app k (restrictV f (succ (app f δ))) = restrictV f (succ (app f δ)) := by
  have hδM : δ ∈ vRank ζ := ord_mem_vRank cζ.ord hδ
  have hsδ_ζ : succ δ ∈ ζ := cζ.limit δ hδ
  have hresM : restrictV f (succ δ) ∈ vRank ζ :=
    restrictV_mem_vRank_of_vRank_map cζ hfun hmem hvr cp.1.succ hsδ_ζ
  have hcrit_r : CriticalAt (restrictV f (succ δ)) δ := by
    refine ⟨cp.1, ?_, ?_⟩
    · rw [app_restrictV (ord_mem_vRank cp.1.succ (self_mem_succ δ))]; exact cp.2.1
    · intro x hx
      rw [app_restrictV (ord_mem_vRank cp.1.succ (mem_succ.mpr (.inl hx)))]
      exact cp.2.2 x hx
  have hcrit_kr : CriticalAt (restrictV f (app k (succ δ))) (app k δ) := by
    have h1 := (ek.preserves_MP2 (MP.CriticalAt_mp cζ) hresM hδM).mp hcrit_r
    rwa [hfix (succ δ) cp.1.succ hsδ_ζ] at h1
  have hksδ_eq : app k (succ δ) = succ (app k δ) :=
    ek.preserves_MT1 (MT.succ_mt cζ) hδM
  rw [hksδ_eq] at hcrit_kr
  have hcrit_kδ : CriticalAt f (app k δ) := by
    refine ⟨hcrit_kr.1, ?_, ?_⟩
    · have h1 := hcrit_kr.2.1
      rwa [app_restrictV (ord_mem_vRank hcrit_kr.1.succ (self_mem_succ (app k δ)))] at h1
    · intro x hx
      have h1 := hcrit_kr.2.2 x hx
      rwa [app_restrictV (ord_mem_vRank hcrit_kr.1.succ (mem_succ.mpr (.inl hx)))] at h1
  have hfixδ : app k δ = δ := hcrit_kδ.unique cp
  have hfix_fδ : app k (app f δ) = app f δ := by
    rw [hfix.commutes cζ hfun hmem hvr ek hδM, hfixδ]
  have ofδ : Ord (app f δ) := cζ.ord.mem hfδ_ζ
  have hsfδ_ζ : succ (app f δ) ∈ ζ := cζ.limit _ hfδ_ζ
  have hfix_sfδ : app k (succ (app f δ)) = succ (app f δ) := by
    rw [ek.preserves_MT1 (MT.succ_mt cζ) (ord_mem_vRank cζ.ord hfδ_ζ), hfix_fδ]
  have hfix_res : app k (restrictV f (succ (app f δ))) = restrictV f (succ (app f δ)) := by
    rw [hfix (succ (app f δ)) ofδ.succ hsfδ_ζ, hfix_sfδ]
  exact ⟨hfixδ, hfix_fδ, hfix_res⟩

/-- **Corollary 6A-1a (No Mutual Self-Fixing — `FixesEmbedding` Version)**:
NO two nontrivial `j, k : V_ζ ≺ V_ζ` can satisfy `FixesEmbedding ζ k j ∧ FixesEmbedding ζ j k`. -/
theorem no_mutually_fixing_embeddings_global {j k δ μ : V}
    (ej : Elementary (vRank ζ) j) (cpj : CriticalAt j δ) (hδ : δ ∈ ζ)
    (ek : Elementary (vRank ζ) k) (cpk : CriticalAt k μ) (hμ : μ ∈ ζ)
    (hkj : FixesEmbedding ζ k j) (hjk : FixesEmbedding ζ j k) : False := by
  have hjδ_ζ : app j δ ∈ ζ :=
    (cζ.ord_mem_iff ((ej.preserves_MP1 (MP.Ord_mp cζ) (ord_mem_vRank cζ.ord hδ)).mp cpj.1)).mp
      (ej.1.app (ord_mem_vRank cζ.ord hδ))
  have hkμ_ζ : app k μ ∈ ζ :=
    (cζ.ord_mem_iff ((ek.preserves_MP1 (MP.Ord_mp cζ) (ord_mem_vRank cζ.ord hμ)).mp cpk.1)).mp
      (ek.1.app (ord_mem_vRank cζ.ord hμ))
  have hb_j := hkj.fixes_bound cζ ej.1 (fun _ _ hx hy => ej.mem_iff hx hy)
    (fun _ oβ hβ => ej.vRank_map cζ oβ hβ) cpj hδ hjδ_ζ ek
  have hb_k := hjk.fixes_bound cζ ek.1 (fun _ _ hx hy => ek.mem_iff hx hy)
    (fun _ oβ hβ => ek.vRank_map cζ oβ hβ) cpk hμ hkμ_ζ ej
  exact no_mutually_fixing_embeddings cζ ej cpj hδ ek cpk hμ
    (cζ.ord.mem hjδ_ζ).succ (cζ.limit _ hjδ_ζ) (fun _ h => h) hb_j.2.2
    (cζ.ord.mem hkμ_ζ).succ (cζ.limit _ hkμ_ζ) (fun _ h => h) hb_k.2.2

/-! ## 5. Corollary 6A-1b: Critical-Point Dominance Over All Internal Iterates & `λ(j)` -/

/-- The `D₁`-definable invariant preserved by `applyEmb2 ζ j` across all `n ∈ omega V`. -/
def IterGood (ζ k f c : V) : Prop :=
  IsFun f (vRank ζ) (vRank ζ) ∧
  (∀ x y, x ∈ vRank ζ → y ∈ vRank ζ → (x ∈ y ↔ app f x ∈ app f y)) ∧
  (∀ β, Ord β → β ∈ ζ → Ord (app f β)) ∧
  (∀ β, Ord β → β ∈ ζ → app f (vRank β) = vRank (app f β)) ∧
  CriticalAt f c ∧ c ∈ ζ ∧ Thin c ∧ c ∈ app f c ∧ app f c ∈ ζ ∧
  Landing c f ∧ Landing c (compM (vRank ζ) f f) ∧
  FixesEmbedding ζ k f

omit cζ in
theorem IterGood_df {Γ : Ctx V} {ζ' k' f' c' : Γ.I → V}
    (dζ : DT Γ ζ') (dk : DT Γ k') (df : DT Γ f') (dc : DT Γ c') :
    DP Γ (fun i => IterGood (ζ' i) (k' i) (f' i) (c' i)) := by
  have dvζ := vRank_df dζ
  have d1 : DP Γ (fun i => IsFun (f' i) (vRank (ζ' i)) (vRank (ζ' i))) := by definable
  have d2 : DP Γ (fun i => ∀ x y, x ∈ vRank (ζ' i) → y ∈ vRank (ζ' i) →
      (x ∈ y ↔ app (f' i) x ∈ app (f' i) y)) := by definable
  have d3 : DP Γ (fun i => ∀ β, Ord β → β ∈ ζ' i → Ord (app (f' i) β)) := by definable
  have d4 : DP Γ (fun i => ∀ β, Ord β → β ∈ ζ' i →
      app (f' i) (vRank β) = vRank (app (f' i) β)) := by definable
  have d5 : DP Γ (fun i => CriticalAt (f' i) (c' i)) := CriticalAt_df df dc
  have d6 : DP Γ (fun i => c' i ∈ ζ' i) := by definable
  have d7 : DP Γ (fun i => Thin (c' i)) := Thin_df dc
  have d8 : DP Γ (fun i => c' i ∈ app (f' i) (c' i)) := by definable
  have d9 : DP Γ (fun i => app (f' i) (c' i) ∈ ζ' i) := by definable
  have d10 : DP Γ (fun i => Landing (c' i) (f' i)) := landing_def dc df
  have d11 : DP Γ (fun i => Landing (c' i) (compM (vRank (ζ' i)) (f' i) (f' i))) :=
    landing_def dc (compM_df dvζ df df)
  have d12 : DP Γ (fun i => FixesEmbedding (ζ' i) (k' i) (f' i)) :=
    FixesEmbedding_df dζ dk df
  exact d1.and (d2.and (d3.and (d4.and (d5.and (d6.and (d7.and (d8.and (d9.and (d10.and (d11.and d12))))))))))

/-- Core evaluation & function properties of `applyEmb2 ζ j f`. -/
theorem applyEmb2_eval {j f : V}
    (ej : Elementary (vRank ζ) j)
    (hfun : IsFun f (vRank ζ) (vRank ζ))
    (hmem : ∀ x y, x ∈ vRank ζ → y ∈ vRank ζ → (x ∈ y ↔ app f x ∈ app f y))
    (hord : ∀ β, Ord β → β ∈ ζ → Ord (app f β))
    (hvr : ∀ β, Ord β → β ∈ ζ → app f (vRank β) = vRank (app f β)) :
    IsFun (applyEmb2 ζ j f) (vRank ζ) (vRank ζ) ∧
    (∀ α, α ∈ ζ → ∀ x, x ∈ vRank (app j α) →
      app (applyEmb2 ζ j f) x = app (app j (restrictV f α)) x) := by
  have hM := trans_vRank cζ.ord
  have hresM : ∀ α, Ord α → α ∈ ζ → restrictV f α ∈ vRank ζ :=
    fun _ oα hα => restrictV_mem_vRank_of_vRank_map cζ hfun hmem hvr oα hα
  have hresFun : ∀ α, Ord α → α ∈ ζ → IsFun (restrictV f α) (vRank α) (vRank (app f α)) :=
    fun _ oα hα => restrictV_isFun_of_vRank_map cζ hfun hmem hvr oα hα
  have hfα_ζ : ∀ α, Ord α → α ∈ ζ → app f α ∈ ζ := fun α oα hα =>
    (cζ.ord_mem_iff (hord α oα hα)).mp (hfun.app (ord_mem_vRank cζ.ord hα))
  have hjα_ζ : ∀ α, α ∈ ζ → app j α ∈ ζ := fun α hα =>
    (cζ.ord_mem_iff ((ej.preserves_MP1 (MP.Ord_mp cζ) (ord_mem_vRank cζ.ord hα)).mp
      (cζ.ord.mem hα))).mp (ej.1.app (ord_mem_vRank cζ.ord hα))
  have hjresFun : ∀ α, Ord α → α ∈ ζ →
      IsFun (app j (restrictV f α)) (vRank (app j α)) (vRank (app j (app f α))) := by
    intro α oα hα
    have hVαM := vRank_mem_vRank cζ oα hα
    have hVfαM := vRank_mem_vRank cζ (hord α oα hα) (hfα_ζ α oα hα)
    have h1 := (ej.preserves_MP3 (MP.IsFun_mp cζ) (hresM α oα hα) hVαM hVfαM).mp (hresFun α oα hα)
    rwa [ej.vRank_map cζ oα hα, ej.vRank_map cζ (hord α oα hα) (hfα_ζ α oα hα)] at h1
  have hcompat : ∀ α β, α ∈ ζ → β ∈ ζ → α ⊆ β →
      app j (restrictV f α) ⊆ app j (restrictV f β) := by
    intro α β hα hβ hsub
    have oα := cζ.ord.mem hα
    have oβ := cζ.ord.mem hβ
    have hsub_res : restrictV f α ⊆ restrictV f β := by
      intro z hz
      unfold restrictV at hz ⊢
      rw [mem_graph (by definable)] at hz ⊢
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨x, vRank_sub_of_sub oα oβ hsub x hx, rfl⟩
    exact (ej.sub_iff hM (hresM α oα hα) (hresM β oβ hβ)).mp hsub_res
  have drep : T₁ (fun α => app j (restrictV f α)) := by definable
  have hop_iff : ∀ x y, op x y ∈ applyEmb2 ζ j f ↔
      ∃ α, α ∈ ζ ∧ x ∈ vRank (app j α) ∧ y = app (app j (restrictV f α)) x := by
    intro x y; unfold applyEmb2; rw [mem_un]
    constructor
    · rintro ⟨g, hg, hxy⟩
      obtain ⟨α, hα, rfl⟩ := (mem_repl drep).mp hg
      have oα := cζ.ord.mem hα
      obtain ⟨hx, hy⟩ := (hjresFun α oα hα).op_mem.mp hxy
      exact ⟨α, hα, hx, hy⟩
    · rintro ⟨α, hα, hx, rfl⟩
      have oα := cζ.ord.mem hα
      exact ⟨app j (restrictV f α), (mem_repl drep).mpr ⟨α, hα, rfl⟩,
        (hjresFun α oα hα).op_mem.mpr ⟨hx, rfl⟩⟩
  have hagree_val : ∀ α β, α ∈ ζ → β ∈ ζ → ∀ x,
      x ∈ vRank (app j α) → x ∈ vRank (app j β) →
      app (app j (restrictV f α)) x = app (app j (restrictV f β)) x := by
    intro α β hα hβ x hxα hxβ
    have oα := cζ.ord.mem hα
    have oβ := cζ.ord.mem hβ
    rcases oα.trichotomy oβ with hlt | rfl | hgt
    · have hsub := hcompat α β hα hβ (oβ.mem_subset hlt)
      have hop : op x (app (app j (restrictV f α)) x) ∈ app j (restrictV f β) :=
        hsub _ ((hjresFun α oα hα).op_mem.mpr ⟨hxα, rfl⟩)
      exact ((hjresFun β oβ hβ).op_mem.mp hop).2
    · rfl
    · have hsub := hcompat β α hβ hα (oα.mem_subset hgt)
      have hop : op x (app (app j (restrictV f β)) x) ∈ app j (restrictV f α) :=
        hsub _ ((hjresFun β oβ hβ).op_mem.mpr ⟨hxβ, rfl⟩)
      exact (((hjresFun α oα hα).op_mem.mp hop).2).symm
  have happ_f' : ∀ α, α ∈ ζ → ∀ x, x ∈ vRank (app j α) →
      app (applyEmb2 ζ j f) x = app (app j (restrictV f α)) x := by
    intro α hα x hx
    apply desc_eq (x := app (app j (restrictV f α)) x) ((hop_iff x _).mpr ⟨α, hα, hx, rfl⟩)
    intro y hy
    obtain ⟨β, hβ, hxβ, rfl⟩ := (hop_iff x y).mp hy
    exact hagree_val β α hβ hα x hxβ hx
  refine ⟨⟨?_, fun x hx => ?_⟩, happ_f'⟩
  · apply ext; intro z
    rw [mem_graph (by definable)]
    constructor
    · intro hz
      unfold applyEmb2 at hz
      obtain ⟨g, hg, hz⟩ := mem_un.mp hz
      obtain ⟨α, hα, rfl⟩ := (mem_repl drep).mp hg
      have oα := cζ.ord.mem hα
      obtain ⟨x, hx, rfl⟩ := (hjresFun α oα hα).mem.mp hz
      have hxM : x ∈ vRank ζ := vRank_sub_of_mem cζ.ord (hjα_ζ α hα) x hx
      exact ⟨x, hxM, congrArg (op x) (happ_f' α hα x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨α, hα, hxsub⟩ := (mem_vRank_iff cζ.ord).mp hx
      have oα := cζ.ord.mem hα
      have hsα : succ α ∈ ζ := cζ.limit α hα
      have hx_in : x ∈ vRank (succ α) := (mem_vRank_iff oα.succ).mpr ⟨α, self_mem_succ α, hxsub⟩
      have hx_j : x ∈ vRank (app j (succ α)) :=
        vRank_sub_of_sub oα.succ (cζ.ord.mem (hjα_ζ _ hsα)) (ej.ord_le_map cζ hsα) x hx_in
      exact (hop_iff x _).mpr ⟨succ α, hsα, hx_j, happ_f' (succ α) hsα x hx_j⟩
  · obtain ⟨α, hα, hxsub⟩ := (mem_vRank_iff cζ.ord).mp hx
    have oα := cζ.ord.mem hα
    have hsα : succ α ∈ ζ := cζ.limit α hα
    have hx_in : x ∈ vRank (succ α) := (mem_vRank_iff oα.succ).mpr ⟨α, self_mem_succ α, hxsub⟩
    have hx_j : x ∈ vRank (app j (succ α)) :=
      vRank_sub_of_sub oα.succ (cζ.ord.mem (hjα_ζ _ hsα)) (ej.ord_le_map cζ hsα) x hx_in
    rw [happ_f' (succ α) hsα x hx_j]
    have hval := (hjresFun _ oα.succ hsα).app hx_j
    exact vRank_sub_of_mem cζ.ord (hjα_ζ _ (hfα_ζ _ oα.succ hsα)) _ hval

/-- Structural preservation (`∈`, `Ord`, `vRank`) under `applyEmb2 ζ j`. -/
theorem applyEmb2_struct {j f : V}
    (ej : Elementary (vRank ζ) j)
    (hfun : IsFun f (vRank ζ) (vRank ζ))
    (hmem : ∀ x y, x ∈ vRank ζ → y ∈ vRank ζ → (x ∈ y ↔ app f x ∈ app f y))
    (hord : ∀ β, Ord β → β ∈ ζ → Ord (app f β))
    (hvr : ∀ β, Ord β → β ∈ ζ → app f (vRank β) = vRank (app f β))
    (happ_f' : ∀ α, α ∈ ζ → ∀ x, x ∈ vRank (app j α) →
      app (applyEmb2 ζ j f) x = app (app j (restrictV f α)) x) :
    (∀ x y, x ∈ vRank ζ → y ∈ vRank ζ → (x ∈ y ↔ app (applyEmb2 ζ j f) x ∈ app (applyEmb2 ζ j f) y)) ∧
    (∀ β, Ord β → β ∈ ζ → Ord (app (applyEmb2 ζ j f) β)) ∧
    (∀ β, Ord β → β ∈ ζ → app (applyEmb2 ζ j f) (vRank β) = vRank (app (applyEmb2 ζ j f) β)) := by
  have hM := trans_vRank cζ.ord
  have hresM : ∀ α, Ord α → α ∈ ζ → restrictV f α ∈ vRank ζ :=
    fun _ oα hα => restrictV_mem_vRank_of_vRank_map cζ hfun hmem hvr oα hα
  have hjα_ζ : ∀ α, α ∈ ζ → app j α ∈ ζ := fun α hα =>
    (cζ.ord_mem_iff ((ej.preserves_MP1 (MP.Ord_mp cζ) (ord_mem_vRank cζ.ord hα)).mp
      (cζ.ord.mem hα))).mp (ej.1.app (ord_mem_vRank cζ.ord hα))
  have hmem' : ∀ x y, x ∈ vRank ζ → y ∈ vRank ζ →
      (x ∈ y ↔ app (applyEmb2 ζ j f) x ∈ app (applyEmb2 ζ j f) y) := by
    intro x y hx hy
    obtain ⟨α₁, hα₁, hxsub⟩ := (mem_vRank_iff cζ.ord).mp hx
    obtain ⟨α₂, hα₂, hysub⟩ := (mem_vRank_iff cζ.ord).mp hy
    let α := succ (bin α₁ α₂)
    have hbin_ζ : bin α₁ α₂ ∈ ζ := mem_bin_ord cζ.ord hα₁ hα₂
    have oα : Ord α := (cζ.ord.mem hbin_ζ).succ
    have hα : α ∈ ζ := cζ.limit _ hbin_ζ
    have hα₁_in : α₁ ∈ α :=
      oα.subset_mem (cζ.ord.mem hα₁) (self_mem_succ (bin α₁ α₂)) (fun u hu => mem_bin.mpr (.inl hu))
    have hα₂_in : α₂ ∈ α :=
      oα.subset_mem (cζ.ord.mem hα₂) (self_mem_succ (bin α₁ α₂)) (fun u hu => mem_bin.mpr (.inr hu))
    have hx_in : x ∈ vRank α := (mem_vRank_iff oα).mpr ⟨α₁, hα₁_in, hxsub⟩
    have hy_in : y ∈ vRank α := (mem_vRank_iff oα).mpr ⟨α₂, hα₂_in, hysub⟩
    have hVαM := vRank_mem_vRank cζ oα hα
    let Pmem : V → V → Prop := fun A g =>
      ∀ u, u ∈ A → ∀ v, v ∈ A → (u ∈ v ↔ app g u ∈ app g v)
    have dPmem : MP2 (vRank ζ) Pmem := fun dA dg =>
      MP.ball hM dA (MP.ball hM dA.old
        (.iff (.mem MT.last.old .last)
          (.mem (MT.app_mt cζ dg.old.old MT.last.old) (MT.app_mt cζ dg.old.old .last))))
    have hP_hold : Pmem (vRank α) (restrictV f α) := fun u hu v hv => by
      rw [app_restrictV hu, app_restrictV hv]
      exact hmem u v (hM _ hVαM u hu) (hM _ hVαM v hv)
    have hP_j : Pmem (vRank (app j α)) (app j (restrictV f α)) := by
      have h1 := (ej.preserves_MP2 (p := Pmem) dPmem hVαM (hresM α oα hα)).mp hP_hold
      rwa [ej.vRank_map cζ oα hα] at h1
    have hx_j : x ∈ vRank (app j α) :=
      vRank_sub_of_sub oα (cζ.ord.mem (hjα_ζ α hα)) (ej.ord_le_map cζ hα) x hx_in
    have hy_j : y ∈ vRank (app j α) :=
      vRank_sub_of_sub oα (cζ.ord.mem (hjα_ζ α hα)) (ej.ord_le_map cζ hα) y hy_in
    rw [happ_f' α hα x hx_j, happ_f' α hα y hy_j]
    exact hP_j x hx_j y hy_j
  have hord' : ∀ β, Ord β → β ∈ ζ → Ord (app (applyEmb2 ζ j f) β) := by
    intro β oβ hβ
    let α := succ β
    have hα : α ∈ ζ := cζ.limit β hβ
    have hαM : α ∈ vRank ζ := ord_mem_vRank cζ.ord hα
    let Pord : V → V → Prop := fun a g => ∀ γ, γ ∈ a → Ord (app g γ)
    have dPord : MP2 (vRank ζ) Pord := fun da dg =>
      MP.ball hM da (MP.Ord_mp cζ (MT.app_mt cζ dg.old .last))
    have hP_hold : Pord α (restrictV f α) := fun γ hγ => by
      rw [app_restrictV (ord_mem_vRank oβ.succ hγ)]
      exact hord γ (oβ.succ.mem hγ) (cζ.ord.mem_trans hα hγ)
    have hP_j : Pord (app j α) (app j (restrictV f α)) :=
      (ej.preserves_MP2 (p := Pord) dPord hαM (hresM α oβ.succ hα)).mp hP_hold
    have hβ_in_jα : β ∈ app j α := ej.ord_le_map cζ hα β (self_mem_succ β)
    have hβ_in_Vjα : β ∈ vRank (app j α) := ord_mem_vRank (cζ.ord.mem (hjα_ζ α hα)) hβ_in_jα
    rw [happ_f' α hα β hβ_in_Vjα]
    exact hP_j β hβ_in_jα
  have hvr' : ∀ β, Ord β → β ∈ ζ →
      app (applyEmb2 ζ j f) (vRank β) = vRank (app (applyEmb2 ζ j f) β) := by
    intro β oβ hβ
    let α := succ β
    have hα : α ∈ ζ := cζ.limit β hβ
    have hαM : α ∈ vRank ζ := ord_mem_vRank cζ.ord hα
    let Pvr : V → V → Prop := fun a g => ∀ γ, γ ∈ a → app g (vRankG γ) = vRankG (app g γ)
    have dPvr : MP2 (vRank ζ) Pvr := fun da dg =>
      MP.ball hM da (.eq (MT.app_mt cζ dg.old (MT.vRankG_mt cζ .last))
        (MT.vRankG_mt cζ (MT.app_mt cζ dg.old .last)))
    have hP_hold : Pvr α (restrictV f α) := fun γ hγ => by
      have oγ := oβ.succ.mem hγ
      have hγζ := cζ.ord.mem_trans hα hγ
      rw [vRankG_of_ord oγ,
        app_restrictV (vRank_mem_of_mem oβ.succ hγ),
        app_restrictV (ord_mem_vRank oβ.succ hγ),
        vRankG_of_ord (hord γ oγ hγζ)]
      exact hvr γ oγ hγζ
    have hP_j : Pvr (app j α) (app j (restrictV f α)) :=
      (ej.preserves_MP2 (p := Pvr) dPvr hαM (hresM α oβ.succ hα)).mp hP_hold
    have ojα : Ord (app j α) := cζ.ord.mem (hjα_ζ α hα)
    have hβ_in_jα : β ∈ app j α := ej.ord_le_map cζ hα β (self_mem_succ β)
    have hβ_V : β ∈ vRank (app j α) := ord_mem_vRank ojα hβ_in_jα
    have hVβ_V : vRank β ∈ vRank (app j α) := vRank_mem_of_mem ojα hβ_in_jα
    have h1 := hP_j β hβ_in_jα
    rw [vRankG_of_ord oβ, ← happ_f' α hα (vRank β) hVβ_V, ← happ_f' α hα β hβ_V,
      vRankG_of_ord (hord' β oβ hβ)] at h1
    exact h1
  exact ⟨hmem', hord', hvr'⟩

/-- Critical-point, `Thin`, and `c' ∈ f'(c')` preservation under `applyEmb2 ζ j`. -/
theorem applyEmb2_crit {j f c : V}
    (ej : Elementary (vRank ζ) j)
    (hfun : IsFun f (vRank ζ) (vRank ζ))
    (hmem : ∀ x y, x ∈ vRank ζ → y ∈ vRank ζ → (x ∈ y ↔ app f x ∈ app f y))
    (hvr : ∀ β, Ord β → β ∈ ζ → app f (vRank β) = vRank (app f β))
    (cp : CriticalAt f c) (hcζ : c ∈ ζ) (thc : Thin c) (hc_lt : c ∈ app f c) (hfc_ζ : app f c ∈ ζ)
    (happ_f' : ∀ α, α ∈ ζ → ∀ x, x ∈ vRank (app j α) →
      app (applyEmb2 ζ j f) x = app (app j (restrictV f α)) x) :
    CriticalAt (applyEmb2 ζ j f) (app j c) ∧ app j c ∈ ζ ∧ Thin (app j c) ∧
      app j c ∈ app (applyEmb2 ζ j f) (app j c) ∧ app (applyEmb2 ζ j f) (app j c) ∈ ζ := by
  have hresM : ∀ α, Ord α → α ∈ ζ → restrictV f α ∈ vRank ζ :=
    fun _ oα hα => restrictV_mem_vRank_of_vRank_map cζ hfun hmem hvr oα hα
  have hjα_ζ : ∀ α, α ∈ ζ → app j α ∈ ζ := fun α hα =>
    (cζ.ord_mem_iff ((ej.preserves_MP1 (MP.Ord_mp cζ) (ord_mem_vRank cζ.ord hα)).mp
      (cζ.ord.mem hα))).mp (ej.1.app (ord_mem_vRank cζ.ord hα))
  have hcM : c ∈ vRank ζ := ord_mem_vRank cζ.ord hcζ
  have hjcζ : app j c ∈ ζ := hjα_ζ c hcζ
  have ojc : Ord (app j c) := cζ.ord.mem hjcζ
  have hscζ : succ c ∈ ζ := cζ.limit c hcζ
  have hcrit_r : CriticalAt (restrictV f (succ c)) c := by
    refine ⟨cp.1, ?_, ?_⟩
    · rw [app_restrictV (ord_mem_vRank cp.1.succ (self_mem_succ c))]; exact cp.2.1
    · intro x hx
      rw [app_restrictV (ord_mem_vRank cp.1.succ (mem_succ.mpr (.inl hx)))]
      exact cp.2.2 x hx
  have hcrit_jr : CriticalAt (app j (restrictV f (succ c))) (app j c) :=
    (ej.preserves_MP2 (MP.CriticalAt_mp cζ) (hresM (succ c) cp.1.succ hscζ) hcM).mp hcrit_r
  have hjsc_eq : app j (succ c) = succ (app j c) := ej.preserves_MT1 (MT.succ_mt cζ) hcM
  have hcrit' : CriticalAt (applyEmb2 ζ j f) (app j c) := by
    refine ⟨ojc, ?_, ?_⟩
    · have hjc_in : app j c ∈ vRank (app j (succ c)) := by
        rw [hjsc_eq]; exact ord_mem_vRank ojc.succ (self_mem_succ (app j c))
      rw [happ_f' (succ c) hscζ (app j c) hjc_in]; exact hcrit_jr.2.1
    · intro x hx
      have hx_in : x ∈ vRank (app j (succ c)) := by
        rw [hjsc_eq]; exact ord_mem_vRank ojc.succ (mem_succ.mpr (.inl hx))
      rw [happ_f' (succ c) hscζ x hx_in]; exact hcrit_jr.2.2 x hx
  have th' : Thin (app j c) := (ej.preserves_MP1 (MP.Thin_mp cζ) hcM).mp thc
  have hf'jc_eq : app (applyEmb2 ζ j f) (app j c) = app j (app f c) := by
    have hjc_in : app j c ∈ vRank (app j (succ c)) := by
      rw [hjsc_eq]; exact ord_mem_vRank ojc.succ (self_mem_succ (app j c))
    rw [happ_f' (succ c) hscζ (app j c) hjc_in,
      ← ej.preserves_MT2 (MT.app_mt cζ) (hresM (succ c) cp.1.succ hscζ) hcM,
      app_restrictV (ord_mem_vRank cp.1.succ (self_mem_succ c))]
  have hc_lt' : app j c ∈ app (applyEmb2 ζ j f) (app j c) := by
    rw [hf'jc_eq]
    exact (ej.mem_iff hcM (ord_mem_vRank cζ.ord hfc_ζ)).mp hc_lt
  have hfc_ζ' : app (applyEmb2 ζ j f) (app j c) ∈ ζ := by
    rw [hf'jc_eq]; exact hjα_ζ _ hfc_ζ
  exact ⟨hcrit', hjcζ, th', hc_lt', hfc_ζ'⟩

/-- `Landing` preservation for `applyEmb2 ζ j f` itself. -/
theorem applyEmb2_landing_self {j f c : V}
    (ej : Elementary (vRank ζ) j)
    (hfun : IsFun f (vRank ζ) (vRank ζ))
    (hmem : ∀ x y, x ∈ vRank ζ → y ∈ vRank ζ → (x ∈ y ↔ app f x ∈ app f y))
    (hvr : ∀ β, Ord β → β ∈ ζ → app f (vRank β) = vRank (app f β))
    (oc : Ord c) (hcζ : c ∈ ζ) (mdf : Landing c f)
    (happ_f' : ∀ α, α ∈ ζ → ∀ x, x ∈ vRank (app j α) →
      app (applyEmb2 ζ j f) x = app (app j (restrictV f α)) x) :
    Landing (app j c) (applyEmb2 ζ j f) := by
  have hM := trans_vRank cζ.ord
  have hresM : ∀ α, Ord α → α ∈ ζ → restrictV f α ∈ vRank ζ :=
    fun _ oα hα => restrictV_mem_vRank_of_vRank_map cζ hfun hmem hvr oα hα
  have hcM : c ∈ vRank ζ := ord_mem_vRank cζ.ord hcζ
  have ojc : Ord (app j c) := (ej.preserves_MP1 (MP.Ord_mp cζ) hcM).mp oc
  have hLD_M : landingDomain c ∈ vRank ζ := landingDomain_mem_vRank cζ hcM
  obtain ⟨αL, hαL_ζ, hLD_sub⟩ := (mem_vRank_iff cζ.ord).mp hLD_M
  have oαL : Ord αL := cζ.ord.mem hαL_ζ
  have hVαLM : vRank αL ∈ vRank ζ := vRank_mem_vRank cζ oαL hαL_ζ
  have hLD_sub_j : landingDomain (app j c) ⊆ vRank (app j αL) := by
    have h1 := (ej.sub_iff hM hLD_M hVαLM).mp hLD_sub
    rwa [ej.landingDomain_map cζ hcM, ej.vRank_map cζ oαL hαL_ζ] at h1
  have mdf_res : Landing c (restrictV f αL) :=
    landing_of_agree_on_domain oc (fun x hx => (app_restrictV (hLD_sub x hx)).symm) mdf
  have mdf_jres : Landing (app j c) (app j (restrictV f αL)) :=
    (ej.landing_iff cζ oc hcM (hresM αL oαL hαL_ζ)).mp mdf_res
  exact landing_of_agree_on_domain ojc
    (fun x hx => (happ_f' αL hαL_ζ x (hLD_sub_j x hx)).symm) mdf_jres

/-- `Landing` preservation for `(applyEmb2 ζ j f) ∘ (applyEmb2 ζ j f)`. -/
theorem applyEmb2_landing_comp {j f c : V}
    (ej : Elementary (vRank ζ) j)
    (hfun : IsFun f (vRank ζ) (vRank ζ))
    (hmem : ∀ x y, x ∈ vRank ζ → y ∈ vRank ζ → (x ∈ y ↔ app f x ∈ app f y))
    (hord : ∀ β, Ord β → β ∈ ζ → Ord (app f β))
    (hvr : ∀ β, Ord β → β ∈ ζ → app f (vRank β) = vRank (app f β))
    (oc : Ord c) (hcζ : c ∈ ζ) (mef : Landing c (compM (vRank ζ) f f))
    (happ_f' : ∀ α, α ∈ ζ → ∀ x, x ∈ vRank (app j α) →
      app (applyEmb2 ζ j f) x = app (app j (restrictV f α)) x) :
    Landing (app j c) (compM (vRank ζ) (applyEmb2 ζ j f) (applyEmb2 ζ j f)) := by
  have hM := trans_vRank cζ.ord
  have hresM : ∀ α, Ord α → α ∈ ζ → restrictV f α ∈ vRank ζ :=
    fun _ oα hα => restrictV_mem_vRank_of_vRank_map cζ hfun hmem hvr oα hα
  have hresFun : ∀ α, Ord α → α ∈ ζ → IsFun (restrictV f α) (vRank α) (vRank (app f α)) :=
    fun _ oα hα => restrictV_isFun_of_vRank_map cζ hfun hmem hvr oα hα
  have hfα_ζ : ∀ α, Ord α → α ∈ ζ → app f α ∈ ζ := fun α oα hα =>
    (cζ.ord_mem_iff (hord α oα hα)).mp (hfun.app (ord_mem_vRank cζ.ord hα))
  have hjα_ζ : ∀ α, α ∈ ζ → app j α ∈ ζ := fun α hα =>
    (cζ.ord_mem_iff ((ej.preserves_MP1 (MP.Ord_mp cζ) (ord_mem_vRank cζ.ord hα)).mp
      (cζ.ord.mem hα))).mp (ej.1.app (ord_mem_vRank cζ.ord hα))
  have hcM : c ∈ vRank ζ := ord_mem_vRank cζ.ord hcζ
  have ojc : Ord (app j c) := cζ.ord.mem (hjα_ζ c hcζ)
  have hLD_M : landingDomain c ∈ vRank ζ := landingDomain_mem_vRank cζ hcM
  obtain ⟨αL, hαL_ζ, hLD_sub⟩ := (mem_vRank_iff cζ.ord).mp hLD_M
  have oαL : Ord αL := cζ.ord.mem hαL_ζ
  have hVαLM : vRank αL ∈ vRank ζ := vRank_mem_vRank cζ oαL hαL_ζ
  have hLD_sub_j : landingDomain (app j c) ⊆ vRank (app j αL) := by
    have h1 := (ej.sub_iff hM hLD_M hVαLM).mp hLD_sub
    rwa [ej.landingDomain_map cζ hcM, ej.vRank_map cζ oαL hαL_ζ] at h1
  let βL := app f αL
  have oβL : Ord βL := hord αL oαL hαL_ζ
  have hβL_ζ : βL ∈ ζ := hfα_ζ αL oαL hαL_ζ
  have hVβLM : vRank βL ∈ vRank ζ := vRank_mem_vRank cζ oβL hβL_ζ
  have hjresFun_αL : IsFun (app j (restrictV f αL)) (vRank (app j αL)) (vRank (app j βL)) := by
    have h1 := (ej.preserves_MP3 (MP.IsFun_mp cζ) (hresM αL oαL hαL_ζ) hVαLM hVβLM).mp
      (hresFun αL oαL hαL_ζ)
    rwa [ej.vRank_map cζ oαL hαL_ζ, ej.vRank_map cζ oβL hβL_ζ] at h1
  let cg := compGraph (vRank αL) (restrictV f βL) (restrictV f αL)
  have hcgM : cg ∈ vRank ζ :=
    (MT.compGraph_mt cζ (Γ := (Ctx.nil V).more.more.more) MT.last.old.old MT.last.old .last).inM
      ((((InM.nil _ ()).more hVαLM).more (hresM βL oβL hβL_ζ)).more (hresM αL oαL hαL_ζ))
  have mef_cg : Landing c cg := by
    refine landing_of_agree_on_domain oc (fun x hx => ?_) mef
    have hxV : x ∈ vRank αL := hLD_sub x hx
    have hxM : x ∈ vRank ζ := hM _ hVαLM x hxV
    have hfxV : app f x ∈ vRank βL := by
      have h1 := (hresFun αL oαL hαL_ζ).app hxV
      rwa [app_restrictV hxV] at h1
    rw [app_compM hxM, app_compGraph hxV, app_restrictV hxV, app_restrictV hfxV]
  have mef_jcg : Landing (app j c) (app j cg) :=
    (ej.landing_iff cζ oc hcM hcgM).mp mef_cg
  have hjcg_eq : app j cg =
      compGraph (vRank (app j αL)) (app j (restrictV f βL)) (app j (restrictV f αL)) := by
    have h1 := ej.preserves_MT3 (MT.compGraph_mt cζ) hVαLM (hresM βL oβL hβL_ζ) (hresM αL oαL hαL_ζ)
    rwa [ej.vRank_map cζ oαL hαL_ζ] at h1
  refine landing_of_agree_on_domain ojc (fun x hx => ?_) mef_jcg
  have hxV : x ∈ vRank (app j αL) := hLD_sub_j x hx
  have hxM : x ∈ vRank ζ := vRank_sub_of_mem cζ.ord (hjα_ζ αL hαL_ζ) x hxV
  have hfx_eq : app (applyEmb2 ζ j f) x = app (app j (restrictV f αL)) x := happ_f' αL hαL_ζ x hxV
  have hfxV : app (applyEmb2 ζ j f) x ∈ vRank (app j βL) := by
    rw [hfx_eq]; exact hjresFun_αL.app hxV
  rw [hjcg_eq, app_compGraph hxV, app_compM hxM, ← hfx_eq, happ_f' βL hβL_ζ _ hfxV]

/-- `FixesEmbedding ζ k` preservation under `applyEmb2 ζ j`. -/
theorem applyEmb2_fixes {j k f : V}
    (ej : Elementary (vRank ζ) j) (ek : Elementary (vRank ζ) k)
    (hfun : IsFun f (vRank ζ) (vRank ζ))
    (hmem : ∀ x y, x ∈ vRank ζ → y ∈ vRank ζ → (x ∈ y ↔ app f x ∈ app f y))
    (hvr : ∀ β, Ord β → β ∈ ζ → app f (vRank β) = vRank (app f β))
    (hkj : FixesEmbedding ζ k j) (hkf : FixesEmbedding ζ k f)
    (happ_f' : ∀ α, α ∈ ζ → ∀ x, x ∈ vRank (app j α) →
      app (applyEmb2 ζ j f) x = app (app j (restrictV f α)) x) :
    FixesEmbedding ζ k (applyEmb2 ζ j f) := by
  have hresM : ∀ α, Ord α → α ∈ ζ → restrictV f α ∈ vRank ζ :=
    fun _ oα hα => restrictV_mem_vRank_of_vRank_map cζ hfun hmem hvr oα hα
  have hjα_ζ : ∀ α, α ∈ ζ → app j α ∈ ζ := fun α hα =>
    (cζ.ord_mem_iff ((ej.preserves_MP1 (MP.Ord_mp cζ) (ord_mem_vRank cζ.ord hα)).mp
      (cζ.ord.mem hα))).mp (ej.1.app (ord_mem_vRank cζ.ord hα))
  intro α oα hα
  have hVαM := vRank_mem_vRank cζ oα hα
  have hres_eq : restrictV (applyEmb2 ζ j f) α = resMap (vRank α) (app j (restrictV f α)) := by
    apply ext; intro z
    unfold restrictV resMap
    rw [mem_graph (by definable), mem_graph (by definable)]
    apply exists_congr; intro x
    apply and_congr_right; intro hx
    have hx_j : x ∈ vRank (app j α) :=
      vRank_sub_of_sub oα (cζ.ord.mem (hjα_ζ α hα)) (ej.ord_le_map cζ hα) x hx
    rw [happ_f' α hα x hx_j]; rfl
  have hkα_o : Ord (app k α) := (ek.preserves_MP1 (MP.Ord_mp cζ) (ord_mem_vRank cζ.ord hα)).mp oα
  have hkα_ζ : app k α ∈ ζ := (cζ.ord_mem_iff hkα_o).mp (ek.1.app (ord_mem_vRank cζ.ord hα))
  have hres_eq_k : restrictV (applyEmb2 ζ j f) (app k α) =
      resMap (vRank (app k α)) (app j (restrictV f (app k α))) := by
    apply ext; intro z
    unfold restrictV resMap
    rw [mem_graph (by definable), mem_graph (by definable)]
    apply exists_congr; intro x
    apply and_congr_right; intro hx
    have hx_j : x ∈ vRank (app j (app k α)) :=
      vRank_sub_of_sub hkα_o (cζ.ord.mem (hjα_ζ _ hkα_ζ)) (ej.ord_le_map cζ hkα_ζ) x hx
    rw [happ_f' (app k α) hkα_ζ x hx_j]; rfl
  have hj_resM : app j (restrictV f α) ∈ vRank ζ := ej.1.app (hresM α oα hα)
  rw [hres_eq, ek.preserves_MT2 (MT.resMap_mt cζ) hVαM hj_resM,
    ek.vRank_map cζ oα hα,
    hkj.commutes cζ ej.1 (fun _ _ hx hy => ej.mem_iff hx hy)
      (fun _ oβ hβ => ej.vRank_map cζ oβ hβ) ek (hresM α oα hα),
    hkf α oα hα, hres_eq_k]

/-- Combined step: `applyEmb2 ζ j` preserves `IterGood ζ k`! -/
theorem IterGood.step {j k f c : V}
    (ej : Elementary (vRank ζ) j) (ek : Elementary (vRank ζ) k)
    (hkj : FixesEmbedding ζ k j)
    (hg : IterGood ζ k f c) :
    IterGood ζ k (applyEmb2 ζ j f) (app j c) := by
  obtain ⟨hfun, hmem, hord, hvr, cp, hcζ, thc, hc_lt, hfc_ζ, mdf, mef, hkf⟩ := hg
  obtain ⟨hfun', happ_f'⟩ := applyEmb2_eval cζ ej hfun hmem hord hvr
  obtain ⟨hmem', hord', hvr'⟩ := applyEmb2_struct cζ ej hfun hmem hord hvr happ_f'
  obtain ⟨hcrit', hjcζ, th', hc_lt', hfc_ζ'⟩ :=
    applyEmb2_crit cζ ej hfun hmem hvr cp hcζ thc hc_lt hfc_ζ happ_f'
  have mdf' := applyEmb2_landing_self cζ ej hfun hmem hvr cp.1 hcζ mdf happ_f'
  have mef' := applyEmb2_landing_comp cζ ej hfun hmem hord hvr cp.1 hcζ mef happ_f'
  have hkf' := applyEmb2_fixes cζ ej ek hfun hmem hvr hkj hkf happ_f'
  exact ⟨hfun', hmem', hord', hvr', hcrit', hjcζ, th', hc_lt', hfc_ζ', mdf', mef', hkf'⟩

/-- **Corollary 6A-1b (Critical-Point Dominance Over ALL Internal Iterates `j^n(δ)`)**:
If `j, k : V_ζ ≺ V_ζ` (`ClosedLimit ζ`) satisfy `FixesEmbedding ζ k j`, then for EVERY
`n ∈ omega V` (including nonstandard `n` in nonstandard models of `ZF`), `j^n(crit(j)) < crit(k)`! -/
theorem crit_gt_iterates_when_fixing {j k δ μ : V}
    (ej : Elementary (vRank ζ) j) (cpj : CriticalAt j δ) (hδ : δ ∈ ζ)
    (ek : Elementary (vRank ζ) k) (cpk : CriticalAt k μ) (_hμ : μ ∈ ζ)
    (hkj : FixesEmbedding ζ k j) :
    ∀ n, n ∈ omega V → app (iterCritSeq j δ) n ∈ μ := by
  let F := omegaRec j (applyEmb2 ζ j)
  have dF : T₁ (applyEmb2 ζ j) := by unfold applyEmb2 restrictV; definable
  have dC : T₁ (app j) := by definable
  have hbase : IterGood ζ k j δ := by
    have hδM := ord_mem_vRank cζ.ord hδ
    have thδ := ej.thin_crit cζ cpj hδ
    have hδ_lt := ej.ord_lt_of_crit cζ cpj hδ
    have hjδ_ζ : app j δ ∈ ζ :=
      (cζ.ord_mem_iff ((ej.preserves_MP1 (MP.Ord_mp cζ) hδM).mp cpj.1)).mp (ej.1.app hδM)
    refine ⟨ej.1, fun _ _ hx hy => ej.mem_iff hx hy,
      fun β oβ hβ => (ej.preserves_MP1 (MP.Ord_mp cζ) (ord_mem_vRank cζ.ord hβ)).mp oβ,
      fun β oβ hβ => ej.vRank_map cζ oβ hβ,
      cpj, hδ, thδ, hδ_lt, hjδ_ζ,
      ej.landing_of_closedLimit cζ cpj.1 hδM thδ,
      (ej.comp ej).landing_of_closedLimit cζ cpj.1 hδM thδ,
      hkj⟩
  have dInv : D₁ (fun n => IterGood ζ k (app F n) (app (iterCritSeq j δ) n)) :=
    fun {_} {_} du => IterGood_df (by definable) (by definable) (by definable) (by definable)
  have hgood : ∀ n, n ∈ omega V → IterGood ζ k (app F n) (app (iterCritSeq j δ) n) := by
    refine omega_induction
      (fun n => IterGood ζ k (app F n) (app (iterCritSeq j δ) n)) dInv ?_ ?_
    · rw [omegaRec_zero dF]; unfold iterCritSeq; rw [omegaRec_zero dC]; exact hbase
    · intro n hn ih
      rw [omegaRec_succ dF hn]; unfold iterCritSeq; rw [omegaRec_succ dC hn]
      exact ih.step cζ ej ek hkj
  intro n hn
  obtain ⟨hfun, hmem, _, hvr, cp, hcζ, th, hc_lt, hfc_ζ, mdf, mef, hkf⟩ := hgood n hn
  have hbd := hkf.fixes_bound cζ hfun hmem hvr cp hcζ hfc_ζ ek
  rcases cpk.1.trichotomy cp.1 with hlt | heq | hgt
  · exact (no_lower_crit_fixing_landing_map cζ hfun hmem hvr cp hcζ th hc_lt hfc_ζ mdf mef ek cpk hlt
      (cζ.ord.mem hfc_ζ).succ (cζ.limit _ hfc_ζ) (fun _ h => h) hbd.2.2).elim
  · exact (cpk.2.1 (heq ▸ hbd.1)).elim
  · exact hgt

/-- **Corollary 6A-1b (Strict Dominance Over `λ(j) = sup_{n ∈ ω} j^n(δ)`)**:
If `j, k : V_ζ ≺ V_ζ` (`ClosedLimit ζ`) satisfy `FixesEmbedding ζ k j`, then strictly
`critSup j δ ∈ crit(k)` (i.e. `λ(j) < crit(k)`). -/
theorem crit_gt_sup_iterates_when_fixing {j k δ μ : V}
    (ej : Elementary (vRank ζ) j) (cpj : CriticalAt j δ) (hδ : δ ∈ ζ)
    (ek : Elementary (vRank ζ) k) (cpk : CriticalAt k μ) (hμ : μ ∈ ζ)
    (hkj : FixesEmbedding ζ k j) :
    critSup j δ ∈ μ := by
  have hall := crit_gt_iterates_when_fixing cζ ej cpj hδ ek cpk hμ hkj
  have dseq : T₁ (app (iterCritSeq j δ)) := by definable
  have hsub : critSup j δ ⊆ μ := by
    intro x hx
    unfold critSup at hx
    obtain ⟨y, hy, hxy⟩ := mem_un.mp hx
    obtain ⟨n, hn, rfl⟩ := (mem_repl dseq).mp hy
    exact cpk.1.mem_trans (hall n hn) hxy
  have olam : Ord (critSup j δ) := by
    apply ord_un_of_ord_members
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (mem_repl dseq).mp hy
    exact cpk.1.mem (hall n hn)
  have hlamζ : critSup j δ ∈ ζ := cζ.ord.subset_mem olam hμ hsub
  have hM := trans_vRank cζ.ord
  have hlamM : critSup j δ ∈ vRank ζ := ord_mem_vRank cζ.ord hlamζ
  have hμM : μ ∈ vRank ζ := ord_mem_vRank cζ.ord hμ
  rcases (olam.subset_iff cpk.1).mp hsub with hlt | heq
  · exact hlt
  · exfalso
    have hseq_fun : IsFun (iterCritSeq j δ) (omega V) μ := by
      refine ⟨?_, fun n hn => hall n hn⟩
      unfold iterCritSeq omegaRec recGraph
      apply ext; intro z
      rw [mem_graph (by definable), mem_graph (by definable)]
      exact exists_congr fun x => and_congr_right fun hx => by
        rw [app_graph (by definable) hx]
    have hseqM : iterCritSeq j δ ∈ vRank ζ :=
      hM _ (cζ.funcs_mem cζ.omega_vRank hμM) _ (mem_funcs.mpr hseq_fun)
    have hk_seq_fun : IsFun (app k (iterCritSeq j δ)) (omega V) (app k μ) := by
      have h1 := (ek.preserves_MP3 (MP.IsFun_mp cζ) hseqM cζ.omega_vRank hμM).mp hseq_fun
      rwa [ek.preserves_MT0 (MT.omega_mt cζ)] at h1
    have hfix_val : ∀ n, n ∈ omega V → app (app k (iterCritSeq j δ)) n = app (iterCritSeq j δ) n := by
      intro n hn
      have hnM := hM _ cζ.omega_vRank n hn
      rw [← ek.fixes_omega cζ n hn, ← ek.preserves_MT2 (MT.app_mt cζ) hseqM hnM,
        ek.fixes_omega cζ n hn, cpk.2.2 _ (hall n hn)]
    have hk_seq_eq : app k (iterCritSeq j δ) = iterCritSeq j δ := by
      apply ext; intro z
      rw [hk_seq_fun.mem, hseq_fun.mem]
      exact exists_congr fun n => and_congr_right fun hn => by rw [hfix_val n hn]
    let Psup : V → V → Prop := fun g u =>
      ∀ x, x ∈ vRank ζ → (x ∈ u ↔ ∃ n, n ∈ omega V ∧ x ∈ app g n)
    have dPsup : MP2 (vRank ζ) Psup := by
      intro Γ g u dg du
      exact MP.all (p := fun j x => x ∈ u j ↔ ∃ n, n ∈ omega V ∧ x ∈ app (g j) n)
        (.iff (.mem .last du.old)
          (MP.bex hM (MT.omega_mt cζ) (.mem MT.last.old (MT.app_mt cζ dg.old.old .last))))
    have hPsup_hold : Psup (iterCritSeq j δ) (critSup j δ) := by
      intro x _
      unfold critSup; rw [mem_un]
      constructor
      · rintro ⟨y, hy, hxy⟩
        obtain ⟨n, hn, rfl⟩ := (mem_repl dseq).mp hy
        exact ⟨n, hn, hxy⟩
      · rintro ⟨n, hn, hxn⟩
        exact ⟨app (iterCritSeq j δ) n, (mem_repl dseq).mpr ⟨n, hn, rfl⟩, hxn⟩
    have hPsup_k : Psup (iterCritSeq j δ) (app k (critSup j δ)) := by
      have h1 := (ek.preserves_MP2 (p := Psup) dPsup hseqM hlamM).mp hPsup_hold
      rwa [hk_seq_eq] at h1
    have hfix_lam : app k (critSup j δ) = critSup j δ := by
      apply ext; intro x
      have hklamM : app k (critSup j δ) ∈ vRank ζ := ek.1.app hlamM
      constructor
      · intro hx; exact (hPsup_hold x (hM _ hklamM x hx)).mpr ((hPsup_k x (hM _ hklamM x hx)).mp hx)
      · intro hx; exact (hPsup_k x (hM _ hlamM x hx)).mpr ((hPsup_hold x (hM _ hlamM x hx)).mp hx)
    rw [heq] at hfix_lam
    exact cpk.2.1 hfix_lam

/-- Bonus `I3`-level Corollary: if `ζ = critSup j δ` (a `ClosedLimit` equal to `λ(j)`),
then NO nontrivial elementary `k : V_ζ ≺ V_ζ` can satisfy `FixesEmbedding ζ k j`! -/
theorem no_fixing_embedding_at_sup {j k δ μ : V}
    (ej : Elementary (vRank ζ) j) (cpj : CriticalAt j δ) (hδ : δ ∈ ζ)
    (ek : Elementary (vRank ζ) k) (cpk : CriticalAt k μ) (hμ : μ ∈ ζ)
    (hsup : critSup j δ = ζ) (hkj : FixesEmbedding ζ k j) : False := by
  have hlt := crit_gt_sup_iterates_when_fixing cζ ej cpj hδ ek cpk hμ hkj
  rw [hsup] at hlt
  exact mem_asymm hμ hlt

end InternalHelpers

end

/-! ## 6. End-to-End First-Order `ModelsZFAxioms` Theorems -/

/-- **First-order ZF Theorem 6A-1**: In every model `m : ModelsZFAxioms V` of the first-order
axioms of ZF, for any `ClosedLimit ζ`, there are NO elementary embeddings `j, k : V_ζ ≺ V_ζ`
with `crit(k) < crit(j) < ζ` such that `k` fixes `j ↾ V_α` for any `α ∈ ζ` with
`succ (j(crit(j))) ⊆ α`. -/
theorem ModelsZFAxioms.no_lower_crit_fixing_embedding {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ ζ j k δ c α : V, ClosedLimit ζ →
      Elementary (vRank ζ) j → CriticalAt j δ → δ ∈ ζ →
      Elementary (vRank ζ) k → CriticalAt k c → c ∈ δ →
      Ord α → α ∈ ζ → succ (app j δ) ⊆ α →
      app k (restrictV j α) ≠ restrictV j α := by
  letI := m.modelsZF.interface
  intro ζ j k δ c α cζ ej cpj hδ ek cpk hcδ oα hα hα_ge hfix
  exact Bk.no_lower_crit_fixing_embedding cζ ej cpj hδ ek cpk hcδ oα hα hα_ge hfix

/-- **First-order ZF Corollary 6A-1a (Bounded)**: In every model `m : ModelsZFAxioms V` of ZF,
NO two nontrivial elementary embeddings `j, k : V_ζ ≺ V_ζ` (`ClosedLimit ζ`) can mutually fix
each other's bounded restrictions (`α ≥ j(crit(j)) + 1` and `β ≥ k(crit(k)) + 1`). -/
theorem ModelsZFAxioms.no_mutually_fixing_embeddings {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ ζ j k δ μ α β : V, ClosedLimit ζ →
      Elementary (vRank ζ) j → CriticalAt j δ → δ ∈ ζ →
      Elementary (vRank ζ) k → CriticalAt k μ → μ ∈ ζ →
      Ord α → α ∈ ζ → succ (app j δ) ⊆ α →
      Ord β → β ∈ ζ → succ (app k μ) ⊆ β →
      ¬ (app k (restrictV j α) = restrictV j α ∧ app j (restrictV k β) = restrictV k β) := by
  letI := m.modelsZF.interface
  intro ζ j k δ μ α β cζ ej cpj hδ ek cpk hμ oα hα hα_ge oβ hβ hβ_ge ⟨hkj, hjk⟩
  exact Bk.no_mutually_fixing_embeddings cζ ej cpj hδ ek cpk hμ oα hα hα_ge hkj oβ hβ hβ_ge hjk

/-- **First-order ZF Corollary 6A-1a (`FixesEmbedding`)**: In every model `m : ModelsZFAxioms V`
of ZF, NO two nontrivial elementary embeddings `j, k : V_ζ ≺ V_ζ` (`ClosedLimit ζ`) can satisfy
`FixesEmbedding ζ k j ∧ FixesEmbedding ζ j k` (i.e. `k^+(j) = j ∧ j^+(k) = k`). -/
theorem ModelsZFAxioms.no_mutually_fixing_embeddings_global {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ ζ j k δ μ : V, ClosedLimit ζ →
      Elementary (vRank ζ) j → CriticalAt j δ → δ ∈ ζ →
      Elementary (vRank ζ) k → CriticalAt k μ → μ ∈ ζ →
      ¬ (FixesEmbedding ζ k j ∧ FixesEmbedding ζ j k) := by
  letI := m.modelsZF.interface
  intro ζ j k δ μ cζ ej cpj hδ ek cpk hμ ⟨hkj, hjk⟩
  exact Bk.no_mutually_fixing_embeddings_global cζ ej cpj hδ ek cpk hμ hkj hjk

/-- **First-order ZF Corollary 6A-1b (Iterates)**: In every model `m : ModelsZFAxioms V` of ZF,
if `j, k : V_ζ ≺ V_ζ` (`ClosedLimit ζ`) satisfy `FixesEmbedding ζ k j`, then
`j^n(crit(j)) < crit(k)` for EVERY `n ∈ omega V`. -/
theorem ModelsZFAxioms.crit_gt_iterates_when_fixing {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ ζ j k δ μ : V, ClosedLimit ζ →
      Elementary (vRank ζ) j → CriticalAt j δ → δ ∈ ζ →
      Elementary (vRank ζ) k → CriticalAt k μ → μ ∈ ζ →
      FixesEmbedding ζ k j →
      ∀ n, n ∈ omega V → app (iterCritSeq j δ) n ∈ μ := by
  letI := m.modelsZF.interface
  intro ζ j k δ μ cζ ej cpj hδ ek cpk hμ hkj
  exact Bk.crit_gt_iterates_when_fixing cζ ej cpj hδ ek cpk hμ hkj

/-- **First-order ZF Corollary 6A-1b (Strict Supremum Dominance)**: In every model
`m : ModelsZFAxioms V` of ZF, if `j, k : V_ζ ≺ V_ζ` (`ClosedLimit ζ`) satisfy
`FixesEmbedding ζ k j`, then strictly `sup_{n ∈ ω} j^n(crit(j)) < crit(k)`. -/
theorem ModelsZFAxioms.crit_gt_sup_iterates_when_fixing {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ ζ j k δ μ : V, ClosedLimit ζ →
      Elementary (vRank ζ) j → CriticalAt j δ → δ ∈ ζ →
      Elementary (vRank ζ) k → CriticalAt k μ → μ ∈ ζ →
      FixesEmbedding ζ k j →
      critSup j δ ∈ μ := by
  letI := m.modelsZF.interface
  intro ζ j k δ μ cζ ej cpj hδ ek cpk hμ hkj
  exact Bk.crit_gt_sup_iterates_when_fixing cζ ej cpj hδ ek cpk hμ hkj

/-- **First-order ZF `I3`-Level Corollary**: In every model `m : ModelsZFAxioms V` of ZF,
if `j : V_ζ ≺ V_ζ` (`ClosedLimit ζ`) has `critSup j δ = ζ`, then NO nontrivial elementary
`k : V_ζ ≺ V_ζ` can satisfy `FixesEmbedding ζ k j`. -/
theorem ModelsZFAxioms.no_fixing_embedding_at_sup {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ ζ j k δ μ : V, ClosedLimit ζ →
      Elementary (vRank ζ) j → CriticalAt j δ → δ ∈ ζ →
      Elementary (vRank ζ) k → CriticalAt k μ → μ ∈ ζ →
      critSup j δ = ζ → ¬ FixesEmbedding ζ k j := by
  letI := m.modelsZF.interface
  intro ζ j k δ μ cζ ej cpj hδ ek cpk hμ hsup hkj
  exact Bk.no_fixing_embedding_at_sup cζ ej cpj hδ ek cpk hμ hsup hkj

end Bk

#print axioms Bk.no_lower_crit_fixing_embedding
#print axioms Bk.no_mutually_fixing_embeddings
#print axioms Bk.no_mutually_fixing_embeddings_global
#print axioms Bk.crit_gt_iterates_when_fixing
#print axioms Bk.crit_gt_sup_iterates_when_fixing
#print axioms Bk.ModelsZFAxioms.no_lower_crit_fixing_embedding
#print axioms Bk.ModelsZFAxioms.no_mutually_fixing_embeddings
#print axioms Bk.ModelsZFAxioms.no_mutually_fixing_embeddings_global
#print axioms Bk.ModelsZFAxioms.crit_gt_iterates_when_fixing
#print axioms Bk.ModelsZFAxioms.crit_gt_sup_iterates_when_fixing
#print axioms Bk.ModelsZFAxioms.no_fixing_embedding_at_sup

