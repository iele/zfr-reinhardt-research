import CofinalWindowPredCountableOrd

/-!
# Wave 37 Gen-22 Track 1: End-to-End First-Order `ZF` Refutation of
# Infinite-Overlap Countable-Ordinal Rank Embeddings (`InfiniteOverlapCountableOrd.lean`)

Lifts the Gen-20 **Cantor-Exponent Infinite-Overlap Cliff** (`LW-68`) end-to-end into pure
first-order `ZF` (`Bk.ModelsZFAxioms`), strictly superseding `CountableOrdBCP`,
`CofinalFixCountableOrd`, `TailPredCountableOrd`, and `CofinalWindowPredCountableOrd`!

Key technical shortcut (zero transfinite `powOmega` recursion needed!):
- Define `IsAddClosed N := Ord N ∧ ∅ ∈ N ∧ (∀ u ∈ N, succ u ∈ N) ∧ (∀ x ∈ N, ∀ y ∈ N, ordAddG x y ∈ N)`.
- Every `ClosedLimit M` satisfies `IsAddClosed M`.
- `IsAddClosed` is `MP1 (vRank ζ)`, hence preserved by every `Elementary (vRank ζ) q`.
- For `M` a `ClosedLimit` above all `β k` (`k ∈ ω`), set
  `cantorBlock M β k := ordAdd (app (muBlock M) k) (β k)` and
  `cantorSet M β := repl (omega V) (cantorBlock M β) ∈ [Ord]^ω`.
- If `app q (cantorBlock M β k) = cantorBlock M β m` for ANY single pair `(k, m) ∈ ω × ω`:
  1. `M ∈ app q M` + `IsAddClosed (app q M)` forces `cantorBlock M β m ∈ app q M`,
     contradicting `app q M ⊆ app (muBlock (app q M)) k ⊆ app q (cantorBlock M β k) = cantorBlock M β m`!
     Hence `app q M = M`.
  2. Disjoint `muBlock M` blocks force `m = k`.
  3. `ordAdd_left_cancel` forces `app q (β k) = β k`.
- Therefore mere infinite image overlap (`∀ x ∈ A, ∃ y ∈ A, x ∈ y ∧ app q y ∈ A` — zero
  fixed-point assumption, zero windows, zero backward preservation, zero `runSet`!)
  forces cofinal fixity of `β`, driving both `two_maps` and `localWitness` to `False`.

Main theorems:
- `Bk.no_infiniteOverlapCountableOrd`
- `Bk.ModelsZFAxioms.no_infiniteOverlapCountableOrd`
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## Section 1: Definition & Additively Closed Limit Ordinals -/

/-- **Infinite-Overlap Countable-Ordinal Rank Embeddings (`|q[A] ∩ A| = ℵ₀`):**
For every countable ordinal set `A ∈ [Ord]^ω` and every `ClosedLimit τ` with `δ ∈ τ` and
`A ∈ vRank τ`, there is `q : V_τ ≺ V_τ` with `crit(q) < δ` mapping cofinally/infinitely many
elements of `A` *anywhere* into `A` (zero fixed-point assumption, zero backward preservation,
zero windows, zero `runSet`). -/
def InfiniteOverlapCountableOrd (δ : V) : Prop :=
  Ord δ ∧ ∀ A, IsCountableOrdSet A → ∀ τ, ClosedLimit τ → δ ∈ τ → A ∈ vRank τ →
    ∃ q, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      (∀ x, x ∈ A → ∃ y, y ∈ A ∧ x ∈ y ∧ app q y ∈ A)

/-- Additive closure of a nonzero limit ordinal, formulated using `ordAddG` for direct `MP1`
preservation under `Elementary (vRank ζ) q`. -/
def IsAddClosed (N : V) : Prop :=
  Ord N ∧ (∅ : V) ∈ N ∧ (∀ u, u ∈ N → succ u ∈ N) ∧
  (∀ x, x ∈ N → ∀ y, y ∈ N → ordAddG x y ∈ N)

/-- Every `ClosedLimit M` satisfies `IsAddClosed M`. -/
theorem ClosedLimit.isAddClosed {M : V} (cM : ClosedLimit M) : IsAddClosed M := by
  refine ⟨cM.ord, cM.ord.mem_trans cM.omega_mem empty_mem_omega, cM.limit, fun x hx y hy => ?_⟩
  rw [ordAddG_of_ord (cM.ord.mem hx) (cM.ord.mem hy)]
  exact ordAdd_mem_closedLimit cM (cM.ord.mem hx) (cM.ord.mem hy) hx hy

/-- `IsAddClosed` is preserved as an `MP1 (vRank ζ)` predicate. -/
theorem IsAddClosed_mp {ζ : V} (cζ : ClosedLimit ζ) : MP1 (vRank ζ) (IsAddClosed (V := V)) := by
  intro Γ N dN
  unfold IsAddClosed
  have hM := trans_vRank cζ.ord
  exact .and (MP.Ord_mp cζ dN)
    (.and (.mem (MT.empty_mt cζ) dN)
      (.and (MP.ball hM dN (.mem (MT.succ_mt cζ .last) dN.old))
        (MP.ball hM dN (MP.ball hM dN.old
          (.mem (MT.ordAddG_mt cζ MT.last.old .last) dN.old.old)))))

/-- Direct `ord_le_map`: every `Elementary (vRank ζ) q` is non-decreasing on ordinals in `ζ`. -/
theorem elem_ord_le_map {ζ q α : V} (cζ : ClosedLimit ζ)
    (eq : Elementary (vRank ζ) q) (hα : α ∈ ζ) : α ⊆ app q α := by
  refine cζ.ord.induction (fun u => u ⊆ app q u) (by definable) ?_ α hα
  intro u hu ih x hx
  have huM := ord_mem_vRank cζ.ord hu
  have hxM := ord_mem_vRank cζ.ord (cζ.ord.mem_trans hu hx)
  have hxu : app q x ∈ app q u := (eq.mem_iff hxM huM).mp hx
  have oju : Ord (app q u) := (eq.preserves_MP1 (MP.Ord_mp cζ) huM).mp (cζ.ord.mem hu)
  exact oju.subset_mem (cζ.ord.mem (cζ.ord.mem_trans hu hx)) hxu (ih x hx)

/-- If `IsAddClosed N` and `M ∈ N`, then every finite `muBlock M n` lies strictly inside `N`. -/
theorem isAddClosed_muBlock_mem {N M : V} (hN : IsAddClosed N) (hMN : M ∈ N) :
    ∀ n, n ∈ omega V → app (muBlock M) n ∈ N := by
  obtain ⟨oN, _, _, haddN⟩ := hN
  have oM : Ord M := oN.mem hMN
  refine omega_induction (fun n => app (muBlock M) n ∈ N) (by definable) ?_ ?_
  · rw [muBlock_zero]; exact hMN
  · intro n hn ih
    rw [muBlock_succ hn]
    have h := haddN (app (muBlock M) n) ih M hMN
    rwa [ordAddG_of_ord (oN.mem ih) oM] at h

/-- Adding any remainder `r ∈ M` to `app (muBlock M) n` stays strictly inside `app (muBlock M) (succ n)`. -/
theorem ordAdd_muBlock_lt_next {M r n : V} (oM : Ord M) (h0M : (∅ : V) ∈ M)
    (hlimM : ∀ u, u ∈ M → succ u ∈ M) (hn : n ∈ omega V) (hr : r ∈ M) :
    ordAdd (app (muBlock M) n) r ∈ app (muBlock M) (succ n) := by
  obtain ⟨hB_ord, _, _, _⟩ := muBlock_props oM h0M hlimM
  rw [muBlock_succ hn]
  exact ordAdd_strict_mono (a := app (muBlock M) n) oM hr

/-- Lower bound `M ⊆ app (muBlock M) n` for all `n ∈ ω`. -/
theorem muBlock_ge_base {M n : V} (oM : Ord M) (h0M : (∅ : V) ∈ M)
    (hlimM : ∀ u, u ∈ M → succ u ∈ M) (hn : n ∈ omega V) :
    M ⊆ app (muBlock M) n := by
  obtain ⟨_, _, _, hB_le⟩ := muBlock_props oM h0M hlimM
  have h0_le : (∅ : V) = n ∨ (∅ : V) ∈ n := by
    rcases ((ord_empty).subset_iff (ord_of_mem_omega hn)).mp (fun _ u => (not_mem_empty _ u).elim) with hlt | heq
    · exact .inr hlt
    · exact .inl heq
  intro w hw
  have h0 : w ∈ app (muBlock M) ∅ := by rw [muBlock_zero]; exact hw
  exact hB_le ∅ n empty_mem_omega hn h0_le w h0

/-! ## Section 2: Cantor-Style Single-Ordinal Block Encoding (`cantorBlock` & `cantorSet`) -/

/-- Single ordinal encoding `M · (k + 1) + β k` (`k ∈ ω`, `β k ∈ M`). -/
def cantorBlock (M : V) (β : V → V) (k : V) : V :=
  ordAdd (app (muBlock M) k) (β k)

theorem cantorBlock_df {M : V} {β : V → V} (dβ : T₁ β) : T₁ (cantorBlock M β) := by
  intro Γ k dk; unfold cantorBlock
  exact ordAdd_df (app_df (.par (muBlock M)) dk) (dβ dk)

/-- Countable set `{cantorBlock M β k : k ∈ ω}`. -/
def cantorSet (M : V) (β : V → V) : V :=
  repl (omega V) (cantorBlock M β)

theorem mem_cantorSet_iff {M : V} {β : V → V} (dβ : T₁ β) {y : V} :
    y ∈ cantorSet M β ↔ ∃ k, k ∈ omega V ∧ cantorBlock M β k = y :=
  (mem_repl (cantorBlock_df dβ)).trans (exists_congr fun _ => and_congr_right fun _ => eq_comm)

theorem cantorBlock_ord {M : V} {β : V → V} (oM : Ord M) (h0M : (∅ : V) ∈ M)
    (hlimM : ∀ u, u ∈ M → succ u ∈ M)
    (hβ_ord : ∀ k, k ∈ omega V → Ord (β k))
    {k : V} (hk : k ∈ omega V) : Ord (cantorBlock M β k) := by
  obtain ⟨hB_ord, _, _, _⟩ := muBlock_props oM h0M hlimM
  exact ord_ordAdd (hB_ord k hk) (hβ_ord k hk)

theorem cantorBlock_strict_mono {M : V} {β : V → V} (oM : Ord M) (h0M : (∅ : V) ∈ M)
    (hlimM : ∀ u, u ∈ M → succ u ∈ M)
    (hβ_ord : ∀ k, k ∈ omega V → Ord (β k))
    (hβ_M : ∀ k, k ∈ omega V → β k ∈ M)
    {k m : V} (hk : k ∈ omega V) (hm : m ∈ omega V) (hkm : k ∈ m) :
    cantorBlock M β k ∈ cantorBlock M β m := by
  obtain ⟨_, _, _, hB_le⟩ := muBlock_props oM h0M hlimM
  have h1 : cantorBlock M β k ∈ app (muBlock M) (succ k) :=
    ordAdd_muBlock_lt_next oM h0M hlimM hk (hβ_M k hk)
  have hsk_le : succ k = m ∨ succ k ∈ m := by
    have hsub : succ k ⊆ m := fun u hu => by
      rcases mem_succ.mp hu with h | rfl
      · exact (ord_of_mem_omega hm).mem_trans hkm h
      · exact hkm
    rcases ((ord_of_mem_omega hk).succ.subset_iff (ord_of_mem_omega hm)).mp hsub with h | h
    · exact .inr h
    · exact .inl h
  have h2 : cantorBlock M β k ∈ app (muBlock M) m :=
    hB_le (succ k) m (succ_mem_omega hk) hm hsk_le _ h1
  exact ordAdd_le_left (hβ_ord m hm) _ h2

theorem cantorSet_countable {M : V} {β : V → V} (dβ : T₁ β)
    (oM : Ord M) (h0M : (∅ : V) ∈ M) (hlimM : ∀ u, u ∈ M → succ u ∈ M)
    (hβ_ord : ∀ k, k ∈ omega V → Ord (β k))
    (hβ_M : ∀ k, k ∈ omega V → β k ∈ M) :
    IsCountableOrdSet (cantorSet M β) := by
  have df : T₁ (cantorBlock M β) := cantorBlock_df dβ
  let f := graph (omega V) (cantorBlock M β)
  refine ⟨fun y hy => ?_, f, ?_, fun k m hk hm heq => ?_, fun y hy => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := (mem_cantorSet_iff dβ).mp hy
    exact cantorBlock_ord oM h0M hlimM hβ_ord hk
  · exact isFun_graph df fun k hk => (mem_cantorSet_iff dβ).mpr ⟨k, hk, rfl⟩
  · rw [app_graph df hk, app_graph df hm] at heq
    rcases (ord_of_mem_omega hk).trichotomy (ord_of_mem_omega hm) with hlt | heq' | hgt
    · have h := cantorBlock_strict_mono oM h0M hlimM hβ_ord hβ_M hk hm hlt
      rw [heq] at h; exact (mem_not_self _ h).elim
    · exact heq'
    · have h := cantorBlock_strict_mono oM h0M hlimM hβ_ord hβ_M hm hk hgt
      rw [heq] at h; exact (mem_not_self _ h).elim
  · obtain ⟨k, hk, rfl⟩ := (mem_cantorSet_iff dβ).mp hy
    exact ⟨k, hk, app_graph df hk⟩

/-! ## Section 3: Master Single-Hit Lock (`cantorBlock_single_hit_pins`) -/

/-- **Single-Hit Full Lock Theorem (first-order `ZF`):**
If `cM : ClosedLimit M` (`M ∈ ζ`, `cζ : ClosedLimit ζ`) and `q : V_ζ ≺ V_ζ` maps ANY single
`cantorBlock M β k` to ANY `cantorBlock M β m` (`k, m ∈ ω`), then simultaneously:
`app q M = M`, `m = k`, and `app q (β k) = β k`. -/
theorem cantorBlock_single_hit_pins {ζ q M k m : V} {β : V → V}
    (cζ : ClosedLimit ζ) (cM : ClosedLimit M) (hMζ : M ∈ ζ)
    (hβ_ord : ∀ n, n ∈ omega V → Ord (β n))
    (hβ_M : ∀ n, n ∈ omega V → β n ∈ M)
    (eq : Elementary (vRank ζ) q)
    (hk : k ∈ omega V) (hm : m ∈ omega V)
    (hhit : app q (cantorBlock M β k) = cantorBlock M β m) :
    app q M = M ∧ m = k ∧ app q (β k) = β k := by
  have oM : Ord M := cM.ord
  have h0M : (∅ : V) ∈ M := cM.ord.mem_trans cM.omega_mem empty_mem_omega
  have hlimM : ∀ u, u ∈ M → succ u ∈ M := cM.limit
  have hMM : M ∈ vRank ζ := ord_mem_vRank cζ.ord hMζ
  have oqM : Ord (app q M) := (eq.preserves_MP1 (MP.Ord_mp cζ) hMM).mp oM
  have hACqM : IsAddClosed (app q M) :=
    (eq.preserves_MP1 (IsAddClosed_mp cζ) hMM).mp cM.isAddClosed
  have h0qM : (∅ : V) ∈ app q M := hACqM.2.1
  have hlimqM : ∀ u, u ∈ app q M → succ u ∈ app q M := hACqM.2.2.1
  obtain ⟨hB_ord, _, _, hB_le⟩ := muBlock_props oM h0M hlimM
  have hB_in_ζ : ∀ n, n ∈ omega V → app (muBlock M) n ∈ ζ := by
    refine omega_induction (fun n => app (muBlock M) n ∈ ζ) (by definable) ?_ ?_
    · rw [muBlock_zero]; exact hMζ
    · intro n hn ih; rw [muBlock_succ hn]
      exact ordAdd_mem_closedLimit cζ (hB_ord n hn) oM ih hMζ
  have hq_block : ∀ n, n ∈ omega V → app q (app (muBlock M) n) = app (muBlock (app q M)) n := by
    refine omega_induction
      (fun n => app q (app (muBlock M) n) = app (muBlock (app q M)) n) (by definable) ?_ ?_
    · rw [muBlock_zero, muBlock_zero]
    · intro n hn ih
      rw [muBlock_succ hn, muBlock_succ hn,
        eq.ordAdd_map cζ (hB_ord n hn) oM (ord_mem_vRank cζ.ord (hB_in_ζ n hn)) hMM, ih]
  have hβk_M : β k ∈ vRank ζ := ord_mem_vRank cζ.ord (cζ.ord.mem_trans hMζ (hβ_M k hk))
  have hoqβk : Ord (app q (β k)) := (eq.preserves_MP1 (MP.Ord_mp cζ) hβk_M).mp (hβ_ord k hk)
  have hq_ak : app q (cantorBlock M β k) =
      ordAdd (app (muBlock (app q M)) k) (app q (β k)) := by
    unfold cantorBlock
    rw [eq.ordAdd_map cζ (hB_ord k hk) (hβ_ord k hk)
      (ord_mem_vRank cζ.ord (hB_in_ζ k hk)) hβk_M, hq_block k hk]
  -- Step 1: Pin `app q M = M`
  have hfixM : app q M = M := by
    rcases (oM.subset_iff oqM).mp (elem_ord_le_map cζ eq hMζ) with hlt | heq
    · have hBm_in_qM : app (muBlock M) (succ m) ∈ app q M :=
        isAddClosed_muBlock_mem hACqM hlt (succ m) (succ_mem_omega hm)
      have ham_lt_Bm : cantorBlock M β m ∈ app (muBlock M) (succ m) :=
        ordAdd_muBlock_lt_next oM h0M hlimM hm (hβ_M m hm)
      have ham_in_qM : cantorBlock M β m ∈ app q M :=
        oqM.mem_trans hBm_in_qM ham_lt_Bm
      have hqM_le_qak : app q M ⊆ app q (cantorBlock M β k) := by
        intro w hw
        rw [hq_ak]
        have h1 : w ∈ app (muBlock (app q M)) k := muBlock_ge_base oqM h0qM hlimqM hk w hw
        exact ordAdd_le_left hoqβk _ h1
      have hbad : cantorBlock M β m ∈ cantorBlock M β m := by
        have h := hqM_le_qak _ ham_in_qM
        rw [hhit] at h; exact h
      exact (mem_not_self _ hbad).elim
    · exact heq.symm
  -- Step 2: Pin `m = k`
  have hqβk_in_M : app q (β k) ∈ M := by
    have h1 := (eq.mem_iff hβk_M hMM).mp (hβ_M k hk)
    rwa [hfixM] at h1
  have heq_blocks : ordAdd (app (muBlock M) k) (app q (β k)) =
      ordAdd (app (muBlock M) m) (β m) := by
    rw [hq_ak, hfixM] at hhit
    exact hhit
  have hmk : m = k := by
    rcases (ord_of_mem_omega hk).trichotomy (ord_of_mem_omega hm) with hkm | heq | hgt
    · have h1 : ordAdd (app (muBlock M) k) (app q (β k)) ∈ app (muBlock M) (succ k) :=
        ordAdd_muBlock_lt_next oM h0M hlimM hk hqβk_in_M
      have hsk_le : succ k = m ∨ succ k ∈ m := by
        have hsub : succ k ⊆ m := fun u hu => by
          rcases mem_succ.mp hu with h | rfl
          · exact (ord_of_mem_omega hm).mem_trans hkm h
          · exact hkm
        rcases ((ord_of_mem_omega hk).succ.subset_iff (ord_of_mem_omega hm)).mp hsub with h | h
        · exact .inr h
        · exact .inl h
      have h2 : ordAdd (app (muBlock M) k) (app q (β k)) ∈ app (muBlock M) m :=
        hB_le (succ k) m (succ_mem_omega hk) hm hsk_le _ h1
      have h3 := ordAdd_le_left (hβ_ord m hm) _ h2
      rw [← heq_blocks] at h3
      exact (mem_not_self _ h3).elim
    · exact heq.symm
    · have h1 : ordAdd (app (muBlock M) m) (β m) ∈ app (muBlock M) (succ m) :=
        ordAdd_muBlock_lt_next oM h0M hlimM hm (hβ_M m hm)
      have hsm_le : succ m = k ∨ succ m ∈ k := by
        have hsub : succ m ⊆ k := fun u hu => by
          rcases mem_succ.mp hu with h | rfl
          · exact (ord_of_mem_omega hk).mem_trans hgt h
          · exact hgt
        rcases ((ord_of_mem_omega hm).succ.subset_iff (ord_of_mem_omega hk)).mp hsub with h | h
        · exact .inr h
        · exact .inl h
      have h2 : ordAdd (app (muBlock M) m) (β m) ∈ app (muBlock M) k :=
        hB_le (succ m) k (succ_mem_omega hm) hk hsm_le _ h1
      have h3 := ordAdd_le_left hoqβk _ h2
      rw [heq_blocks] at h3
      exact (mem_not_self _ h3).elim
  -- Step 3: Pin `app q (β k) = β k`
  rw [hmk] at heq_blocks
  exact ⟨hfixM, hmk, ordAdd_left_cancel hoqβk (hβ_ord k hk) heq_blocks⟩

/-! ## Section 4: Master Cofinal-Fix Lemma, `two_maps`, `localWitness`, & Headline Refutations -/

theorem InfiniteOverlapCountableOrd.cantor_cofinal_fix {δ M ζ : V} {β : V → V}
    (io : InfiniteOverlapCountableOrd δ)
    (cζ : ClosedLimit ζ) (cM : ClosedLimit M) (hδζ : δ ∈ ζ) (hMζ : M ∈ ζ)
    (dβ : T₁ β)
    (hβ_ord : ∀ k, k ∈ omega V → Ord (β k))
    (hβ_M : ∀ k, k ∈ omega V → β k ∈ M)
    (habvζ : aboveSet (cantorSet M β) ∈ ζ) :
    ∃ q, Elementary (vRank ζ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      app q M = M ∧
      (∀ K, K ∈ omega V → ∃ k, k ∈ omega V ∧ K ⊆ k ∧ app q (β k) = β k) := by
  have oM : Ord M := cM.ord
  have h0M : (∅ : V) ∈ M := cM.ord.mem_trans cM.omega_mem empty_mem_omega
  have hlimM : ∀ u, u ∈ M → succ u ∈ M := cM.limit
  have hcnt : IsCountableOrdSet (cantorSet M β) :=
    cantorSet_countable dβ oM h0M hlimM hβ_ord hβ_M
  have hsub : cantorSet M β ⊆ aboveSet (cantorSet M β) :=
    fun y hy => mem_aboveSet (hcnt.1 y hy) hy
  have hset_M : cantorSet M β ∈ vRank ζ :=
    cζ.sub_mem (ord_mem_vRank cζ.ord habvζ) hsub
  obtain ⟨q, eq, hcrit, hcof⟩ := io.2 (cantorSet M β) hcnt ζ cζ hδζ hset_M
  have hx0 : cantorBlock M β ∅ ∈ cantorSet M β :=
    (mem_cantorSet_iff dβ).mpr ⟨∅, empty_mem_omega, rfl⟩
  obtain ⟨y0, hy0, _, hqy0⟩ := hcof _ hx0
  obtain ⟨k0, hk0, rfl⟩ := (mem_cantorSet_iff dβ).mp hy0
  obtain ⟨m0, hm0, hq0_eq⟩ := (mem_cantorSet_iff dβ).mp hqy0
  obtain ⟨hfixM, _, _⟩ :=
    cantorBlock_single_hit_pins cζ cM hMζ hβ_ord hβ_M eq hk0 hm0 hq0_eq.symm
  refine ⟨q, eq, hcrit, hfixM, fun K hK => ?_⟩
  have hxK : cantorBlock M β K ∈ cantorSet M β :=
    (mem_cantorSet_iff dβ).mpr ⟨K, hK, rfl⟩
  obtain ⟨y, hy, hxy, hqy⟩ := hcof _ hxK
  obtain ⟨k, hk, rfl⟩ := (mem_cantorSet_iff dβ).mp hy
  obtain ⟨m, hm, hqm⟩ := (mem_cantorSet_iff dβ).mp hqy
  have hKk : K ⊆ k := by
    rcases (ord_of_mem_omega hK).trichotomy (ord_of_mem_omega hk) with hlt | heq | hgt
    · exact (ord_of_mem_omega hk).mem_subset hlt
    · rw [heq]; exact fun _ w => w
    · have h := cantorBlock_strict_mono oM h0M hlimM hβ_ord hβ_M hk hK hgt
      exact (mem_not_self _ ((cantorBlock_ord oM h0M hlimM hβ_ord hK).mem_trans h hxy)).elim
  obtain ⟨_, _, hfixβk⟩ :=
    cantorBlock_single_hit_pins cζ cM hMζ hβ_ord hβ_M eq hk hm hqm.symm
  exact ⟨k, hk, hKk, hfixβk⟩

theorem InfiniteOverlapCountableOrd.two_maps {δ : V}
    (io : InfiniteOverlapCountableOrd δ) :
    ∃ h d e : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ Landing h d ∧ Landing h e ∧
      app d h ∈ app e h ∧ (∀ x, x ∈ δ → app d x = app e x) := by
  have od : Ord δ := io.1
  let H := recGraph δ (fun x y => x ∈ y) (nextTest δ (F_land δ))
  have dfF : T₂ (F_land δ) := F_land_df δ
  have dH : T₁ (app H) := by definable
  have hH_rec : ∀ i, i ∈ δ → app H i = nextTest δ (F_land δ) i H := fun i hi =>
    (mem_wfOn δ).rec_eq (by definable) (nextTest_def δ dfF) (nextTest_local od dfF) hi
  have hH_spec : ∀ i, i ∈ δ → Ord (app H i) ∧ Thin (app H i) ∧ δ ∈ app H i ∧
      ∀ x, x ∈ i → ∀ z, z ∈ funcs δ δ → Ord (F_land δ (app H x) z) → F_land δ (app H x) z ∈ app H i := by
    intro i hi
    rw [hH_rec i hi]
    let B := fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)
    have db : T₁ B := by unfold B; definable
    obtain ⟨o, t, cover⟩ := past_spec (fun _ ha => exists_thin_above ha) (bin (up δ δ) (un (repl i B)))
    refine ⟨o, t, cover _ od (mem_bin.mpr (.inl (mem_up.mpr (.inl rfl)))), ?_⟩
    intro x hx z hz ofv
    have dz : T₁ (F_land δ (app H x)) := by definable
    exact cover _ ofv (mem_bin.mpr (.inr (mem_un.mpr
      ⟨B x, (mem_repl db).mpr ⟨x, hx, rfl⟩, (mem_repl dz).mpr ⟨z, hz, rfl⟩⟩)))
  let θ := aboveSet (repl δ (app H))
  have oθ : Ord θ := ord_aboveSet _
  have hH_in_θ : ∀ i, i ∈ δ → app H i ∈ θ := fun i hi =>
    mem_aboveSet (hH_spec i hi).1 ((mem_repl dH).mpr ⟨i, hi, rfl⟩)
  obtain ⟨M, cM, hδM, _⟩ := exists_closedLimit_above od.succ
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have hδ_in_M : δ ∈ M := cM.ord.mem_trans hδM (self_mem_succ δ)
  let cβ : V → V := fun _ => δ
  have dcβ : T₁ cβ := by unfold cβ; definable
  let topOrd := bin (succ θ) (bin (succ (aboveSet (cantorSet M cβ))) (succ M))
  have otop : Ord topOrd :=
    ord_bin oθ.succ (ord_bin (ord_aboveSet (cantorSet M cβ)).succ cM.ord.succ)
  obtain ⟨ζ, cζ, htopζ, hextra⟩ := exists_closedLimit_above otop
    (extraLand δ) (extraLand_df δ) (fun β _ => ord_extraLand δ β)
  have hM := trans_vRank cζ.ord
  have hθζ : θ ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ θ)))
  have hθM : θ ∈ vRank ζ := ord_mem_vRank cζ.ord hθζ
  have habvζ : aboveSet (cantorSet M cβ) ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inl (self_mem_succ _)))))
  have hMζ : M ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inr (self_mem_succ _)))))
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans hMζ hδ_in_M
  have hδ_v : δ ∈ vRank ζ := ord_mem_vRank cζ.ord hδζ
  have hHM : H ∈ vRank ζ := by
    have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
      (by definable) (nextTest_def δ dfF)
    have hfun : IsFun H δ θ := by
      refine ⟨?_, hH_in_θ⟩
      apply ext; intro z; unfold H recGraph
      rw [mem_graph drv, mem_graph (by definable)]
      exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph drv hx]
    exact hM _ (cζ.funcs_mem hδ_v hθM) _ (mem_funcs.mpr hfun)
  have hH_op : ∀ x y, op x y ∈ H ↔ x ∈ δ ∧ y = app H x := by
    have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
      (by definable) (nextTest_def δ dfF)
    intro x y; unfold H recGraph; rw [mem_graph drv]
    constructor
    · rintro ⟨u, hu, heq⟩; obtain ⟨rfl, rfl⟩ := op_inj heq
      exact ⟨hu, (app_graph drv hu).symm⟩
    · rintro ⟨hx, rfl⟩; exact ⟨x, hx, by rw [app_graph drv hx]⟩
  have hH_is : IsTestSeqO (vRank ζ) δ H := by
    refine ⟨fun w hw => ?_, fun i hi => ?_⟩
    · have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
        (by definable) (nextTest_def δ dfF)
      obtain ⟨x, hx, rfl⟩ := (mem_graph drv).mp hw
      exact ⟨x, hx, _, (op_parts hM (hM _ hHM _ hw)).2, rfl⟩
    · have hiH := hH_spec i hi
      have hHiM : app H i ∈ vRank ζ := hM _ hθM _ (hH_in_θ i hi)
      let Bi := bin (up δ δ) (un (repl i (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z))))
      have hBi_sub : Bi ⊆ app H i := by
        intro u hu
        rcases mem_bin.mp hu with h1 | h2
        · rcases mem_up.mp h1 with rfl | rfl <;> exact hiH.2.2.1
        · obtain ⟨S, hS, huS⟩ := mem_un.mp h2
          have db : T₁ (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)) := by definable
          obtain ⟨x, hx, rfl⟩ := (mem_repl db).mp hS
          have dz : T₁ (F_land δ (app H x)) := by definable
          obtain ⟨z, hz, rfl⟩ := (mem_repl dz).mp huS
          exact hiH.2.2.2 x hx z hz (ord_F_land δ (app H x) z)
      have hBiM : Bi ∈ vRank ζ := cζ.sub_mem hHiM hBi_sub
      refine ⟨app H i, hHiM, (hH_op i _).mpr ⟨hi, rfl⟩,
        fun h' _ hh' => ((hH_op i h').mp hh').2, hiH.1, Bi, hBiM, fun u _ => ?_, hH_rec i hi⟩
      unfold Bi; rw [mem_bin, mem_up, mem_un]
      have db : T₁ (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)) := by definable
      constructor
      · rintro ((rfl | rfl) | ⟨S, hS, huS⟩)
        · exact .inl rfl
        · exact .inl rfl
        · obtain ⟨x, hx, rfl⟩ := (mem_repl db).mp hS
          have dz : T₁ (F_land δ (app H x)) := by definable
          obtain ⟨z, hz, rfl⟩ := (mem_repl dz).mp huS
          have hxδ := od.mem_trans hi hx
          have hfl := IsFLandO_iff_eq cζ (k := F_land δ (app H x) z) hextra (hH_spec x hxδ).1
            (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδ_v hδ_v) _ hz)
          exact .inr ⟨x, hx, z, hz, hfl.2.mpr rfl⟩
      · rintro (rfl | ⟨x, hx, z, hz, hfl⟩)
        · exact .inl (.inl rfl)
        · have hxδ := od.mem_trans hi hx
          have heq := (IsFLandO_iff_eq cζ (k := u) hextra (hH_spec x hxδ).1
            (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδ_v hδ_v) _ hz)).2.mp hfl
          subst heq
          have dz : T₁ (F_land δ (app H x)) := by definable
          exact .inr ⟨_, (mem_repl db).mpr ⟨x, hx, rfl⟩, (mem_repl dz).mpr ⟨z, hz, rfl⟩⟩
  have hH_uniq : ∀ g, g ∈ vRank ζ → IsTestSeqO (vRank ζ) δ g → g = H := by
    intro g hgM ⟨hg_dom, hg_step⟩
    have hval : ∀ i, i ∈ δ → app g i = app H i := by
      refine od.induction (fun i => app g i = app H i) (by definable) ?_
      intro i hi ih
      obtain ⟨h, hhM, hoph, huniq, _, B, hBM, hBspec, hpast⟩ := hg_step i hi
      have hgi_eq : app g i = h := by
        unfold app
        exact desc_eq (x := h) hoph fun w hw => huniq w (op_parts hM (hM _ hgM _ hw)).2 hw
      let Bi := bin (up δ δ) (un (repl i (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z))))
      have hBi_eq : B = Bi := by
        apply ext; intro u
        have db : T₁ (fun x => repl (funcs δ δ) (fun z => F_land δ (app H x) z)) := by definable
        have hBi_mem : u ∈ Bi ↔ u = δ ∨ ∃ x, x ∈ i ∧ ∃ z, z ∈ funcs δ δ ∧ u = F_land δ (app H x) z := by
          unfold Bi; rw [mem_bin, mem_up, mem_un]
          constructor
          · rintro ((rfl | rfl) | ⟨S, hS, huS⟩)
            · exact .inl rfl
            · exact .inl rfl
            · obtain ⟨x, hx, rfl⟩ := (mem_repl db).mp hS
              have dz : T₁ (F_land δ (app H x)) := by definable
              obtain ⟨z, hz, rfl⟩ := (mem_repl dz).mp huS
              exact .inr ⟨x, hx, z, hz, rfl⟩
          · rintro (rfl | ⟨x, hx, z, hz, rfl⟩)
            · exact .inl (.inl rfl)
            · have dz : T₁ (F_land δ (app H x)) := by definable
              exact .inr ⟨_, (mem_repl db).mpr ⟨x, hx, rfl⟩, (mem_repl dz).mpr ⟨z, hz, rfl⟩⟩
        constructor
        · intro huB
          have huM : u ∈ vRank ζ := hM _ hBM _ huB
          rcases (hBspec u huM).mp huB with heq | ⟨x, hx, z, hz, hfl⟩
          · exact hBi_mem.mpr (.inl heq)
          · rw [ih x hx] at hfl
            have hxδ := od.mem_trans hi hx
            have heq := (IsFLandO_iff_eq cζ (k := u) hextra (hH_spec x hxδ).1
              (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδ_v hδ_v) _ hz)).2.mp hfl
            exact hBi_mem.mpr (.inr ⟨x, hx, z, hz, heq⟩)
        · intro huBi
          rcases hBi_mem.mp huBi with heq | ⟨x, hx, z, hz, rfl⟩
          · rw [heq]; exact (hBspec δ hδ_v).mpr (.inl rfl)
          · have hxδ := od.mem_trans hi hx
            have hfl := IsFLandO_iff_eq cζ (k := F_land δ (app H x) z) hextra (hH_spec x hxδ).1
              (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδ_v hδ_v) _ hz)
            exact (hBspec _ hfl.1).mpr (.inr ⟨x, hx, z, hz, by rw [ih x hx]; exact hfl.2.mpr rfl⟩)
      rw [hgi_eq, hpast, hBi_eq, hH_rec i hi]
      rfl
    apply ext; intro w
    constructor
    · intro hw
      obtain ⟨i, hi, h, hhM, rfl⟩ := hg_dom w hw
      obtain ⟨h0, _, hoph0, huniq0, _⟩ := hg_step i hi
      have heq1 : h = h0 := huniq0 h hhM hw
      have heq2 : app g i = h0 := desc_eq (x := h0) hoph0
        fun u hu => huniq0 u (op_parts hM (hM _ hgM _ hu)).2 hu
      rw [heq1, ← heq2, hval i hi]
      exact (hH_op i _).mpr ⟨hi, rfl⟩
    · intro hw
      obtain ⟨i, hi, heq⟩ := (mem_graph (@defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
        (by definable) (nextTest_def δ dfF))).mp hw
      have hw' : w = op i (app H i) := by
        rw [heq]; congr 1
        exact (app_graph (@defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
          (by definable) (nextTest_def δ dfF)) hi).symm
      rw [hw', ← hval i hi]
      obtain ⟨h0, _, hoph0, huniq0, _⟩ := hg_step i hi
      have heq2 : app g i = h0 := desc_eq (x := h0) hoph0
        fun u hu => huniq0 u (op_parts hM (hM _ hgM _ hu)).2 hu
      rwa [heq2]
  obtain ⟨j, ej, ⟨c, cp, hcδ⟩, _, hcof⟩ :=
    io.cantor_cofinal_fix cζ cM hδζ hMζ dcβ (fun _ _ => od) (fun _ _ => hδ_in_M) habvζ
  obtain ⟨_, _, _, hfixδ⟩ := hcof ∅ empty_mem_omega
  have hfixH : app j H = H := by
    have h1 := (ej.preserves_MP2 (MP.IsTestSeqO_mp cζ) hδ_v hHM).mp hH_is
    rw [hfixδ] at h1
    exact hH_uniq (app j H) (ej.1.app hHM) h1
  have actδ := ej.action_of_closedLimit cζ hδ_v hfixδ
  have hcc : c ∈ app j c := (actδ.increasing od hcδ).resolve_left (Ne.symm cp.2.1)
  obtain ⟨oh, th, dh, _⟩ := hH_spec c hcδ
  have hhM : app H c ∈ vRank ζ := hM _ hθM _ (hH_in_θ c hcδ)
  have pj : Landing (app H c) j := ej.landing_of_closedLimit cζ oh hhM th
  have bad : app j (app H c) ≠ F_land δ (app H c) (graph δ (app j)) := by
    intro heq
    have hev : app H (app j c) = F_land δ (app H c) (graph δ (app j)) := by
      have h1 := ej.preserves_MT2 (MT.app_mt cζ) hHM (hM _ hδ_v _ hcδ)
      rw [hfixH] at h1
      exact h1.symm.trans heq
    have hz : graph δ (app j) ∈ funcs δ δ :=
      mem_funcs.mpr (isFun_graph (by definable) actδ.ord)
    have all := hH_spec (app j c) (actδ.ord c hcδ)
    have ofv : Ord (F_land δ (app H c) (graph δ (app j))) := hev ▸ all.1
    have hlt := all.2.2.2 c hcc (graph δ (app j)) hz ofv
    rw [← hev] at hlt
    exact mem_not_self _ hlt
  let h := app H c
  have wit : ∃ i : V, Landing h i ∧ graph δ (app i) = graph δ (app j) ∧ app i h ≠ app j h := by
    apply Classical.byContradiction
    intro hn
    apply bad
    symm
    unfold F_land
    apply desc_eq ⟨j, pj, rfl, rfl⟩
    rintro k ⟨i, pi, eq, rfl⟩
    exact Classical.byContradiction fun ne => hn ⟨i, pi, eq, ne⟩
  obtain ⟨i, pi, eq, ne⟩ := wit
  have matchOn : ∀ x, x ∈ δ → app i x = app j x := by
    intro x hx
    have di : T₁ (app i) := by definable
    have dj : T₁ (app j) := by definable
    rw [← app_graph di hx, eq, app_graph dj hx]
  rcases pi.ord.trichotomy pj.ord with lt | same | gt
  · exact ⟨h, i, j, oh, th, dh, pi, pj, lt, matchOn⟩
  · exact (ne same).elim
  · exact ⟨h, j, i, oh, th, dh, pj, pi, gt, fun x hx => (matchOn x hx).symm⟩

theorem InfiniteOverlapCountableOrd.localWitness {δ h s : V}
    (io : InfiniteOverlapCountableOrd δ)
    (oh : Ord h) (th : Thin h) (dh : δ ∈ h) (ls : ListAt h s)
    (each : ∀ n, n ∈ omega V → app s n ∈ KW h h) :
    row h s ∈ δ ∧ ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
      LocalGood h t ∧ Pass h s t ∧ app t (row h s) ≠ row h s := by
  have od : Ord δ := io.1
  obtain ⟨h', oh', th', hh'⟩ := exists_thin_above oh
  have hbound : IsFun (kRank h h) (KW h h) h' := th.bound oh th' oh' hh'
  have hrk_mem : ∀ n, n ∈ omega V → app (kRank h h) (app s n) ∈ h' := fun n hn =>
    hbound.app (each n hn)
  let pred1I : V → V := fun n => desc (fun k => n = succ k)
  have dpred1I : T₁ pred1I := by unfold pred1I; definable
  have hpred1I_succ : ∀ k, k ∈ omega V → pred1I (succ k) = k := by
    intro k hk; unfold pred1I
    exact desc_eq rfl (fun w hw => succ_inj_ord
      ((ord_of_mem_omega hk).succ.mem (hw.symm ▸ self_mem_succ w))
      (ord_of_mem_omega hk) hw.symm)
  let seq : V → V := fun n =>
    ifSet (n = ∅) h (app (kRank h h) (app s (pred1I n)))
  have dseq : T₁ seq := by
    intro Γ n dn; unfold seq
    exact ifSet_df (.eq dn (.par ∅)) (.par h)
      (app_df (.par (kRank h h)) (app_df (.par s) (dpred1I dn)))
  have hseq0 : seq ∅ = h := by unfold seq; rw [ifSet_pos rfl]
  have hseq_succ : ∀ k, k ∈ omega V → seq (succ k) = app (kRank h h) (app s k) := by
    intro k hk; unfold seq
    rw [ifSet_neg (neEmpty_of_mem (self_mem_succ k)), hpred1I_succ k hk]
  have hseq_ord : ∀ n, n ∈ omega V → Ord (seq n) := by
    intro n hn
    rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
    · rw [hseq0]; exact oh
    · rw [hseq_succ k hk]; exact oh'.mem (hrk_mem k hk)
  let fSeq := graph (omega V) seq
  have hfSeq_ord : ∀ n, n ∈ omega V → Ord (app fSeq n) := by
    intro n hn; rw [app_graph dseq hn]; exact hseq_ord n hn
  let β_fn : V → V := betaVal h' fSeq
  have dβ : T₁ β_fn := betaVal_df h' fSeq
  have hβ_ord : ∀ k, k ∈ omega V → Ord (β_fn k) := ord_betaVal oh' hfSeq_ord
  let B := aboveSet (repl (omega V) β_fn)
  have oB : Ord B := ord_aboveSet _
  obtain ⟨M, cM, hBM, _⟩ := exists_closedLimit_above oB.succ
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have hβ_M : ∀ k, k ∈ omega V → β_fn k ∈ M := fun k hk =>
    cM.ord.mem_trans hBM (oB.succ.mem_trans (self_mem_succ B)
      (mem_aboveSet (hβ_ord k hk) ((mem_repl dβ).mpr ⟨k, hk, rfl⟩)))
  let topOrd := bin (succ (aboveSet (cantorSet M β_fn))) (bin (succ M) (succ (succ h')))
  have otop : Ord topOrd :=
    ord_bin (ord_aboveSet (cantorSet M β_fn)).succ (ord_bin cM.ord.succ oh'.succ.succ)
  obtain ⟨ζ, cζ, htopζ, _⟩ := exists_closedLimit_above otop
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have habvζ : aboveSet (cantorSet M β_fn) ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ _)))
  have hMζ : M ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inl (self_mem_succ _)))))
  have hsh'ζ : succ h' ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (mem_bin.mpr (.inr (self_mem_succ _)))))
  have hh'ζ : h' ∈ ζ := cζ.ord.mem_trans hsh'ζ (self_mem_succ h')
  have hhζ : h ∈ ζ := cζ.ord.mem_trans hh'ζ hh'
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans hhζ dh
  have hh'M : h' ∈ vRank ζ := ord_mem_vRank cζ.ord hh'ζ
  have hhM : h ∈ vRank ζ := ord_mem_vRank cζ.ord hhζ
  have hseq_ζ : ∀ n, n ∈ omega V → seq n ∈ ζ := by
    intro n hn
    rcases omega_zero_or_succ hn with rfl | ⟨k, hk, rfl⟩
    · rw [hseq0]; exact hhζ
    · rw [hseq_succ k hk]; exact cζ.ord.mem_trans hh'ζ (hrk_mem k hk)
  have hfSeq_ζ : ∀ n, n ∈ omega V → app fSeq n ∈ ζ := by
    intro n hn; rw [app_graph dseq hn]; exact hseq_ζ n hn
  have hβ_ζ : ∀ k, k ∈ omega V → β_fn k ∈ ζ :=
    fun k hk => cζ.ord.mem_trans hMζ (hβ_M k hk)
  obtain ⟨j, ej, ⟨c, cp, hcδ⟩, _, hcof⟩ :=
    io.cantor_cofinal_fix cζ cM hδζ hMζ dβ hβ_ord hβ_M habvζ
  obtain ⟨n0, hn0, _, hfn0⟩ := hcof ∅ empty_mem_omega
  have hfixh' : app j h' = h' :=
    (betaVal_fixed_downward cζ ej oh' hh'ζ hfSeq_ord hfSeq_ζ hβ_ζ n0 hn0 hfn0).1
  have hfix_seq : ∀ m, m ∈ omega V → app j (seq m) = seq m := by
    intro m hm
    obtain ⟨n, hn, hmn, hfn⟩ := hcof m hm
    have hfapp := (betaVal_fixed_downward cζ ej oh' hh'ζ hfSeq_ord hfSeq_ζ hβ_ζ n hn hfn).2 m hm hmn
    rwa [app_graph dseq hm] at hfapp
  have hfixh : app j h = h := by
    have h0 := hfix_seq ∅ empty_mem_omega; rwa [hseq0] at h0
  have hfix_rk : ∀ k, k ∈ omega V →
      app j (app (kRank h h) (app s k)) = app (kRank h h) (app s k) := by
    intro k hk
    have h1 := hfix_seq (succ k) (succ_mem_omega hk); rwa [hseq_succ k hk] at h1
  have hfix_sh' : app j (succ h') = succ h' := by
    rw [ej.preserves_MT1 (MT.succ_mt cζ) hh'M, hfixh']
  have act' := ej.action_of_closedLimit cζ (cζ.succ_mem hh'M) hfix_sh'
  have tst := act'.tests oh'.succ (agree_refl _ _) (mem_succ.mpr (.inl hh')) hfixh
  have hfix_s : app j s = s := by
    apply tst.2 s ls
    intro k hk
    exact tst.fixed oh (th.kwf oh) (each k hk) (mem_succ.mpr (.inl (hrk_mem k hk))) (hfix_rk k hk)
  have hfix_sh : app j (succ h) = succ h := by
    rw [ej.preserves_MT1 (MT.succ_mt cζ) hhM, hfixh]
  have m : LowerMap (succ h) (localRecord (succ h)) j :=
    ej.lowerMap_of_closedLimit cζ oh.succ (cζ.succ_mem hhM) hfix_sh
  let f := graph (arena (succ h)) (app j)
  have d : T₁ (app j) := by definable
  have r : Agree (succ h) j f := fun _ hi => app_graph d hi
  have ht : f ∈ funcs (arena (succ h)) (arena (succ h)) :=
    mem_funcs.mpr (isFun_graph d m.closed)
  have hh := self_mem_succ h
  have live := (m.good oh.succ hh hfixh r).toRowGood oh
  have pass := m.passing oh.succ hh hfixh r (th.kwf oh) ls each hfix_s
  have hch := oh.mem_trans dh hcδ
  have moved : app f c ≠ c := by
    rw [r c (arena_ord oh.succ (oh.succ.mem_trans hh hch))]
    exact cp.2.1
  obtain ⟨mem, le⟩ := row_min oh ls (mem_rowMoves.mpr ⟨hch, f, ht, live, pass, moved⟩)
  obtain ⟨hr, w⟩ := mem_rowMoves.mp mem
  exact ⟨od.subset_mem (oh.mem hr) hcδ le, w⟩

/-- **Headline Pure-`ZF` Refutation (`Bk.no_infiniteOverlapCountableOrd`):** -/
theorem no_infiniteOverlapCountableOrd : ¬ ∃ δ : V, InfiniteOverlapCountableOrd δ := by
  rintro ⟨δ, io⟩
  obtain ⟨h, d, e, oh, th, dh, md, me, kl, agree⟩ := io.two_maps
  obtain ⟨b, s, w⟩ := build_series md me kl
  obtain ⟨xd, t, ht, g, pass, moved⟩ := io.localWitness oh th dh w.list w.each
  have xh := oh.mem_trans dh xd
  have keep := w.fixes_move md me kl ht g pass xh
  rw [agree _ xd] at keep
  have val := (me.2.2.2.2.2 t ht g).2.2 _ xh
  have l := g.low _ xh
  have step := l.2.resolve_left (Ne.symm moved)
  have strict := me.2.2.2.1 _ xh _ l.1 step
  rw [val, keep] at strict
  exact mem_not_self _ strict

end

/-! ## Section 5: First-Order `ZF` Model Lift (`Bk.ModelsZFAxioms`) -/

theorem ModelsZFAxioms.no_infiniteOverlapCountableOrd {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, InfiniteOverlapCountableOrd δ := by
  letI := m.modelsZF.interface
  exact Bk.no_infiniteOverlapCountableOrd

end Bk

#print axioms Bk.ClosedLimit.isAddClosed
#print axioms Bk.IsAddClosed_mp
#print axioms Bk.cantorBlock_single_hit_pins
#print axioms Bk.InfiniteOverlapCountableOrd.cantor_cofinal_fix
#print axioms Bk.no_infiniteOverlapCountableOrd
#print axioms Bk.ModelsZFAxioms.no_infiniteOverlapCountableOrd
