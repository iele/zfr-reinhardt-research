import ElemPreserves2
import TwoMaps
import Derivation

/-!
# End-to-End First-Order ZF Refutation of `[Ord]^ω`-Proto Rank-Berkeley (Theorem R4-1)

Proves directly from `[ZF V]` — and hence in every model `m : ModelsZFAxioms V` of the
first-order axioms of ZF — that no ordinal `δ` is `[Ord]^ω`-proto Rank-Berkeley
(`OrdOmegaProtoRankBerkeley δ`).

Both calls to the proto-Berkeley hypothesis in `TwoMaps.lean` (`two_maps` and `localWitness`)
are executed using only `j : V_ζ ≺ V_ζ` fixing a single bounded order-type-`ω` set of ordinals
`A ⊆ ζ` (`A ∈ V_ζ`), via:
1. Call #1 (`two_maps`): `A_δ = {δ + n : n < ω}` inside a `ClosedLimit ζ` reflecting landing
   witnesses for `F_land δ`, forcing `j(δ) = δ` and `j(H) = H`, yielding twin landings `d, e`.
2. Call #2 (`localWitness`): `A = {δ, h, h'} ∪ {h'·(n+1) + rk_h(s_n) : n < ω}` inside a
   `ClosedLimit ζ`, forcing `j(δ) = δ`, `j(h) = h`, `j(h') = h'`, `j(rk_h(s_n)) = rk_h(s_n)`,
   hence `j(s) = s` via `Tests.fixed`, and executing `LocalRows.lean` at `succ h`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## 1. Generic least-ordinal helper and reflection for `F_land` -/

def leastOrd (p : V → Prop) : V :=
  desc (fun α => Ord α ∧ p α ∧ ∀ β, Ord β → p β → α ⊆ β)

theorem leastOrd_spec {p : V → Prop} (dp : D₁ p) (hex : ∃ α, Ord α ∧ p α) :
    Ord (leastOrd p) ∧ p (leastOrd p) ∧ ∀ β, Ord β → p β → leastOrd p ⊆ β := by
  obtain ⟨α, oα, hpα⟩ := hex
  let S := sep (succ α) p
  have hαS : α ∈ S := (mem_sep dp).mpr ⟨self_mem_succ α, hpα⟩
  obtain ⟨m, hmS, hmin⟩ := oα.succ.minimal (fun _ h => ((mem_sep dp).mp h).1) (neEmpty_of_mem hαS)
  obtain ⟨hmα, hpm⟩ := (mem_sep dp).mp hmS
  have om := oα.succ.mem hmα
  have hle : ∀ β, Ord β → p β → m ⊆ β := by
    intro β oβ hpβ
    by_cases hβα : β ∈ succ α
    · exact hmin β ((mem_sep dp).mpr ⟨hβα, hpβ⟩)
    · exact fun u hu => oα.succ.of_not_mem oβ hβα u (oα.succ.mem_trans hmα hu)
  have heq : leastOrd p = m := by
    unfold leastOrd
    exact desc_eq (x := m) ⟨om, hpm, hle⟩ fun γ ⟨oγ, hpγ, hγmin⟩ =>
      ext fun u => ⟨hγmin m om hpm u, hle γ oγ hpγ u⟩
  rw [heq]
  exact ⟨om, hpm, hle⟩

theorem ord_leastOrd {p : V → Prop} (dp : D₁ p) : Ord (leastOrd p) := by
  by_cases hex : ∃ α, Ord α ∧ p α
  · exact (leastOrd_spec dp hex).1
  · unfold leastOrd desc
    rw [dif_neg]
    · exact ord_empty
    · rintro ⟨α, hα⟩
      have h := (hα α).mpr rfl
      exact hex ⟨α, h.1, h.2.1⟩

def F_land (δ h z : V) : V :=
  desc (fun k => ∃ i, Landing h i ∧ graph δ (app i) = z ∧ app i h = k)

theorem F_land_df (δ : V) : T₂ (F_land δ) := by
  unfold F_land; definable

theorem ord_F_land (δ h z : V) : Ord (F_land δ h z) := by
  unfold F_land desc
  by_cases hex : ∃ k, ∀ u, (∃ i, Landing h i ∧ graph δ (app i) = z ∧ app i h = u) ↔ u = k
  · rw [dif_pos hex]
    obtain ⟨i, hi, _, heq⟩ := (Classical.choose_spec hex _).mpr rfl
    exact heq ▸ hi.ord
  · rw [dif_neg hex]
    exact ord_empty

def wit1 (δ x : V) : V :=
  leastOrd (fun α => ∃ h z, x = op h z ∧
    ∃ i, i ∈ vRank α ∧ Landing h i ∧ graph δ (app i) = z)

def wit2 (δ x : V) : V :=
  leastOrd (fun α => ∃ h z, x = op h z ∧
    ∃ i₁, i₁ ∈ vRank α ∧ ∃ i₂, i₂ ∈ vRank α ∧
      Landing h i₁ ∧ graph δ (app i₁) = z ∧
      Landing h i₂ ∧ graph δ (app i₂) = z ∧ app i₁ h ≠ app i₂ h)

theorem wit1_df (δ : V) : T₁ (wit1 δ) := by
  unfold wit1 leastOrd; definable

theorem wit2_df (δ : V) : T₁ (wit2 δ) := by
  unfold wit2 leastOrd; definable

theorem ord_wit1 (δ x : V) : Ord (wit1 δ x) :=
  ord_leastOrd (by definable)

theorem ord_wit2 (δ x : V) : Ord (wit2 δ x) :=
  ord_leastOrd (by definable)

def extraLand (δ β : V) : V :=
  bin (un (repl (vRank β) (wit1 δ))) (un (repl (vRank β) (wit2 δ)))

theorem extraLand_df (δ : V) : T₁ (extraLand δ) := by
  intro Γ β dβ
  unfold extraLand
  exact bin_df (un_df (repl_df (vRank_df dβ) (wit1_df δ DT.last)))
    (un_df (repl_df (vRank_df dβ) (wit2_df δ DT.last)))

theorem ord_extraLand (δ β : V) : Ord (extraLand δ β) := by
  apply ord_bin
  · apply ord_un_of_ord_members
    intro y hy
    obtain ⟨x, _, rfl⟩ := (mem_repl (wit1_df δ)).mp hy
    exact ord_wit1 δ x
  · apply ord_un_of_ord_members
    intro y hy
    obtain ⟨x, _, rfl⟩ := (mem_repl (wit2_df δ)).mp hy
    exact ord_wit2 δ x

section LandReflection
variable {ζ δ : V} (cζ : ClosedLimit ζ) (hextra : ∀ β, β ∈ ζ → extraLand δ β ∈ ζ)
include cζ hextra

theorem wit1_mem_zeta {h z : V} (hh : h ∈ vRank ζ) (hz : z ∈ vRank ζ) :
    wit1 δ (op h z) ∈ ζ := by
  have hop : op h z ∈ vRank ζ := cζ.op_mem hh hz
  obtain ⟨β, hβ, hsub⟩ := (mem_vRank_iff cζ.ord).mp hop
  have hopβ : op h z ∈ vRank (succ β) := (mem_vRank_iff (cζ.ord.mem hβ).succ).mpr
    ⟨β, self_mem_succ β, hsub⟩
  have hβ' : succ β ∈ ζ := cζ.limit β hβ
  have he : extraLand δ (succ β) ∈ ζ := hextra (succ β) hβ'
  have hle : wit1 δ (op h z) ⊆ extraLand δ (succ β) := fun u hu =>
    mem_bin.mpr (.inl (mem_un.mpr ⟨wit1 δ (op h z),
      (mem_repl (wit1_df δ)).mpr ⟨op h z, hopβ, rfl⟩, hu⟩))
  exact cζ.ord.subset_mem (ord_wit1 δ (op h z)) (cζ.limit _ he)
    (fun u hu => mem_succ.mpr (.inl (hle u hu)))

theorem wit2_mem_zeta {h z : V} (hh : h ∈ vRank ζ) (hz : z ∈ vRank ζ) :
    wit2 δ (op h z) ∈ ζ := by
  have hop : op h z ∈ vRank ζ := cζ.op_mem hh hz
  obtain ⟨β, hβ, hsub⟩ := (mem_vRank_iff cζ.ord).mp hop
  have hopβ : op h z ∈ vRank (succ β) := (mem_vRank_iff (cζ.ord.mem hβ).succ).mpr
    ⟨β, self_mem_succ β, hsub⟩
  have hβ' : succ β ∈ ζ := cζ.limit β hβ
  have he : extraLand δ (succ β) ∈ ζ := hextra (succ β) hβ'
  have hle : wit2 δ (op h z) ⊆ extraLand δ (succ β) := fun u hu =>
    mem_bin.mpr (.inr (mem_un.mpr ⟨wit2 δ (op h z),
      (mem_repl (wit2_df δ)).mpr ⟨op h z, hopβ, rfl⟩, hu⟩))
  exact cζ.ord.subset_mem (ord_wit2 δ (op h z)) (cζ.limit _ he)
    (fun u hu => mem_succ.mpr (.inl (hle u hu)))

theorem reflect_wit1 {h z : V} (hh : h ∈ vRank ζ) (hz : z ∈ vRank ζ)
    (hw : ∃ i, Landing h i ∧ graph δ (app i) = z) :
    ∃ i, i ∈ vRank ζ ∧ Landing h i ∧ graph δ (app i) = z := by
  obtain ⟨i0, hi0, hgr0⟩ := hw
  obtain ⟨α0, oα0, hi0M⟩ := exists_vRank i0
  have hsp := leastOrd_spec (p := fun α => ∃ h' z', op h z = op h' z' ∧
      ∃ i, i ∈ vRank α ∧ Landing h' i ∧ graph δ (app i) = z')
    (by definable) ⟨α0, oα0, h, z, rfl, i0, hi0M, hi0, hgr0⟩
  obtain ⟨h', z', heq, i, hiα, hli, hgi⟩ := hsp.2.1
  obtain ⟨rfl, rfl⟩ := op_inj heq
  have hαζ : wit1 δ (op h z) ∈ ζ := wit1_mem_zeta cζ hextra hh hz
  exact ⟨i, vRank_sub_of_mem cζ.ord hαζ i hiα, hli, hgi⟩

theorem reflect_wit2 {h z : V} (hh : h ∈ vRank ζ) (hz : z ∈ vRank ζ)
    (hw : ∃ i₁ i₂, Landing h i₁ ∧ graph δ (app i₁) = z ∧
      Landing h i₂ ∧ graph δ (app i₂) = z ∧ app i₁ h ≠ app i₂ h) :
    ∃ i₁, i₁ ∈ vRank ζ ∧ ∃ i₂, i₂ ∈ vRank ζ ∧
      Landing h i₁ ∧ graph δ (app i₁) = z ∧
      Landing h i₂ ∧ graph δ (app i₂) = z ∧ app i₁ h ≠ app i₂ h := by
  obtain ⟨i1, i2, h1, hg1, h2, hg2, hne⟩ := hw
  obtain ⟨α1, oα1, hi1M⟩ := exists_vRank i1
  obtain ⟨α2, oα2, hi2M⟩ := exists_vRank i2
  have obin := ord_bin oα1 oα2
  have h1b : i1 ∈ vRank (bin α1 α2) :=
    vRank_sub_of_sub oα1 obin (fun _ u => mem_bin.mpr (.inl u)) i1 hi1M
  have h2b : i2 ∈ vRank (bin α1 α2) :=
    vRank_sub_of_sub oα2 obin (fun _ u => mem_bin.mpr (.inr u)) i2 hi2M
  have hsp := leastOrd_spec (p := fun α => ∃ h' z', op h z = op h' z' ∧
      ∃ i₁, i₁ ∈ vRank α ∧ ∃ i₂, i₂ ∈ vRank α ∧
        Landing h' i₁ ∧ graph δ (app i₁) = z' ∧
        Landing h' i₂ ∧ graph δ (app i₂) = z' ∧ app i₁ h' ≠ app i₂ h')
    (by definable) ⟨bin α1 α2, obin, h, z, rfl, i1, h1b, i2, h2b, h1, hg1, h2, hg2, hne⟩
  obtain ⟨h', z', heq, a1, ha1, a2, ha2, hl1, hga1, hl2, hga2, hnea⟩ := hsp.2.1
  obtain ⟨rfl, rfl⟩ := op_inj heq
  have hαζ : wit2 δ (op h z) ∈ ζ := wit2_mem_zeta cζ hextra hh hz
  exact ⟨a1, vRank_sub_of_mem cζ.ord hαζ a1 ha1, a2, vRank_sub_of_mem cζ.ord hαζ a2 ha2,
    hl1, hga1, hl2, hga2, hnea⟩

end LandReflection

section InternalTestSeq
variable {ζ : V} (cζ : ClosedLimit ζ)
include cζ

theorem MP.graphAppEq_mp : MP3 (vRank ζ) (fun δ i z => graph δ (app i) = z) := by
  intro Γ δ i z dδ di dz
  have hM := trans_vRank cζ.ord
  have dP : MP (vRank ζ) Γ (fun k =>
      (∀ w, w ∈ z k → ∃ x, x ∈ δ k ∧ w = op x (app (i k) x)) ∧
      (∀ x, x ∈ δ k → op x (app (i k) x) ∈ z k)) :=
    .and (MP.ball hM dz (MP.bex hM dδ.old (.eq MT.last.old (MT.op_mt cζ .last (MT.app_mt cζ di.old.old .last)))))
      (MP.ball hM dδ (.mem (MT.op_mt cζ .last (MT.app_mt cζ di.old .last)) dz.old))
  refine MP.congr dP (fun k _ => ?_)
  have di_df : T₁ (app (i k)) := by definable
  constructor
  · rintro ⟨h1, h2⟩
    apply ext; intro w
    rw [mem_graph di_df]
    exact ⟨fun ⟨x, hx, he⟩ => he ▸ h2 x hx, h1 w⟩
  · intro h
    rw [← h]
    exact ⟨fun w hw => (mem_graph di_df).mp hw, fun x hx => (mem_graph di_df).mpr ⟨x, hx, rfl⟩⟩

def HasWitO (M δ h z k : V) : Prop :=
  ∃ i, i ∈ M ∧ LandingO h i ∧ graph δ (app i) = z ∧ app i h = k

def UniqWitO (M δ h z k : V) : Prop :=
  HasWitO M δ h z k ∧ ∀ i, i ∈ M → LandingO h i → graph δ (app i) = z → app i h = k

def IsFLandO (M δ h z k : V) : Prop :=
  UniqWitO M δ h z k ∨ (¬ (∃ k', k' ∈ M ∧ UniqWitO M δ h z k') ∧ k = ∅)

theorem MP.HasWitO_mp {Γ : Ctx V} {δ h z k : Γ.I → V}
    (dδ : MT (vRank ζ) Γ δ) (dh : MT (vRank ζ) Γ h)
    (dz : MT (vRank ζ) Γ z) (dk : MT (vRank ζ) Γ k) :
    MP (vRank ζ) Γ (fun j => HasWitO (vRank ζ) (δ j) (h j) (z j) (k j)) :=
  MP.ex (p := fun j i => LandingO (h j) i ∧ graph (δ j) (app i) = z j ∧ app i (h j) = k j)
    (.and (MP.LandingO_mp cζ dh.old .last)
      (.and (MP.graphAppEq_mp cζ dδ.old .last dz.old)
        (.eq (MT.app_mt cζ .last dh.old) dk.old)))

theorem MP.UniqWitO_mp {Γ : Ctx V} {δ h z k : Γ.I → V}
    (dδ : MT (vRank ζ) Γ δ) (dh : MT (vRank ζ) Γ h)
    (dz : MT (vRank ζ) Γ z) (dk : MT (vRank ζ) Γ k) :
    MP (vRank ζ) Γ (fun j => UniqWitO (vRank ζ) (δ j) (h j) (z j) (k j)) :=
  .and (MP.HasWitO_mp cζ dδ dh dz dk)
    (MP.all (p := fun j i => LandingO (h j) i → graph (δ j) (app i) = z j → app i (h j) = k j)
      (.imp (MP.LandingO_mp cζ dh.old .last)
        (.imp (MP.graphAppEq_mp cζ dδ.old .last dz.old)
          (.eq (MT.app_mt cζ .last dh.old) dk.old))))

theorem MP.IsFLandO_mp {Γ : Ctx V} {δ h z k : Γ.I → V}
    (dδ : MT (vRank ζ) Γ δ) (dh : MT (vRank ζ) Γ h)
    (dz : MT (vRank ζ) Γ z) (dk : MT (vRank ζ) Γ k) :
    MP (vRank ζ) Γ (fun j => IsFLandO (vRank ζ) (δ j) (h j) (z j) (k j)) :=
  .or (MP.UniqWitO_mp cζ dδ dh dz dk)
    (.and (.neg (MP.ex (p := fun j k' => UniqWitO (vRank ζ) (δ j) (h j) (z j) k')
        (MP.UniqWitO_mp cζ dδ.old dh.old dz.old .last)))
      (.eq dk (MT.empty_mt cζ)))

theorem IsFLandO_iff_eq {δ h z k : V} (hextra : ∀ β, β ∈ ζ → extraLand δ β ∈ ζ)
    (oh : Ord h) (hh : h ∈ vRank ζ) (hz : z ∈ vRank ζ) :
    F_land δ h z ∈ vRank ζ ∧ (IsFLandO (vRank ζ) δ h z k ↔ k = F_land δ h z) := by
  have hM := trans_vRank cζ.ord
  have happM : ∀ i, i ∈ vRank ζ → app i h ∈ vRank ζ := fun i hiM =>
    (MT.app_mt cζ (Γ := (Ctx.nil V).more.more) MT.last.old .last).inM
      (((InM.nil (vRank ζ) ()).more hiM).more hh)
  by_cases hw1 : ∃ i, Landing h i ∧ graph δ (app i) = z
  · by_cases hw2 : ∃ i₁ i₂, Landing h i₁ ∧ graph δ (app i₁) = z ∧
        Landing h i₂ ∧ graph δ (app i₂) = z ∧ app i₁ h ≠ app i₂ h
    · -- Two distinct outputs: F_land = ∅ and no unique output inside vRank ζ
      have hF0 : F_land δ h z = ∅ := by
        unfold F_land desc; rw [dif_neg]
        rintro ⟨k0, hk0⟩
        obtain ⟨i1, i2, hl1, hg1, hl2, hg2, hne⟩ := hw2
        have e1 : app i1 h = k0 := (hk0 _).mp ⟨i1, hl1, hg1, rfl⟩
        have e2 : app i2 h = k0 := (hk0 _).mp ⟨i2, hl2, hg2, rfl⟩
        exact hne (e1.trans e2.symm)
      obtain ⟨a1, ha1M, a2, ha2M, hl1, hg1, hl2, hg2, hne⟩ := reflect_wit2 cζ hextra hh hz hw2
      have hnoU : ∀ u, ¬ UniqWitO (vRank ζ) δ h z u := by
        intro u ⟨_, hall⟩
        have e1 := hall a1 ha1M ((LandingO_iff oh).mpr hl1) hg1
        have e2 := hall a2 ha2M ((LandingO_iff oh).mpr hl2) hg2
        exact hne (e1.trans e2.symm)
      rw [hF0]
      refine ⟨cζ.empty_mem, ?_⟩
      constructor
      · rintro (hu | ⟨_, rfl⟩)
        · exact (hnoU k hu).elim
        · rfl
      · rintro rfl
        exact .inr ⟨fun ⟨k', _, hu⟩ => hnoU k' hu, rfl⟩
    · -- Unique output!
      obtain ⟨i0, hi0M, hl0, hg0⟩ := reflect_wit1 cζ hextra hh hz hw1
      have hall_eq : ∀ i, Landing h i → graph δ (app i) = z → app i h = app i0 h := by
        intro i hli hgi
        apply Classical.byContradiction
        intro hne
        exact hw2 ⟨i, i0, hli, hgi, hl0, hg0, hne⟩
      have hFeq : F_land δ h z = app i0 h := by
        unfold F_land
        apply desc_eq (x := app i0 h) ⟨i0, hl0, hg0, rfl⟩
        rintro u ⟨i, hli, hgi, rfl⟩
        exact hall_eq i hli hgi
      have hU0 : UniqWitO (vRank ζ) δ h z (app i0 h) :=
        ⟨⟨i0, hi0M, (LandingO_iff oh).mpr hl0, hg0, rfl⟩,
          fun i _ hli hgi => hall_eq i ((LandingO_iff oh).mp hli) hgi⟩
      rw [hFeq]
      refine ⟨happM i0 hi0M, ?_⟩
      constructor
      · rintro (⟨⟨i, _, hli, hgi, rfl⟩, _⟩ | ⟨hne, _⟩)
        · exact hall_eq i ((LandingO_iff oh).mp hli) hgi
        · exact (hne ⟨app i0 h, happM i0 hi0M, hU0⟩).elim
      · rintro rfl; exact .inl hU0
  · -- No witness at all
    have hF0 : F_land δ h z = ∅ := by
      unfold F_land desc; rw [dif_neg]
      rintro ⟨k0, hk0⟩
      obtain ⟨i, hli, hgi, _⟩ := (hk0 k0).mpr rfl
      exact hw1 ⟨i, hli, hgi⟩
    have hnoU : ∀ u, ¬ UniqWitO (vRank ζ) δ h z u := by
      intro u ⟨⟨i, _, hli, hgi, _⟩, _⟩
      exact hw1 ⟨i, (LandingO_iff oh).mp hli, hgi⟩
    rw [hF0]
    refine ⟨cζ.empty_mem, ?_⟩
    constructor
    · rintro (hu | ⟨_, rfl⟩)
      · exact (hnoU k hu).elim
      · rfl
    · rintro rfl
      exact .inr ⟨fun ⟨k', _, hu⟩ => hnoU k' hu, rfl⟩

def IsTestSeqO (M δ g : V) : Prop :=
  (∀ w, w ∈ g → ∃ i, i ∈ δ ∧ ∃ h, h ∈ M ∧ w = op i h) ∧
  (∀ i, i ∈ δ → ∃ h, h ∈ M ∧ op i h ∈ g ∧
    (∀ h', h' ∈ M → op i h' ∈ g → h' = h) ∧ Ord h ∧
    ∃ B, B ∈ M ∧
      (∀ u, u ∈ M → (u ∈ B ↔ u = δ ∨
        ∃ x, x ∈ i ∧ ∃ z, z ∈ funcs δ δ ∧ IsFLandO M δ (app g x) z u)) ∧
      h = past B)

theorem MP.IsTestSeqO_mp : MP2 (vRank ζ) (IsTestSeqO (vRank ζ)) := by
  intro Γ δ g dδ dg
  have hM := trans_vRank cζ.ord
  exact .and
    (MP.ball hM dg (MP.bex hM dδ.old (MP.ex (p := fun (j : Γ.more.more.I) h => j.1.2 = op j.2 h)
      (.eq MT.last.old.old (MT.op_mt cζ MT.last.old .last)))))
    (MP.ball hM dδ (MP.ex (p := fun (j : Γ.more.I) h =>
        op j.2 h ∈ g j.1 ∧
        (∀ h', h' ∈ vRank ζ → op j.2 h' ∈ g j.1 → h' = h) ∧ Ord h ∧
        ∃ B, B ∈ vRank ζ ∧
          (∀ u, u ∈ vRank ζ → (u ∈ B ↔ u = δ j.1 ∨
            ∃ x, x ∈ j.2 ∧ ∃ z, z ∈ funcs (δ j.1) (δ j.1) ∧
              IsFLandO (vRank ζ) (δ j.1) (app (g j.1) x) z u)) ∧
          h = past B)
      (.and (.mem (MT.op_mt cζ MT.last.old .last) dg.old.old)
        (.and
          (MP.all (p := fun (j : Γ.more.more.I) h' => op j.1.2 h' ∈ g j.1.1 → h' = j.2)
            (.imp (.mem (MT.op_mt cζ MT.last.old.old .last) dg.old.old.old) (.eq .last MT.last.old)))
          (.and (MP.Ord_mp cζ .last)
            (MP.ex (p := fun (j : Γ.more.more.I) B =>
                (∀ u, u ∈ vRank ζ → (u ∈ B ↔ u = δ j.1.1 ∨
                  ∃ x, x ∈ j.1.2 ∧ ∃ z, z ∈ funcs (δ j.1.1) (δ j.1.1) ∧
                    IsFLandO (vRank ζ) (δ j.1.1) (app (g j.1.1) x) z u)) ∧
                j.2 = past B)
              (.and
                (MP.all (p := fun (j : Γ.more.more.more.I) u =>
                    u ∈ j.2 ↔ u = δ j.1.1.1 ∨
                    ∃ x, x ∈ j.1.1.2 ∧ ∃ z, z ∈ funcs (δ j.1.1.1) (δ j.1.1.1) ∧
                      IsFLandO (vRank ζ) (δ j.1.1.1) (app (g j.1.1.1) x) z u)
                  (.iff (.mem .last MT.last.old)
                    (.or (.eq .last dδ.old.old.old.old)
                      (MP.bex hM MT.last.old.old.old
                        (MP.bex hM (MT.funcs_mt cζ dδ.old.old.old.old.old dδ.old.old.old.old.old)
                          (MP.IsFLandO_mp cζ dδ.old.old.old.old.old.old
                            (MT.app_mt cζ dg.old.old.old.old.old.old MT.last.old)
                            .last MT.last.old.old))))))
                (.eq MT.last.old (MT.past_mt cζ .last)))))))))

end InternalTestSeq

/-! ## 2. Call #1: `OrdOmegaProtoRankBerkeley.two_maps` -/

theorem OrdOmegaProtoRankBerkeley.two_maps {δ : V} (pr : OrdOmegaProtoRankBerkeley δ) :
    ∃ h d e : V, Ord h ∧ Thin h ∧ δ ∈ h ∧ Landing h d ∧ Landing h e ∧
      app d h ∈ app e h ∧ (∀ x, x ∈ δ → app d x = app e x) := by
  have od : Ord δ := pr.1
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
  let topOrd := bin (succ θ) (succ (ordAdd δ (omega V)))
  have otop : Ord topOrd := ord_bin oθ.succ (ord_ordAdd od ord_omega).succ
  obtain ⟨ζ, cζ, htopζ, hextra⟩ := exists_closedLimit_above otop
    (extraLand δ) (extraLand_df δ) (fun β _ => ord_extraLand δ β)
  have hM := trans_vRank cζ.ord
  have hθζ : θ ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ θ)))
  have hθM : θ ∈ vRank ζ := ord_mem_vRank cζ.ord hθζ
  have hδωζ : ordAdd δ (omega V) ∈ ζ :=
    cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (self_mem_succ _)))
  have hδζ : δ ∈ ζ :=
    cζ.ord.subset_mem od hδωζ (ordAdd_le_left ord_omega)
  have hδM : δ ∈ vRank ζ := ord_mem_vRank cζ.ord hδζ
  have hHM : H ∈ vRank ζ := by
    have drv := @defRecVal V _ (fun x y => x ∈ y) (nextTest δ (F_land δ)) δ
      (by definable) (nextTest_def δ dfF)
    have hfun : IsFun H δ θ := by
      refine ⟨?_, hH_in_θ⟩
      apply ext; intro z; unfold H recGraph
      rw [mem_graph drv, mem_graph (by definable)]
      exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph drv hx]
    exact hM _ (cζ.funcs_mem hδM hθM) _ (mem_funcs.mpr hfun)
  -- Show `H` satisfies `IsTestSeqO (vRank ζ) δ H` and is its unique solution in `vRank ζ`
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
            (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)
          exact .inr ⟨x, hx, z, hz, hfl.2.mpr rfl⟩
      · rintro (rfl | ⟨x, hx, z, hz, hfl⟩)
        · exact .inl (.inl rfl)
        · have hxδ := od.mem_trans hi hx
          have heq := (IsFLandO_iff_eq cζ (k := u) hextra (hH_spec x hxδ).1
            (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)).2.mp hfl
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
              (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)).2.mp hfl
            exact hBi_mem.mpr (.inr ⟨x, hx, z, hz, heq⟩)
        · intro huBi
          rcases hBi_mem.mp huBi with heq | ⟨x, hx, z, hz, rfl⟩
          · rw [heq]; exact (hBspec δ hδM).mpr (.inl rfl)
          · have hxδ := od.mem_trans hi hx
            have hfl := IsFLandO_iff_eq cζ (k := F_land δ (app H x) z) hextra (hH_spec x hxδ).1
              (hM _ hθM _ (hH_in_θ x hxδ)) (hM _ (cζ.funcs_mem hδM hδM) _ hz)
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
  -- Build `A_δ = {δ + n : n < ω}` of order type `ω` inside `vRank ζ`
  let fA := graph (omega V) (fun n => ordAdd δ n)
  let A := repl (omega V) (fun n => ordAdd δ n)
  have dfA_t : T₁ (fun n => ordAdd δ n) := by definable
  have hA_sub : A ⊆ ordAdd δ (omega V) := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (mem_repl dfA_t).mp hy
    exact ordAdd_strict_mono ord_omega hn
  have hA_sub_ζ : A ⊆ ζ := fun y hy => cζ.ord.mem_trans hδωζ (hA_sub y hy)
  have hA_M : A ∈ vRank ζ := cζ.sub_mem (ord_mem_vRank cζ.ord hδωζ) hA_sub
  have hfA_fun : IsFun fA (omega V) A :=
    isFun_graph dfA_t (fun n hn => (mem_repl dfA_t).mpr ⟨n, hn, rfl⟩)
  have hfA_ord : ∀ n, n ∈ omega V → Ord (app fA n) := fun n hn => by
    rw [app_graph dfA_t hn]; exact ord_ordAdd od (ord_of_mem_omega hn)
  have hfA_mono : ∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n → app fA m ∈ app fA n := fun m n hm hn hmn => by
    rw [app_graph dfA_t hm, app_graph dfA_t hn]
    exact ordAdd_strict_mono (ord_of_mem_omega hn) hmn
  have hfA_onto : ∀ y, y ∈ A → ∃ n, n ∈ omega V ∧ app fA n = y := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (mem_repl dfA_t).mp hy
    exact ⟨n, hn, app_graph dfA_t hn⟩
  have hA_ot : OrderTypeOmega A := ⟨fA, hfA_fun, hfA_ord, hfA_mono, hfA_onto⟩
  -- Invoke `[Ord]^ω`-proto Rank-Berkeley on `(ζ, A)`!
  obtain ⟨j, c, ej, cp, hcδ, hfixA⟩ := pr.2 ζ A cζ.ord hδζ hA_M hA_sub_ζ hA_ot
  have hfixδ : app j δ = δ := by
    have h0 := OrderTypeOmega.pointwise_fixed hM ej hA_M hfA_fun hfA_ord hfA_mono hfA_onto hfixA
      ∅ empty_mem_omega
    rwa [app_graph dfA_t empty_mem_omega, ordAdd_zero δ] at h0
  have hfixH : app j H = H := by
    have h1 := (ej.preserves_MP2 (MP.IsTestSeqO_mp cζ) hδM hHM).mp hH_is
    rw [hfixδ] at h1
    exact hH_uniq (app j H) (ej.1.app hHM) h1
  -- Defeat `F_land δ` at `h := app H c`
  have actδ := ej.action_of_closedLimit cζ hδM hfixδ
  have hcc : c ∈ app j c := (actδ.increasing od hcδ).resolve_left (Ne.symm cp.2.1)
  obtain ⟨oh, th, dh, _⟩ := hH_spec c hcδ
  have hhM : app H c ∈ vRank ζ := hM _ hθM _ (hH_in_θ c hcδ)
  have pj : Landing (app H c) j := ej.landing_of_closedLimit cζ oh hhM th
  have bad : app j (app H c) ≠ F_land δ (app H c) (graph δ (app j)) := by
    intro heq
    have hev : app H (app j c) = F_land δ (app H c) (graph δ (app j)) := by
      have h1 := ej.preserves_MT2 (MT.app_mt cζ) hHM (hM _ hδM _ hcδ)
      rw [hfixH] at h1
      exact h1.symm.trans heq
    have hz : graph δ (app j) ∈ funcs δ δ :=
      mem_funcs.mpr (isFun_graph (by definable) actδ.ord)
    have all := hH_spec (app j c) (actδ.ord c hcδ)
    have ofv : Ord (F_land δ (app H c) (graph δ (app j))) := hev ▸ all.1
    have hlt := all.2.2.2 c hcc (graph δ (app j)) hz ofv
    rw [← hev] at hlt
    exact mem_not_self _ hlt
  -- Fork into twin landings `d, e` (`Escape.lean` lines 158–177)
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

/-! ## 3. Call #2: `OrdOmegaProtoRankBerkeley.localWitness` -/

theorem succ_inj_ord {a b : V} (oa : Ord a) (ob : Ord b) (h : succ a = succ b) : a = b := by
  have ha : a ∈ succ b := h ▸ self_mem_succ a
  have hb : b ∈ succ a := h.symm ▸ self_mem_succ b
  rcases mem_succ.mp ha with h1 | rfl
  · rcases mem_succ.mp hb with h2 | rfl
    · exact (mem_asymm h1 h2).elim
    · rfl
  · rfl

theorem omega_cases {n : V} (hn : n ∈ omega V) :
    n = ∅ ∨ n = succ ∅ ∨ n = succ (succ ∅) ∨ ∃ k, k ∈ omega V ∧ n = succ (succ (succ k)) := by
  refine omega_induction
    (fun m => m = ∅ ∨ m = succ ∅ ∨ m = succ (succ ∅) ∨ ∃ k, k ∈ omega V ∧ m = succ (succ (succ k)))
    (by definable) (.inl rfl) ?_ n hn
  intro m hm ih
  rcases ih with rfl | rfl | rfl | ⟨k, hk, rfl⟩
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr ⟨∅, empty_mem_omega, rfl⟩))
  · exact .inr (.inr (.inr ⟨succ k, succ_mem_omega hk, rfl⟩))

def pred3 (n : V) : V :=
  desc (fun k => k ∈ omega V ∧ n = succ (succ (succ k)))

theorem pred3_df {Γ : Ctx V} {n : Γ.I → V} (dn : DT Γ n) : DT Γ (fun i => pred3 (n i)) := by
  unfold pred3; definable

theorem pred3_eq {k : V} (hk : k ∈ omega V) : pred3 (succ (succ (succ k))) = k := by
  unfold pred3
  apply desc_eq (x := k) ⟨hk, rfl⟩
  rintro u ⟨hu, heq⟩
  have ok := ord_of_mem_omega hk
  have ou := ord_of_mem_omega hu
  exact (succ_inj_ord ok ou (succ_inj_ord ok.succ ou.succ (succ_inj_ord ok.succ.succ ou.succ.succ heq))).symm

theorem OrdOmegaProtoRankBerkeley.localWitness {δ h s : V} (pr : OrdOmegaProtoRankBerkeley δ)
    (oh : Ord h) (th : Thin h) (dh : δ ∈ h) (ls : ListAt h s)
    (each : ∀ n, n ∈ omega V → app s n ∈ KW h h) :
    row h s ∈ δ ∧ ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
      LocalGood h t ∧ Pass h s t ∧ app t (row h s) ≠ row h s := by
  have od : Ord δ := pr.1
  obtain ⟨h', oh', th', hh'⟩ := exists_thin_above oh
  have hbound : IsFun (kRank h h) (KW h h) h' := th.bound oh th' oh' hh'
  have hrk_mem : ∀ n, n ∈ omega V → app (kRank h h) (app s n) ∈ h' := fun n hn =>
    hbound.app (each n hn)
  have h0h' : (∅ : V) ∈ h' :=
    ord_empty.mem_of_subset_ne oh' (fun _ u => (not_mem_empty _ u).elim) (neEmpty_of_mem hh').symm
  -- Build block offsets `hBlock(n) = h' · (n + 1)`
  let hBlock := omegaRec h' (fun x => ordAdd x h')
  have dfB : T₁ (fun x => ordAdd x h') := by definable
  have hB_ord : ∀ n, n ∈ omega V → Ord (app hBlock n) := by
    refine omega_induction (fun n => Ord (app hBlock n)) (by definable) ?_ ?_
    · rw [omegaRec_zero dfB]; exact oh'
    · intro n hn ih; rw [omegaRec_succ dfB hn]; exact ord_ordAdd ih oh'
  have hB_step : ∀ n, n ∈ omega V → app hBlock n ∈ app hBlock (succ n) := by
    intro n hn
    rw [omegaRec_succ dfB hn]
    have h1 := ordAdd_strict_mono (a := app hBlock n) oh' h0h'
    rwa [ordAdd_zero] at h1
  have hB_mono : ∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n → app hBlock m ∈ app hBlock n := by
    intro m n hm hn
    refine omega_induction (fun k => m ∈ k → app hBlock m ∈ app hBlock k) (by definable)
      (fun h0 => (not_mem_empty m h0).elim) ?_ n hn
    intro k hk ih hmk
    rcases mem_succ.mp hmk with hlt | rfl
    · exact (hB_ord (succ k) (succ_mem_omega hk)).mem_trans (hB_step k hk) (ih hlt)
    · exact hB_step m hm
  have hB_le : ∀ m n, m ∈ omega V → n ∈ omega V → (m = n ∨ m ∈ n) → app hBlock m ⊆ app hBlock n := by
    intro m n hm hn hle
    rcases hle with rfl | hlt
    · exact fun _ u => u
    · exact (hB_ord n hn).mem_subset (hB_mono m n hm hn hlt)
  -- Define strictly increasing `ω`-sequence `seqA` encoding `(δ, h, h', ⟨rk_h(s_n)⟩)`
  let seqA : V → V := fun n =>
    ifSet (n = ∅) δ
      (ifSet (n = succ ∅) h
        (ifSet (n = succ (succ ∅)) h'
          (ordAdd (app hBlock (succ (pred3 n))) (app (kRank h h) (app s (pred3 n))))))
  have dseqA : T₁ seqA := by unfold seqA; definable
  have hseq0 : seqA ∅ = δ := by unfold seqA; rw [ifSet_pos rfl]
  have hseq1 : seqA (succ ∅) = h := by
    unfold seqA
    have h10 : succ (∅ : V) ≠ ∅ := neEmpty_of_mem (self_mem_succ ∅)
    rw [ifSet_neg h10, ifSet_pos rfl]
  have hseq2 : seqA (succ (succ ∅)) = h' := by
    unfold seqA
    have h20 : succ (succ (∅ : V)) ≠ ∅ := neEmpty_of_mem (self_mem_succ _)
    have h21 : succ (succ (∅ : V)) ≠ succ ∅ := fun e =>
      neEmpty_of_mem (self_mem_succ ∅) (succ_inj_ord ord_empty.succ ord_empty e)
    rw [ifSet_neg h20, ifSet_neg h21, ifSet_pos rfl]
  have hseq3 : ∀ k, k ∈ omega V →
      seqA (succ (succ (succ k))) = ordAdd (app hBlock (succ k)) (app (kRank h h) (app s k)) := by
    intro k hk
    have ok := ord_of_mem_omega hk
    have hne0 : succ (succ (succ k)) ≠ ∅ := neEmpty_of_mem (self_mem_succ _)
    have hne1 : succ (succ (succ k)) ≠ succ ∅ := fun e =>
      neEmpty_of_mem (self_mem_succ _) (succ_inj_ord ok.succ.succ ord_empty e)
    have hne2 : succ (succ (succ k)) ≠ succ (succ ∅) := fun e =>
      neEmpty_of_mem (self_mem_succ k)
        (succ_inj_ord ok.succ ord_empty (succ_inj_ord ok.succ.succ ord_empty.succ e))
    unfold seqA
    rw [ifSet_neg hne0, ifSet_neg hne1, ifSet_neg hne2, pred3_eq hk]
  have hseq_ord : ∀ n, n ∈ omega V → Ord (seqA n) := by
    intro n hn
    rcases omega_cases hn with rfl | rfl | rfl | ⟨k, hk, rfl⟩
    · rw [hseq0]; exact od
    · rw [hseq1]; exact oh
    · rw [hseq2]; exact oh'
    · rw [hseq3 k hk]; exact ord_ordAdd (hB_ord (succ k) (succ_mem_omega hk)) (oh'.mem (hrk_mem k hk))
  have hseq_step : ∀ n, n ∈ omega V → seqA n ∈ seqA (succ n) := by
    intro n hn
    rcases omega_cases hn with rfl | rfl | rfl | ⟨k, hk, rfl⟩
    · rw [hseq0, hseq1]; exact dh
    · rw [hseq1, hseq2]; exact hh'
    · rw [hseq2, hseq3 ∅ empty_mem_omega]
      have h01 : h' ∈ app hBlock (succ ∅) := by
        have h1 := hB_step ∅ empty_mem_omega
        rwa [omegaRec_zero dfB] at h1
      exact ordAdd_le_left (oh'.mem (hrk_mem ∅ empty_mem_omega)) h' h01
    · rw [hseq3 k hk, hseq3 (succ k) (succ_mem_omega hk)]
      have h1 : ordAdd (app hBlock (succ k)) (app (kRank h h) (app s k)) ∈ app hBlock (succ (succ k)) := by
        rw [omegaRec_succ dfB (succ_mem_omega hk)]
        exact ordAdd_strict_mono oh' (hrk_mem k hk)
      exact ordAdd_le_left (oh'.mem (hrk_mem (succ k) (succ_mem_omega hk))) _ h1
  have hseq_mono : ∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n → seqA m ∈ seqA n := by
    intro m n hm hn
    refine omega_induction (fun k => m ∈ k → seqA m ∈ seqA k) (by definable)
      (fun h0 => (not_mem_empty m h0).elim) ?_ n hn
    intro k hk ih hmk
    rcases mem_succ.mp hmk with hlt | rfl
    · exact (hseq_ord (succ k) (succ_mem_omega hk)).mem_trans (hseq_step k hk) (ih hlt)
    · exact hseq_step m hm
  let fA := graph (omega V) seqA
  let A := repl (omega V) seqA
  have hfA_fun : IsFun fA (omega V) A :=
    isFun_graph dseqA (fun n hn => (mem_repl dseqA).mpr ⟨n, hn, rfl⟩)
  have hfA_ord : ∀ n, n ∈ omega V → Ord (app fA n) := fun n hn => by
    rw [app_graph dseqA hn]; exact hseq_ord n hn
  have hfA_mono : ∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n → app fA m ∈ app fA n := fun m n hm hn hmn => by
    rw [app_graph dseqA hm, app_graph dseqA hn]; exact hseq_mono m n hm hn hmn
  have hfA_onto : ∀ y, y ∈ A → ∃ n, n ∈ omega V ∧ app fA n = y := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (mem_repl dseqA).mp hy
    exact ⟨n, hn, app_graph dseqA hn⟩
  have hA_ot : OrderTypeOmega A := ⟨fA, hfA_fun, hfA_ord, hfA_mono, hfA_onto⟩
  -- Pick `ClosedLimit ζ` above `aboveSet A` and `succ (succ h')`
  let topOrd := bin (succ (aboveSet A)) (succ (succ h'))
  have otop : Ord topOrd := ord_bin (ord_aboveSet A).succ oh'.succ.succ
  obtain ⟨ζ, cζ, htopζ, _⟩ := exists_closedLimit_above otop
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have hM := trans_vRank cζ.ord
  have habvζ : aboveSet A ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ _)))
  have hsh'ζ : succ h' ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (self_mem_succ _)))
  have hh'ζ : h' ∈ ζ := cζ.ord.mem_trans hsh'ζ (self_mem_succ h')
  have hhζ : h ∈ ζ := cζ.ord.mem_trans hh'ζ hh'
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans hhζ dh
  have hh'M : h' ∈ vRank ζ := ord_mem_vRank cζ.ord hh'ζ
  have hhM : h ∈ vRank ζ := ord_mem_vRank cζ.ord hhζ
  have hA_sub_abv : A ⊆ aboveSet A := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (mem_repl dseqA).mp hy
    exact mem_aboveSet (hseq_ord n hn) hy
  have hA_sub_ζ : A ⊆ ζ := fun y hy => cζ.ord.mem_trans habvζ (hA_sub_abv y hy)
  have hA_M : A ∈ vRank ζ := cζ.sub_mem (ord_mem_vRank cζ.ord habvζ) hA_sub_abv
  -- Invoke `[Ord]^ω`-proto Rank-Berkeley on `(ζ, A)`!
  obtain ⟨j, c, ej, cp, hcδ, hfixA⟩ := pr.2 ζ A cζ.ord hδζ hA_M hA_sub_ζ hA_ot
  have hpt := OrderTypeOmega.pointwise_fixed hM ej hA_M hfA_fun hfA_ord hfA_mono hfA_onto hfixA
  have hfix_seq : ∀ n, n ∈ omega V → app j (seqA n) = seqA n := fun n hn => by
    have h1 := hpt n hn; rwa [app_graph dseqA hn] at h1
  have hfixh : app j h = h := by
    have h1 := hfix_seq (succ ∅) (succ_mem_omega empty_mem_omega)
    rwa [hseq1] at h1
  have hfixh' : app j h' = h' := by
    have h1 := hfix_seq (succ (succ ∅)) (succ_mem_omega (succ_mem_omega empty_mem_omega))
    rwa [hseq2] at h1
  -- Show `app j (app hBlock n) = app hBlock n` for all `n ∈ ω`
  have hB_in_ζ : ∀ n, n ∈ omega V → app hBlock n ∈ ζ := by
    refine omega_induction (fun n => app hBlock n ∈ ζ) (by definable) ?_ ?_
    · rw [omegaRec_zero dfB]; exact hh'ζ
    · intro n hn ih; rw [omegaRec_succ dfB hn]
      exact ordAdd_mem_closedLimit cζ (hB_ord n hn) oh' ih hh'ζ
  have hfixB : ∀ n, n ∈ omega V → app j (app hBlock n) = app hBlock n := by
    refine omega_induction (fun n => app j (app hBlock n) = app hBlock n) (by definable) ?_ ?_
    · rw [omegaRec_zero dfB]; exact hfixh'
    · intro n hn ih
      rw [omegaRec_succ dfB hn,
        ej.ordAdd_map cζ (hB_ord n hn) oh' (ord_mem_vRank cζ.ord (hB_in_ζ n hn)) hh'M,
        ih, hfixh']
  -- Cancel `app hBlock (succ k)` on the left to prove `j` fixes every `kRank h h (s_k)`!
  have hfix_rk : ∀ k, k ∈ omega V →
      app j (app (kRank h h) (app s k)) = app (kRank h h) (app s k) := by
    intro k hk
    have hrk_o : Ord (app (kRank h h) (app s k)) := oh'.mem (hrk_mem k hk)
    have hrk_M : app (kRank h h) (app s k) ∈ vRank ζ :=
      ord_mem_vRank cζ.ord (cζ.ord.mem_trans hh'ζ (hrk_mem k hk))
    have hjrk_o : Ord (app j (app (kRank h h) (app s k))) :=
      (ej.preserves_MP1 (MP.Ord_mp cζ) hrk_M).mp hrk_o
    have h1 := hfix_seq (succ (succ (succ k)))
      (succ_mem_omega (succ_mem_omega (succ_mem_omega hk)))
    rw [hseq3 k hk,
      ej.ordAdd_map cζ (hB_ord (succ k) (succ_mem_omega hk)) hrk_o
        (ord_mem_vRank cζ.ord (hB_in_ζ (succ k) (succ_mem_omega hk))) hrk_M,
      hfixB (succ k) (succ_mem_omega hk)] at h1
    exact ordAdd_left_cancel hjrk_o hrk_o h1
  -- Apply `Tests.fixed` at `succ h'` to deduce `app j s = s`!
  have hfix_sh' : app j (succ h') = succ h' := by
    rw [ej.preserves_MT1 (MT.succ_mt cζ) hh'M, hfixh']
  have act' := ej.action_of_closedLimit cζ (cζ.succ_mem hh'M) hfix_sh'
  have tst := act'.tests oh'.succ (agree_refl _ _) (mem_succ.mpr (.inl hh')) hfixh
  have hfix_s : app j s = s := by
    apply tst.2 s ls
    intro k hk
    exact tst.fixed oh (th.kwf oh) (each k hk) (mem_succ.mpr (.inl (hrk_mem k hk))) (hfix_rk k hk)
  -- Apply `LowerMap (succ h) (localRecord (succ h)) j` to produce the local witness!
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

/-! ## 4. Main Theorem R4-1: `ZF ⊢ ¬([Ord]^ω-proto Rank-Berkeley)` -/

theorem OrdOmegaProtoRankBerkeley.impossible {δ : V} (pr : OrdOmegaProtoRankBerkeley δ) : False := by
  obtain ⟨h, d, e, oh, th, dh, md, me, kl, agree⟩ := pr.two_maps
  obtain ⟨b, s, w⟩ := build_series md me kl
  obtain ⟨xd, t, ht, g, pass, moved⟩ := pr.localWitness oh th dh w.list w.each
  have xh := oh.mem_trans dh xd
  have keep := w.fixes_move md me kl ht g pass xh
  rw [agree _ xd] at keep
  have val := (me.2.2.2.2.2 t ht g).2.2 _ xh
  have l := g.low _ xh
  have step := l.2.resolve_left (Ne.symm moved)
  have strict := me.2.2.2.1 _ xh _ l.1 step
  rw [val, keep] at strict
  exact mem_not_self _ strict

theorem no_ord_omega_proto_rBC (δ : V) : ¬ OrdOmegaProtoRankBerkeley δ :=
  fun pr => pr.impossible

end

/-- First-order ZF theorem: in every model `m : ModelsZFAxioms V` of the first-order axioms of ZF,
no ordinal is `[Ord]^ω`-proto Rank-Berkeley. -/
theorem ModelsZFAxioms.no_ord_omega_proto_rBC {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, OrdOmegaProtoRankBerkeley δ := by
  letI := m.modelsZF.interface
  rintro ⟨δ, pr⟩
  exact Bk.no_ord_omega_proto_rBC δ pr

end Bk

#print axioms Bk.OrdOmegaProtoRankBerkeley.impossible
#print axioms Bk.no_ord_omega_proto_rBC
#print axioms Bk.ModelsZFAxioms.no_ord_omega_proto_rBC
