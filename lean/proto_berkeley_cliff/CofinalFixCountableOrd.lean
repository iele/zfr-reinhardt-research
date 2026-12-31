import OrdOmegaProtoBerkeley

/-!
# End-to-End First-Order `ZF` Refutation of `CofinalFixCountableOrd` (`LW-53`)

Permanently lowers the machine-checked pure-`ZF` inconsistency cliff in `proto_berkeley_cliff/`
directly in `[ZF V]` — and lifted across all first-order models `m : ModelsZFAxioms V` of `ZF`
(zero `AC`/`DC`/`KM`, zero `sorry`, zero custom axioms, `-DwarningAsError=true`,
`leanchecker --fresh` verified) — down to the razor-edge weakening immediately above
`ZFR ⊢ BCP_rank([Ord]^{<ω})`:

$$\mathrm{AllFixCountableOrd}(\delta)
  \;\implies\; \mathrm{EventualFixCountableOrd}(\delta)
  \;\implies\; \mathrm{CofinalFixCountableOrd}(\delta)
  \;\implies\; \bot.$$

Key mechanism:
1. **Parameter-free Gödel canonical square pairing `gPair x y`**:
   Defined via `app (rank (gDom (succ (bin x y))) gLt) (op x y)` on `gDom α = α × α` ordered by
   Gödel's square order `<_G`.
   - Well-founded on `gDom α` for every `Ord α` (`wfOn_gLt`) using three applications of `foundation`.
   - Domain-independent across ordinals (`rank_gLt_indep`), ordinal-valued (`ord_gPair`), and
     injective on ordinals (`gPair_inj`).
   - Closed inside every `ClosedLimit ζ` (`gPair_mem_closedLimit` via `ClosedLimit.rank_mem_wf`)
     and preserved by every elementary `j : V_ζ ≺ V_ζ` (`Elementary.gPair_map` via `MT.rank_mt`).
2. **Prefix-tuple ordinal recursion `betaVal μ seq`**:
   `β₀ = gPair μ (seq ∅)`, `β_{n+1} = gPair β_n (seq (succ n))`.
   Fixing `β_n` at even a single index `n ∈ ω^V` unwinds downward to fix `μ` and every `seq_m`
   (`m ⊆ n`), so cofinal fixity (`∀ k ∈ ω^V, ∃ n ∈ ω^V, k ⊆ n ∧ q(β_n) = β_n`) fixes `μ` and
   **every** `seq_k` (`k ∈ ω^V`), driving both `two_maps` and `localWitness` to `⊥`.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-! ## Section 1: Weakened `ω`-Sequence Fixity Hierarchy in `[ZF V]` -/

/-- Pointwise fixity of every `ω`-sequence of ordinals in `τ` by an elementary `q : V_τ ≺ V_τ`
with `crit(q) < δ`. -/
def AllFixCountableOrd (δ : V) : Prop :=
  Ord δ ∧ ∀ β τ, ClosedLimit τ → δ ∈ τ → IsFun β (omega V) τ →
    ∃ q, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      (∀ n, n ∈ omega V → app q (app β n) = app β n)

/-- Eventual (tail) fixity of every `ω`-sequence of ordinals in `τ` (`∃ N₀ ∈ ω^V, ∀ n ≥ N₀`). -/
def EventualFixCountableOrd (δ : V) : Prop :=
  Ord δ ∧ ∀ β τ, ClosedLimit τ → δ ∈ τ → IsFun β (omega V) τ →
    ∃ q, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      (∃ N₀, N₀ ∈ omega V ∧ ∀ n, n ∈ omega V → N₀ ⊆ n → app q (app β n) = app β n)

/-- Cofinal fixity of every `ω`-sequence of ordinals in `τ` (`∀ k ∈ ω^V, ∃ n ≥ k, q(β_n) = β_n`). -/
def CofinalFixCountableOrd (δ : V) : Prop :=
  Ord δ ∧ ∀ β τ, ClosedLimit τ → δ ∈ τ → IsFun β (omega V) τ →
    ∃ q, Elementary (vRank τ) q ∧ (∃ κ, CriticalAt q κ ∧ κ ∈ δ) ∧
      (∀ k, k ∈ omega V → ∃ n, n ∈ omega V ∧ k ⊆ n ∧ app q (app β n) = app β n)

theorem AllFixCountableOrd.toEventualFix {δ : V} (h : AllFixCountableOrd δ) :
    EventualFixCountableOrd δ := by
  refine ⟨h.1, fun β τ cτ hδτ hβ => ?_⟩
  obtain ⟨q, eq, hcrit, hall⟩ := h.2 β τ cτ hδτ hβ
  exact ⟨q, eq, hcrit, ∅, empty_mem_omega, fun n hn _ => hall n hn⟩

theorem EventualFixCountableOrd.toCofinalFix {δ : V} (h : EventualFixCountableOrd δ) :
    CofinalFixCountableOrd δ := by
  refine ⟨h.1, fun β τ cτ hδτ hβ => ?_⟩
  obtain ⟨q, eq, hcrit, N₀, hN₀, hev⟩ := h.2 β τ cτ hδτ hβ
  refine ⟨q, eq, hcrit, fun k hk => ?_⟩
  have ok := ord_of_mem_omega hk
  have oN := ord_of_mem_omega hN₀
  rcases ok.trichotomy oN with hlt | rfl | hgt
  · exact ⟨N₀, hN₀, oN.mem_subset hlt, hev N₀ hN₀ (fun _ u => u)⟩
  · exact ⟨k, hk, fun _ u => u, hev k hk (fun _ u => u)⟩
  · exact ⟨k, hk, fun _ u => u, hev k hk (ok.mem_subset hgt)⟩

/-! ## Section 2: Parameter-Free Gödel Canonical Square Pairing `gPair` -/

/-- Cartesian square `a × a` inside `pow (pow a)`. -/
def gDom (a : V) : V :=
  sep (pow (pow a)) (fun p => ∃ x, x ∈ a ∧ ∃ y, y ∈ a ∧ p = op x y)

theorem gDom_df : T₁ (gDom (V := V)) := by
  unfold gDom; definable

theorem mem_gDom {a p : V} :
    p ∈ gDom a ↔ ∃ x, x ∈ a ∧ ∃ y, y ∈ a ∧ p = op x y := by
  unfold gDom
  rw [mem_sep (by definable)]
  constructor
  · exact And.right
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨op_mem_pow hx hy, x, hx, y, hy, rfl⟩

/-- Gödel's canonical square relation `<_G` on ordered pairs `op x y`. -/
def gLt (p₁ p₂ : V) : Prop :=
  ∃ x₁ y₁ x₂ y₂ : V, p₁ = op x₁ y₁ ∧ p₂ = op x₂ y₂ ∧
    (bin x₁ y₁ ∈ bin x₂ y₂ ∨
      (bin x₁ y₁ = bin x₂ y₂ ∧ (x₁ ∈ x₂ ∨ (x₁ = x₂ ∧ y₁ ∈ y₂))))

theorem gLt_def : D₂ (gLt (V := V)) := by
  unfold gLt; definable

theorem gLt_op_iff {x₁ y₁ x₂ y₂ : V} :
    gLt (op x₁ y₁) (op x₂ y₂) ↔
      (bin x₁ y₁ ∈ bin x₂ y₂ ∨
        (bin x₁ y₁ = bin x₂ y₂ ∧ (x₁ ∈ x₂ ∨ (x₁ = x₂ ∧ y₁ ∈ y₂)))) := by
  unfold gLt
  constructor
  · rintro ⟨u₁, v₁, u₂, v₂, h1, h2, hrel⟩
    obtain ⟨rfl, rfl⟩ := op_inj h1
    obtain ⟨rfl, rfl⟩ := op_inj h2
    exact hrel
  · intro hrel
    exact ⟨x₁, y₁, x₂, y₂, rfl, rfl, hrel⟩

/-- `gLt` is well-founded on `gDom α` for every ordinal `α` (using three applications of `foundation`). -/
theorem wfOn_gLt {α : V} (oα : Ord α) : WFOn (gDom α) gLt := by
  intro s hs hne
  obtain ⟨p_init, hp_init⟩ := exists_mem hne
  obtain ⟨xi, hxi, yi, hyi, rfl⟩ := mem_gDom.mp (hs p_init hp_init)
  let mSet := sep α (fun m => ∃ x, x ∈ α ∧ ∃ y, y ∈ α ∧ op x y ∈ s ∧ bin x y = m)
  have dmSet : D₁ (fun m => ∃ x, x ∈ α ∧ ∃ y, y ∈ α ∧ op x y ∈ s ∧ bin x y = m) := by definable
  have hm_ne : mSet ≠ ∅ := neEmpty_of_mem
    ((mem_sep dmSet).mpr ⟨mem_bin_ord oα hxi hyi, xi, hxi, yi, hyi, hp_init, rfl⟩)
  obtain ⟨m₀, hm₀, hm₀_min⟩ := foundation hm_ne
  obtain ⟨hm₀α, x_a, hx_a, y_a, hy_a, hop_a, hbin_a⟩ := (mem_sep dmSet).mp hm₀
  let xSet := sep α (fun x => ∃ y, y ∈ α ∧ op x y ∈ s ∧ bin x y = m₀)
  have dxSet : D₁ (fun x => ∃ y, y ∈ α ∧ op x y ∈ s ∧ bin x y = m₀) := by definable
  have hx_ne : xSet ≠ ∅ := neEmpty_of_mem
    ((mem_sep dxSet).mpr ⟨hx_a, y_a, hy_a, hop_a, hbin_a⟩)
  obtain ⟨x₀, hx₀, hx₀_min⟩ := foundation hx_ne
  obtain ⟨hx₀α, y_b, hy_b, hop_b, hbin_b⟩ := (mem_sep dxSet).mp hx₀
  let ySet := sep α (fun y => op x₀ y ∈ s ∧ bin x₀ y = m₀)
  have dySet : D₁ (fun y => op x₀ y ∈ s ∧ bin x₀ y = m₀) := by definable
  have hy_ne : ySet ≠ ∅ := neEmpty_of_mem
    ((mem_sep dySet).mpr ⟨hy_b, hop_b, hbin_b⟩)
  obtain ⟨y₀, hy₀, hy₀_min⟩ := foundation hy_ne
  obtain ⟨hy₀α, hop₀, hbin₀⟩ := (mem_sep dySet).mp hy₀
  refine ⟨op x₀ y₀, hop₀, fun q hqs hlt => ?_⟩
  obtain ⟨x, hxα, y, hyα, rfl⟩ := mem_gDom.mp (hs q hqs)
  have hrel := gLt_op_iff.mp hlt
  rw [hbin₀] at hrel
  rcases hrel with hlt_m | ⟨heq_m, hlt_x | ⟨rfl, hlt_y⟩⟩
  · exact hm₀_min (bin x y) hlt_m
      ((mem_sep dmSet).mpr ⟨mem_bin_ord oα hxα hyα, x, hxα, y, hyα, hqs, rfl⟩)
  · exact hx₀_min x hlt_x ((mem_sep dxSet).mpr ⟨hxα, y, hyα, hqs, heq_m⟩)
  · exact hy₀_min y hlt_y ((mem_sep dySet).mpr ⟨hyα, hqs, heq_m⟩)

/-- Every `gLt`-predecessor in `gDom β` (`Ord β`) of a pair `op x y ∈ gDom α` (`Ord α`) already
belongs to `gDom α`. -/
theorem gLt_pred_mem_gDom {α β q p : V} (oα : Ord α) (oβ : Ord β)
    (hp : p ∈ gDom α) (hq : q ∈ gDom β) (hlt : gLt q p) : q ∈ gDom α := by
  obtain ⟨x, hxα, y, hyα, rfl⟩ := mem_gDom.mp hp
  obtain ⟨u, huβ, v, hvβ, rfl⟩ := mem_gDom.mp hq
  have hbin_xy : bin x y ∈ α := mem_bin_ord oα hxα hyα
  have hbin_uv : bin u v ∈ α := by
    rcases gLt_op_iff.mp hlt with h1 | ⟨h2, _⟩
    · exact oα.mem_trans hbin_xy h1
    · rwa [h2]
  have huα : u ∈ α :=
    oα.subset_mem (oβ.mem huβ) hbin_uv (fun z hz => mem_bin.mpr (.inl hz))
  have hvα : v ∈ α :=
    oα.subset_mem (oβ.mem hvβ) hbin_uv (fun z hz => mem_bin.mpr (.inr hz))
  exact mem_gDom.mpr ⟨u, huα, v, hvα, rfl⟩

/-- Domain independence of `rank (gDom α) gLt` across all ordinals `α, β`. -/
theorem rank_gLt_indep {α β p : V} (oα : Ord α) (oβ : Ord β)
    (hpα : p ∈ gDom α) (hpβ : p ∈ gDom β) :
    app (rank (gDom α) gLt) p = app (rank (gDom β) gLt) p := by
  have wfα := wfOn_gLt oα
  have wfβ := wfOn_gLt oβ
  refine wfα.induction
    (fun z => z ∈ gDom β → app (rank (gDom α) gLt) z = app (rank (gDom β) gLt) z)
    (by definable) ?_ p hpα hpβ
  intro z hzα ih hzβ
  apply ext; intro b
  rw [wfα.rank_mem_iff gLt_def hzα, wfβ.rank_mem_iff gLt_def hzβ]
  constructor
  · rintro ⟨w, hwα, hwz, hb⟩
    have hwβ : w ∈ gDom β := gLt_pred_mem_gDom oβ oα hzβ hwα hwz
    exact ⟨w, hwβ, hwz, ih w hwα hwz hwβ ▸ hb⟩
  · rintro ⟨w, hwβ, hwz, hb⟩
    have hwα : w ∈ gDom α := gLt_pred_mem_gDom oα oβ hzα hwβ hwz
    exact ⟨w, hwα, hwz, (ih w hwα hwz hwβ).symm ▸ hb⟩

/-- Parameter-free Gödel canonical square pairing `gPair x y`. -/
def gPair (x y : V) : V :=
  app (rank (gDom (succ (bin x y))) gLt) (op x y)

theorem gPair_df : T₂ (gPair (V := V)) := by
  unfold gPair gDom; definable

theorem op_mem_gDom_self {x y : V} (ox : Ord x) (oy : Ord y) :
    op x y ∈ gDom (succ (bin x y)) := by
  have ob := (ord_bin ox oy).succ
  have hx : x ∈ succ (bin x y) :=
    ob.subset_mem ox (self_mem_succ _) (fun z hz => mem_bin.mpr (.inl hz))
  have hy : y ∈ succ (bin x y) :=
    ob.subset_mem oy (self_mem_succ _) (fun z hz => mem_bin.mpr (.inr hz))
  exact mem_gDom.mpr ⟨x, hx, y, hy, rfl⟩

theorem ord_gPair {x y : V} (ox : Ord x) (oy : Ord y) : Ord (gPair x y) :=
  (wfOn_gLt (ord_bin ox oy).succ).rankOrd gLt_def (op_mem_gDom_self ox oy)

/-- `gPair` is injective on ordinals. -/
theorem gPair_inj {x₁ y₁ x₂ y₂ : V}
    (ox₁ : Ord x₁) (oy₁ : Ord y₁) (ox₂ : Ord x₂) (oy₂ : Ord y₂)
    (heq : gPair x₁ y₁ = gPair x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  let γ := succ (bin (bin x₁ y₁) (bin x₂ y₂))
  have oγ : Ord γ := (ord_bin (ord_bin ox₁ oy₁) (ord_bin ox₂ oy₂)).succ
  have hx₁ : x₁ ∈ γ := oγ.subset_mem ox₁ (self_mem_succ _)
    (fun z hz => mem_bin.mpr (.inl (mem_bin.mpr (.inl hz))))
  have hy₁ : y₁ ∈ γ := oγ.subset_mem oy₁ (self_mem_succ _)
    (fun z hz => mem_bin.mpr (.inl (mem_bin.mpr (.inr hz))))
  have hx₂ : x₂ ∈ γ := oγ.subset_mem ox₂ (self_mem_succ _)
    (fun z hz => mem_bin.mpr (.inr (mem_bin.mpr (.inl hz))))
  have hy₂ : y₂ ∈ γ := oγ.subset_mem oy₂ (self_mem_succ _)
    (fun z hz => mem_bin.mpr (.inr (mem_bin.mpr (.inr hz))))
  have hp₁ : op x₁ y₁ ∈ gDom γ := mem_gDom.mpr ⟨x₁, hx₁, y₁, hy₁, rfl⟩
  have hp₂ : op x₂ y₂ ∈ gDom γ := mem_gDom.mpr ⟨x₂, hx₂, y₂, hy₂, rfl⟩
  have wfγ := wfOn_gLt oγ
  have heqγ : app (rank (gDom γ) gLt) (op x₁ y₁) = app (rank (gDom γ) gLt) (op x₂ y₂) := by
    rw [← rank_gLt_indep (ord_bin ox₁ oy₁).succ oγ (op_mem_gDom_self ox₁ oy₁) hp₁,
        ← rank_gLt_indep (ord_bin ox₂ oy₂).succ oγ (op_mem_gDom_self ox₂ oy₂) hp₂]
    exact heq
  rcases (ord_bin ox₁ oy₁).trichotomy (ord_bin ox₂ oy₂) with hMlt | hMeq | hMgt
  · have hlt := wfγ.rank_lt gLt_def hp₁ hp₂ (gLt_op_iff.mpr (.inl hMlt))
    rw [heqγ] at hlt
    exact (mem_not_self _ hlt).elim
  · rcases ox₁.trichotomy ox₂ with hxlt | rfl | hxgt
    · have hlt := wfγ.rank_lt gLt_def hp₁ hp₂ (gLt_op_iff.mpr (.inr ⟨hMeq, .inl hxlt⟩))
      rw [heqγ] at hlt
      exact (mem_not_self _ hlt).elim
    · rcases oy₁.trichotomy oy₂ with hylt | rfl | hygt
      · have hlt := wfγ.rank_lt gLt_def hp₁ hp₂ (gLt_op_iff.mpr (.inr ⟨hMeq, .inr ⟨rfl, hylt⟩⟩))
        rw [heqγ] at hlt
        exact (mem_not_self _ hlt).elim
      · exact ⟨rfl, rfl⟩
      · have hlt := wfγ.rank_lt gLt_def hp₂ hp₁
          (gLt_op_iff.mpr (.inr ⟨hMeq.symm, .inr ⟨rfl, hygt⟩⟩))
        rw [heqγ] at hlt
        exact (mem_not_self _ hlt).elim
    · have hlt := wfγ.rank_lt gLt_def hp₂ hp₁ (gLt_op_iff.mpr (.inr ⟨hMeq.symm, .inl hxgt⟩))
      rw [heqγ] at hlt
      exact (mem_not_self _ hlt).elim
  · have hlt := wfγ.rank_lt gLt_def hp₂ hp₁ (gLt_op_iff.mpr (.inl hMgt))
    rw [heqγ] at hlt
    exact (mem_not_self _ hlt).elim

/-! ## Section 3: `ClosedLimit` Closure & `Elementary` Preservation of `gPair` -/

section GPairPreserves
variable {ζ : V} (cζ : ClosedLimit ζ)
include cζ

theorem ClosedLimit.gDom_mem {a : V} (ha : a ∈ vRank ζ) : gDom a ∈ vRank ζ :=
  cζ.sep_mem (by definable) (cζ.pow_mem (cζ.pow_mem ha))

theorem gPair_mem_closedLimit {x y : V} (ox : Ord x) (oy : Ord y) (hx : x ∈ ζ) (hy : y ∈ ζ) :
    gPair x y ∈ ζ := by
  have hxM : x ∈ vRank ζ := ord_mem_vRank cζ.ord hx
  have hyM : y ∈ vRank ζ := ord_mem_vRank cζ.ord hy
  have hdomM : gDom (succ (bin x y)) ∈ vRank ζ :=
    ClosedLimit.gDom_mem cζ (cζ.succ_mem (cζ.bin_mem hxM hyM))
  have hrkM : rank (gDom (succ (bin x y))) gLt ∈ vRank ζ :=
    cζ.rank_mem_wf gLt_def (wfOn_gLt (ord_bin ox oy).succ) hdomM
  have hop_rk : op (op x y) (gPair x y) ∈ rank (gDom (succ (bin x y))) gLt := by
    rw [mem_rank_graph gLt_def]
    exact ⟨op x y, op_mem_gDom_self ox oy, rfl⟩
  have hM := trans_vRank cζ.ord
  have hgpM : gPair x y ∈ vRank ζ := (op_parts hM (hM _ hrkM _ hop_rk)).2
  exact (cζ.ord_mem_iff (ord_gPair ox oy)).mp hgpM

theorem MT.gDom_mt : MT1 (vRank ζ) (gDom (V := V)) := by
  intro Γ a da
  have hM := trans_vRank cζ.ord
  exact MT.sep_mt cζ (MT.pow_mt cζ (MT.pow_mt cζ da))
    (MP.bex hM da.old
      (MP.bex hM da.old.old
        (.eq MT.last.old.old (MT.op_mt cζ MT.last.old .last))))
    (fun _ => by definable)

theorem MP.gLt_mp : MP2 (vRank ζ) (gLt (V := V)) := by
  intro Γ p₁ p₂ dp₁ dp₂
  have hM := trans_vRank cζ.ord
  have dBounded : MP (vRank ζ) Γ (fun i =>
      ∃ x₁, x₁ ∈ vRank ζ ∧ ∃ y₁, y₁ ∈ vRank ζ ∧
      ∃ x₂, x₂ ∈ vRank ζ ∧ ∃ y₂, y₂ ∈ vRank ζ ∧
        p₁ i = op x₁ y₁ ∧ p₂ i = op x₂ y₂ ∧
        (bin x₁ y₁ ∈ bin x₂ y₂ ∨
          (bin x₁ y₁ = bin x₂ y₂ ∧ (x₁ ∈ x₂ ∨ (x₁ = x₂ ∧ y₁ ∈ y₂))))) :=
    MP.ex (p := fun i x₁ =>
      ∃ y₁, y₁ ∈ vRank ζ ∧ ∃ x₂, x₂ ∈ vRank ζ ∧ ∃ y₂, y₂ ∈ vRank ζ ∧
        p₁ i = op x₁ y₁ ∧ p₂ i = op x₂ y₂ ∧
        (bin x₁ y₁ ∈ bin x₂ y₂ ∨
          (bin x₁ y₁ = bin x₂ y₂ ∧ (x₁ ∈ x₂ ∨ (x₁ = x₂ ∧ y₁ ∈ y₂)))))
      (MP.ex (p := fun (j : Γ.more.I) y₁ =>
        ∃ x₂, x₂ ∈ vRank ζ ∧ ∃ y₂, y₂ ∈ vRank ζ ∧
          p₁ j.1 = op j.2 y₁ ∧ p₂ j.1 = op x₂ y₂ ∧
          (bin j.2 y₁ ∈ bin x₂ y₂ ∨
            (bin j.2 y₁ = bin x₂ y₂ ∧ (j.2 ∈ x₂ ∨ (j.2 = x₂ ∧ y₁ ∈ y₂)))))
        (MP.ex (p := fun (k : Γ.more.more.I) x₂ =>
          ∃ y₂, y₂ ∈ vRank ζ ∧
            p₁ k.1.1 = op k.1.2 k.2 ∧ p₂ k.1.1 = op x₂ y₂ ∧
            (bin k.1.2 k.2 ∈ bin x₂ y₂ ∨
              (bin k.1.2 k.2 = bin x₂ y₂ ∧ (k.1.2 ∈ x₂ ∨ (k.1.2 = x₂ ∧ k.2 ∈ y₂)))))
          (MP.ex (p := fun (l : Γ.more.more.more.I) y₂ =>
            p₁ l.1.1.1 = op l.1.1.2 l.1.2 ∧ p₂ l.1.1.1 = op l.2 y₂ ∧
            (bin l.1.1.2 l.1.2 ∈ bin l.2 y₂ ∨
              (bin l.1.1.2 l.1.2 = bin l.2 y₂ ∧
                (l.1.1.2 ∈ l.2 ∨ (l.1.1.2 = l.2 ∧ l.1.2 ∈ y₂)))))
            (.and (.eq dp₁.old.old.old.old (MT.op_mt cζ MT.last.old.old.old MT.last.old.old))
              (.and (.eq dp₂.old.old.old.old (MT.op_mt cζ MT.last.old .last))
                (.or (.mem (MT.bin_mt cζ MT.last.old.old.old MT.last.old.old)
                        (MT.bin_mt cζ MT.last.old .last))
                  (.and (.eq (MT.bin_mt cζ MT.last.old.old.old MT.last.old.old)
                          (MT.bin_mt cζ MT.last.old .last))
                    (.or (.mem MT.last.old.old.old MT.last.old)
                      (.and (.eq MT.last.old.old.old MT.last.old)
                        (.mem MT.last.old.old .last))))))))))
  refine MP.congr dBounded (fun i hi => ?_)
  have hp₁M : p₁ i ∈ vRank ζ := dp₁.inM hi
  have hp₂M : p₂ i ∈ vRank ζ := dp₂.inM hi
  constructor
  · rintro ⟨x₁, _, y₁, _, x₂, _, y₂, _, h1, h2, hrel⟩
    exact ⟨x₁, y₁, x₂, y₂, h1, h2, hrel⟩
  · rintro ⟨x₁, y₁, x₂, y₂, h1, h2, hrel⟩
    obtain ⟨hx₁M, hy₁M⟩ := op_parts hM (h1 ▸ hp₁M)
    obtain ⟨hx₂M, hy₂M⟩ := op_parts hM (h2 ▸ hp₂M)
    exact ⟨x₁, hx₁M, y₁, hy₁M, x₂, hx₂M, y₂, hy₂M, h1, h2, hrel⟩

theorem MT.gPair_mt : MT2 (vRank ζ) (gPair (V := V)) := by
  intro Γ x y dx dy
  exact MT.app_mt cζ
    (MT.rank_mt cζ (MT.gDom_mt cζ (MT.succ_mt cζ (MT.bin_mt cζ dx dy)))
      (MP.gLt_mp cζ MT.last.old .last)
      (fun _ => gLt_def))
    (MT.op_mt cζ dx dy)

theorem Elementary.gPair_map {j x y : V} (ej : Elementary (vRank ζ) j)
    (hx : x ∈ vRank ζ) (hy : y ∈ vRank ζ) :
    app j (gPair x y) = gPair (app j x) (app j y) :=
  ej.preserves_MT2 (MT.gPair_mt cζ) hx hy

end GPairPreserves

/-! ## Section 4: Prefix-Tuple `ω`-Recursion `betaVal` & Downward Fixity Unwinding -/

def gPairFst (p : V) : V := desc (fun x => ∃ y, p = op x y)
def gPairSnd (p : V) : V := desc (fun y => ∃ x, p = op x y)

theorem gPairFst_df : T₁ (gPairFst (V := V)) := by unfold gPairFst; definable
theorem gPairSnd_df : T₁ (gPairSnd (V := V)) := by unfold gPairSnd; definable

theorem gPairFst_op (x y : V) : gPairFst (op x y) = x :=
  desc_eq ⟨y, rfl⟩ (fun _ ⟨_, h⟩ => (op_inj h).1.symm)

theorem gPairSnd_op (x y : V) : gPairSnd (op x y) = y :=
  desc_eq ⟨x, rfl⟩ (fun _ ⟨_, h⟩ => (op_inj h).2.symm)

def gPred1 (n : V) : V := desc (fun k => k ∈ omega V ∧ n = succ k)

theorem gPred1_df : T₁ (gPred1 (V := V)) := by unfold gPred1; definable

theorem gPred1_succ {k : V} (hk : k ∈ omega V) : gPred1 (succ k) = k :=
  desc_eq ⟨hk, rfl⟩ (fun _ ⟨hu, heq⟩ =>
    (succ_inj_ord (ord_of_mem_omega hk) (ord_of_mem_omega hu) heq).symm)

/-- Ordered-pair recursion `G(0) = op 0 (gPair μ (app fSeq 0))`,
`G(n+1) = op (succ n) (gPair (gPairSnd G(n)) (app fSeq (succ n)))` for a set function `fSeq`. -/
def betaGraph (μ fSeq : V) : V :=
  omegaRec (op ∅ (gPair μ (app fSeq ∅)))
    (fun p => op (succ (gPairFst p)) (gPair (gPairSnd p) (app fSeq (succ (gPairFst p)))))

def betaVal (μ fSeq n : V) : V :=
  gPairSnd (app (betaGraph μ fSeq) n)

theorem betaVal_df (μ fSeq : V) : T₁ (betaVal μ fSeq) := by
  unfold betaVal betaGraph gPairFst gPairSnd gPair gDom; definable

theorem betaGraph_fst (μ fSeq : V) :
    ∀ n, n ∈ omega V → gPairFst (app (betaGraph μ fSeq) n) = n := by
  have dstep : T₁ (fun p =>
      op (succ (gPairFst p)) (gPair (gPairSnd p) (app fSeq (succ (gPairFst p))))) := by
    unfold gPairFst gPairSnd gPair gDom; definable
  refine omega_induction (fun n => gPairFst (app (betaGraph μ fSeq) n) = n) (by definable) ?_ ?_
  · unfold betaGraph; rw [omegaRec_zero dstep, gPairFst_op]
  · intro n hn ih
    unfold betaGraph
    rw [omegaRec_succ dstep hn, gPairFst_op]
    unfold betaGraph at ih
    rw [ih]

theorem betaVal_zero (μ fSeq : V) :
    betaVal μ fSeq ∅ = gPair μ (app fSeq ∅) := by
  have dstep : T₁ (fun p =>
      op (succ (gPairFst p)) (gPair (gPairSnd p) (app fSeq (succ (gPairFst p))))) := by
    unfold gPairFst gPairSnd gPair gDom; definable
  unfold betaVal betaGraph
  rw [omegaRec_zero dstep, gPairSnd_op]

theorem betaVal_succ (μ fSeq : V) {n : V} (hn : n ∈ omega V) :
    betaVal μ fSeq (succ n) = gPair (betaVal μ fSeq n) (app fSeq (succ n)) := by
  have dstep : T₁ (fun p =>
      op (succ (gPairFst p)) (gPair (gPairSnd p) (app fSeq (succ (gPairFst p))))) := by
    unfold gPairFst gPairSnd gPair gDom; definable
  have hfst := betaGraph_fst μ fSeq n hn
  unfold betaVal betaGraph at *
  rw [omegaRec_succ dstep hn, gPairSnd_op, hfst]

theorem ord_betaVal {μ fSeq : V} (oμ : Ord μ)
    (hord : ∀ n, n ∈ omega V → Ord (app fSeq n)) :
    ∀ n, n ∈ omega V → Ord (betaVal μ fSeq n) := by
  refine omega_induction (fun n => Ord (betaVal μ fSeq n))
    (fun dx => Ord_df (betaVal_df μ fSeq dx)) ?_ ?_
  · rw [betaVal_zero]; exact ord_gPair oμ (hord ∅ empty_mem_omega)
  · intro n hn ih
    rw [betaVal_succ μ fSeq hn]
    exact ord_gPair ih (hord (succ n) (succ_mem_omega hn))

theorem betaVal_fixed_downward {ζ j μ fSeq : V} (cζ : ClosedLimit ζ)
    (ej : Elementary (vRank ζ) j)
    (oμ : Ord μ) (hμζ : μ ∈ ζ)
    (hord : ∀ n, n ∈ omega V → Ord (app fSeq n))
    (hmemζ : ∀ n, n ∈ omega V → app fSeq n ∈ ζ)
    (hbζ : ∀ n, n ∈ omega V → betaVal μ fSeq n ∈ ζ) :
    ∀ n, n ∈ omega V → app j (betaVal μ fSeq n) = betaVal μ fSeq n →
      app j μ = μ ∧ ∀ m, m ∈ omega V → m ⊆ n → app j (app fSeq m) = app fSeq m := by
  have hμM : μ ∈ vRank ζ := ord_mem_vRank cζ.ord hμζ
  have dP : D₁ (fun n => app j (betaVal μ fSeq n) = betaVal μ fSeq n →
      app j μ = μ ∧ ∀ m, m ∈ omega V → m ⊆ n → app j (app fSeq m) = app fSeq m) := by
    intro Γ n dn
    exact .imp (.eq (app_df (.par j) (betaVal_df μ fSeq dn)) (betaVal_df μ fSeq dn))
      (.and (.eq (.par (app j μ)) (.par μ))
        (DP.all (p := fun i m => m ∈ omega V → m ⊆ n i → app j (app fSeq m) = app fSeq m)
          (.imp (.mem .last (.par (omega V)))
            (.imp (DT.last.sub dn.old)
              (.eq (app_df (.par j) (app_df (.par fSeq) .last)) (app_df (.par fSeq) .last))))))
  refine omega_induction _ dP ?_ ?_
  · intro h0
    have hs0M : app fSeq ∅ ∈ vRank ζ := ord_mem_vRank cζ.ord (hmemζ ∅ empty_mem_omega)
    have ojμ : Ord (app j μ) := (ej.preserves_MP1 (MP.Ord_mp cζ) hμM).mp oμ
    have ojs0 : Ord (app j (app fSeq ∅)) :=
      (ej.preserves_MP1 (MP.Ord_mp cζ) hs0M).mp (hord ∅ empty_mem_omega)
    rw [betaVal_zero, ej.gPair_map cζ hμM hs0M] at h0
    obtain ⟨hfixμ, hfix0⟩ := gPair_inj ojμ ojs0 oμ (hord ∅ empty_mem_omega) h0
    refine ⟨hfixμ, fun m _ hm0 => ?_⟩
    have hm_eq : m = ∅ := ext fun z => ⟨fun hz => hm0 z hz, fun hz => (not_mem_empty z hz).elim⟩
    rwa [hm_eq]
  · intro n hn ih hsn
    have hbn_o : Ord (betaVal μ fSeq n) := ord_betaVal oμ hord n hn
    have hbn_M : betaVal μ fSeq n ∈ vRank ζ := ord_mem_vRank cζ.ord (hbζ n hn)
    have hsn1_o : Ord (app fSeq (succ n)) := hord (succ n) (succ_mem_omega hn)
    have hsn1_M : app fSeq (succ n) ∈ vRank ζ :=
      ord_mem_vRank cζ.ord (hmemζ (succ n) (succ_mem_omega hn))
    have ojbn : Ord (app j (betaVal μ fSeq n)) :=
      (ej.preserves_MP1 (MP.Ord_mp cζ) hbn_M).mp hbn_o
    have ojsn1 : Ord (app j (app fSeq (succ n))) :=
      (ej.preserves_MP1 (MP.Ord_mp cζ) hsn1_M).mp hsn1_o
    rw [betaVal_succ μ fSeq hn, ej.gPair_map cζ hbn_M hsn1_M] at hsn
    obtain ⟨hfix_bn, hfix_sn1⟩ := gPair_inj ojbn ojsn1 hbn_o hsn1_o hsn
    obtain ⟨hfixμ, hprev⟩ := ih hfix_bn
    refine ⟨hfixμ, fun m hm hmsub => ?_⟩
    have om := ord_of_mem_omega hm
    have on := ord_of_mem_omega hn
    rcases (om.subset_iff on.succ).mp hmsub with hlt | rfl
    · rcases mem_succ.mp hlt with hmn | rfl
      · exact hprev m hm (on.mem_subset hmn)
      · exact hprev m hm (fun _ u => u)
    · exact hfix_sn1

/-! ## Section 5: Call #1 (`CofinalFixCountableOrd.two_maps`) & Call #2 (`localWitness`) -/

theorem CofinalFixCountableOrd.two_maps {δ : V} (pr : CofinalFixCountableOrd δ) :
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
  let topOrd := bin (succ θ) (succ δ)
  have otop : Ord topOrd := ord_bin oθ.succ od.succ
  obtain ⟨ζ, cζ, htopζ, hextra⟩ := exists_closedLimit_above otop
    (extraLand δ) (extraLand_df δ) (fun β _ => ord_extraLand δ β)
  have hM := trans_vRank cζ.ord
  have hθζ : θ ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ θ)))
  have hθM : θ ∈ vRank ζ := ord_mem_vRank cζ.ord hθζ
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (self_mem_succ δ)))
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
  -- Constant `ω`-sequence `β_n := δ` in `ζ`!
  let β := graph (omega V) (fun _ => δ)
  have dconst : T₁ (fun _ : V => δ) := by definable
  have hβ_fun : IsFun β (omega V) ζ := isFun_graph dconst (fun _ _ => hδζ)
  obtain ⟨j, ej, ⟨c, cp, hcδ⟩, hcof⟩ := pr.2 β ζ cζ hδζ hβ_fun
  obtain ⟨n₀, hn₀, _, hfix_n₀⟩ := hcof ∅ empty_mem_omega
  have hfixδ : app j δ = δ := by
    rwa [app_graph dconst hn₀] at hfix_n₀
  have hfixH : app j H = H := by
    have h1 := (ej.preserves_MP2 (MP.IsTestSeqO_mp cζ) hδM hHM).mp hH_is
    rw [hfixδ] at h1
    exact hH_uniq (app j H) (ej.1.app hHM) h1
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

theorem CofinalFixCountableOrd.localWitness {δ h s : V}
    (pr : CofinalFixCountableOrd δ)
    (oh : Ord h) (th : Thin h) (dh : δ ∈ h) (ls : ListAt h s)
    (each : ∀ n, n ∈ omega V → app s n ∈ KW h h) :
    row h s ∈ δ ∧ ∃ t, t ∈ funcs (arena (succ h)) (arena (succ h)) ∧
      LocalGood h t ∧ Pass h s t ∧ app t (row h s) ≠ row h s := by
  have od : Ord δ := pr.1
  obtain ⟨h', oh', th', hh'⟩ := exists_thin_above oh
  have hbound : IsFun (kRank h h) (KW h h) h' := th.bound oh th' oh' hh'
  have hrk_mem : ∀ n, n ∈ omega V → app (kRank h h) (app s n) ∈ h' := fun n hn =>
    hbound.app (each n hn)
  -- Encode `fSeq(0) = h`, `fSeq(succ k) = app (kRank h h) (app s k)` as a set function `ω → h'`
  let seqFn : V → V := fun n =>
    ifSet (n = ∅) h (app (kRank h h) (app s (gPred1 n)))
  have dseqFn : T₁ seqFn := by unfold seqFn gPred1; definable
  have hseq0 : seqFn ∅ = h := by unfold seqFn; rw [ifSet_pos rfl]
  have hseqS : ∀ k, k ∈ omega V → seqFn (succ k) = app (kRank h h) (app s k) := by
    intro k hk
    have hne : succ k ≠ ∅ := neEmpty_of_mem (self_mem_succ k)
    unfold seqFn
    rw [ifSet_neg hne, gPred1_succ hk]
  have hseq_mem : ∀ n, n ∈ omega V → seqFn n ∈ h' := by
    refine omega_induction (fun n => seqFn n ∈ h') (by definable) ?_ ?_
    · rw [hseq0]; exact hh'
    · intro k hk _; rw [hseqS k hk]; exact hrk_mem k hk
  let fSeq := graph (omega V) seqFn
  have hfSeq_app0 : app fSeq ∅ = h := by
    rw [app_graph dseqFn empty_mem_omega, hseq0]
  have hfSeq_appS : ∀ k, k ∈ omega V → app fSeq (succ k) = app (kRank h h) (app s k) := by
    intro k hk
    rw [app_graph dseqFn (succ_mem_omega hk), hseqS k hk]
  have hfSeq_mem : ∀ n, n ∈ omega V → app fSeq n ∈ h' := by
    intro n hn; rw [app_graph dseqFn hn]; exact hseq_mem n hn
  have hfSeq_ord : ∀ n, n ∈ omega V → Ord (app fSeq n) :=
    fun n hn => oh'.mem (hfSeq_mem n hn)
  -- Build prefix-tuple sequence `betaVal h' fSeq` and bound its range inside a `ClosedLimit ζ`
  let B := repl (omega V) (betaVal h' fSeq)
  have hb_ord : ∀ n, n ∈ omega V → Ord (betaVal h' fSeq n) := ord_betaVal oh' hfSeq_ord
  let topOrd := bin (succ (aboveSet B)) (succ (succ h'))
  have otop : Ord topOrd := ord_bin (ord_aboveSet B).succ oh'.succ.succ
  obtain ⟨ζ, cζ, htopζ, _⟩ := exists_closedLimit_above otop
    (fun _ => ∅) (by definable) (fun _ _ => ord_empty)
  have habvζ : aboveSet B ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inl (self_mem_succ _)))
  have hsh'ζ : succ h' ∈ ζ := cζ.ord.mem_trans htopζ (mem_bin.mpr (.inr (self_mem_succ _)))
  have hh'ζ : h' ∈ ζ := cζ.ord.mem_trans hsh'ζ (self_mem_succ h')
  have hhζ : h ∈ ζ := cζ.ord.mem_trans hh'ζ hh'
  have hδζ : δ ∈ ζ := cζ.ord.mem_trans hhζ dh
  have hh'M : h' ∈ vRank ζ := ord_mem_vRank cζ.ord hh'ζ
  have hhM : h ∈ vRank ζ := ord_mem_vRank cζ.ord hhζ
  have hb_in_ζ : ∀ n, n ∈ omega V → betaVal h' fSeq n ∈ ζ := fun n hn =>
    cζ.ord.mem_trans habvζ
      (mem_aboveSet (hb_ord n hn) ((mem_repl (betaVal_df h' fSeq)).mpr ⟨n, hn, rfl⟩))
  have hfSeq_in_ζ : ∀ n, n ∈ omega V → app fSeq n ∈ ζ := fun n hn =>
    cζ.ord.mem_trans hh'ζ (hfSeq_mem n hn)
  let β := graph (omega V) (betaVal h' fSeq)
  have hβ_fun : IsFun β (omega V) ζ := isFun_graph (betaVal_df h' fSeq) hb_in_ζ
  -- Invoke `CofinalFixCountableOrd δ` on `(β, ζ)`!
  obtain ⟨j, ej, ⟨c, cp, hcδ⟩, hcof⟩ := pr.2 β ζ cζ hδζ hβ_fun
  obtain ⟨n₀, hn₀, _, hfix_n₀⟩ := hcof ∅ empty_mem_omega
  rw [app_graph (betaVal_df h' fSeq) hn₀] at hfix_n₀
  obtain ⟨hfixh', hfix_at_0⟩ :=
    betaVal_fixed_downward cζ ej oh' hh'ζ hfSeq_ord hfSeq_in_ζ hb_in_ζ n₀ hn₀ hfix_n₀
  have hfixh : app j h = h := by
    have h0 := hfix_at_0 ∅ empty_mem_omega (fun _ u => (not_mem_empty _ u).elim)
    rwa [hfSeq_app0] at h0
  have hfix_rk : ∀ k, k ∈ omega V →
      app j (app (kRank h h) (app s k)) = app (kRank h h) (app s k) := by
    intro k hk
    obtain ⟨n, hn, hkn, hfix_n⟩ := hcof (succ k) (succ_mem_omega hk)
    rw [app_graph (betaVal_df h' fSeq) hn] at hfix_n
    have h1 := (betaVal_fixed_downward cζ ej oh' hh'ζ hfSeq_ord hfSeq_in_ζ hb_in_ζ n hn hfix_n).2
      (succ k) (succ_mem_omega hk) hkn
    rwa [hfSeq_appS k hk] at h1
  -- Apply `Tests.fixed` at `succ h'` to deduce `app j s = s`
  have hfix_sh' : app j (succ h') = succ h' := by
    rw [ej.preserves_MT1 (MT.succ_mt cζ) hh'M, hfixh']
  have act' := ej.action_of_closedLimit cζ (cζ.succ_mem hh'M) hfix_sh'
  have tst := act'.tests oh'.succ (agree_refl _ _) (mem_succ.mpr (.inl hh')) hfixh
  have hfix_s : app j s = s := by
    apply tst.2 s ls
    intro k hk
    exact tst.fixed oh (th.kwf oh) (each k hk) (mem_succ.mpr (.inl (hrk_mem k hk))) (hfix_rk k hk)
  -- Apply `LowerMap (succ h) (localRecord (succ h)) j` to extract the local witness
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

/-! ## Section 6: Headline Pure-`ZF` Refutations (`[ZF V]` & `ModelsZFAxioms`) -/

theorem no_cofinalFixCountableOrd : ¬ ∃ δ : V, CofinalFixCountableOrd δ := by
  rintro ⟨δ, pr⟩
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

theorem no_eventualFixCountableOrd : ¬ ∃ δ : V, EventualFixCountableOrd δ := by
  rintro ⟨δ, h⟩
  exact no_cofinalFixCountableOrd ⟨δ, h.toCofinalFix⟩

theorem no_allFixCountableOrd : ¬ ∃ δ : V, AllFixCountableOrd δ := by
  rintro ⟨δ, h⟩
  exact no_eventualFixCountableOrd ⟨δ, h.toEventualFix⟩

end

/-- First-order `ZF` theorem: in every model `m : ModelsZFAxioms V` of the first-order axioms of
`ZF` (including nonstandard models, zero `AC`/`DC`/`KM`), no ordinal satisfies
`CofinalFixCountableOrd δ`. -/
theorem ModelsZFAxioms.no_cofinalFixCountableOrd {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, CofinalFixCountableOrd δ := by
  letI := m.modelsZF.interface
  exact Bk.no_cofinalFixCountableOrd

theorem ModelsZFAxioms.no_eventualFixCountableOrd {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, EventualFixCountableOrd δ := by
  letI := m.modelsZF.interface
  exact Bk.no_eventualFixCountableOrd

theorem ModelsZFAxioms.no_allFixCountableOrd {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ¬ ∃ δ : V, AllFixCountableOrd δ := by
  letI := m.modelsZF.interface
  exact Bk.no_allFixCountableOrd

end Bk

#print axioms Bk.no_cofinalFixCountableOrd
#print axioms Bk.no_eventualFixCountableOrd
#print axioms Bk.no_allFixCountableOrd
#print axioms Bk.ModelsZFAxioms.no_cofinalFixCountableOrd
#print axioms Bk.ModelsZFAxioms.no_eventualFixCountableOrd
#print axioms Bk.ModelsZFAxioms.no_allFixCountableOrd
