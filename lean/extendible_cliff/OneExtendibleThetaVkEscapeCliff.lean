import OneExtendibleSelfLiftFixedAperiodicity

/-!
# End-to-End First-Order `ZF` Choiceless Sub-`Θ(V_κ)` Seed Escape & Amenable Fixed-`κ` Subset Recovery (`Wave 51 Gen-156`, `v2.51.0-gen156`, `LW-476`..`LW-478`)

14th `extendible_cliff/` End-to-End First-Order `ZF` Module (`OneExtendibleThetaVkEscapeCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless
`ZF` (**zero `AC`, zero `DC`**).

## Main Results
1. **`FirstOrderTRAmenable` & `firstOrderTRAmenable_imp_firstOrderTR`**:
   Defines amenable first-order total Reinhardtness at `V_α` (`∀ A ⊆ V_α, ∃ q c, q : V_α ≺ V_α ∧
   CriticalAt q c ∧ c ∈ α ∧ ∀ X ∈ V_α, app q (cap X A) = cap (app q X) A`) and proves that for
   `ClosedRank α`, `FirstOrderTRAmenable α → FirstOrderTR α`.
2. **`selfLiftFixed_amenable_cap` & `oneExtendible_trAmenable_fixed_kappa_recovers_subset`**:
   Transfers amenability `app (selfLiftFixed κ q n) (cap X A) = cap (app (selfLiftFixed κ q n) X) A`
   across all `n ∈ omega V` via `up3_step_iter_holds`, pushes it across `p : V_{κ+1} ≺ V_{H+1}`,
   and at stage `M ∈ omega V` stabilizing `κ` (`app r_M κ = κ`, from `Gen-155`) proves
   **`app (app p (selfLiftFixed κ q n)) A = A`** for all `n ≥ M` — overcoming the bare-push
   `r(κ) > κ` stretching obstruction of Audit 87 (`LW-471`).
3. **`IsOntoOrdMap` & `isOntoOrdMap_unique`**:
   Proves by `Ord.induction` (zero Mostowski recursion, zero Choice) that any onto ordinal rank
   surjection `π : Z ↠ γ` (`Ord γ`) is uniquely determined (both `γ` and `π`) by its induced
   prewellorder `R = {op x y | x ∈ Z ∧ y ∈ Z ∧ app π x ⊆ app π y}`.
4. **`no_1extendible_trAmenable_vRank_surjection_covers_seeds` & `ModelsZFAxioms` Lifts**:
   Proves in pure first-order `ZF` (**zero `AC`, zero `DC`**) that at any 1-extendible witness
   `(κ, H, p)` satisfying `FirstOrderTRAmenable κ`, **no surjection `f : W ↠ γ` from any subset
   `W ⊆ V_κ` onto any ordinal `γ` (not even assumed `< H`) can cover all seeds
   `{app (oneExtSeed κ p) i | i ∈ omega V}`** — unconditionally forcing
   `sup_{i ∈ ω^V} (succ b_i) ≥ Θ(V_κ)` and `H ≥ Θ(V_κ)`.
-/

set_option autoImplicit false

namespace Bk

noncomputable section

variable {V : Type} [ZF V]

private theorem isVM_tr156 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem UP.emb4 {C : V → Prop} {p : V → V → V → V → V → Prop}
    (hp : UP C (Ctx.nil V).more.more.more.more (fun M i => p M i.1.1.1.2 i.1.1.2 i.1.2 i.2))
    {M N e a b c d : V} (hCM : C M) (hCN : C N) (ee : ElemEmb M N e)
    (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hd : d ∈ M) :
    p M a b c d ↔ p N (app e a) (app e b) (app e c) (app e d) := by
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
  obtain ⟨φ, hφ⟩ := hp.compile hn
  have hiM : InM M (Γ := (Ctx.nil V).more.more.more.more) (((((), a), b), c), d) :=
    ((((InM.nil M ()).more ha).more hb).more hc).more hd
  have hiN : InM N (Γ := (Ctx.nil V).more.more.more.more)
      (((((), app e a), app e b), app e c), app e d) :=
    ((((InM.nil N ()).more (ee.1.app ha)).more (ee.1.app hb)).more (ee.1.app hc)).more (ee.1.app hd)
  have h1 := hφ M hCM (((((), a), b), c), d) hiM
  have h2 := hφ N hCN (((((), app e a), app e b), app e c), app e d) hiN
  have hvM : ∀ k, v (((((), a), b), c), d) k ∈ M := fun k => match k with
    | ⟨0, _⟩ => ha | ⟨1, _⟩ => hb | ⟨2, _⟩ => hc | ⟨3, _⟩ => hd
  have h3 := ee.2 φ (v (((((), a), b), c), d)) hvM
  have hfun : (fun k => app e (v (((((), a), b), c), d) k)) =
      v (((((), app e a), app e b), app e c), app e d) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [hfun] at h3
  exact h1.symm.trans (h3.trans h2)

private theorem ElemEmb.v_fun156 {M N e f a b : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (ha : a ∈ M) (hb : b ∈ M) :
    IsFun f a b ↔ IsFun (app e f) (app e a) (app e b) :=
  UP.emb3 (p := fun _ u v w => IsFun u v w)
    (UP.isFun isVM_tr156 UT.last.old.old UT.last.old .last) hM hN ee hf ha hb

/-! ## 1. `FirstOrderTRAmenable` & Strict Strengthening Over `FirstOrderTR` -/

/-- Amenable first-order total Reinhardtness at rank `V_α`:
    every subset `A ⊆ V_α` admits `q : V_α ≺ V_α` (`crit(q) = c ∈ α`) commuting with `cap · A`
    on every internal set `X ∈ V_α`. -/
def FirstOrderTRAmenable (α : V) : Prop :=
  ∀ A, A ⊆ vRank α →
    ∃ q c, Elementary (vRank α) q ∧ CriticalAt q c ∧ c ∈ α ∧
      ∀ X, X ∈ vRank α → app q (cap X A) = cap (app q X) A

/-- Amenable `cap · A` commutation implies pointwise `A`-preservation on `vRank κ` (`ClosedRank κ`). -/
theorem amenable_elem_preserves_mem {κ q A : V}
    (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q)
    (h_amen : ∀ X, X ∈ vRank κ → app q (cap X A) = cap (app q X) A) :
    ∀ x, x ∈ vRank κ → (x ∈ A ↔ app q x ∈ A) := by
  intro x hx
  have hsing : up x x ∈ vRank κ :=
    (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.1 hx hx
  have hcap := h_amen (up x x) hsing
  have hqsing : app q (up x x) = up (app q x) (app q x) :=
    eq.toElemEmb.up_map (trans_vRank cκ.ord) (trans_vRank cκ.ord) hsing
  rw [hqsing] at hcap
  constructor
  · intro hxA
    have hx_in : x ∈ cap (up x x) A := mem_cap.mpr ⟨mem_up.mpr (Or.inl rfl), hxA⟩
    have hqx_in : app q x ∈ app q (cap (up x x) A) :=
      (eq.toElemEmb.preserves hx
        ((vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hsing
          (fun _ h => (mem_cap.mp h).1))).mp hx_in
    rw [hcap] at hqx_in
    exact (mem_cap.mp hqx_in).2
  · intro hqxA
    have hqx_in : app q x ∈ cap (up (app q x) (app q x)) A :=
      mem_cap.mpr ⟨mem_up.mpr (Or.inl rfl), hqxA⟩
    rw [← hcap] at hqx_in
    have hx_in : x ∈ cap (up x x) A :=
      (eq.toElemEmb.preserves hx
        ((vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hsing
          (fun _ h => (mem_cap.mp h).1))).mpr hqx_in
    exact (mem_cap.mp hx_in).2

/-- For any `ClosedRank κ`, `FirstOrderTRAmenable κ` implies `FirstOrderTR κ`. -/
theorem firstOrderTRAmenable_imp_firstOrderTR {κ : V}
    (cκ : ClosedRank κ) (hTR : FirstOrderTRAmenable κ) :
    FirstOrderTR κ := by
  intro A hA
  obtain ⟨q, c, eq, cqc, hcκ, h_amen⟩ := hTR A hA
  exact ⟨q, c, eq, cqc, hcκ, amenable_elem_preserves_mem cκ eq h_amen⟩

/-! ## 2. Modular `UP IsVModel` Homomorphism Predicates & `selfLiftFixed` Transfer -/

/-- `f` commutes with `cap · A₀` on all `X ∈ V₀` inside `(M, ∈)`. -/
def AmenMapM (M V₀ A₀ f : V) : Prop :=
  ∀ X, X ∈ V₀ → ∀ C, C ∈ M → C = cap X A₀ →
    ∀ fX, fX ∈ M → op X fX ∈ f → ∀ fC, fC ∈ M → op C fC ∈ f → fC = cap fX A₀

theorem UP.amenMapM {Γ : Ctx V} {V₀ A₀ f : V → Γ.I → V}
    (dV : UT IsVModel Γ V₀) (dA : UT IsVModel Γ A₀) (df : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => AmenMapM M (V₀ M i) (A₀ M i) (f M i)) :=
  UP.ball isVM_tr156 dV
    (.all (.imp (UP.isCap isVM_tr156 UT.last.old dA.old.old .last)
      (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old .last df.old.old.old)
        (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old .last df.old.old.old.old)
          (UP.isCap isVM_tr156 UT.last.old dA.old.old.old.old .last)))))))

/-- `f` commutes with `vRank` for all ordinals `β ∈ α₀` inside `(M, ∈)`. -/
def VRankMapM (M α₀ V₀ f : V) : Prop :=
  ∀ β, β ∈ α₀ → ∀ Vβ, Vβ ∈ V₀ → IsVRankM M β Vβ →
    ∀ fβ, fβ ∈ M → op β fβ ∈ f → ∀ fVβ, fVβ ∈ M → op Vβ fVβ ∈ f →
      Ord fβ ∧ IsVRankM M fβ fVβ

theorem UP.vRankMapM {Γ : Ctx V} {α₀ V₀ f : V → Γ.I → V}
    (dα : UT IsVModel Γ α₀) (dV : UT IsVModel Γ V₀) (df : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => VRankMapM M (α₀ M i) (V₀ M i) (f M i)) :=
  UP.ball isVM_tr156 dα
    (UP.ball isVM_tr156 dV.old
      (.imp (UP.isVRankM UT.last.old .last)
        (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old .last df.old.old.old)
          (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old .last df.old.old.old.old)
            (.and (UP.ord isVM_tr156 UT.last.old) (UP.isVRankM UT.last.old .last))))))))

/-- `f` fixes every `i ∈ omega V` and commutes with `op` and `∈` on `V₀`. -/
def BasicHomMapM (M V₀ f : V) : Prop :=
  (∀ ω₀, ω₀ ∈ M → ω₀ = omega V → ∀ i, i ∈ ω₀ → op i i ∈ f) ∧
  (∀ x, x ∈ V₀ → ∀ y, y ∈ V₀ → ∀ xy, xy ∈ V₀ → xy = op x y →
    ∀ fx, fx ∈ M → op x fx ∈ f → ∀ fy, fy ∈ M → op y fy ∈ f →
      ∀ fxy, fxy ∈ M → op xy fxy ∈ f → fxy = op fx fy) ∧
  (∀ x, x ∈ V₀ → ∀ Y, Y ∈ V₀ →
    ∀ fx, fx ∈ M → op x fx ∈ f → ∀ fY, fY ∈ M → op Y fY ∈ f →
      (x ∈ Y ↔ fx ∈ fY))

theorem UP.basicHomMapM {Γ : Ctx V} {V₀ f : V → Γ.I → V}
    (dV : UT IsVModel Γ V₀) (df : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => BasicHomMapM M (V₀ M i) (f M i)) :=
  .and
    (.all (.imp (UP.isOmega isVM_tr156 .last)
      (UP.ball isVM_tr156 .last (UP.opMem isVM_tr156 .last .last df.old.old))))
    (.and
      (UP.ball isVM_tr156 dV
        (UP.ball isVM_tr156 dV.old
          (UP.ball isVM_tr156 dV.old.old
            (.imp (UP.isOp isVM_tr156 UT.last.old.old UT.last.old .last)
              (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old.old .last df.old.old.old.old)
                (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old.old .last df.old.old.old.old.old)
                  (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old.old .last df.old.old.old.old.old.old)
                    (UP.isOp isVM_tr156 UT.last.old.old UT.last.old .last)))))))))))
      (UP.ball isVM_tr156 dV
        (UP.ball isVM_tr156 dV.old
          (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old .last df.old.old.old)
            (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old .last df.old.old.old.old)
              (.iff (.mem UT.last.old.old.old UT.last.old.old)
                (.mem UT.last.old .last)))))))))

/-- Tagged slice `tagSlice V₁ tag A₀ := {z ∈ V₁ | op tag z ∈ A₀}` and 3-set packing `tagPack3`. -/
def tagSlice (V₁ tag A₀ : V) : V :=
  sep V₁ (fun z => op tag z ∈ A₀)

def tagPack3 (Z R F : V) : V :=
  bin (repl Z (op ∅))
    (bin (repl R (op (succ ∅)))
         (repl F (op (succ (succ ∅)))))

theorem tagPack3_slices {V₁ Z R F : V}
    (hZ : Z ⊆ V₁) (hR : R ⊆ V₁) (hF : F ⊆ V₁) :
    tagSlice V₁ ∅ (tagPack3 Z R F) = Z ∧
    tagSlice V₁ (succ ∅) (tagPack3 Z R F) = R ∧
    tagSlice V₁ (succ (succ ∅)) (tagPack3 Z R F) = F := by
  have d0 : T₁ (op (∅ : V)) := by definable
  have d1 : T₁ (op (succ (∅ : V))) := by definable
  have d2 : T₁ (op (succ (succ (∅ : V)))) := by definable
  have hne01 : (∅ : V) ≠ succ (∅ : V) := fun h => by
    have hm : (∅ : V) ∈ succ (∅ : V) := self_mem_succ (∅ : V)
    rw [← h] at hm; exact not_mem_empty (∅ : V) hm
  have hne02 : (∅ : V) ≠ succ (succ (∅ : V)) := fun h => by
    have hm : succ (∅ : V) ∈ succ (succ (∅ : V)) := self_mem_succ (succ (∅ : V))
    rw [← h] at hm; exact not_mem_empty (succ (∅ : V)) hm
  have hne12 : succ (∅ : V) ≠ succ (succ (∅ : V)) := fun h => by
    have hm : succ (∅ : V) ∈ succ (succ (∅ : V)) := self_mem_succ (succ (∅ : V))
    rw [← h] at hm; exact mem_not_self (succ (∅ : V)) hm
  have hmem : ∀ tag z, op tag z ∈ tagPack3 Z R F ↔
      (tag = ∅ ∧ z ∈ Z) ∨ (tag = succ ∅ ∧ z ∈ R) ∨ (tag = succ (succ ∅) ∧ z ∈ F) := by
    intro tag z; unfold tagPack3
    rw [mem_bin, mem_bin]
    constructor
    · rintro (h0 | h1 | h2)
      · obtain ⟨x, hx, heq⟩ := (mem_repl d0).mp h0
        obtain ⟨ht, hzx⟩ := op_inj heq; exact .inl ⟨ht, hzx ▸ hx⟩
      · obtain ⟨x, hx, heq⟩ := (mem_repl d1).mp h1
        obtain ⟨ht, hzx⟩ := op_inj heq; exact .inr (.inl ⟨ht, hzx ▸ hx⟩)
      · obtain ⟨x, hx, heq⟩ := (mem_repl d2).mp h2
        obtain ⟨ht, hzx⟩ := op_inj heq; exact .inr (.inr ⟨ht, hzx ▸ hx⟩)
    · rintro (⟨rfl, hz⟩ | ⟨rfl, hz⟩ | ⟨rfl, hz⟩)
      · exact .inl ((mem_repl d0).mpr ⟨z, hz, rfl⟩)
      · exact .inr (.inl ((mem_repl d1).mpr ⟨z, hz, rfl⟩))
      · exact .inr (.inr ((mem_repl d2).mpr ⟨z, hz, rfl⟩))
  have dp : ∀ t : V, D₁ (fun z => op t z ∈ tagPack3 Z R F) := fun _ => by definable
  refine ⟨ext fun z => ?_, ext fun z => ?_, ext fun z => ?_⟩
  · rw [tagSlice, mem_sep (dp ∅), hmem]
    exact ⟨fun ⟨_, h⟩ => h.elim (·.2) (fun h2 => h2.elim (fun h1 => (hne01 h1.1).elim)
      (fun h3 => (hne02 h3.1).elim)), fun hz => ⟨hZ z hz, .inl ⟨rfl, hz⟩⟩⟩
  · rw [tagSlice, mem_sep (dp (succ ∅)), hmem]
    exact ⟨fun ⟨_, h⟩ => h.elim (fun h0 => (hne01 h0.1.symm).elim)
      (fun h2 => h2.elim (·.2) (fun h3 => (hne12 h3.1).elim)),
      fun hz => ⟨hR z hz, .inr (.inl ⟨rfl, hz⟩)⟩⟩
  · rw [tagSlice, mem_sep (dp (succ (succ ∅))), hmem]
    exact ⟨fun ⟨_, h⟩ => h.elim (fun h0 => (hne02 h0.1.symm).elim)
      (fun h2 => h2.elim (fun h1 => (hne12 h1.1.symm).elim) (·.2)),
      fun hz => ⟨hF z hz, .inr (.inr ⟨rfl, hz⟩)⟩⟩

def IsTagSliceM (M V₁ tag A₀ S : V) : Prop :=
  (∀ z, z ∈ S → z ∈ V₁ ∧ ∃ p, p ∈ M ∧ p = op tag z ∧ p ∈ A₀) ∧
  (∀ z, z ∈ V₁ → ∀ p, p ∈ M → p = op tag z → p ∈ A₀ → z ∈ S)

theorem UP.isTagSliceM {Γ : Ctx V} {V₁ tag A₀ S : V → Γ.I → V}
    (dV₁ : UT IsVModel Γ V₁) (dt : UT IsVModel Γ tag)
    (dA : UT IsVModel Γ A₀) (dS : UT IsVModel Γ S) :
    UP IsVModel Γ (fun M i => IsTagSliceM M (V₁ M i) (tag M i) (A₀ M i) (S M i)) :=
  .and
    (UP.ball isVM_tr156 dS
      (.and (.mem .last dV₁.old)
        (.ex (.and (UP.isOp isVM_tr156 dt.old.old UT.last.old .last)
          (.mem .last dA.old.old)))))
    (UP.ball isVM_tr156 dV₁
      (.all (.imp (UP.isOp isVM_tr156 dt.old.old UT.last.old .last)
        (.imp (.mem .last dA.old.old) (.mem UT.last.old dS.old.old)))))

theorem isTagSliceM_iff {M V₁ tag A₀ S : V}
    (hop : ∀ z, z ∈ V₁ → op tag z ∈ M) :
    IsTagSliceM M V₁ tag A₀ S ↔ S = tagSlice V₁ tag A₀ := by
  have dp : D₁ (fun z => op tag z ∈ A₀) := by definable
  constructor
  · rintro ⟨h1, h2⟩
    apply ext; intro z; rw [tagSlice, mem_sep dp]
    constructor
    · intro hz; obtain ⟨hzV, p, _, hp_eq, hpA⟩ := h1 z hz
      exact ⟨hzV, hp_eq ▸ hpA⟩
    · rintro ⟨hzV, hopA⟩
      exact h2 z hzV (op tag z) (hop z hzV) rfl hopA
  · rintro rfl
    refine ⟨fun z hz => ?_, fun z hzV p _ hp_eq hpA => ?_⟩
    · obtain ⟨hzV, hopA⟩ := (mem_sep dp).mp hz
      exact ⟨hzV, op tag z, hop z hzV, rfl, hopA⟩
    · exact (mem_sep dp).mpr ⟨hzV, hp_eq ▸ hpA⟩

/-- `f` preserves `IsTagSliceM` across all `V₁, tag, A₀, S ∈ V₀`. -/
def TagSliceMapM (M V₀ f : V) : Prop :=
  ∀ V₁, V₁ ∈ V₀ → ∀ tag, tag ∈ V₀ → ∀ A₀, A₀ ∈ V₀ → ∀ S, S ∈ V₀ →
    IsTagSliceM M V₁ tag A₀ S →
    ∀ fV₁, fV₁ ∈ M → op V₁ fV₁ ∈ f → ∀ ftag, ftag ∈ M → op tag ftag ∈ f →
      ∀ fA₀, fA₀ ∈ M → op A₀ fA₀ ∈ f → ∀ fS, fS ∈ M → op S fS ∈ f →
        IsTagSliceM M fV₁ ftag fA₀ fS

theorem UP.tagSliceMapM {Γ : Ctx V} {V₀ f : V → Γ.I → V}
    (dV : UT IsVModel Γ V₀) (df : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => TagSliceMapM M (V₀ M i) (f M i)) :=
  UP.ball isVM_tr156 dV
    (UP.ball isVM_tr156 dV.old
      (UP.ball isVM_tr156 dV.old.old
        (UP.ball isVM_tr156 dV.old.old.old
          (.imp (UP.isTagSliceM UT.last.old.old.old UT.last.old.old UT.last.old .last)
            (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old.old.old .last df.old.old.old.old.old)
              (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old.old.old .last df.old.old.old.old.old.old)
                (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old.old.old .last df.old.old.old.old.old.old.old)
                  (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old.old.old .last df.old.old.old.old.old.old.old.old)
                    (UP.isTagSliceM UT.last.old.old.old UT.last.old.old UT.last.old .last)))))))))))))

/-- Along `selfLiftFixed κ q n`, amenability `app q (cap X A) = cap (app q X) A` transfers to
    **all `n ∈ omega V`** and **all `X ∈ vRank κ`**. -/
theorem selfLiftFixed_amenable_cap {κ q A : V}
    (cκ : ClosedRank κ)
    (hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ)
    (eq : Elementary (vRank κ) q)
    (h_amen : ∀ X, X ∈ vRank κ → app q (cap X A) = cap (app q X) A) :
    ∀ n, n ∈ omega V → ∀ X, X ∈ vRank κ →
      app (selfLiftFixed κ q n) (cap X A) = cap (app (selfLiftFixed κ q n) X) A := by
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have dq : T₁ (app q) := by definable
  obtain ⟨hendo, _⟩ := fixedCutIterTower_endo_and_mono cκ eq
  have heval_all := selfLiftFixed_isFun_and_eval cκ hωReg eq
  have dAmen3 : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => AmenMapM M idx.1.1.2 idx.1.2 idx.2) :=
    UP.amenMapM UT.last.old.old UT.last.old .last
  intro n hn X hX
  obtain ⟨ξ, hξ, hXsub⟩ := (mem_vRank_iff cκ.ord).mp hX
  have hsξ : succ ξ ∈ κ := cκ.limit ξ hξ
  have hXv : X ∈ vRank (succ ξ) := (mem_vRank_succ_iff (cκ.ord.mem hξ)).mpr hXsub
  obtain ⟨oη, hηκ, hsξη, _, _, hqη⟩ := limitOrbitCeiling_props cκ hωReg eq hsξ
  let η := limitOrbitCeiling q (succ ξ)
  have hηC : η ∈ qFixedCuts κ q := mem_qFixedCuts.mpr ⟨hηκ, hqη⟩
  have hvη_fix : app q (vRank η) = vRank η := (hendo η hηC).1
  have hvηM : vRank η ∈ vRank κ := vRank_mem_vRank cκ.ord hηκ
  let Aη := cap (vRank η) A
  have hAηM : Aη ∈ vRank κ := hM.sub_closed hvηM (cap_left_sub (vRank η) A)
  have hqAη : app q Aη = Aη := by
    show app q (cap (vRank η) A) = cap (vRank η) A
    rw [h_amen (vRank η) hvηM, hvη_fix]
  have ha_vη : ∀ m, m ∈ omega V → app (iterOrdSeq q (vRank η)) m = vRank η := by
    have d1 : D₁ (fun m => app (iterOrdSeq q (vRank η)) m = vRank η) := by
      unfold iterOrdSeq; definable
    refine omega_induction _ d1 (by unfold iterOrdSeq; exact omegaRec_zero dq) ?_
    intro m hm ihm; unfold iterOrdSeq at ihm ⊢
    rw [omegaRec_succ dq hm, ihm, hvη_fix]
  have hb_Aη : ∀ m, m ∈ omega V → app (iterOrdSeq q Aη) m = Aη := by
    have d1 : D₁ (fun m => app (iterOrdSeq q Aη) m = Aη) := by
      unfold iterOrdSeq; definable
    refine omega_induction _ d1 (by unfold iterOrdSeq; exact omegaRec_zero dq) ?_
    intro m hm ihm; unfold iterOrdSeq at ihm ⊢
    rw [omegaRec_succ dq hm, ihm, hqAη]
  have hbase : AmenMapM (vRank κ) (vRank η) Aη (graph (vRank η) (app q)) := by
    have hu0 : IsFun (graph (vRank η) (app q)) (vRank η) (vRank η) := by
      have h0 := ((hendo η hηC).2 ∅ empty_mem_omega).1
      unfold fixedCutIterTower iterOrdSeq at h0; rwa [omegaRec_zero dq] at h0
    intro X0 hX0 C0 _ hC0 wX _ hwX wC _ hwC
    have hwX_eq : wX = app q X0 := (hu0.op_mem.mp hwX).2.trans (app_graph dq hX0)
    have hX0_sub : X0 ⊆ vRank η := trans_vRank oη X0 hX0
    have hC0_η : C0 ∈ vRank η := by
      rw [hC0]
      obtain ⟨β, hβ, hX0β⟩ := (mem_vRank_iff oη).mp hX0
      exact (mem_vRank_iff oη).mpr ⟨β, hβ, fun z hz => hX0β z (mem_cap.mp hz).1⟩
    have hwC_eq : wC = app q C0 := (hu0.op_mem.mp hwC).2.trans (app_graph dq hC0_η)
    have hcap_eq1 : cap X0 Aη = cap X0 A := ext fun z => by
      simp only [Aη, mem_cap]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hX0_sub z h1, h3⟩⟩
    have hqX0_η : app q X0 ∈ vRank η := by
      rw [← app_graph dq hX0]; exact hu0.app hX0
    have hqX0_sub : app q X0 ⊆ vRank η := trans_vRank oη _ hqX0_η
    have hcap_eq2 : cap (app q X0) A = cap (app q X0) Aη := ext fun z => by
      simp only [Aη, mem_cap]
      exact ⟨fun ⟨h1, h3⟩ => ⟨h1, hqX0_sub z h1, h3⟩, fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩⟩
    rw [hwC_eq, hwX_eq, hC0, hcap_eq1, h_amen X0 (vRank_mono_mem cκ.ord hηκ X0 hX0), hcap_eq2]
  have hall_n := up3_step_iter_holds cκ eq dAmen3
    (fun m hm => by rw [ha_vη m hm]; exact hvηM)
    (fun m hm => by rw [hb_Aη m hm]; exact hAηM)
    (fun m hm => ((hendo η hηC).2 m hm).2)
    hbase n hn
  rw [ha_vη n hn, hb_Aη n hn] at hall_n
  have hXη : X ∈ vRank η := vRank_mono_mem oη hsξη X hXv
  have hX_sub : X ⊆ vRank η := trans_vRank oη X hXη
  have hcap_eq1 : cap X A = cap X Aη := ext fun z => by
    simp only [Aη, mem_cap]
    exact ⟨fun ⟨h1, h3⟩ => ⟨h1, hX_sub z h1, h3⟩, fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩⟩
  have hCη : cap X A ∈ vRank η := by
    obtain ⟨β, hβ, hXβ⟩ := (mem_vRank_iff oη).mp hXη
    exact (mem_vRank_iff oη).mpr ⟨β, hβ, fun z hz => hXβ z (mem_cap.mp hz).1⟩
  have hwn_fun : IsFun (app (fixedCutIterTower q η) n) (vRank η) (vRank η) :=
    ((hendo η hηC).2 n hn).1
  let wX := app (app (fixedCutIterTower q η) n) X
  let wC := app (app (fixedCutIterTower q η) n) (cap X A)
  have hwXη : wX ∈ vRank η := hwn_fun.app hXη
  have hwCη : wC ∈ vRank η := hwn_fun.app hCη
  have hwX_sub : wX ⊆ vRank η := trans_vRank oη wX hwXη
  have hcap_eq2 : cap wX Aη = cap wX A := ext fun z => by
    simp only [Aη, mem_cap]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hwX_sub z h1, h3⟩⟩
  have heq_w := hall_n X hXη (cap X A) (vRank_mono_mem cκ.ord hηκ _ hCη) hcap_eq1
    wX (vRank_mono_mem cκ.ord hηκ _ hwXη) (hwn_fun.op_mem.mpr ⟨hXη, rfl⟩)
    wC (vRank_mono_mem cκ.ord hηκ _ hwCη) (hwn_fun.op_mem.mpr ⟨hCη, rfl⟩)
  rw [(heval_all n hn).2 η hηC (cap X A) hCη, (heval_all n hn).2 η hηC X hXη]
  exact heq_w.trans hcap_eq2

/-! ## 3. Unique Prewellorder Ordinal-Rank Surjection (`IsOntoOrdMap`) -/

/-- `π : Z ↠ γ` is an onto ordinal rank map inducing the prewellorder `R` on `Z`. -/
def IsOntoOrdMap (π Z γ R : V) : Prop :=
  Ord γ ∧ IsFun π Z γ ∧ (∀ α, α ∈ γ → ∃ x, x ∈ Z ∧ app π x = α) ∧
  (∀ x y, x ∈ Z → y ∈ Z → (op x y ∈ R ↔ app π x ⊆ app π y))

/-- **Uniqueness of `(γ, π)` from `(Z, R)` (`isOntoOrdMap_unique`)**:
    Any two onto ordinal rank surjections `π₁ : Z ↠ γ₁` and `π₂ : Z ↠ γ₂` inducing the same
    prewellorder `R` on `Z` satisfy **`γ₁ = γ₂ ∧ π₁ = π₂`** (pure `Ord.induction`, zero Choice). -/
theorem isOntoOrdMap_unique {π₁ π₂ Z γ₁ γ₂ R : V}
    (h1 : IsOntoOrdMap π₁ Z γ₁ R) (h2 : IsOntoOrdMap π₂ Z γ₂ R) :
    γ₁ = γ₂ ∧ π₁ = π₂ := by
  obtain ⟨o1, hf1, honto1, hR1⟩ := h1
  obtain ⟨o2, hf2, honto2, hR2⟩ := h2
  have h_le_iff : ∀ x y, x ∈ Z → y ∈ Z → (app π₁ x ⊆ app π₁ y ↔ app π₂ x ⊆ app π₂ y) :=
    fun x y hx hy => (hR1 x y hx hy).symm.trans (hR2 x y hx hy)
  have h_lt_iff : ∀ x y, x ∈ Z → y ∈ Z → (app π₁ x ∈ app π₁ y ↔ app π₂ x ∈ app π₂ y) := by
    intro x y hx hy
    have ox1 : Ord (app π₁ x) := o1.mem (hf1.app hx)
    have oy1 : Ord (app π₁ y) := o1.mem (hf1.app hy)
    have ox2 : Ord (app π₂ x) := o2.mem (hf2.app hx)
    have oy2 : Ord (app π₂ y) := o2.mem (hf2.app hy)
    constructor
    · intro hlt
      have hsub : app π₂ x ⊆ app π₂ y := (h_le_iff x y hx hy).mp (oy1.mem_subset hlt)
      rcases (ox2.subset_iff oy2).mp hsub with h | heq
      · exact h
      · have hrev : app π₁ y ⊆ app π₁ x := (h_le_iff y x hy hx).mpr (fun _ hz => heq ▸ hz)
        exact (mem_not_self (app π₁ x) (hrev (app π₁ x) hlt)).elim
    · intro hlt
      have hsub : app π₁ x ⊆ app π₁ y := (h_le_iff x y hx hy).mpr (oy2.mem_subset hlt)
      rcases (ox1.subset_iff oy1).mp hsub with h | heq
      · exact h
      · have hrev : app π₂ y ⊆ app π₂ x := (h_le_iff y x hy hx).mp (fun _ hz => heq ▸ hz)
        exact (mem_not_self (app π₂ x) (hrev (app π₂ x) hlt)).elim
  have h_agree_at : ∀ α, α ∈ γ₁ → ∀ x, x ∈ Z → app π₁ x = α → app π₂ x = α := by
    refine o1.induction (fun α => ∀ x, x ∈ Z → app π₁ x = α → app π₂ x = α) (by definable) ?_
    intro α hα ih x hx hxα
    apply ext; intro β
    constructor
    · intro hβ2
      have hβγ2 : β ∈ γ₂ := o2.mem_trans (hf2.app hx) hβ2
      obtain ⟨y, hy, hyβ⟩ := honto2 β hβγ2
      have hlt1 : app π₁ y ∈ app π₁ x := (h_lt_iff y x hy hx).mpr (hyβ.symm ▸ hβ2)
      rw [hxα] at hlt1
      have heq := ih (app π₁ y) hlt1 y hy rfl
      rw [hyβ] at heq
      exact heq ▸ hlt1
    · intro hβα
      have hβγ1 : β ∈ γ₁ := o1.mem_trans hα hβα
      obtain ⟨y, hy, hyβ⟩ := honto1 β hβγ1
      have heq := ih β hβα y hy hyβ
      have hlt2 : app π₂ y ∈ app π₂ x := (h_lt_iff y x hy hx).mp (by rw [hyβ, hxα]; exact hβα)
      rwa [heq] at hlt2
  have h_app_eq : ∀ x, x ∈ Z → app π₁ x = app π₂ x :=
    fun x hx => (h_agree_at (app π₁ x) (hf1.app hx) x hx rfl).symm
  have hγ_eq : γ₁ = γ₂ := by
    apply ext; intro α
    constructor
    · intro hα; obtain ⟨x, hx, hxα⟩ := honto1 α hα; rw [← hxα, h_app_eq x hx]; exact hf2.app hx
    · intro hα; obtain ⟨x, hx, hxα⟩ := honto2 α hα; rw [← hxα, ← h_app_eq x hx]; exact hf1.app hx
  have hπ_eq : π₁ = π₂ := by
    apply ext; intro z; rw [hf1.mem, hf2.mem]
    exact exists_congr fun x => and_congr_right fun hx => by rw [h_app_eq x hx]
  exact ⟨hγ_eq, hπ_eq⟩

def IsOntoOrdMapM (M π Z γ R : V) : Prop :=
  Ord γ ∧ IsFun π Z γ ∧
  (∀ α, α ∈ γ → ∃ x, x ∈ Z ∧ op x α ∈ π) ∧
  (∀ x, x ∈ Z → ∀ y, y ∈ Z → ∀ pxy, pxy ∈ M → pxy = op x y →
    ∀ α, α ∈ γ → op x α ∈ π → ∀ β, β ∈ γ → op y β ∈ π →
      (pxy ∈ R ↔ α ⊆ β))

theorem UP.isOntoOrdMapM {Γ : Ctx V} {π Z γ R : V → Γ.I → V}
    (dπ : UT IsVModel Γ π) (dZ : UT IsVModel Γ Z)
    (dγ : UT IsVModel Γ γ) (dR : UT IsVModel Γ R) :
    UP IsVModel Γ (fun M i => IsOntoOrdMapM M (π M i) (Z M i) (γ M i) (R M i)) :=
  .and (UP.ord isVM_tr156 dγ)
    (.and (UP.isFun isVM_tr156 dπ dZ dγ)
      (.and
        (UP.ball isVM_tr156 dγ
          (UP.bex isVM_tr156 dZ.old (UP.opMem isVM_tr156 .last UT.last.old dπ.old.old)))
        (UP.ball isVM_tr156 dZ
          (UP.ball isVM_tr156 dZ.old
            (.all (.imp (UP.isOp isVM_tr156 UT.last.old.old UT.last.old .last)
              (UP.ball isVM_tr156 dγ.old.old.old
                (.imp (UP.opMem isVM_tr156 UT.last.old.old.old .last dπ.old.old.old.old)
                  (UP.ball isVM_tr156 dγ.old.old.old.old
                    (.imp (UP.opMem isVM_tr156 UT.last.old.old.old .last dπ.old.old.old.old.old)
                      (.iff (.mem UT.last.old.old dR.old.old.old.old.old)
                        (UT.sub isVM_tr156 UT.last.old .last))))))))))))

theorem isOntoOrdMapM_iff {M π Z γ R : V}
    (hop : ∀ x y, x ∈ Z → y ∈ Z → op x y ∈ M) :
    IsOntoOrdMapM M π Z γ R ↔ IsOntoOrdMap π Z γ R := by
  constructor
  · rintro ⟨oγ, hf, honto, hR⟩
    refine ⟨oγ, hf, ?_, ?_⟩
    · intro α hα; obtain ⟨x, hx, hxp⟩ := honto α hα
      exact ⟨x, hx, (hf.op_mem.mp hxp).2.symm⟩
    · intro x y hx hy
      exact hR x hx y hy (op x y) (hop x y hx hy) rfl
        (app π x) (hf.app hx) (hf.op_mem.mpr ⟨hx, rfl⟩)
        (app π y) (hf.app hy) (hf.op_mem.mpr ⟨hy, rfl⟩)
  · rintro ⟨oγ, hf, honto, hR⟩
    refine ⟨oγ, hf, ?_, ?_⟩
    · intro α hα; obtain ⟨x, hx, hxα⟩ := honto α hα
      exact ⟨x, hx, hf.op_mem.mpr ⟨hx, hxα.symm⟩⟩
    · intro x hx y hy pxy _ hpxy α _ hxα β _ hyβ
      rw [hpxy, (hf.op_mem.mp hxα).2, (hf.op_mem.mp hyβ).2]
      exact hR x y hx hy

/-- `f` preserves `IsOntoOrdMapM` across all `π₀, Z₀, γ₁, R₀ ∈ V₀`. -/
def OntoOrdMapHomM (M V₀ f : V) : Prop :=
  ∀ π₀, π₀ ∈ V₀ → ∀ Z₀, Z₀ ∈ V₀ → ∀ γ₁, γ₁ ∈ V₀ → ∀ R₀, R₀ ∈ V₀ →
    IsOntoOrdMapM M π₀ Z₀ γ₁ R₀ →
    ∀ fπ, fπ ∈ M → op π₀ fπ ∈ f → ∀ fZ, fZ ∈ M → op Z₀ fZ ∈ f →
      ∀ fγ, fγ ∈ M → op γ₁ fγ ∈ f → ∀ fR, fR ∈ M → op R₀ fR ∈ f →
        IsOntoOrdMapM M fπ fZ fγ fR

theorem UP.ontoOrdMapHomM {Γ : Ctx V} {V₀ f : V → Γ.I → V}
    (dV : UT IsVModel Γ V₀) (df : UT IsVModel Γ f) :
    UP IsVModel Γ (fun M i => OntoOrdMapHomM M (V₀ M i) (f M i)) :=
  UP.ball isVM_tr156 dV
    (UP.ball isVM_tr156 dV.old
      (UP.ball isVM_tr156 dV.old.old
        (UP.ball isVM_tr156 dV.old.old.old
          (.imp (UP.isOntoOrdMapM UT.last.old.old.old UT.last.old.old UT.last.old .last)
            (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old.old.old .last df.old.old.old.old.old)
              (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old.old.old .last df.old.old.old.old.old.old)
                (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old.old.old .last df.old.old.old.old.old.old.old)
                  (.all (.imp (UP.opMem isVM_tr156 UT.last.old.old.old.old .last df.old.old.old.old.old.old.old.old)
                    (UP.isOntoOrdMapM UT.last.old.old.old UT.last.old.old UT.last.old .last)))))))))))))

/-! ## 4. Full Structural Homomorphism Bundle of `selfLiftFixed κ q n` on `vRank κ` -/

/-- Every `qn := selfLiftFixed κ q n` (`n ∈ omega V`) satisfies `VRankMapM`, `BasicHomMapM`,
    `TagSliceMapM`, and `OntoOrdMapHomM` on `(vRank (succ κ), κ, vRank κ)`. -/
theorem selfLiftFixed_structural_hom {κ q : V}
    (cκ : ClosedRank κ)
    (hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ)
    (eq : Elementary (vRank κ) q) :
    ∀ n, n ∈ omega V →
      let qn := selfLiftFixed κ q n
      VRankMapM (vRank (succ κ)) κ (vRank κ) qn ∧
      BasicHomMapM (vRank (succ κ)) (vRank κ) qn ∧
      TagSliceMapM (vRank (succ κ)) (vRank κ) qn ∧
      OntoOrdMapHomM (vRank (succ κ)) (vRank κ) qn := by
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have hMs : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  obtain ⟨_, hω_fix, _⟩ := eq.vRank_props cκ
  have dq : T₁ (app q) := by definable
  obtain ⟨hendo, _⟩ := fixedCutIterTower_endo_and_mono cκ eq
  have heval_all := selfLiftFixed_isFun_and_eval cκ hωReg eq
  have hcommon_cut : ∀ β₀ a b c d, β₀ ∈ κ →
      a ∈ vRank κ → b ∈ vRank κ → c ∈ vRank κ → d ∈ vRank κ →
      ∃ η, η ∈ qFixedCuts κ q ∧ Ord η ∧ η ∈ κ ∧ omega V ∈ η ∧ (∀ α, α ∈ η → succ α ∈ η) ∧
        β₀ ∈ η ∧ a ∈ vRank η ∧ b ∈ vRank η ∧ c ∈ vRank η ∧ d ∈ vRank η := by
    intro β₀ a b c d hβ₀ ha hb hc hd
    obtain ⟨ξa, hξa, hasub⟩ := (mem_vRank_iff cκ.ord).mp ha
    obtain ⟨ξb, hξb, hbsub⟩ := (mem_vRank_iff cκ.ord).mp hb
    obtain ⟨ξc, hξc, hcsub⟩ := (mem_vRank_iff cκ.ord).mp hc
    obtain ⟨ξd, hξd, hdsub⟩ := (mem_vRank_iff cκ.ord).mp hd
    obtain ⟨_, h12κ, h1_12, h2_12⟩ := ord_bin_in_of_mem cκ.ord hξa hξb
    obtain ⟨_, h34κ, h3_34, h4_34⟩ := ord_bin_in_of_mem cκ.ord hξc hξd
    obtain ⟨_, h4κ, h12_4, h34_4⟩ := ord_bin_in_of_mem cκ.ord h12κ h34κ
    obtain ⟨oξ, hξκ, hβ_ξ, h4_ξ⟩ := ord_bin_in_of_mem cκ.ord hβ₀ h4κ
    let ξ := bin β₀ (bin (bin ξa ξb) (bin ξc ξd))
    have hsξ : succ ξ ∈ κ := cκ.limit ξ hξκ
    obtain ⟨oη, hηκ, hsξη, hωη, hlimη, hqη⟩ := limitOrbitCeiling_props cκ hωReg eq hsξ
    let η := limitOrbitCeiling q (succ ξ)
    have hβ₀_sξ : β₀ ∈ succ ξ := by
      rcases ((cκ.ord.mem hβ₀).subset_iff oξ).mp hβ_ξ with hlt | heq
      · exact mem_succ.mpr (.inl hlt)
      · change β₀ ∈ succ (bin β₀ (bin (bin ξa ξb) (bin ξc ξd)))
        rw [← heq]; exact self_mem_succ _
    have hto_η : ∀ {u ξu : V}, ξu ∈ κ → ξu ⊆ ξ → u ⊆ vRank ξu → u ∈ vRank η := by
      intro u ξu hξu hsub_u husub
      have hu1 : u ∈ vRank (succ ξu) := (mem_vRank_succ_iff (cκ.ord.mem hξu)).mpr husub
      have hs_le : succ ξu ⊆ succ ξ := fun z hz => by
        rcases mem_succ.mp hz with hlt | rfl
        · exact mem_succ.mpr (.inl (hsub_u z hlt))
        · rcases ((cκ.ord.mem hξu).subset_iff oξ).mp hsub_u with hlt' | rfl
          · exact mem_succ.mpr (.inl hlt')
          · exact self_mem_succ _
      have hu2 : u ∈ vRank (succ ξ) := by
        rcases ((cκ.ord.mem (cκ.limit ξu hξu)).subset_iff oξ.succ).mp hs_le with hlt | heq
        · exact vRank_mono_mem oξ.succ hlt u hu1
        · rwa [← heq]
      exact vRank_mono_mem oη hsξη u hu2
    exact ⟨η, mem_qFixedCuts.mpr ⟨hηκ, hqη⟩, oη, hηκ, hωη, hlimη,
      oη.mem_trans hsξη hβ₀_sξ,
      hto_η hξa (fun z hz => h4_ξ z (h12_4 z (h1_12 z hz))) hasub,
      hto_η hξb (fun z hz => h4_ξ z (h12_4 z (h2_12 z hz))) hbsub,
      hto_η hξc (fun z hz => h4_ξ z (h34_4 z (h3_34 z hz))) hcsub,
      hto_η hξd (fun z hz => h4_ξ z (h34_4 z (h4_34 z hz))) hdsub⟩
  let CutBundleM : V → V → V → V → Prop := fun M η0 Vη w =>
    VRankMapM M η0 Vη w ∧ BasicHomMapM M Vη w ∧ TagSliceMapM M Vη w ∧ OntoOrdMapHomM M Vη w
  have dCutBundleM : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => CutBundleM M idx.1.1.2 idx.1.2 idx.2) :=
    .and (UP.vRankMapM UT.last.old.old UT.last.old .last)
      (.and (UP.basicHomMapM UT.last.old .last)
        (.and (UP.tagSliceMapM UT.last.old .last)
          (UP.ontoOrdMapHomM UT.last.old .last)))
  have hCutAll : ∀ η, η ∈ qFixedCuts κ q → Ord η → η ∈ κ → omega V ∈ η →
      (∀ α, α ∈ η → succ α ∈ η) →
      ∀ n, n ∈ omega V → CutBundleM (vRank κ) η (vRank η) (app (fixedCutIterTower q η) n) := by
    intro η hηC oη hηκ hωη _
    have hvη_fix : app q (vRank η) = vRank η := (hendo η hηC).1
    have hqη : app q η = η := (mem_qFixedCuts.mp hηC).2
    have hηM : η ∈ vRank κ := ord_mem_vRank cκ.ord hηκ
    have hvηM : vRank η ∈ vRank κ := vRank_mem_vRank cκ.ord hηκ
    have ha_η : ∀ m, m ∈ omega V → app (iterOrdSeq q η) m = η := by
      have d1 : D₁ (fun m => app (iterOrdSeq q η) m = η) := by unfold iterOrdSeq; definable
      refine omega_induction _ d1 (by unfold iterOrdSeq; exact omegaRec_zero dq) ?_
      intro m hm ihm; unfold iterOrdSeq at ihm ⊢; rw [omegaRec_succ dq hm, ihm, hqη]
    have hb_vη : ∀ m, m ∈ omega V → app (iterOrdSeq q (vRank η)) m = vRank η := by
      have d1 : D₁ (fun m => app (iterOrdSeq q (vRank η)) m = vRank η) := by
        unfold iterOrdSeq; definable
      refine omega_induction _ d1 (by unfold iterOrdSeq; exact omegaRec_zero dq) ?_
      intro m hm ihm; unfold iterOrdSeq at ihm ⊢; rw [omegaRec_succ dq hm, ihm, hvη_fix]
    have hu0 : IsFun (graph (vRank η) (app q)) (vRank η) (vRank η) := by
      have h0 := ((hendo η hηC).2 ∅ empty_mem_omega).1
      unfold fixedCutIterTower iterOrdSeq at h0; rwa [omegaRec_zero dq] at h0
    have hu0_eq : ∀ {u wu : V}, u ∈ vRank η → op u wu ∈ graph (vRank η) (app q) → wu = app q u :=
      fun {u _} hu h => (hu0.op_mem.mp h).2.trans (app_graph dq hu)
    have hbase : CutBundleM (vRank κ) η (vRank η) (graph (vRank η) (app q)) := by
      refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro β hβ Vβ hVβ hVR fβ _ hfβ fVβ _ hfVβ
        have hβκ : β ∈ κ := cκ.ord.mem_trans hηκ hβ
        have hβM : β ∈ vRank κ := ord_mem_vRank cκ.ord hβκ
        have hVβM : Vβ ∈ vRank κ := vRank_mono_mem cκ.ord hηκ Vβ hVβ
        rw [hu0_eq (ord_mem_vRank oη hβ) hfβ, hu0_eq hVβ hfVβ]
        exact ⟨cκ.ord.mem (((eq.vRank_props cκ).1 β hβκ).1),
          (UP.emb2 (UP.isVRankM UT.last.old .last) hM hM ee hβM hVβM).mp hVR⟩
      · intro ω0 _ hω0 i hi
        rw [hω0] at hi
        have hiη : i ∈ vRank η := ord_mem_vRank oη (oη.mem_trans hωη hi)
        have hop := hu0.op_mem.mpr ⟨hiη, rfl⟩
        rwa [app_graph dq hiη, hω_fix i hi] at hop
      · intro x hx y hy xy hxy hxy_eq fx _ hfx fy _ hfy fxy _ hfxy
        rw [hu0_eq hx hfx, hu0_eq hy hfy, hu0_eq hxy hfxy]
        let dOp3 : UP IsVModel (Ctx.nil V).more.more.more
            (fun _ idx => idx.2 = op idx.1.1.2 idx.1.2) :=
          UP.isOp isVM_tr156 UT.last.old.old UT.last.old .last
        exact (UP.emb3 (p := fun _ x0 y0 xy0 => xy0 = op x0 y0) dOp3 hM hM ee
          (vRank_mono_mem cκ.ord hηκ x hx)
          (vRank_mono_mem cκ.ord hηκ y hy)
          (vRank_mono_mem cκ.ord hηκ xy hxy)).mp hxy_eq
      · intro x hx Y hY fx _ hfx fY _ hfY
        rw [hu0_eq hx hfx, hu0_eq hY hfY]
        exact ee.preserves (vRank_mono_mem cκ.ord hηκ x hx) (vRank_mono_mem cκ.ord hηκ Y hY)
      · intro V1 hV1 tag htag A0 hA0 S hS hTS fV1 _ hfV1 ftag _ hftag fA0 _ hfA0 fS _ hfS
        rw [hu0_eq hV1 hfV1, hu0_eq htag hftag, hu0_eq hA0 hfA0, hu0_eq hS hfS]
        let d4 : UP IsVModel (Ctx.nil V).more.more.more.more
            (fun M idx => IsTagSliceM M idx.1.1.1.2 idx.1.1.2 idx.1.2 idx.2) :=
          UP.isTagSliceM UT.last.old.old.old UT.last.old.old UT.last.old .last
        exact (UP.emb4 d4 hM hM ee
          (vRank_mono_mem cκ.ord hηκ V1 hV1)
          (vRank_mono_mem cκ.ord hηκ tag htag)
          (vRank_mono_mem cκ.ord hηκ A0 hA0)
          (vRank_mono_mem cκ.ord hηκ S hS)).mp hTS
      · intro π0 hπ0 Z0 hZ0 γ1 hγ1 R0 hR0 hOM fπ _ hfπ fZ _ hfZ fγ _ hfγ fR _ hfR
        rw [hu0_eq hπ0 hfπ, hu0_eq hZ0 hfZ, hu0_eq hγ1 hfγ, hu0_eq hR0 hfR]
        let d4 : UP IsVModel (Ctx.nil V).more.more.more.more
            (fun M idx => IsOntoOrdMapM M idx.1.1.1.2 idx.1.1.2 idx.1.2 idx.2) :=
          UP.isOntoOrdMapM UT.last.old.old.old UT.last.old.old UT.last.old .last
        exact (UP.emb4 d4 hM hM ee
          (vRank_mono_mem cκ.ord hηκ π0 hπ0)
          (vRank_mono_mem cκ.ord hηκ Z0 hZ0)
          (vRank_mono_mem cκ.ord hηκ γ1 hγ1)
          (vRank_mono_mem cκ.ord hηκ R0 hR0)).mp hOM
    exact fun n hn => by
      have h := up3_step_iter_holds cκ eq dCutBundleM
        (fun m hm => by rw [ha_η m hm]; exact hηM)
        (fun m hm => by rw [hb_vη m hm]; exact hvηM)
        (fun m hm => ((hendo η hηC).2 m hm).2)
        hbase n hn
      rwa [ha_η n hn, hb_vη n hn] at h
  -- Stitch across `vRank κ` into `(vRank (succ κ), κ, vRank κ, selfLiftFixed κ q n)`:
  intro n hn
  obtain ⟨hqn_fun, heval_n⟩ := heval_all n hn
  have hsub_Ms : ∀ {u : V}, u ∈ vRank κ → u ∈ vRank (succ κ) :=
    fun {u} hu => vRank_mono_mem cκ.ord.succ (self_mem_succ κ) u hu
  have hop_κ : ∀ {a b : V}, a ∈ vRank κ → b ∈ vRank κ → op a b ∈ vRank κ :=
    fun {a b} ha hb => vRank_limit_op cκ.ord cκ.omega_mem cκ.limit ha hb
  have h0κ : (∅ : V) ∈ κ := cκ.ord.mem_trans cκ.omega_mem empty_mem_omega
  have h0V : (∅ : V) ∈ vRank κ := ord_mem_vRank cκ.ord h0κ
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- VRankMapM:
    intro β hβ Vβ hVβ hVR_s fβ _ hfβ fVβ _ hfVβ
    have hβV : β ∈ vRank κ := ord_mem_vRank cκ.ord hβ
    have hoβ : Ord β := cκ.ord.mem hβ
    have hVβ_eq : Vβ = vRank β := (isVRankM_iff hMs hoβ (hsub_Ms hβV) (hsub_Ms hVβ)).mp hVR_s
    obtain ⟨η, hηC, oη, hηκ, hωη, hlimη, hβη, hVβη, _, _, _⟩ :=
      hcommon_cut β Vβ ∅ ∅ ∅ hβ hVβ h0V h0V h0V
    have hwn := ((hendo η hηC).2 n hn).1
    have hVR_κ : IsVRankM (vRank κ) β Vβ := (isVRankM_iff hM hoβ hβV hVβ).mpr hVβ_eq
    have hfβ_eq : fβ = app (app (fixedCutIterTower q η) n) β :=
      (hqn_fun.op_mem.mp hfβ).2.trans (heval_n η hηC β (ord_mem_vRank oη hβη))
    have hfVβ_eq : fVβ = app (app (fixedCutIterTower q η) n) Vβ :=
      (hqn_fun.op_mem.mp hfVβ).2.trans (heval_n η hηC Vβ hVβη)
    have hfβη : fβ ∈ vRank η := hfβ_eq ▸ hwn.app (ord_mem_vRank oη hβη)
    have hfVβη : fVβ ∈ vRank η := hfVβ_eq ▸ hwn.app hVβη
    have hVR_out := (hCutAll η hηC oη hηκ hωη hlimη n hn).1 β hβη Vβ hVβη hVR_κ
      fβ (vRank_mono_mem cκ.ord hηκ fβ hfβη) (hwn.op_mem.mpr ⟨ord_mem_vRank oη hβη, hfβ_eq⟩)
      fVβ (vRank_mono_mem cκ.ord hηκ fVβ hfVβη) (hwn.op_mem.mpr ⟨hVβη, hfVβ_eq⟩)
    have hofβ : Ord fβ := hVR_out.1
    have hfVβ_eq2 : fVβ = vRank fβ :=
      (isVRankM_iff hM hofβ (vRank_mono_mem cκ.ord hηκ fβ hfβη)
        (vRank_mono_mem cκ.ord hηκ fVβ hfVβη)).mp hVR_out.2
    exact ⟨hofβ, (isVRankM_iff hMs hofβ (hsub_Ms (vRank_mono_mem cκ.ord hηκ fβ hfβη))
      (hsub_Ms (vRank_mono_mem cκ.ord hηκ fVβ hfVβη))).mpr hfVβ_eq2⟩
  · -- OmegaFixMapM:
    intro ω0 _ hω0 i hi
    rw [hω0] at hi
    obtain ⟨η, hηC, oη, hηκ, hωη, hlimη, _, _, _, _, _⟩ :=
      hcommon_cut ∅ ∅ ∅ ∅ ∅ h0κ h0V h0V h0V h0V
    have hwn := ((hendo η hηC).2 n hn).1
    have hiη : i ∈ vRank η := ord_mem_vRank oη (oη.mem_trans hωη hi)
    have hop_w := (hCutAll η hηC oη hηκ hωη hlimη n hn).2.1.1 (omega V)
      (ord_mem_vRank cκ.ord cκ.omega_mem) rfl i hi
    have hi_eq : app (app (fixedCutIterTower q η) n) i = i := (hwn.op_mem.mp hop_w).2.symm
    exact hqn_fun.op_mem.mpr ⟨ord_mem_vRank cκ.ord (cκ.ord.mem_trans cκ.omega_mem hi),
      ((heval_n η hηC i hiη).trans hi_eq).symm⟩
  · -- OpHomMapM:
    intro x hx y hy xy hxy hxy_eq fx _ hfx fy _ hfy fxy _ hfxy
    obtain ⟨η, hηC, oη, hηκ, hωη, hlimη, _, hxη, hyη, hxyη, _⟩ :=
      hcommon_cut ∅ x y xy ∅ h0κ hx hy hxy h0V
    have hwn := ((hendo η hηC).2 n hn).1
    have hfx_eq : fx = app (app (fixedCutIterTower q η) n) x :=
      (hqn_fun.op_mem.mp hfx).2.trans (heval_n η hηC x hxη)
    have hfy_eq : fy = app (app (fixedCutIterTower q η) n) y :=
      (hqn_fun.op_mem.mp hfy).2.trans (heval_n η hηC y hyη)
    have hfxy_eq : fxy = app (app (fixedCutIterTower q η) n) xy :=
      (hqn_fun.op_mem.mp hfxy).2.trans (heval_n η hηC xy hxyη)
    exact (hCutAll η hηC oη hηκ hωη hlimη n hn).2.1.2.1 x hxη y hyη xy hxyη hxy_eq
      fx (vRank_mono_mem cκ.ord hηκ fx (hfx_eq ▸ hwn.app hxη)) (hwn.op_mem.mpr ⟨hxη, hfx_eq⟩)
      fy (vRank_mono_mem cκ.ord hηκ fy (hfy_eq ▸ hwn.app hyη)) (hwn.op_mem.mpr ⟨hyη, hfy_eq⟩)
      fxy (vRank_mono_mem cκ.ord hηκ fxy (hfxy_eq ▸ hwn.app hxyη)) (hwn.op_mem.mpr ⟨hxyη, hfxy_eq⟩)
  · -- MemHomMapM:
    intro x hx Y hY fx _ hfx fY _ hfY
    obtain ⟨η, hηC, oη, hηκ, hωη, hlimη, _, hxη, hYη, _, _⟩ :=
      hcommon_cut ∅ x Y ∅ ∅ h0κ hx hY h0V h0V
    have hwn := ((hendo η hηC).2 n hn).1
    have hfx_eq : fx = app (app (fixedCutIterTower q η) n) x :=
      (hqn_fun.op_mem.mp hfx).2.trans (heval_n η hηC x hxη)
    have hfY_eq : fY = app (app (fixedCutIterTower q η) n) Y :=
      (hqn_fun.op_mem.mp hfY).2.trans (heval_n η hηC Y hYη)
    exact (hCutAll η hηC oη hηκ hωη hlimη n hn).2.1.2.2 x hxη Y hYη
      fx (vRank_mono_mem cκ.ord hηκ fx (hfx_eq ▸ hwn.app hxη)) (hwn.op_mem.mpr ⟨hxη, hfx_eq⟩)
      fY (vRank_mono_mem cκ.ord hηκ fY (hfY_eq ▸ hwn.app hYη)) (hwn.op_mem.mpr ⟨hYη, hfY_eq⟩)
  · -- TagSliceMapM (`IsTagSliceM` is absolute between `vRank κ` and `vRank (succ κ)`):
    intro V1 hV1 tag htag A0 hA0 S hS hTS_s fV1 _ hfV1 ftag _ hftag fA0 _ hfA0 fS _ hfS
    have hTS_κ : IsTagSliceM (vRank κ) V1 tag A0 S :=
      (isTagSliceM_iff (fun z hz => hop_κ htag (trans_vRank cκ.ord V1 hV1 z hz))).mpr
        ((isTagSliceM_iff (fun z hz => hsub_Ms (hop_κ htag (trans_vRank cκ.ord V1 hV1 z hz)))).mp hTS_s)
    obtain ⟨η, hηC, oη, hηκ, hωη, hlimη, _, hV1η, htagη, hA0η, hSη⟩ :=
      hcommon_cut ∅ V1 tag A0 S h0κ hV1 htag hA0 hS
    have hwn := ((hendo η hηC).2 n hn).1
    have h1eq : fV1 = app (app (fixedCutIterTower q η) n) V1 :=
      (hqn_fun.op_mem.mp hfV1).2.trans (heval_n η hηC V1 hV1η)
    have h2eq : ftag = app (app (fixedCutIterTower q η) n) tag :=
      (hqn_fun.op_mem.mp hftag).2.trans (heval_n η hηC tag htagη)
    have h3eq : fA0 = app (app (fixedCutIterTower q η) n) A0 :=
      (hqn_fun.op_mem.mp hfA0).2.trans (heval_n η hηC A0 hA0η)
    have h4eq : fS = app (app (fixedCutIterTower q η) n) S :=
      (hqn_fun.op_mem.mp hfS).2.trans (heval_n η hηC S hSη)
    have hfV1κ : fV1 ∈ vRank κ := vRank_mono_mem cκ.ord hηκ fV1 (h1eq ▸ hwn.app hV1η)
    have hftagκ : ftag ∈ vRank κ := vRank_mono_mem cκ.ord hηκ ftag (h2eq ▸ hwn.app htagη)
    have hfA0κ : fA0 ∈ vRank κ := vRank_mono_mem cκ.ord hηκ fA0 (h3eq ▸ hwn.app hA0η)
    have hfSκ : fS ∈ vRank κ := vRank_mono_mem cκ.ord hηκ fS (h4eq ▸ hwn.app hSη)
    have hTS_out := (hCutAll η hηC oη hηκ hωη hlimη n hn).2.2.1 V1 hV1η tag htagη A0 hA0η S hSη hTS_κ
      fV1 hfV1κ (hwn.op_mem.mpr ⟨hV1η, h1eq⟩)
      ftag hftagκ (hwn.op_mem.mpr ⟨htagη, h2eq⟩)
      fA0 hfA0κ (hwn.op_mem.mpr ⟨hA0η, h3eq⟩)
      fS hfSκ (hwn.op_mem.mpr ⟨hSη, h4eq⟩)
    exact (isTagSliceM_iff (fun z hz => hsub_Ms (hop_κ hftagκ (trans_vRank cκ.ord fV1 hfV1κ z hz)))).mpr
      ((isTagSliceM_iff (fun z hz => hop_κ hftagκ (trans_vRank cκ.ord fV1 hfV1κ z hz))).mp hTS_out)
  · -- OntoOrdMapHomM (`IsOntoOrdMapM` is absolute between `vRank κ` and `vRank (succ κ)`):
    intro π0 hπ0 Z0 hZ0 γ1 hγ1 R0 hR0 hOM_s fπ _ hfπ fZ _ hfZ fγ _ hfγ fR _ hfR
    have hOM_κ : IsOntoOrdMapM (vRank κ) π0 Z0 γ1 R0 :=
      (isOntoOrdMapM_iff (fun x y hx hy =>
        hop_κ (trans_vRank cκ.ord Z0 hZ0 x hx) (trans_vRank cκ.ord Z0 hZ0 y hy))).mpr
        ((isOntoOrdMapM_iff (fun x y hx hy =>
          hsub_Ms (hop_κ (trans_vRank cκ.ord Z0 hZ0 x hx) (trans_vRank cκ.ord Z0 hZ0 y hy)))).mp hOM_s)
    obtain ⟨η, hηC, oη, hηκ, hωη, hlimη, _, hπη, hZη, hγη, hRη⟩ :=
      hcommon_cut ∅ π0 Z0 γ1 R0 h0κ hπ0 hZ0 hγ1 hR0
    have hwn := ((hendo η hηC).2 n hn).1
    have h1eq : fπ = app (app (fixedCutIterTower q η) n) π0 :=
      (hqn_fun.op_mem.mp hfπ).2.trans (heval_n η hηC π0 hπη)
    have h2eq : fZ = app (app (fixedCutIterTower q η) n) Z0 :=
      (hqn_fun.op_mem.mp hfZ).2.trans (heval_n η hηC Z0 hZη)
    have h3eq : fγ = app (app (fixedCutIterTower q η) n) γ1 :=
      (hqn_fun.op_mem.mp hfγ).2.trans (heval_n η hηC γ1 hγη)
    have h4eq : fR = app (app (fixedCutIterTower q η) n) R0 :=
      (hqn_fun.op_mem.mp hfR).2.trans (heval_n η hηC R0 hRη)
    have hfπκ : fπ ∈ vRank κ := vRank_mono_mem cκ.ord hηκ fπ (h1eq ▸ hwn.app hπη)
    have hfZκ : fZ ∈ vRank κ := vRank_mono_mem cκ.ord hηκ fZ (h2eq ▸ hwn.app hZη)
    have hfγκ : fγ ∈ vRank κ := vRank_mono_mem cκ.ord hηκ fγ (h3eq ▸ hwn.app hγη)
    have hfRκ : fR ∈ vRank κ := vRank_mono_mem cκ.ord hηκ fR (h4eq ▸ hwn.app hRη)
    have hOM_out := (hCutAll η hηC oη hηκ hωη hlimη n hn).2.2.2 π0 hπη Z0 hZη γ1 hγη R0 hRη hOM_κ
      fπ hfπκ (hwn.op_mem.mpr ⟨hπη, h1eq⟩)
      fZ hfZκ (hwn.op_mem.mpr ⟨hZη, h2eq⟩)
      fγ hfγκ (hwn.op_mem.mpr ⟨hγη, h3eq⟩)
      fR hfRκ (hwn.op_mem.mpr ⟨hRη, h4eq⟩)
    exact (isOntoOrdMapM_iff (fun x y hx hy =>
      hsub_Ms (hop_κ (trans_vRank cκ.ord fZ hfZκ x hx) (trans_vRank cκ.ord fZ hfZκ y hy)))).mpr
      ((isOntoOrdMapM_iff (fun x y hx hy =>
        hop_κ (trans_vRank cκ.ord fZ hfZκ x hx) (trans_vRank cκ.ord fZ hfZκ y hy))).mp hOM_out)

/-! ## 5. Fixed-`κ` Subset Recovery `app r_n A = A` Across `p : V_{κ+1} ≺ V_{H+1}` -/

/-- **First-Order `ZF` Theorem 1 (`oneExtendible_trAmenable_fixed_kappa_recovers_subset`):**
    At any 1-extendible witness `(κ, H, p)` and any amenable `q : V_κ ≺ V_κ` for `A ⊆ V_κ`,
    there exists `M ∈ omega V` such that for all `n ∈ omega V` with `M ⊆ n`,
    `r_n := app p (selfLiftFixed κ q n)` satisfies **both** `app r_n κ = κ`,
    `app r_n (vRank κ) = vRank κ`, **and `app r_n A = A`**! -/
theorem oneExtendible_trAmenable_fixed_kappa_recovers_subset {κ H p q A : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q)
    (hA : A ⊆ vRank κ)
    (h_amen : ∀ X, X ∈ vRank κ → app q (cap X A) = cap (app q X) A) :
    ∃ M, M ∈ omega V ∧ ∀ n, n ∈ omega V → M ⊆ n →
      let rn := app p (selfLiftFixed κ q n)
      IsFun rn (vRank H) (vRank H) ∧
      app rn κ = κ ∧
      app rn (vRank κ) = vRank κ ∧
      app rn A = A ∧
      VRankMapM (vRank (succ H)) H (vRank H) rn ∧
      BasicHomMapM (vRank (succ H)) (vRank H) rn ∧
      TagSliceMapM (vRank (succ H)) (vRank H) rn ∧
      OntoOrdMapHomM (vRank (succ H)) (vRank H) rn := by
  obtain ⟨hpκ, hκH, hfixV, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.2⟩
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hvκM : vRank κ ∈ vRank (succ κ) := vRank_mem_vRank_succ oκ
  have hAM : A ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr hA
  have hp_vκ : app p (vRank κ) = vRank H := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hMκ hMH ep hκM hvκM).mp
      ((isVRankM_iff hMκ oκ hκM hvκM).mpr rfl)
    rw [hpκ] at h1
    exact (isVRankM_iff hMH oH (ord_mem_vRank oH.succ (self_mem_succ H)) (ep.1.app hvκM)).mp h1
  have heval_all := selfLiftFixed_isFun_and_eval cκ hωReg eq
  have hamen_all := selfLiftFixed_amenable_cap cκ hωReg eq h_amen
  have hhom_all := selfLiftFixed_structural_hom cκ hωReg eq
  obtain ⟨M, hMω, hM_fixκ⟩ := oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH ep cp eq κ hκH
  refine ⟨M, hMω, fun n hn hMn => ?_⟩
  let qn := selfLiftFixed κ q n
  let rn := app p qn
  have hqn_fun : IsFun qn (vRank κ) (vRank κ) := (heval_all n hn).1
  have hqnM : qn ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨u, hu, rfl⟩ := hqn_fun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (hqn_fun.app hu)
  have hrn_fun : IsFun rn (vRank H) (vRank H) := by
    have h1 := (ep.v_fun156 hMκ hMH hqnM hvκM hvκM).mp hqn_fun
    rwa [hp_vκ] at h1
  -- 1. Transfer `AmenMapM` across `ep`:
  have hAmen_κ : AmenMapM (vRank (succ κ)) (vRank κ) A qn := by
    intro X hX C _ hC fX _ hfX fC _ hfC
    have hCX : cap X A ∈ vRank κ :=
      (vRank_limit_closed oκ cκ.omega_mem cκ.limit).2.2.2.2 hX (cap_left_sub X A)
    rw [(hqn_fun.op_mem.mp hfC).2, (hqn_fun.op_mem.mp hfX).2, hC]
    exact hamen_all n hn X hX
  let dAmen3 : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => AmenMapM M idx.1.1.2 idx.1.2 idx.2) :=
    UP.amenMapM UT.last.old.old UT.last.old .last
  have hAmen_H : AmenMapM (vRank (succ H)) (vRank H) (app p A) rn := by
    have h1 := (UP.emb3 dAmen3 hMκ hMH ep hvκM hAM hqnM).mp hAmen_κ
    rwa [hp_vκ] at h1
  -- 2. Transfer `VRankMapM ∧ BasicHomMapM ∧ TagSliceMapM ∧ OntoOrdMapHomM` across `ep`:
  let FullHom3 : V → V → V → V → Prop := fun M α0 V0 f =>
    VRankMapM M α0 V0 f ∧ BasicHomMapM M V0 f ∧ TagSliceMapM M V0 f ∧ OntoOrdMapHomM M V0 f
  have dFullHom3 : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => FullHom3 M idx.1.1.2 idx.1.2 idx.2) :=
    .and (UP.vRankMapM UT.last.old.old UT.last.old .last)
      (.and (UP.basicHomMapM UT.last.old .last)
        (.and (UP.tagSliceMapM UT.last.old .last)
          (UP.ontoOrdMapHomM UT.last.old .last)))
  have hHom_H : FullHom3 (vRank (succ H)) H (vRank H) rn := by
    have h1 := (UP.emb3 dFullHom3 hMκ hMH ep hκM hvκM hqnM).mp (hhom_all n hn)
    rwa [hpκ, hp_vκ] at h1
  -- 3. Evaluate at `κ ∈ H` using `app rn κ = κ`:
  have hrn_κ : app rn κ = κ := hM_fixκ n hn hMn
  have hκ_vH : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hvκ_vH : vRank κ ∈ vRank H := vRank_mem_vRank oH hκH
  have hsub_MH : ∀ {u : V}, u ∈ vRank H → u ∈ vRank (succ H) :=
    fun {u} hu => vRank_mono_mem oH.succ (self_mem_succ H) u hu
  have hVR_κH : IsVRankM (vRank (succ H)) κ (vRank κ) :=
    (isVRankM_iff hMH oκ (hsub_MH hκ_vH) (hsub_MH hvκ_vH)).mpr rfl
  have hVR_out := hHom_H.1 κ hκH (vRank κ) hvκ_vH hVR_κH
    κ (hsub_MH hκ_vH) (hrn_fun.op_mem.mpr ⟨hκ_vH, hrn_κ.symm⟩)
    (app rn (vRank κ)) (hsub_MH (hrn_fun.app hvκ_vH)) (hrn_fun.op_mem.mpr ⟨hvκ_vH, rfl⟩)
  have hrn_vκ : app rn (vRank κ) = vRank κ :=
    (isVRankM_iff hMH oκ (hsub_MH hκ_vH) (hsub_MH (hrn_fun.app hvκ_vH))).mp hVR_out.2
  -- 4. Recover `cap (vRank κ) (app p A) = A` and `app rn A = A`:
  have hcap_pA : cap (vRank κ) (app p A) = A := ext fun x => by
    rw [mem_cap]
    constructor
    · rintro ⟨hxV, hxpA⟩
      have hpx : app p x = x := hfixV x hxV
      rw [← hpx] at hxpA
      exact (ep.preserves (vRank_mono_mem oκ.succ (self_mem_succ κ) x hxV) hAM).mpr hxpA
    · intro hxA
      have hxV : x ∈ vRank κ := hA x hxA
      have hxpA : app p x ∈ app p A :=
        (ep.preserves (vRank_mono_mem oκ.succ (self_mem_succ κ) x hxV) hAM).mp hxA
      rw [hfixV x hxV] at hxpA
      exact ⟨hxV, hxpA⟩
  have hA_vH : A ∈ vRank H :=
    vRank_mono_mem oH (cH.limit κ hκH) A hAM
  have hrn_A : app rn A = A := by
    have h1 := hAmen_H (vRank κ) hvκ_vH A (hsub_MH hA_vH) hcap_pA.symm
      (vRank κ) (hsub_MH hvκ_vH) (hrn_fun.op_mem.mpr ⟨hvκ_vH, hrn_vκ.symm⟩)
      (app rn A) (hsub_MH (hrn_fun.app hA_vH)) (hrn_fun.op_mem.mpr ⟨hA_vH, rfl⟩)
    exact h1.trans hcap_pA
  exact ⟨hrn_fun, hrn_κ, hrn_vκ, hrn_A, hHom_H.1, hHom_H.2.1, hHom_H.2.2.1, hHom_H.2.2.2⟩

/-! ## 6. Main Choiceless Sub-`Θ(V_κ)` Seed-Cover Refutation (`⊢ False`, Zero `AC`, Zero `DC`) -/

/-- **First-Order `ZF` Theorem 2 (`no_1extendible_trAmenable_vRank_surjection_covers_seeds`):**
    At any 1-extendible witness `(κ, H, p)` satisfying `FirstOrderTRAmenable κ`, there does **NOT**
    exist any subset `W ⊆ V_κ`, any ordinal `γ` (`Ord γ`, not even assumed `< H`), and any
    surjection `f : W ↠ γ` (`IsFun f W γ`, `∀ α ∈ γ, ∃ x ∈ W, app f x = α`) covering all seeds
    (`∀ i ∈ omega V, app (oneExtSeed κ p) i ∈ γ`) — unconditionally forcing
    `sup_{i ∈ ω^V} (succ b_i) ≥ Θ(V_κ)` and `H ≥ Θ(V_κ)` (**zero `AC`, zero `DC`**)! -/
theorem no_1extendible_trAmenable_vRank_surjection_covers_seeds {κ H p W γ f : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hTR : FirstOrderTRAmenable κ)
    (hW : W ⊆ vRank κ) (oγ : Ord γ) (_hf : IsFun f W γ)
    (honto : ∀ α, α ∈ γ → ∃ x, x ∈ W ∧ app f x = α)
    (hcover : ∀ i, i ∈ omega V → app (oneExtSeed κ p) i ∈ γ) :
    False := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨_, _, hb_inH, _, _, _, _, _⟩ := oneExtSeries_spec oκ oH ep cp
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hsub_MH : ∀ {u : V}, u ∈ vRank H → u ∈ vRank (succ H) :=
    fun {u} hu => vRank_mono_mem oH.succ (self_mem_succ H) u hu
  have hop_κ : ∀ {a b : V}, a ∈ vRank κ → b ∈ vRank κ → op a b ∈ vRank κ :=
    fun {a b} ha hb => vRank_limit_op oκ cκ.omega_mem cκ.limit ha hb
  have hop_H : ∀ {a b : V}, a ∈ vRank H → b ∈ vRank H → op a b ∈ vRank H :=
    fun {a b} ha hb => vRank_limit_op oH cH.omega_mem cH.limit ha hb
  -- 1. Truncate codomain to `γ₀ := sup_{i ∈ ω^V} succ b_i ∈ H` via `oneExtendible_target_regular`:
  let gSucc := graph (omega V) (fun i => succ (app (oneExtSeed κ p) i))
  have dgS : T₁ (fun i => succ (app (oneExtSeed κ p) i)) := by unfold oneExtSeed; definable
  have hgSucc_fun : IsFun gSucc (omega V) H := by
    refine ⟨ext fun z => ?_, fun i hi => ?_⟩
    · rw [mem_graph dgS, mem_graph (by definable)]
      exact exists_congr fun x => and_congr_right fun hx => by
        show z = op x (succ (app (oneExtSeed κ p) x)) ↔ z = op x (app gSucc x)
        rw [app_graph dgS hx]
    · rw [app_graph dgS hi]; exact cH.limit _ (hb_inH i hi)
  obtain ⟨oγ₀, hγ₀H⟩ := oneExtendible_target_regular oκ oH ep cp cH.omega_mem hgSucc_fun
  let γ₀ := un (repl (omega V) (app gSucc))
  have hb_in_γ₀ : ∀ i, i ∈ omega V → app (oneExtSeed κ p) i ∈ γ₀ := by
    intro i hi
    refine mem_un.mpr ⟨app gSucc i, (mem_repl (by definable)).mpr ⟨i, hi, rfl⟩, ?_⟩
    rw [app_graph dgS hi]; exact self_mem_succ _
  have hγ₀_sub_γ : γ₀ ⊆ γ := by
    intro α hα
    obtain ⟨w, hw, hαw⟩ := mem_un.mp hα
    obtain ⟨i, hi, rfl⟩ := (mem_repl (by definable)).mp hw
    rw [app_graph dgS hi] at hαw
    rcases mem_succ.mp hαw with hlt | rfl
    · exact oγ.mem_trans (hcover i hi) hlt
    · exact hcover i hi
  -- 2. Define truncated domain `Z ⊆ W ⊆ vRank κ`, surjection `π : Z ↠ γ₀`, prewellorder `R`, and fiber `F`:
  have dZpred : D₁ (fun x => app f x ∈ γ₀) := by definable
  let Z := sep W (fun x => app f x ∈ γ₀)
  have hZ_sub_W : Z ⊆ W := fun _ h => ((mem_sep dZpred).mp h).1
  have hZ_sub : Z ⊆ vRank κ := fun x hx => hW x (hZ_sub_W x hx)
  let π := graph Z (app f)
  have dappf : T₁ (app f) := by definable
  have hπ_fun : IsFun π Z γ₀ := by
    refine ⟨ext fun z => ?_, fun x hx => ?_⟩
    · rw [mem_graph dappf, mem_graph (by definable)]
      exact exists_congr fun u => and_congr_right fun hu => by
        show z = op u (app f u) ↔ z = op u (app π u)
        rw [app_graph dappf hu]
    · rw [app_graph dappf hx]; exact ((mem_sep dZpred).mp hx).2
  have hπ_onto : ∀ α, α ∈ γ₀ → ∃ x, x ∈ Z ∧ app π x = α := by
    intro α hα
    obtain ⟨x, hxW, hfx⟩ := honto α (hγ₀_sub_γ α hα)
    have hxZ : x ∈ Z := (mem_sep dZpred).mpr ⟨hxW, hfx ▸ hα⟩
    exact ⟨x, hxZ, (app_graph dappf hxZ).trans hfx⟩
  let ZxZ := un (repl Z (fun x => repl Z (fun y => op x y)))
  have dZxZ_in : ∀ x : V, T₁ (fun y => op x y) := fun _ => by definable
  have dZxZ_out : T₁ (fun x => repl Z (fun y => op x y)) := by definable
  have hZxZ_mem : ∀ u, u ∈ ZxZ ↔ ∃ x y, x ∈ Z ∧ y ∈ Z ∧ u = op x y := by
    intro u; unfold ZxZ; rw [mem_un]
    constructor
    · rintro ⟨w, hw, huw⟩
      obtain ⟨x, hx, rfl⟩ := (mem_repl dZxZ_out).mp hw
      obtain ⟨y, hy, rfl⟩ := (mem_repl (dZxZ_in x)).mp huw
      exact ⟨x, y, hx, hy, rfl⟩
    · rintro ⟨x, y, hx, hy, rfl⟩
      exact ⟨_, (mem_repl dZxZ_out).mpr ⟨x, hx, rfl⟩, (mem_repl (dZxZ_in x)).mpr ⟨y, hy, rfl⟩⟩
  have dRpred : D₁ (fun u => ∃ x y, x ∈ Z ∧ y ∈ Z ∧ u = op x y ∧ app π x ⊆ app π y) := by definable
  let R := sep ZxZ (fun u => ∃ x y, x ∈ Z ∧ y ∈ Z ∧ u = op x y ∧ app π x ⊆ app π y)
  have hR_sub : R ⊆ vRank κ := by
    intro u hu
    obtain ⟨huZ, _⟩ := (mem_sep dRpred).mp hu
    obtain ⟨x, y, hx, hy, rfl⟩ := (hZxZ_mem u).mp huZ
    exact hop_κ (hZ_sub x hx) (hZ_sub y hy)
  have hOntoMap : IsOntoOrdMap π Z γ₀ R := by
    refine ⟨oγ₀, hπ_fun, hπ_onto, fun x y hx hy => ?_⟩
    rw [mem_sep dRpred]
    constructor
    · rintro ⟨_, x', y', _, _, heq, hle⟩
      obtain ⟨rfl, rfl⟩ := op_inj heq; exact hle
    · intro hle
      exact ⟨(hZxZ_mem _).mpr ⟨x, y, hx, hy, rfl⟩, x, y, hx, hy, rfl, hle⟩
  let ωxZ := un (repl (omega V) (fun i => repl Z (fun x => op i x)))
  have dωxZ_out : T₁ (fun i => repl Z (fun x => op i x)) := by definable
  have hωxZ_mem : ∀ u, u ∈ ωxZ ↔ ∃ i x, i ∈ omega V ∧ x ∈ Z ∧ u = op i x := by
    intro u; unfold ωxZ; rw [mem_un]
    constructor
    · rintro ⟨w, hw, huw⟩
      obtain ⟨i, hi, rfl⟩ := (mem_repl dωxZ_out).mp hw
      obtain ⟨x, hx, rfl⟩ := (mem_repl (dZxZ_in i)).mp huw
      exact ⟨i, x, hi, hx, rfl⟩
    · rintro ⟨i, x, hi, hx, rfl⟩
      exact ⟨_, (mem_repl dωxZ_out).mpr ⟨i, hi, rfl⟩, (mem_repl (dZxZ_in i)).mpr ⟨x, hx, rfl⟩⟩
  have dFpred : D₁ (fun u => ∃ i x, i ∈ omega V ∧ x ∈ Z ∧ u = op i x ∧
      app π x = app (oneExtSeed κ p) i) := by unfold oneExtSeed; definable
  let F := sep ωxZ (fun u => ∃ i x, i ∈ omega V ∧ x ∈ Z ∧ u = op i x ∧
      app π x = app (oneExtSeed κ p) i)
  have hF_sub : F ⊆ vRank κ := by
    intro u hu
    obtain ⟨huω, _⟩ := (mem_sep dFpred).mp hu
    obtain ⟨i, x, hi, hx, rfl⟩ := (hωxZ_mem u).mp huω
    exact hop_κ (ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem hi)) (hZ_sub x hx)
  have hF_iff : ∀ i x, i ∈ omega V → (op i x ∈ F ↔ x ∈ Z ∧ app π x = app (oneExtSeed κ p) i) := by
    intro i x hi
    rw [mem_sep dFpred]
    constructor
    · rintro ⟨_, i', x', _, hx', heq, hπx⟩
      obtain ⟨rfl, rfl⟩ := op_inj heq; exact ⟨hx', hπx⟩
    · rintro ⟨hx, hπx⟩
      exact ⟨(hωxZ_mem _).mpr ⟨i, x, hi, hx, rfl⟩, i, x, hi, hx, rfl, hπx⟩
  -- 3. Pack `(Z, R, F)` into ONE subset `A := tagPack3 Z R F ⊆ vRank κ`:
  let A := tagPack3 Z R F
  have h0Vκ : (∅ : V) ∈ vRank κ := ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem empty_mem_omega)
  have h1Vκ : succ (∅ : V) ∈ vRank κ :=
    ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem (succ_mem_omega empty_mem_omega))
  have h2Vκ : succ (succ (∅ : V)) ∈ vRank κ :=
    ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem (succ_mem_omega (succ_mem_omega empty_mem_omega)))
  have hA_sub : A ⊆ vRank κ := by
    intro w hw; unfold A tagPack3 at hw
    rw [mem_bin, mem_bin] at hw
    rcases hw with h0 | h1 | h2
    · obtain ⟨z, hz, rfl⟩ := (mem_repl (by definable)).mp h0; exact hop_κ h0Vκ (hZ_sub z hz)
    · obtain ⟨z, hz, rfl⟩ := (mem_repl (by definable)).mp h1; exact hop_κ h1Vκ (hR_sub z hz)
    · obtain ⟨z, hz, rfl⟩ := (mem_repl (by definable)).mp h2; exact hop_κ h2Vκ (hF_sub z hz)
  obtain ⟨hZ_slice, hR_slice, hF_slice⟩ := tagPack3_slices hZ_sub hR_sub hF_sub
  -- 4. Apply `FirstOrderTRAmenable κ` to `A` and recover `app r_M A = A` at fixed-`κ` stage `M`:
  obtain ⟨q, c, eq, cqc, hcκ, h_amen⟩ := hTR A hA_sub
  obtain ⟨M, hMω, hM_props⟩ :=
    oneExtendible_trAmenable_fixed_kappa_recovers_subset oκ oH ep cp eq hA_sub h_amen
  obtain ⟨hrM_fun, _, hrM_vκ, hrM_A, _, hBasicH, hTagH, hOntoH⟩ :=
    hM_props M hMω (fun _ hz => hz)
  let rM := app p (selfLiftFixed κ q M)
  -- 5. Verify `vRank κ, A, Z, R, F, γ₀, π ∈ vRank H`:
  have hsκH : succ κ ∈ H := cH.limit κ hκH
  have hvκ_vH : vRank κ ∈ vRank H := vRank_mem_vRank oH hκH
  have hto_vH : ∀ {S : V}, S ⊆ vRank κ → S ∈ vRank H := fun {S} hS =>
    vRank_mono_mem oH hsκH S ((mem_vRank_succ_iff oκ).mpr hS)
  have hA_vH : A ∈ vRank H := hto_vH hA_sub
  have hZ_vH : Z ∈ vRank H := hto_vH hZ_sub
  have hR_vH : R ∈ vRank H := hto_vH hR_sub
  have hF_vH : F ∈ vRank H := hto_vH hF_sub
  have hγ₀_vH : γ₀ ∈ vRank H := ord_mem_vRank oH hγ₀H
  have hZB_H : InBase (vRank H) Z := ⟨H, cH, .inl rfl, hZ_vH⟩
  have hγB_H : InBase (vRank H) γ₀ := ⟨H, cH, .inl rfl, hγ₀_vH⟩
  have hπ_vH : π ∈ vRank H := (hZB_H.fun_inBase hγB_H hπ_fun).mem
  have hω_vH : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hrM_fix_ω : ∀ i, i ∈ omega V → app rM i = i := fun i hi =>
    (hrM_fun.op_mem.mp (hBasicH.1 (omega V) (hsub_MH hω_vH) rfl i hi)).2.symm
  -- 6. Deduce `app rM Z = Z`, `app rM R = R`, `app rM F = F` from `TagSliceMapM`:
  have hfix_slice : ∀ {tag S : V}, tag ∈ omega V → S ∈ vRank H →
      S = tagSlice (vRank κ) tag A → app rM S = S := by
    intro tag S htag hSvH hSeq
    have htag_vH : tag ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem htag)
    have hTS_in : IsTagSliceM (vRank (succ H)) (vRank κ) tag A S :=
      (isTagSliceM_iff (fun z hz =>
        hsub_MH (hop_H htag_vH (vRank_mono_mem oH hκH z hz)))).mpr hSeq
    have hTS_out := hTagH (vRank κ) hvκ_vH tag htag_vH A hA_vH S hSvH hTS_in
      (vRank κ) (hsub_MH hvκ_vH) (hrM_fun.op_mem.mpr ⟨hvκ_vH, hrM_vκ.symm⟩)
      tag (hsub_MH htag_vH) (hrM_fun.op_mem.mpr ⟨htag_vH, (hrM_fix_ω tag htag).symm⟩)
      A (hsub_MH hA_vH) (hrM_fun.op_mem.mpr ⟨hA_vH, hrM_A.symm⟩)
      (app rM S) (hsub_MH (hrM_fun.app hSvH)) (hrM_fun.op_mem.mpr ⟨hSvH, rfl⟩)
    exact ((isTagSliceM_iff (fun z hz =>
      hsub_MH (hop_H htag_vH (vRank_mono_mem oH hκH z hz)))).mp hTS_out).trans hSeq.symm
  have hrM_Z : app rM Z = Z := hfix_slice empty_mem_omega hZ_vH hZ_slice.symm
  have hrM_R : app rM R = R := hfix_slice (succ_mem_omega empty_mem_omega) hR_vH hR_slice.symm
  have hrM_F : app rM F = F :=
    hfix_slice (succ_mem_omega (succ_mem_omega empty_mem_omega)) hF_vH hF_slice.symm
  -- 7. Deduce `app rM π = π` via `OntoOrdMapHomM` + `isOntoOrdMap_unique`:
  have hOM_in : IsOntoOrdMapM (vRank (succ H)) π Z γ₀ R :=
    (isOntoOrdMapM_iff (fun x y hx hy =>
      hsub_MH (hop_H (trans_vRank oH Z hZ_vH x hx) (trans_vRank oH Z hZ_vH y hy)))).mpr hOntoMap
  have hOM_out_M := hOntoH π hπ_vH Z hZ_vH γ₀ hγ₀_vH R hR_vH hOM_in
    (app rM π) (hsub_MH (hrM_fun.app hπ_vH)) (hrM_fun.op_mem.mpr ⟨hπ_vH, rfl⟩)
    Z (hsub_MH hZ_vH) (hrM_fun.op_mem.mpr ⟨hZ_vH, hrM_Z.symm⟩)
    (app rM γ₀) (hsub_MH (hrM_fun.app hγ₀_vH)) (hrM_fun.op_mem.mpr ⟨hγ₀_vH, rfl⟩)
    R (hsub_MH hR_vH) (hrM_fun.op_mem.mpr ⟨hR_vH, hrM_R.symm⟩)
  have hOM_out : IsOntoOrdMap (app rM π) Z (app rM γ₀) R :=
    (isOntoOrdMapM_iff (fun x y hx hy =>
      hsub_MH (hop_H (trans_vRank oH Z hZ_vH x hx) (trans_vRank oH Z hZ_vH y hy)))).mp hOM_out_M
  have hrM_π : app rM π = π := (isOntoOrdMap_unique hOM_out hOntoMap).2
  -- 8. Stabilize EVERY seed `b_i` (`i ∈ omega V`) simultaneously at stage `M`, contradicting `Gen-155`!
  apply oneExtendible_i3_unbounded_stabilization_clock oκ oH ep cp eq cqc hcκ
  refine ⟨M, hMω, fun i hi => ?_⟩
  let bi := app (oneExtSeed κ p) i
  obtain ⟨x, hxZ, hπx⟩ := hπ_onto bi (hb_in_γ₀ i hi)
  have hop_ix_F : op i x ∈ F := (hF_iff i x hi).mpr ⟨hxZ, hπx⟩
  have hi_vH : i ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hi)
  have hx_vH : x ∈ vRank H := trans_vRank oH Z hZ_vH x hxZ
  have hbi_vH : bi ∈ vRank H := ord_mem_vRank oH (hb_inH i hi)
  -- `rM` maps `op i x ∈ F` to `op i (app rM x) ∈ F`:
  have hop_ix_vH : op i x ∈ vRank H := hop_H hi_vH hx_vH
  have hrM_op_ix : app rM (op i x) = op i (app rM x) :=
    hBasicH.2.1 i hi_vH x hx_vH (op i x) hop_ix_vH rfl
      i (hsub_MH hi_vH) (hrM_fun.op_mem.mpr ⟨hi_vH, (hrM_fix_ω i hi).symm⟩)
      (app rM x) (hsub_MH (hrM_fun.app hx_vH)) (hrM_fun.op_mem.mpr ⟨hx_vH, rfl⟩)
      (app rM (op i x)) (hsub_MH (hrM_fun.app hop_ix_vH)) (hrM_fun.op_mem.mpr ⟨hop_ix_vH, rfl⟩)
  have hop_rMx_F : op i (app rM x) ∈ F := by
    have h1 := (hBasicH.2.2 (op i x) hop_ix_vH F hF_vH
      (app rM (op i x)) (hsub_MH (hrM_fun.app hop_ix_vH)) (hrM_fun.op_mem.mpr ⟨hop_ix_vH, rfl⟩)
      F (hsub_MH hF_vH) (hrM_fun.op_mem.mpr ⟨hF_vH, hrM_F.symm⟩)).mp hop_ix_F
    rwa [hrM_op_ix] at h1
  have hπ_rMx : app π (app rM x) = bi := ((hF_iff i (app rM x) hi).mp hop_rMx_F).2
  -- `rM` maps `op x bi ∈ π` to `op (app rM x) (app rM bi) ∈ π`:
  have hop_xbi_π : op x bi ∈ π := hπ_fun.op_mem.mpr ⟨hxZ, hπx.symm⟩
  have hop_xbi_vH : op x bi ∈ vRank H := hop_H hx_vH hbi_vH
  have hrM_op_xbi : app rM (op x bi) = op (app rM x) (app rM bi) :=
    hBasicH.2.1 x hx_vH bi hbi_vH (op x bi) hop_xbi_vH rfl
      (app rM x) (hsub_MH (hrM_fun.app hx_vH)) (hrM_fun.op_mem.mpr ⟨hx_vH, rfl⟩)
      (app rM bi) (hsub_MH (hrM_fun.app hbi_vH)) (hrM_fun.op_mem.mpr ⟨hbi_vH, rfl⟩)
      (app rM (op x bi)) (hsub_MH (hrM_fun.app hop_xbi_vH)) (hrM_fun.op_mem.mpr ⟨hop_xbi_vH, rfl⟩)
  have hop_rMx_rMbi_π : op (app rM x) (app rM bi) ∈ π := by
    have h1 := (hBasicH.2.2 (op x bi) hop_xbi_vH π hπ_vH
      (app rM (op x bi)) (hsub_MH (hrM_fun.app hop_xbi_vH)) (hrM_fun.op_mem.mpr ⟨hop_xbi_vH, rfl⟩)
      π (hsub_MH hπ_vH) (hrM_fun.op_mem.mpr ⟨hπ_vH, hrM_π.symm⟩)).mp hop_xbi_π
    rwa [hrM_op_xbi] at h1
  exact (hπ_fun.op_mem.mp hop_rMx_rMbi_π).2.trans hπ_rMx

/-- Prewellorder-form corollary (`no_1extendible_trAmenable_vRank_pwo_covers_seeds`):
    No onto ordinal rank map `IsOntoOrdMap π Z γ R` on any `Z ⊆ vRank κ` covers all seeds
    `{app (oneExtSeed κ p) i | i ∈ omega V}`. -/
theorem no_1extendible_trAmenable_vRank_pwo_covers_seeds {κ H p Z γ π R : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hTR : FirstOrderTRAmenable κ)
    (hZ : Z ⊆ vRank κ) (hOnto : IsOntoOrdMap π Z γ R)
    (hcover : ∀ i, i ∈ omega V → app (oneExtSeed κ p) i ∈ γ) :
    False :=
  no_1extendible_trAmenable_vRank_surjection_covers_seeds oκ oH ep cp hTR
    hZ hOnto.1 hOnto.2.1 hOnto.2.2.1 hcover

end

/-! ## 7. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.oneExtendible_trAmenable_fixed_kappa_recovers_subset
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q A : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank κ) q → A ⊆ vRank κ →
      (∀ X, X ∈ vRank κ → app q (cap X A) = cap (app q X) A) →
      ∃ M, M ∈ omega V ∧ ∀ n, n ∈ omega V → M ⊆ n →
        app (app p (selfLiftFixed κ q n)) κ = κ ∧
        app (app p (selfLiftFixed κ q n)) (vRank κ) = vRank κ ∧
        app (app p (selfLiftFixed κ q n)) A = A := by
  letI := m.modelsZF.interface
  intro κ H p q A oκ oH ep cp eq hA h_amen
  obtain ⟨M, hMω, hprops⟩ :=
    _root_.Bk.oneExtendible_trAmenable_fixed_kappa_recovers_subset oκ oH ep cp eq hA h_amen
  exact ⟨M, hMω, fun n hn hMn =>
    ⟨(hprops n hn hMn).2.1, (hprops n hn hMn).2.2.1, (hprops n hn hMn).2.2.2.1⟩⟩

theorem ModelsZFAxioms.no_1extendible_trAmenable_vRank_surjection_covers_seeds
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p W γ f : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      FirstOrderTRAmenable κ →
      W ⊆ vRank κ → Ord γ → IsFun f W γ →
      (∀ α, α ∈ γ → ∃ x, x ∈ W ∧ app f x = α) →
      (∀ i, i ∈ omega V → app (oneExtSeed κ p) i ∈ γ) →
      False := by
  letI := m.modelsZF.interface
  intro κ H p W γ f oκ oH ep cp hTR hW oγ hf honto hcover
  exact _root_.Bk.no_1extendible_trAmenable_vRank_surjection_covers_seeds
    oκ oH ep cp hTR hW oγ hf honto hcover

end Bk
