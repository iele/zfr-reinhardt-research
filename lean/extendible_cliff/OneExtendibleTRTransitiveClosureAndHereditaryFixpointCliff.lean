import OneExtendibleTRSkolemHullAndUniqueDefinabilityCliff

/-!
# Pure-`ZF` Wave 123 Front A: Hereditary & Powerset/Union Closure of `Fix(r₀) ∩ V_{σ_O}` Inside `V_{δ*}` Cliff
(`Wave 123 Gen-233`, 78th `extendible_cliff/` Module — Historic `400+` Modules Mega-Milestone)

All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`δstar := ρ ∅`, and `dSeq := iterOrdSeq r₀ δstar`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_set_in_vSigmaO_members_in_vDeltaStar`**:
   For ANY `r₀`-fixed `X ∈ vRank σ_O` (`app r₀ X = X`),
   `∀ y, y ∈ X → y ∈ vRank (app dSeq ∅)`.
2. **`no_1extendible_intI3_with_r0_fixed_set_in_vSigmaO_containing_annulus_member`** (`⊢ False`):
   Refutes ANY `r₀`-fixed `X ∈ vRank σ_O` containing ANY member `y ∈ X` with
   `y ∉ vRank (app dSeq ∅)`.
3. **`oneExtendible_intI3_r0_fixed_set_in_vSigmaO_union_and_powerset_in_vDeltaStar`**:
   For ANY `r₀`-fixed `X ∈ vRank σ_O` (`app r₀ X = X`),
   `app r₀ (un X) = un X ∧ un X ∈ vRank (app dSeq ∅) ∧ app r₀ (pow X) = pow X ∧ pow X ∈ vRank (app dSeq ∅)`.
4. **`no_1extendible_intI3_with_r0_fixed_set_in_vSigmaO_powerset_escaping_vDeltaStar`** (`⊢ False`):
   Refutes ANY `r₀`-fixed `X ∈ vRank σ_O` with `pow X ∉ vRank (app dSeq ∅)`.
5. **`oneExtendible_intI3_r0_fixed_pair_and_op_in_vSigmaO_in_vDeltaStar`**:
   For ANY two `r₀`-fixed `X, Y ∈ vRank σ_O` (`app r₀ X = X`, `app r₀ Y = Y`),
   `app r₀ (up X Y) = up X Y ∧ up X Y ∈ vRank (app dSeq ∅) ∧ app r₀ (op X Y) = op X Y ∧ op X Y ∈ vRank (app dSeq ∅)`.
6. **`no_1extendible_intI3_with_r0_fixed_vSigmaO_elements_pairing_into_annulus`** (`⊢ False`):
   Refutes ANY two `r₀`-fixed `X, Y ∈ vRank σ_O` with
   `up X Y ∉ vRank (app dSeq ∅) ∨ op X Y ∉ vRank (app dSeq ∅)`.
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

section OneExtendibleTRTransitiveClosureAndHereditaryFixpointCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Elementarity Helpers & Limit Closure of `vRank σ_O` (`Wave 123 Gen-233`) -/

private theorem up_emb1_233 {p : V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more (fun M i => p M i.2))
    {H r x : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) :
    p (vRank H) x ↔ p (vRank H) (app r x) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  let v : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more) v := by
    constructor
    rintro _ (rfl | ⟨_, h1, _⟩)
    · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
    · exact h1.elim
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have hiM : InM (vRank H) (Γ := (Ctx.nil V).more) ((), x) := (InM.nil _ ()).more hx
  have hiN : InM (vRank H) (Γ := (Ctx.nil V).more) ((), app r x) :=
    (InM.nil _ ()).more (er.1.app hx)
  have hvM : ∀ k, v ((), x) k ∈ vRank H := fun _ => hx
  have h3 := er.2 φ (v ((), x)) hvM
  have hfun : (fun k => app r (v ((), x) k)) = v ((), app r x) := by
    funext _; rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem up_emb2_233 {p : V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more (fun M i => p M i.1.2 i.2))
    {H r x y : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) :
    p (vRank H) x y ↔ p (vRank H) (app r x) (app r y) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  let v : (Ctx.nil V).more.more.I → Fin 2 → V := fun i k =>
    match k with | ⟨0, _⟩ => i.1.2 | ⟨1, _⟩ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more.more) v := by
    constructor
    rintro _ (rfl | ⟨_, h1, rfl⟩)
    · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
    · rcases h1 with rfl | ⟨_, h2, _⟩
      · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
      · exact h2.elim
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have hiM : InM (vRank H) (Γ := (Ctx.nil V).more.more) (((), x), y) :=
    ((InM.nil _ ()).more hx).more hy
  have hiN : InM (vRank H) (Γ := (Ctx.nil V).more.more) (((), app r x), app r y) :=
    ((InM.nil _ ()).more (er.1.app hx)).more (er.1.app hy)
  have hvM : ∀ k, v (((), x), y) k ∈ vRank H := fun k =>
    match k with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy
  have h3 := er.2 φ (v (((), x), y)) hvM
  have hfun : (fun k => app r (v (((), x), y) k)) = v (((), app r x), app r y) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem up_emb3_233 {p : V → V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more.more (fun M i => p M i.1.1.2 i.1.2 i.2))
    {H r x y z : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hz : z ∈ vRank H) :
    p (vRank H) x y z ↔ p (vRank H) (app r x) (app r y) (app r z) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  let v : (Ctx.nil V).more.more.more.I → Fin 3 → V := fun i k =>
    match k with | ⟨0, _⟩ => i.1.1.2 | ⟨1, _⟩ => i.1.2 | ⟨2, _⟩ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more.more.more) v := by
    constructor
    rintro _ (rfl | ⟨_, h1, rfl⟩)
    · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
    · rcases h1 with rfl | ⟨_, h2, rfl⟩
      · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
      · rcases h2 with rfl | ⟨_, h3, _⟩
        · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
        · exact h3.elim
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have hiM : InM (vRank H) (Γ := (Ctx.nil V).more.more.more) ((((), x), y), z) :=
    (((InM.nil _ ()).more hx).more hy).more hz
  have hiN : InM (vRank H) (Γ := (Ctx.nil V).more.more.more) ((((), app r x), app r y), app r z) :=
    (((InM.nil _ ()).more (er.1.app hx)).more (er.1.app hy)).more (er.1.app hz)
  have hvM : ∀ k, v ((((), x), y), z) k ∈ vRank H := fun k =>
    match k with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy | ⟨2, _⟩ => hz
  have h3 := er.2 φ (v ((((), x), y), z)) hvM
  have hfun : (fun k => app r (v ((((), x), y), z) k)) = v ((((), app r x), app r y), app r z) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  rw [hfun] at h3
  exact (hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))

private theorem elem_mem_iff_233 {H r x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hx : x ∈ vRank H) (hy : y ∈ vRank H) :
    x ∈ y ↔ app r x ∈ app r y :=
  up_emb2_233 (p := fun _ a b => a ∈ b) (UP.mem UT.last.old .last) cH er hx hy

private theorem elem_app_eq_233 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_233 (p := fun _ f' x' y' => op x' y' ∈ f')
      (UP.opMem (fun _ h => h.trans) UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_233 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem (fun _ h => h.trans) UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_preserves_up_233 {H r a b : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (ha : a ∈ vRank H) (hb : b ∈ vRank H) (hup : up a b ∈ vRank H) :
    app r (up a b) = up (app r a) (app r b) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z = i.1.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.eq .last UT.last.old.old.old) (UP.eq .last UT.last.old.old)))
  have h1 := (up_emb3_233
    (p := fun M a' b' u' => ∀ z, z ∈ M → (z ∈ u' ↔ z = a' ∨ z = b'))
    dp cH er ha hb hup).mp (fun z _ => mem_up)
  apply ext
  intro z
  rw [mem_up]
  constructor
  · intro hz
    exact (h1 z (hTH _ (er.1.app hup) _ hz)).mp hz
  · rintro (rfl | rfl)
    · exact (h1 (app r a) (er.1.app ha)).mpr (Or.inl rfl)
    · exact (h1 (app r b) (er.1.app hb)).mpr (Or.inr rfl)

private theorem elem_preserves_op_233 {H r a b : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (ha : a ∈ vRank H) (hb : b ∈ vRank H) (hop : op a b ∈ vRank H) :
    app r (op a b) = op (app r a) (app r b) :=
  (up_emb3_233 (p := fun _ a' b' p' => p' = op a' b')
    (UP.isOp (fun _ h => h.trans) UT.last.old.old UT.last.old .last) cH er ha hb hop).mp rfl

private theorem elem_preserves_un_233 {H r X : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hX : X ∈ vRank H) (hunX : un X ∈ vRank H) :
    app r (un X) = un (app r X) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ ∃ y, y ∈ M ∧ y ∈ i.1.2 ∧ z ∈ y)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old) (UP.mem UT.last.old .last))))
  have hsrc : ∀ z, z ∈ vRank H → (z ∈ un X ↔ ∃ y, y ∈ vRank H ∧ y ∈ X ∧ z ∈ y) := by
    intro z _
    rw [mem_un]
    exact ⟨fun ⟨y, hyX, hzy⟩ => ⟨y, hTH _ hX _ hyX, hyX, hzy⟩,
      fun ⟨y, _, hyX, hzy⟩ => ⟨y, hyX, hzy⟩⟩
  have h1 := (up_emb2_233
    (p := fun M X' u' => ∀ z, z ∈ M → (z ∈ u' ↔ ∃ y, y ∈ M ∧ y ∈ X' ∧ z ∈ y))
    dp cH er hX hunX).mp hsrc
  apply ext
  intro z
  rw [mem_un]
  constructor
  · intro hz
    have hzM : z ∈ vRank H := hTH _ (er.1.app hunX) _ hz
    obtain ⟨y, _, hyrX, hzy⟩ := (h1 z hzM).mp hz
    exact ⟨y, hyrX, hzy⟩
  · rintro ⟨y, hyrX, hzy⟩
    have hyM : y ∈ vRank H := hTH _ (er.1.app hX) _ hyrX
    have hzM : z ∈ vRank H := hTH _ hyM _ hzy
    exact (h1 z hzM).mpr ⟨y, hyM, hyrX, hzy⟩

private theorem elem_preserves_pow_233 {H r X : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hX : X ∈ vRank H) (hpowX : pow X ∈ vRank H) :
    app r (pow X) = pow (app r X) := by
  have h := (up_emb2_233 (p := fun _ X' P' => P' = pow X')
    (UP.isPow (fun _ (h : IsVModel _) => h.trans) (fun _ (h : IsVModel _) _ _ => h.sub_closed)
      UT.last.old .last) cH er hX hpowX).mp rfl
  exact h

private theorem elem_preserves_vRank_233 {H r α : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (oα : Ord α) (hαH : α ∈ H)
    (orα : Ord (app r α)) :
    app r (vRank α) = vRank (app r α) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hαM : α ∈ vRank H := ord_mem_vRank cH.ord hαH
  have hVαM : vRank α ∈ vRank H := vRank_mem_vRank cH.ord hαH
  have h1 := (up_emb2_233 (UP.isVRankM UT.last.old .last) cH er hαM hVαM).mp
    ((isVRankM_iff hMH oα hαM hVαM).mpr rfl)
  exact (isVRankM_iff hMH orα (er.1.app hαM) (er.1.app hVαM)).mp h1

private theorem elem_fix_empty_233 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have heM : (∅ : V) ∈ vRank H := hTH _ (ord_mem_vRank cH.ord cH.omega_mem) _ empty_mem_omega
  exact (up_emb1_233 (p := fun _ x => x = ∅)
    (UP.isEmpty (fun _ (h : IsVModel _) => h.trans) .last) cH er heM).mp rfl

private theorem elem_preserves_succ_233 {H r n : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hn : n ∈ vRank H) (hsn : succ n ∈ vRank H) :
    app r (succ n) = succ (app r n) :=
  (up_emb2_233 (p := fun _ a b => b = succ a)
    (UP.isSucc (fun _ (h : IsVModel _) => h.trans) UT.last.old .last) cH er hn hsn).mp rfl

private theorem elem_fix_omega_233 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  exact (up_emb1_233 (p := fun _ x => x = omega V)
    (UP.isOmega (fun _ (h : IsVModel _) => h.trans) .last) cH er hωM).mp rfl

private theorem elem_fix_nat_233 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  exact omega_induction (fun n => app r n = n) (by definable)
    (elem_fix_empty_233 cH er)
    (fun n hn ih => by
      have hnM : n ∈ vRank H := hTH _ hωM _ hn
      have hsnM : succ n ∈ vRank H := hTH _ hωM _ (succ_mem_omega hn)
      rw [elem_preserves_succ_233 cH er hnM hsnM, ih])

/-- Closure of `vRank σ_O` under `un`, `pow`, `up`, `op` when `σ_O` is a limit ordinal
(`∀ α ∈ σ_O, succ α ∈ σ_O`). -/
private theorem vRank_un_mem_of_ord_233 {σ X : V} (oσ : Ord σ)
    (hX : X ∈ vRank σ) : un X ∈ vRank σ := by
  obtain ⟨α, hασ, hsub⟩ := (mem_vRank_iff oσ).mp hX
  have oα : Ord α := oσ.mem hασ
  refine (mem_vRank_iff oσ).mpr ⟨α, hασ, fun z hz => ?_⟩
  obtain ⟨y, hyX, hzy⟩ := mem_un.mp hz
  exact trans_vRank oα y (hsub y hyX) z hzy

private theorem vRank_pow_mem_of_lim_233 {σ X : V} (oσ : Ord σ)
    (hlim : ∀ α, α ∈ σ → succ α ∈ σ) (hX : X ∈ vRank σ) : pow X ∈ vRank σ := by
  obtain ⟨α, hασ, hsub⟩ := (mem_vRank_iff oσ).mp hX
  have oα : Ord α := oσ.mem hασ
  have hX_in : X ∈ vRank (succ α) := (mem_vRank_iff oα.succ).mpr ⟨α, mem_succ.mpr (Or.inr rfl), hsub⟩
  refine (mem_vRank_iff oσ).mpr ⟨succ α, hlim α hασ, fun y hy => ?_⟩
  have hyX : y ⊆ X := mem_pow.mp hy
  exact (mem_vRank_iff oα.succ).mpr ⟨α, mem_succ.mpr (Or.inr rfl), fun z hz => hsub z (hyX z hz)⟩

private theorem vRank_up_mem_of_lim_233 {σ X Y : V} (oσ : Ord σ)
    (hlim : ∀ α, α ∈ σ → succ α ∈ σ) (hX : X ∈ vRank σ) (hY : Y ∈ vRank σ) :
    up X Y ∈ vRank σ := by
  obtain ⟨α, hασ, hsubX⟩ := (mem_vRank_iff oσ).mp hX
  obtain ⟨β, hβσ, hsubY⟩ := (mem_vRank_iff oσ).mp hY
  have oα : Ord α := oσ.mem hασ
  have oβ : Ord β := oσ.mem hβσ
  have hγ : ∃ γ, γ ∈ σ ∧ X ∈ vRank (succ γ) ∧ Y ∈ vRank (succ γ) := by
    rcases oα.trichotomy oβ with hlt | rfl | hgt
    · refine ⟨β, hβσ,
        (mem_vRank_iff oβ.succ).mpr ⟨α, mem_succ.mpr (Or.inl hlt), hsubX⟩,
        (mem_vRank_iff oβ.succ).mpr ⟨β, mem_succ.mpr (Or.inr rfl), hsubY⟩⟩
    · refine ⟨α, hασ,
        (mem_vRank_iff oα.succ).mpr ⟨α, mem_succ.mpr (Or.inr rfl), hsubX⟩,
        (mem_vRank_iff oα.succ).mpr ⟨α, mem_succ.mpr (Or.inr rfl), hsubY⟩⟩
    · refine ⟨α, hασ,
        (mem_vRank_iff oα.succ).mpr ⟨α, mem_succ.mpr (Or.inr rfl), hsubX⟩,
        (mem_vRank_iff oα.succ).mpr ⟨β, mem_succ.mpr (Or.inl hgt), hsubY⟩⟩
  obtain ⟨γ, hγσ, hXγ, hYγ⟩ := hγ
  refine (mem_vRank_iff oσ).mpr ⟨succ γ, hlim γ hγσ, fun z hz => ?_⟩
  rcases mem_up.mp hz with rfl | rfl
  · exact hXγ
  · exact hYγ

private theorem vRank_op_mem_of_lim_233 {σ X Y : V} (oσ : Ord σ)
    (hlim : ∀ α, α ∈ σ → succ α ∈ σ) (hX : X ∈ vRank σ) (hY : Y ∈ vRank σ) :
    op X Y ∈ vRank σ :=
  vRank_up_mem_of_lim_233 oσ hlim
    (vRank_up_mem_of_lim_233 oσ hlim hX hX)
    (vRank_up_mem_of_lim_233 oσ hlim hX hY)

/-- Master Wave 123 setup providing `r₀`-elementarity on `vRank H`, limit property of `σ_O`,
`dSeq` step/rank-shift identities, and coverage of `σ_O`. -/
private theorem oneExtendible_w123_setup
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let dSeq := iterOrdSeq r₀ δstar
      ClosedRank H ∧
      Elementary (vRank H) r₀ ∧
      Ord σ_O ∧ σ_O ∈ H ∧
      (∀ α, α ∈ σ_O → succ α ∈ σ_O) ∧
      (∀ n, n ∈ omega V → Ord (app dSeq n)) ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ σ_O) ∧
      (∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n))) ∧
      (∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n) := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, hasc, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  let δstar : V := ρ ∅
  let dSeq : V := iterOrdSeq r₀ δstar
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have dr₀ : T₁ (app r₀) := by definable
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have ⟨hrk_fix, _⟩ := oneExtendible_r0_fixes_ketonenSup oκ oH ep cp er₀ hfixκ
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hKSM : ketonenSup κ ∈ vRank H := ord_mem_vRank oH hKSH
  have hKWκM : KW κ κ ∈ vRank H := hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 hκM)) (KW_sub κ κ)
  have hrk_fun : IsFun (kRank κ κ) (KW κ κ) (ketonenSup κ) := by
    have hrk_H : IsFun (kRank κ κ) (KW κ κ) H := Thin.bound cκ.thin oκ cH.thin oH hκH
    exact ⟨hrk_H.1, fun E hE => hmemKS E hE⟩
  have hrkM : kRank κ κ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hKWκM hKSM) (kRank κ κ)
      (mem_funcs.mpr hrk_fun)
  have dρ : T₁ ρ := by unfold ρ; definable
  have hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ := fun n hn => hmemKS _ (hmem_all n hn).1
  have hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n) := fun n hn => oKS.mem (hρ_KS n hn)
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := (hmem_all n hn).1
    have huM : app uSeq n ∈ vRank H := hTH _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hTH _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_233 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
      (fun z _ hz => (hrk_fun.op_mem.mp hz).2)
    rw [hrk_fix, ← hstep n hn] at h
    exact h.symm
  have hd0 : app dSeq ∅ = δstar := by unfold dSeq iterOrdSeq; exact omegaRec_zero dr₀
  have hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r₀ (app dSeq n) := fun n hn => by
    unfold dSeq iterOrdSeq; exact omegaRec_succ dr₀ hn
  have hd_eq_ρ : ∀ n, n ∈ omega V → app dSeq n = ρ n :=
    omega_induction (fun n => app dSeq n = ρ n) (by unfold dSeq ρ iterOrdSeq; definable)
      hd0
      (fun n hn ih => by rw [hds n hn, ih, hρ_shift n hn])
  have hσ_iff : ∀ α, α ∈ σ_O ↔ ∃ n, n ∈ omega V ∧ α ∈ ρ n := fun α => by
    unfold σ_O
    exact ⟨fun h => by
        obtain ⟨s, hs, hαs⟩ := mem_un.mp h
        obtain ⟨n, hn, rfl⟩ := (mem_repl dρ).mp hs
        exact ⟨n, hn, hαs⟩,
      fun ⟨n, hn, hαn⟩ => mem_un.mpr ⟨ρ n, (mem_repl dρ).mpr ⟨n, hn, rfl⟩, hαn⟩⟩
  have oσ : Ord σ_O := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
      exact (hσ_iff y).mpr ⟨n, hn, (hρ_ord n hn).1 x hxn y hy⟩
    · obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
      exact (hρ_ord n hn).2 x hxn a ha b hb
  have hσ_sub_KS : σ_O ⊆ ketonenSup κ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hσ_iff x).mp hx
    exact oKS.1 _ (hρ_KS n hn) x hxn
  have hσH : σ_O ∈ H := by
    rcases oσ.trichotomy oKS with hlt | heq | hgt
    · exact oH.1 _ hKSH _ hlt
    · exact heq ▸ hKSH
    · exact (mem_not_self _ (hσ_sub_KS _ hgt)).elim
  have hσ_lim : ∀ α, α ∈ σ_O → succ α ∈ σ_O := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    have hord_n : Ord (ρ n) := hρ_ord n hn
    have hsord : Ord (succ α) := (hord_n.mem hαn).succ
    rcases hsord.trichotomy hord_n with hlt | heq | hgt
    · exact (hσ_iff _).mpr ⟨n, hn, hlt⟩
    · exact (hσ_iff _).mpr ⟨succ n, succ_mem_omega hn, heq ▸ hasc n hn⟩
    · rcases mem_succ.mp hgt with h | h
      · exact (mem_not_self _ (hord_n.mem_trans hαn h)).elim
      · exact (mem_not_self _ (h ▸ hαn)).elim
  have hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n) := fun n hn => by
    rw [hd_eq_ρ n hn]; exact hρ_ord n hn
  have hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O := fun n hn => by
    rw [hd_eq_ρ n hn]; exact (hσ_iff (ρ n)).mpr ⟨succ n, succ_mem_omega hn, hasc n hn⟩
  have hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)) :=
    fun n hn => by
      have hdnH : app dSeq n ∈ H := oH.mem_trans hσH (hd_in_σ n hn)
      have hord_succ : Ord (app r₀ (app dSeq n)) := by
        rw [← hds n hn]; exact hd_ord (succ n) (succ_mem_omega hn)
      rw [elem_preserves_vRank_233 cH er₀ (hd_ord n hn) hdnH hord_succ, ← hds n hn]
  have hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    exact ⟨n, hn, by rw [hd_eq_ρ n hn]; exact hαn⟩
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hσ_lim,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩

/-- Helper: any `r₀`-fixed element `x ∈ vRank σ_O` is trapped in `vRank (app dSeq ∅)`. -/
private theorem r0_fixed_elem_in_vSigmaO_in_vDeltaStar_233
    {H r₀ σ_O dSeq x : V} (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H)
    (hd_ord : ∀ n, n ∈ omega V → Ord (app dSeq n))
    (hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O)
    (hV_shift : ∀ n, n ∈ omega V → app r₀ (vRank (app dSeq n)) = vRank (app dSeq (succ n)))
    (hσ_cov : ∀ α, α ∈ σ_O → ∃ n, n ∈ omega V ∧ α ∈ app dSeq n)
    (hxσ : x ∈ vRank σ_O) (hxfix : app r₀ x = x) :
    x ∈ vRank (app dSeq ∅) := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hxM : x ∈ vRank H := hTH _ (vRank_mem_vRank oH hσH) _ hxσ
  refine Classical.byContradiction fun hx_not => ?_
  have hAll : ∀ n, n ∈ omega V → x ∉ vRank (app dSeq n) := by
    refine omega_induction
      (fun n => x ∉ vRank (app dSeq n))
      (by definable) hx_not ?_
    intro k hk ih
    have hdkH : app dSeq k ∈ H := oH.mem_trans hσH (hd_in_σ k hk)
    have hVdkM : vRank (app dSeq k) ∈ vRank H := vRank_mem_vRank oH hdkH
    have heq := up_emb2_233 (p := fun _ m' Va => m' ∉ Va)
      (UP.neg (UP.mem UT.last.old .last)) cH er₀ hxM hVdkM
    rw [hxfix, hV_shift k hk] at heq
    exact heq.mp ih
  obtain ⟨α, hασ, hsub⟩ := (mem_vRank_iff oσ).mp hxσ
  obtain ⟨n, hn, hαn⟩ := hσ_cov α hασ
  exact hAll n hn ((mem_vRank_iff (hd_ord n hn)).mpr ⟨α, hαn, hsub⟩)

/-! ## Section 2: Public Theorems 1–6 (`Wave 123 Gen-233`) -/

/-- **Theorem 1 (`Wave 123 Gen-233`)**:
For ANY `r₀`-fixed `X ∈ vRank σ_O` (`app r₀ X = X`), every member `y ∈ X` lies in
`vRank (app dSeq ∅)`. -/
theorem oneExtendible_intI3_r0_fixed_set_in_vSigmaO_members_in_vDeltaStar
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let dSeq := iterOrdSeq r₀ δstar
      ∀ X, X ∈ vRank σ_O → app r₀ X = X →
        ∀ y, y ∈ X → y ∈ vRank (app dSeq ∅) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, _,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩ := oneExtendible_w123_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun X hXσ hXfix y hyX => ?_⟩
  have hXΔ : X ∈ vRank (app (iterOrdSeq (app p t₀) δstar) ∅) :=
    r0_fixed_elem_in_vSigmaO_in_vDeltaStar_233 cH er₀ oσ hσH
      hd_ord hd_in_σ hV_shift hσ_cov hXσ hXfix
  exact trans_vRank (hd_ord ∅ empty_mem_omega) X hXΔ y hyX

/-- **Theorem 2 (`Wave 123 Gen-233`, `⊢ False`)**:
Refutes ANY `r₀`-fixed `X ∈ vRank σ_O` containing ANY member `y ∈ X` outside
`vRank (app dSeq ∅)`. -/
theorem no_1extendible_intI3_with_r0_fixed_set_in_vSigmaO_containing_annulus_member
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let dSeq := iterOrdSeq r₀ δstar
      ∀ X y, X ∈ vRank σ_O → app r₀ X = X →
        y ∈ X → y ∉ vRank (app dSeq ∅) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hthm⟩ :=
    oneExtendible_intI3_r0_fixed_set_in_vSigmaO_members_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun X y hXσ hXfix hyX hynot => hynot (hthm X hXσ hXfix y hyX)⟩

/-- **Theorem 3 (`Wave 123 Gen-233`)**:
For ANY `r₀`-fixed `X ∈ vRank σ_O` (`app r₀ X = X`), both `un X` and `pow X` are
`r₀`-fixed and trapped in `vRank (app dSeq ∅)`. -/
theorem oneExtendible_intI3_r0_fixed_set_in_vSigmaO_union_and_powerset_in_vDeltaStar
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let dSeq := iterOrdSeq r₀ δstar
      ∀ X, X ∈ vRank σ_O → app r₀ X = X →
        app r₀ (un X) = un X ∧ un X ∈ vRank (app dSeq ∅) ∧
          app r₀ (pow X) = pow X ∧ pow X ∈ vRank (app dSeq ∅) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hσ_lim,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩ := oneExtendible_w123_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun X hXσ hXfix => ?_⟩
  have hVσM : vRank _ ∈ vRank H := vRank_mem_vRank oH hσH
  have hunσ : un X ∈ vRank _ := vRank_un_mem_of_ord_233 oσ hXσ
  have hpowσ : pow X ∈ vRank _ := vRank_pow_mem_of_lim_233 oσ hσ_lim hXσ
  have hXM : X ∈ vRank H := hTH _ hVσM _ hXσ
  have hunM : un X ∈ vRank H := hTH _ hVσM _ hunσ
  have hpowM : pow X ∈ vRank H := hTH _ hVσM _ hpowσ
  have hunfix : app (app p t₀) (un X) = un X := by
    rw [elem_preserves_un_233 cH er₀ hXM hunM, hXfix]
  have hpowfix : app (app p t₀) (pow X) = pow X := by
    rw [elem_preserves_pow_233 cH er₀ hXM hpowM, hXfix]
  exact ⟨hunfix,
    r0_fixed_elem_in_vSigmaO_in_vDeltaStar_233 cH er₀ oσ hσH
      hd_ord hd_in_σ hV_shift hσ_cov hunσ hunfix,
    hpowfix,
    r0_fixed_elem_in_vSigmaO_in_vDeltaStar_233 cH er₀ oσ hσH
      hd_ord hd_in_σ hV_shift hσ_cov hpowσ hpowfix⟩

/-- **Theorem 4 (`Wave 123 Gen-233`, `⊢ False`)**:
Refutes ANY `r₀`-fixed `X ∈ vRank σ_O` with `pow X ∉ vRank (app dSeq ∅)`. -/
theorem no_1extendible_intI3_with_r0_fixed_set_in_vSigmaO_powerset_escaping_vDeltaStar
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let dSeq := iterOrdSeq r₀ δstar
      ∀ X, X ∈ vRank σ_O → app r₀ X = X →
        pow X ∉ vRank (app dSeq ∅) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hthm⟩ :=
    oneExtendible_intI3_r0_fixed_set_in_vSigmaO_union_and_powerset_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ,
    fun X hXσ hXfix hnot => hnot (hthm X hXσ hXfix).2.2.2⟩

/-- **Theorem 5 (`Wave 123 Gen-233`)**:
For ANY two `r₀`-fixed `X, Y ∈ vRank σ_O` (`app r₀ X = X`, `app r₀ Y = Y`), both
`up X Y` and `op X Y` are `r₀`-fixed and trapped in `vRank (app dSeq ∅)`. -/
theorem oneExtendible_intI3_r0_fixed_pair_and_op_in_vSigmaO_in_vDeltaStar
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let dSeq := iterOrdSeq r₀ δstar
      ∀ X Y, X ∈ vRank σ_O → Y ∈ vRank σ_O →
        app r₀ X = X → app r₀ Y = Y →
        app r₀ (up X Y) = up X Y ∧ up X Y ∈ vRank (app dSeq ∅) ∧
          app r₀ (op X Y) = op X Y ∧ op X Y ∈ vRank (app dSeq ∅) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ, hσH, hσ_lim,
    hd_ord, hd_in_σ, hV_shift, hσ_cov⟩ := oneExtendible_w123_setup oκ oH ep cp hq cqc hcκ
  have hTH : TransSet (vRank H) := trans_vRank oH
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun X Y hXσ hYσ hXfix hYfix => ?_⟩
  have hVσM : vRank _ ∈ vRank H := vRank_mem_vRank oH hσH
  have hupσ : up X Y ∈ vRank _ := vRank_up_mem_of_lim_233 oσ hσ_lim hXσ hYσ
  have hopσ : op X Y ∈ vRank _ := vRank_op_mem_of_lim_233 oσ hσ_lim hXσ hYσ
  have hXM : X ∈ vRank H := hTH _ hVσM _ hXσ
  have hYM : Y ∈ vRank H := hTH _ hVσM _ hYσ
  have hupM : up X Y ∈ vRank H := hTH _ hVσM _ hupσ
  have hopM : op X Y ∈ vRank H := hTH _ hVσM _ hopσ
  have hupfix : app (app p t₀) (up X Y) = up X Y := by
    rw [elem_preserves_up_233 cH er₀ hXM hYM hupM, hXfix, hYfix]
  have hopfix : app (app p t₀) (op X Y) = op X Y := by
    rw [elem_preserves_op_233 cH er₀ hXM hYM hopM, hXfix, hYfix]
  exact ⟨hupfix,
    r0_fixed_elem_in_vSigmaO_in_vDeltaStar_233 cH er₀ oσ hσH
      hd_ord hd_in_σ hV_shift hσ_cov hupσ hupfix,
    hopfix,
    r0_fixed_elem_in_vSigmaO_in_vDeltaStar_233 cH er₀ oσ hσH
      hd_ord hd_in_σ hV_shift hσ_cov hopσ hopfix⟩

/-- **Theorem 6 (`Wave 123 Gen-233`, `⊢ False`)**:
Refutes ANY two `r₀`-fixed `X, Y ∈ vRank σ_O` with
`up X Y ∉ vRank (app dSeq ∅) ∨ op X Y ∉ vRank (app dSeq ∅)`. -/
theorem no_1extendible_intI3_with_r0_fixed_vSigmaO_elements_pairing_into_annulus
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let uSeq := iterOrdSeq r₀ (trace p κ κ)
      let ρ := fun n => app (kRank κ κ) (app uSeq n)
      let σ_O := un (repl (omega V) ρ)
      let dSeq := iterOrdSeq r₀ δstar
      ∀ X Y, X ∈ vRank σ_O → Y ∈ vRank σ_O →
        app r₀ X = X → app r₀ Y = Y →
        (up X Y ∉ vRank (app dSeq ∅) ∨ op X Y ∉ vRank (app dSeq ∅)) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, hthm⟩ :=
    oneExtendible_intI3_r0_fixed_pair_and_op_in_vSigmaO_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun X Y hXσ hYσ hXfix hYfix hdisj => ?_⟩
  obtain ⟨_, hupΔ, _, hopΔ⟩ := hthm X Y hXσ hYσ hXfix hYfix
  rcases hdisj with hupnot | hopnot
  · exact hupnot hupΔ
  · exact hopnot hopΔ

end OneExtendibleTRTransitiveClosureAndHereditaryFixpointCliff

/-! ## Section 3: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_set_in_vSigmaO_members_in_vDeltaStar
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀ δstar,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        let dSeq := iterOrdSeq r₀ δstar
        ∀ X, X ∈ vRank σ_O → app r₀ X = X →
          ∀ y, y ∈ X → y ∈ vRank (app dSeq ∅) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_set_in_vSigmaO_members_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_set_in_vSigmaO_containing_annulus_member
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀ δstar,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        let dSeq := iterOrdSeq r₀ δstar
        ∀ X y, X ∈ vRank σ_O → app r₀ X = X →
          y ∈ X → y ∉ vRank (app dSeq ∅) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_set_in_vSigmaO_containing_annulus_member
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_set_in_vSigmaO_union_and_powerset_in_vDeltaStar
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀ δstar,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        let dSeq := iterOrdSeq r₀ δstar
        ∀ X, X ∈ vRank σ_O → app r₀ X = X →
          app r₀ (un X) = un X ∧ un X ∈ vRank (app dSeq ∅) ∧
            app r₀ (pow X) = pow X ∧ pow X ∈ vRank (app dSeq ∅) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_set_in_vSigmaO_union_and_powerset_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_set_in_vSigmaO_powerset_escaping_vDeltaStar
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀ δstar,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        let dSeq := iterOrdSeq r₀ δstar
        ∀ X, X ∈ vRank σ_O → app r₀ X = X →
          pow X ∉ vRank (app dSeq ∅) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_set_in_vSigmaO_powerset_escaping_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_pair_and_op_in_vSigmaO_in_vDeltaStar
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀ δstar,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        let dSeq := iterOrdSeq r₀ δstar
        ∀ X Y, X ∈ vRank σ_O → Y ∈ vRank σ_O →
          app r₀ X = X → app r₀ Y = Y →
          app r₀ (up X Y) = up X Y ∧ up X Y ∈ vRank (app dSeq ∅) ∧
            app r₀ (op X Y) = op X Y ∧ op X Y ∈ vRank (app dSeq ∅) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_pair_and_op_in_vSigmaO_in_vDeltaStar
      oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_vSigmaO_elements_pairing_into_annulus
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      ∃ t₀ x₀ δstar,
        Elementary (vRank κ) t₀ ∧
        x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
        app (app p t₀) κ = κ ∧
        let r₀ := app p t₀
        let uSeq := iterOrdSeq r₀ (trace p κ κ)
        let ρ := fun n => app (kRank κ κ) (app uSeq n)
        let σ_O := un (repl (omega V) ρ)
        let dSeq := iterOrdSeq r₀ δstar
        ∀ X Y, X ∈ vRank σ_O → Y ∈ vRank σ_O →
          app r₀ X = X → app r₀ Y = Y →
          (up X Y ∉ vRank (app dSeq ∅) ∨ op X Y ∉ vRank (app dSeq ∅)) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_vSigmaO_elements_pairing_into_annulus
      oκ oH ep cp hq cqc hcκ

end
end Bk
