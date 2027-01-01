import ExtendibleIntI3CofinalSecondCritCliff

/-!
# Wave 79 Gen-189 (`LW-575`, Track XVII):
# Double Critical Tower, Fixed `ketonenSup κ`, Two Disjoint Fixed Limit Ordinals `(λ₀, λ₁)`,
# and Pure-`ZF` Rigidity Refutations under Choiceless `Extendible(κ) + IsIntElem(V_κ, q)`

Built directly on `ExtendibleIntI3CofinalSecondCritCliff` (Wave 78 Gen-188) over arbitrary
first-order models `[ZF V]` / `Bk.ModelsZFAxioms V` of choiceless `ZF`
(**zero `AC`, zero `DC`, zero `WO`, zero toy wrapper structures**).

## Main Theorems
1. **`oneExtendible_r0_fixes_ketonenSup`** & **`extendible_intI3_r0_fixes_ketonenSup`** (Theorem 1):
   For any 1-extendible witness `(κ, H, p)` and any `r₀ : V_H ≺ V_H` fixing `κ`,
   `app r₀ (kRank κ κ) = kRank κ κ` and **`app r₀ (ketonenSup κ) = ketonenSup κ`**!
   Applied to the Wave-78 embedding `r₀` under `ChoicelessExtendible κ + IsIntElem (vRank κ) q`,
   `r₀` generates **two strictly ascending, disjoint `ω`-towers**:
   - Lower Tower (`< κ`): `iterApp r₀ n c₀ ∈ κ`, `iterApp r₀ n c₀ ∈ iterApp r₀ (n + 1) c₀` for all `n : Nat`.
   - Upper Tower (`∈ (κ, ketonenSup κ)`): `κ ∈ iterApp r₀ n γ`, `iterApp r₀ n γ ∈ ketonenSup κ`,
     `iterApp r₀ n γ ∈ H`, `iterApp r₀ n γ ∈ iterApp r₀ (n + 1) γ` for all `n : Nat`.
2. **`extendible_intI3_forces_two_disjoint_crit_sup_limits`** (Theorem 2):
   Using the pure-`ZF` `omegaRec` sequences `lowerSeq := omegaRec c₀ (app r₀)`,
   `upperSeq := omegaRec γ (app r₀)` and their ordinal suprema
   `λ₀ := un (repl (omega V) (app lowerSeq))`, `λ₁ := un (repl (omega V) (app upperSeq))`:
   - (a) `Ord λ₀ ∧ IsLimitOrd λ₀ ∧ λ₀ ⊆ κ ∧ λ₀ ∈ H ∧ c₀ ∈ λ₀ ∧ app r₀ λ₀ = λ₀`,
   - (b) `Ord λ₁ ∧ IsLimitOrd λ₁ ∧ κ ∈ λ₁ ∧ λ₁ ⊆ ketonenSup κ ∧ λ₁ ∈ H ∧ λ₀ ∈ λ₁ ∧ γ ∈ λ₁ ∧ app r₀ λ₁ = λ₁`,
   - (c) `r₀` restricts to nontrivial elementary self-embeddings of **both** `vRank λ₀`
         (critical point `c₀`) and `vRank λ₁` (fixing `κ`, critical point `c₀`, second critical
         point `γ ∈ (κ, λ₁)`), AND moves **every** ordinal in `[γ, λ₁)` strictly upward:
         `∀ α, γ ⊆ α → α ∈ λ₁ → α ∈ app r₀ α`.
3. **Pure-`ZF` Rigidity Refutations (`⊢ False`)** (Theorem 3):
   - `no_r0_fixed_ord_in_upper_tower_interval`: no `r₀`-fixed ordinal exists in `[γ, λ₁)`.
   - `no_extendible_intI3_with_r0_fixed_param_defining_upper_tower`: no `r₀`-fixed parameter
     `p ∈ vRank H` can uniquely define any ordinal in `[γ, λ₁)` (in particular, any term
     `iterApp r₀ n γ` of the upper critical tower) via a first-order formula over `vRank H` (`⊢ False`).
   - `no_extendible_intI3_with_r0_fixed_nonempty_subset_of_upper_tower_interval`: no nonempty
     `S ∈ vRank H` with `S ⊆ sep λ₁ (fun α => γ ⊆ α)` can satisfy `app r₀ S = S` (`⊢ False`).
   - `no_extendible_intI3_with_finite_upper_tower_orbit`: no nonempty `r₀`-invariant finite
     set of ordinals in `[γ, λ₁)` exists (`⊢ False`).
4. **`Bk.ModelsZFAxioms.*` lifts** for all main theorems.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
section ExtendibleIntI3DoubleTowerAndKetonenSupCliff

variable {V : Type} [ZF V]

/-! ## Section 1: Pure-`ZF` `IsLimitOrd`, `omega` Helpers, and Formula Relativization -/

/-- Pure-`ZF` limit ordinal predicate: `Ord α ∧ ∅ ∈ α ∧ ∀ β ∈ α, succ β ∈ α`. -/
def IsLimitOrd (α : V) : Prop :=
  Ord α ∧ (∅ : V) ∈ α ∧ ∀ β, β ∈ α → succ β ∈ α

/- `Bk.omega_zero_or_succ` is already available from the imported base. -/

private def swapTop2 : {ι : Type} → Option (Option ι) → Option (Option ι)
  | _, none => some none
  | _, some none => none
  | _, some (some i) => some (some i)

private def Formula.rel2 : {ι : Type} → Formula ι → Formula (Option ι)
  | _, .mem a b => .mem (some a) (some b)
  | _, .eq a b => .eq (some a) (some b)
  | _, .neg φ => .neg φ.rel2
  | _, .and φ ψ => .and φ.rel2 ψ.rel2
  | _, .all φ => .all (.imp (.mem none (some none)) (φ.rel2.ren swapTop2))

private theorem sat_ren2 {M : V} {α β : Type} (φ : Formula α)
    (f : α → β) (v : β → V) :
    (φ.ren f).sat M v ↔ φ.sat M (v ∘ f) := by
  induction φ generalizing β with
  | mem _ _ => rfl
  | eq _ _ => rfl
  | neg φ ih => exact not_congr (ih f v)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ f v) (ih₂ f v)
  | all φ ih =>
    simp only [Formula.ren, Formula.sat]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    have heq : extendEnv v x ∘ Option.map f = extendEnv (v ∘ f) x := by
      funext a; cases a <;> rfl
    exact (ih (Option.map f) (extendEnv v x)).trans (by rw [heq])

private theorem Formula.sat_rel2 {M N : V} (hM : TransSet M) (hMN : M ∈ N) (hN : TransSet N) :
    ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
      (φ.rel2.sat N (extendEnv v M) ↔ φ.sat M v)
  | _, .mem _ _, _, _ => Iff.rfl
  | _, .eq _ _, _, _ => Iff.rfl
  | _, .neg φ, v, hv => not_congr (Formula.sat_rel2 hM hMN hN φ v hv)
  | _, .and φ ψ, v, hv =>
      and_congr (Formula.sat_rel2 hM hMN hN φ v hv) (Formula.sat_rel2 hM hMN hN ψ v hv)
  | _, .all φ, v, hv => by
      simp only [Formula.rel2, Formula.sat, Formula.sat_imp]
      constructor
      · intro h x hxM
        have hxN : x ∈ N := hN M hMN x hxM
        have h1 := (sat_ren2 (M := N) φ.rel2 swapTop2 (extendEnv (extendEnv v M) x)).mp (h x hxN hxM)
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq] at h1
        exact (Formula.sat_rel2 hM hMN hN φ (extendEnv v x) (fun | none => hxM | some i => hv i)).mp h1
      · intro h x _ hxM
        refine (sat_ren2 (M := N) φ.rel2 swapTop2 (extendEnv (extendEnv v M) x)).mpr ?_
        have heq : (extendEnv (extendEnv v M) x ∘ swapTop2) = extendEnv (extendEnv v x) M := by
          funext a; cases a with
          | none => rfl
          | some b => cases b with | none => rfl | some _ => rfl
        rw [heq]
        exact (Formula.sat_rel2 hM hMN hN φ (extendEnv v x) (fun | none => hxM | some i => hv i)).mpr (h x hxM)

private theorem UP_emb2_dt {p : V → V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more.more (fun M i => p M i.1.2 i.2))
    {M N j x y : V} (hM : IsVModel M) (hN : IsVModel N) (ej : ElemEmb M N j)
    (hx : x ∈ M) (hy : y ∈ M) :
    p M x y ↔ p N (app j x) (app j y) := by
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
  have hiM : InM M (Γ := (Ctx.nil V).more.more) (((), x), y) :=
    ((InM.nil M ()).more hx).more hy
  have hiN : InM N (Γ := (Ctx.nil V).more.more) (((), app j x), app j y) :=
    ((InM.nil N ()).more (ej.1.app hx)).more (ej.1.app hy)
  have h1 := hφ M hM (((), x), y) hiM
  have h2 := hφ N hN (((), app j x), app j y) hiN
  have hvM : ∀ k, v (((), x), y) k ∈ M := fun k => match k with | ⟨0, _⟩ => hx | ⟨1, _⟩ => hy
  have h3 := ej.2 φ (v (((), x), y)) hvM
  have hfun : (fun k => app j (v (((), x), y) k)) = v (((), app j x), app j y) := by
    funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hfun] at h3
  exact h1.symm.trans (h3.trans h2)

/-- Restrict an elementary self-embedding `r : vRank H ≺ vRank H` fixing `lam ∈ H`
to an elementary self-embedding of `vRank lam`. -/
private theorem elementary_restrict_fixed_rank {H r lam : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (olam : Ord lam) (hlamH : lam ∈ H) (hfix : app r lam = lam) :
    let r' := graph (vRank lam) (app r)
    Elementary (vRank lam) r' ∧ (∀ x, x ∈ vRank lam → app r' x = app r x) := by
  intro r'
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hM : TransSet (vRank H) := trans_vRank cH.ord
  have hlamM : lam ∈ vRank H := ord_mem_vRank cH.ord hlamH
  have hVlamM : vRank lam ∈ vRank H := vRank_mem_vRank cH.ord hlamH
  have hr_Vlam : app r (vRank lam) = vRank lam := by
    have h1 := (UP_emb2_dt (UP.isVRankM UT.last.old .last) hMH hMH er.toElemEmb hlamM hVlamM).mp
      ((isVRankM_iff hMH olam hlamM hVlamM).mpr rfl)
    rw [hfix] at h1
    exact (isVRankM_iff hMH olam (hfix ▸ er.1.app hlamM) (er.1.app hVlamM)).mp h1
  have hr'_fun : IsFun r' (vRank lam) (vRank lam) := by
    refine isFun_graph (by definable) fun x hx => ?_
    have hxM : x ∈ vRank H := hM _ hVlamM x hx
    have hmem : app r x ∈ app r (vRank lam) := (er.toElemEmb.preserves hxM hVlamM).mp hx
    rwa [hr_Vlam] at hmem
  have happ : ∀ x, x ∈ vRank lam → app r' x = app r x :=
    fun _ hx => app_graph (by definable) hx
  have helem : ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ vRank lam) →
      (φ.sat (vRank lam) v ↔ φ.sat (vRank lam) (fun i => app r' (v i))) := by
    intro ι φ v hv
    have hL := Formula.sat_rel2 (trans_vRank olam) hVlamM hM φ v hv
    have hv' : ∀ i, app r' (v i) ∈ vRank lam := fun i => hr'_fun.app (hv i)
    have hR := Formula.sat_rel2 (trans_vRank olam) hVlamM hM φ (fun i => app r' (v i)) hv'
    have hvM : ∀ i, extendEnv v (vRank lam) i ∈ vRank H := fun
      | none => hVlamM
      | some i => hM _ hVlamM _ (hv i)
    have hmid := er.2 φ.rel2 (extendEnv v (vRank lam)) hvM
    have heq : (fun i => app r (extendEnv v (vRank lam) i)) =
        extendEnv (fun i => app r' (v i)) (vRank lam) := by
      funext i; cases i with
      | none => exact hr_Vlam
      | some j => exact (happ (v j) (hv j)).symm
    rw [heq] at hmid
    exact hL.symm.trans (hmid.trans hR)
  exact ⟨⟨hr'_fun, helem⟩, happ⟩

/-- `r : vRank H ≺ vRank H` fixes `∅`. -/
private theorem elementary_fixes_empty {H r : V} (cH : ClosedRank H) (er : Elementary (vRank H) r) :
    app r ∅ = ∅ := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  exact (UP.emb1 (C := IsVModel) (p := fun _ x => x = ∅)
    (UP.isEmpty (fun _ hM => IsVModel.trans hM) .last) hMH hMH er.toElemEmb h0M).mp rfl

/-- `r : vRank H ≺ vRank H` preserves `succ` on `H`. -/
private theorem elementary_maps_succ {H r x : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hxH : x ∈ H) :
    app r (succ x) = succ (app r x) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hxM : x ∈ vRank H := ord_mem_vRank cH.ord hxH
  have hsxM : succ x ∈ vRank H := ord_mem_vRank cH.ord (cH.limit x hxH)
  exact (UP_emb2_dt (p := fun _ a b => b = succ a)
    (UP.isSucc (fun _ hM => IsVModel.trans hM) UT.last.old .last)
    hMH hMH er.toElemEmb hxM hsxM).mp rfl

/-- `r : vRank H ≺ vRank H` fixes every `n ∈ omega V`. -/
private theorem elementary_fixes_nat {H r : V} (cH : ClosedRank H) (er : Elementary (vRank H) r) :
    ∀ n, n ∈ omega V → app r n = n :=
  omega_induction (fun n => app r n = n) (by definable)
    (elementary_fixes_empty cH er)
    (fun n hn ih => by
      rw [elementary_maps_succ cH er (cH.ord.mem_trans cH.omega_mem hn), ih])

/-- `r : vRank H ≺ vRank H` fixes `omega V`. -/
private theorem elementary_fixes_omega {H r : V} (cH : ClosedRank H) (er : Elementary (vRank H) r) :
    app r (omega V) = omega V := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hωM : omega V ∈ vRank H := ord_mem_vRank cH.ord cH.omega_mem
  exact (UP.emb1 (C := IsVModel) (p := fun _ x => x = omega V)
    (UP.isOmega (fun _ hM => IsVModel.trans hM) .last) hMH hMH er.toElemEmb hωM).mp rfl

/-- Helper: `mem` of ordered pair inside `graph A f`. -/
private theorem mem_of_mem_graph {A : V} {f : V → V} (df : T₁ f) {z : V}
    (hz : z ∈ graph A f) :
    ∃ x, x ∈ A ∧ z = op x (f x) := by
  obtain ⟨x, hxA, hz_eq⟩ := (mem_graph df).mp hz
  exact ⟨x, hxA, hz_eq⟩

/-! ## Section 2: Theorem 1 — `r₀` Fixes `kRank κ κ` and `ketonenSup κ` -/

/-- **Key Lemma (`oneExtendible_r0_fixes_ketonenSup`)**:
For **any** 1-extendible witness `(κ, H, p)` and **any** elementary self-embedding
`r₀ : vRank H ≺ vRank H` with `app r₀ κ = κ`, `r₀` fixes **both** `kRank κ κ` and
`ketonenSup κ`! -/
theorem oneExtendible_r0_fixes_ketonenSup {κ H p r₀ : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (er₀ : Elementary (vRank H) r₀) (hfixκ : app r₀ κ = κ) :
    app r₀ (kRank κ κ) = kRank κ κ ∧ app r₀ (ketonenSup κ) = ketonenSup κ := by
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
  have hwf : WFOn (KW κ κ) (KRel κ κ) := cκ.thin.kwf oκ
  have hcl := vRank_limit_closed oH cH.omega_mem cH.limit
  have hM : TransSet (vRank H) := trans_vRank oH
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hKSM : ketonenSup κ ∈ vRank H := ord_mem_vRank oH hKSH
  have hKWκM : KW κ κ ∈ vRank H := hcl.2.2.2.2 (hcl.2.2.2.1 (hcl.2.2.2.1 hκM)) (KW_sub κ κ)
  have hrk_fun : IsFun (kRank κ κ) (KW κ κ) (ketonenSup κ) := by
    have hrk_H : IsFun (kRank κ κ) (KW κ κ) H := Thin.bound cκ.thin oκ cH.thin oH hκH
    exact ⟨hrk_H.1, fun E hE => hmemKS E hE⟩
  have hrkM : kRank κ κ ∈ vRank H :=
    hM _ (vRank_limit_funcs oH cH.omega_mem cH.limit hKWκM hKSM) (kRank κ κ) (mem_funcs.mpr hrk_fun)
  have hKW_fix : app r₀ (KW κ κ) = KW κ κ := by
    have h1 := (UP.emb3 (UP.isKWM_v UT.last.old.old UT.last.old .last)
      hMH hMH er₀.toElemEmb hκM hκM hKWκM).mp
      ((isKWM_v_iff hM hκM hκM (hcl.2.2.2.1 hκM) (hcl.2.2.2.1 (hcl.2.2.2.1 hκM))
        (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM)
        (hcl.2.2.2.1 (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM))
        (vRank_limit_funcs oH cH.omega_mem cH.limit (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM) hκM)
        hKWκM).mpr rfl)
    rw [hfixκ] at h1
    exact (isKWM_v_iff hM hκM hκM (hcl.2.2.2.1 hκM) (hcl.2.2.2.1 (hcl.2.2.2.1 hκM))
      (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM)
      (hcl.2.2.2.1 (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM))
      (vRank_limit_funcs oH cH.omega_mem cH.limit (vRank_limit_funcs oH cH.omega_mem cH.limit hκM hκM) hκM)
      (er₀.1.app hKWκM)).mp h1
  have hcert_src : IsPartialKRankM (vRank H) κ κ (KW κ κ) (kRank κ κ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z _ hz
      have hz' : z ∈ graph (KW κ κ) (app (kRank κ κ)) := hrk_fun.1 ▸ hz
      obtain ⟨E, hEK, rfl⟩ := mem_of_mem_graph (by definable) hz'
      have hβKS : app (kRank κ κ) E ∈ ketonenSup κ := hmemKS E hEK
      have hβ_ord : Ord (app (kRank κ κ) E) := oKS.mem hβKS
      have hβM : app (kRank κ κ) E ∈ vRank H := hM _ hKSM _ hβKS
      exact ⟨E, hM _ hKWκM E hEK, hEK, app (kRank κ κ) E, hβM, (isOrdM_iff hM hβM).mpr hβ_ord, rfl⟩
    · intro E _ β₁ _ β₂ _ h1 h2
      exact (hrk_fun.op_mem.mp h1).2.trans (hrk_fun.op_mem.mp h2).2.symm
    · intro E _ β _ hEβ C _ hCK hCE
      exact ⟨app (kRank κ κ) C, hM _ hKSM _ (hmemKS C hCK), hrk_fun.op_mem.mpr ⟨hCK, rfl⟩⟩
    · intro E _ β _ hEβ α _
      have hEkw := (hrk_fun.op_mem.mp hEβ).1
      have hβ_eq : β = app (kRank κ κ) E := (hrk_fun.op_mem.mp hEβ).2
      rw [hβ_eq]; unfold kRank
      rw [hwf.rank_mem_iff (KRel_def κ κ) hEkw]
      constructor
      · rintro ⟨C, hCK, hCE, hαC⟩
        exact ⟨C, hM _ hKWκM C hCK, hCK,
          (isKRelM_iff cH hκH (ultra_of_mem_KW hEkw) (hM _ hKWκM C hCK) (hM _ hKWκM E hEkw)).mpr hCE,
          app (kRank κ κ) C, hM _ hKSM _ (hmemKS C hCK),
          hrk_fun.op_mem.mpr ⟨hCK, rfl⟩, hαC⟩
      · rintro ⟨C, _, hCK, hCE, γ, _, hCγ, hαγ⟩
        have hγ_eq : γ = app (kRank κ κ) C := (hrk_fun.op_mem.mp hCγ).2
        exact ⟨C, hCK, (isKRelM_iff cH hκH (ultra_of_mem_KW hEkw) (hM _ hKWκM C hCK) (hM _ hKWκM E hEkw)).mp hCE,
          hγ_eq ▸ hαγ⟩
  have hcert_img : IsPartialKRankM (vRank H) κ κ (KW κ κ) (app r₀ (kRank κ κ)) := by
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
    obtain ⟨φ, hφ⟩ := (UP.isPartialKRankM UT.last.old.old.old UT.last.old.old UT.last.old .last).compile hn
    have hiM : InM (vRank H) (Γ := (Ctx.nil V).more.more.more.more) (((((), κ), κ), KW κ κ), kRank κ κ) :=
      ((((InM.nil _ ()).more hκM).more hκM).more hKWκM).more hrkM
    have hiN : InM (vRank H) (Γ := (Ctx.nil V).more.more.more.more)
        (((((), app r₀ κ), app r₀ κ), app r₀ (KW κ κ)), app r₀ (kRank κ κ)) :=
      ((((InM.nil _ ()).more (er₀.1.app hκM)).more (er₀.1.app hκM)).more (er₀.1.app hKWκM)).more (er₀.1.app hrkM)
    have hvM : ∀ k, v (((((), κ), κ), KW κ κ), kRank κ κ) k ∈ vRank H := fun k => match k with
      | ⟨0, _⟩ => hκM | ⟨1, _⟩ => hκM | ⟨2, _⟩ => hKWκM | ⟨3, _⟩ => hrkM
    have h3 := er₀.2 φ (v (((((), κ), κ), KW κ κ), kRank κ κ)) hvM
    have hfun : (fun k => app r₀ (v (((((), κ), κ), KW κ κ), kRank κ κ) k)) =
        v (((((), app r₀ κ), app r₀ κ), app r₀ (KW κ κ)), app r₀ (kRank κ κ)) := by
      funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    rw [hfun] at h3
    have h := ((hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))).mp hcert_src
    rwa [hfixκ, hKW_fix] at h
  have huniq : ∀ E, E ∈ KW κ κ → ∀ β, op E β ∈ app r₀ (kRank κ κ) → β = app (kRank κ κ) E :=
    hwf.induction (fun E => ∀ β, op E β ∈ app r₀ (kRank κ κ) → β = app (kRank κ κ) E) (by definable) (by
      intro E hEK ih β hEβ
      have hg'M := er₀.1.app hrkM
      have hEM := hM _ hKWκM E hEK
      have hβM : β ∈ vRank H := by
        obtain ⟨_, _, _, β', hβ'M, _, heq⟩ := hcert_img.1 _ (hM _ hg'M _ hEβ) hEβ
        exact (op_inj heq).2 ▸ hβ'M
      apply ext; intro α
      unfold kRank
      rw [hwf.rank_mem_iff (KRel_def κ κ) hEK]
      constructor
      · intro hα
        have hαM := hM _ hβM α hα
        obtain ⟨C, hCM, hCK, hCE, γ, _, hCγ, hαγ⟩ := (hcert_img.2.2.2 E hEM β hβM hEβ α hαM).mp hα
        have hCE' := (isKRelM_iff cH hκH (ultra_of_mem_KW hEK) hCM hEM).mp hCE
        exact ⟨C, hCK, hCE', (ih C hCK hCE' γ hCγ) ▸ hαγ⟩
      · rintro ⟨C, hCK, hCE, hαC⟩
        have hCM := hM _ hKWκM C hCK
        have hCE' := (isKRelM_iff cH hκH (ultra_of_mem_KW hEK) hCM hEM).mpr hCE
        obtain ⟨γ, hγM, hCγ⟩ := hcert_img.2.2.1 E hEM β hβM hEβ C hCM hCK hCE'
        have hγ_eq := ih C hCK hCE γ hCγ
        have hαM : α ∈ vRank H := by
          rcases hαC with rfl | hα'
          · exact hγ_eq ▸ hγM
          · exact hM _ hγM α (hγ_eq.symm ▸ hα')
        exact (hcert_img.2.2.2 E hEM β hβM hEβ α hαM).mpr ⟨C, hCM, hCK, hCE', γ, hγM, hCγ, hγ_eq.symm ▸ hαC⟩)
  have hrk_fix : app r₀ (kRank κ κ) = kRank κ κ := by
    apply ext; intro z
    constructor
    · intro hz
      obtain ⟨E, hEM, hEK, β, hβM, _, rfl⟩ := hcert_img.1 z (hM _ (er₀.1.app hrkM) z hz) hz
      have hβ_eq := huniq E hEK β hz
      rw [hβ_eq]
      exact hrk_fun.op_mem.mpr ⟨hEK, rfl⟩
    · intro hz
      have hz' : z ∈ graph (KW κ κ) (app (kRank κ κ)) := hrk_fun.1 ▸ hz
      obtain ⟨E, hEK, rfl⟩ := mem_of_mem_graph (by definable) hz'
      have hdom_img : ∀ E', E' ∈ KW κ κ → ∃ β', op E' β' ∈ app r₀ (kRank κ κ) := by
        let pDom : V → V → V → Prop := fun M K g =>
          ∀ E', E' ∈ K → ∃ β', β' ∈ M ∧ op E' β' ∈ g
        have dpDom : UP IsVModel (Ctx.nil V).more.more (fun M i => pDom M i.1.2 i.2) :=
          UP.ball (fun _ hM => hM.trans) UT.last.old
            (UP.ex (UP.opMem (fun _ hM => hM.trans) UT.last.old .last (UT.last.old.old)))
        have hsrc : pDom (vRank H) (KW κ κ) (kRank κ κ) := fun E' hE' =>
          ⟨app (kRank κ κ) E', hM _ hKSM _ (hmemKS E' hE'), hrk_fun.op_mem.mpr ⟨hE', rfl⟩⟩
        have himg := (UP_emb2_dt dpDom hMH hMH er₀.toElemEmb hKWκM hrkM).mp hsrc
        rw [hKW_fix] at himg
        intro E' hE'
        obtain ⟨β', _, hβ'⟩ := himg E' hE'
        exact ⟨β', hβ'⟩
      obtain ⟨β', hEβ'⟩ := hdom_img E hEK
      have hβ'_eq := huniq E hEK β' hEβ'
      rwa [← hβ'_eq]
  have hsurj_pred : ∀ W, W ∈ KW κ κ → ∀ y, y ∈ app (kRank κ κ) W →
      ∃ D, D ∈ KW κ κ ∧ app (kRank κ κ) D = y :=
    hwf.induction (fun W => ∀ y, y ∈ app (kRank κ κ) W →
      ∃ D, D ∈ KW κ κ ∧ app (kRank κ κ) D = y) (by definable) (by
        intro W hW ih y hy
        obtain ⟨D, hD, hDW, rfl | hyD⟩ := (hwf.rank_mem_iff (KRel_def κ κ) hW).mp hy
        · exact ⟨D, hD, rfl⟩
        · exact ih D hD hDW y hyD)
  have hrange : ∀ α, α ∈ ketonenSup κ ↔ ∃ W, W ∈ KW κ κ ∧ op W α ∈ kRank κ κ := by
    intro α
    constructor
    · intro hα
      obtain ⟨s, hs, hαs⟩ := mem_un.mp hα
      obtain ⟨W, hW, rfl⟩ := (mem_repl (by definable)).mp hs
      rcases mem_succ.mp hαs with hlt | rfl
      · obtain ⟨D, hD, hD_eq⟩ := hsurj_pred W hW α hlt
        exact ⟨D, hD, hrk_fun.op_mem.mpr ⟨hD, hD_eq.symm⟩⟩
      · exact ⟨W, hW, hrk_fun.op_mem.mpr ⟨hW, rfl⟩⟩
    · rintro ⟨W, hW, hWα⟩
      have hα_eq : α = app (kRank κ κ) W := (hrk_fun.op_mem.mp hWα).2
      rw [hα_eq]; exact hmemKS W hW
  have hKS_fix : app r₀ (ketonenSup κ) = ketonenSup κ := by
    let pRan : V → V → V → Prop := fun M g s =>
      (∀ α, α ∈ s → ∃ W, W ∈ M ∧ op W α ∈ g) ∧
      (∀ α, α ∈ M → (∃ W, W ∈ M ∧ op W α ∈ g) → α ∈ s)
    have dpRan : UP IsVModel (Ctx.nil V).more.more (fun M i => pRan M i.1.2 i.2) :=
      .and
        (UP.ball (fun _ hM => hM.trans) .last
          (UP.ex (UP.opMem (fun _ hM => hM.trans) .last UT.last.old UT.last.old.old.old)))
        (UP.all (UP.imp
          (UP.ex (UP.opMem (fun _ hM => hM.trans) .last UT.last.old UT.last.old.old.old))
          (UP.mem .last UT.last.old)))
    have hsrc : pRan (vRank H) (kRank κ κ) (ketonenSup κ) := by
      refine ⟨fun α hα => ?_, fun α _ ⟨W, _, hWα⟩ => ?_⟩
      · obtain ⟨W, hW, hWα⟩ := (hrange α).mp hα
        exact ⟨W, hM _ hKWκM W hW, hWα⟩
      · exact (hrange α).mpr ⟨W, (hrk_fun.op_mem.mp hWα).1, hWα⟩
    have himg := (UP_emb2_dt dpRan hMH hMH er₀.toElemEmb hrkM hKSM).mp hsrc
    rw [hrk_fix] at himg
    apply ext; intro α
    constructor
    · intro hα
      obtain ⟨W, _, hWα⟩ := himg.1 α hα
      exact (hrange α).mpr ⟨W, (hrk_fun.op_mem.mp hWα).1, hWα⟩
    · intro hα
      obtain ⟨W, hW, hWα⟩ := (hrange α).mp hα
      exact himg.2 α (hM _ hKSM α hα) ⟨W, hM _ hKWκM W hW, hWα⟩
  exact ⟨hrk_fix, hKS_fix⟩

/-- **Theorem 1 (`extendible_intI3_r0_fixes_ketonenSup`)**:
Under `ChoicelessExtendible κ + IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`),
for every ordinal `β`, there exist `H > β` (`ClosedRank H`, `ketonenSup κ ∈ H`),
`r₀ : vRank H ≺ vRank H`, `c₀ ∈ κ`, and `γ ∈ (κ, ketonenSup κ)` such that:
- `app r₀ κ = κ` and **`app r₀ (ketonenSup κ) = ketonenSup κ`**,
- `CriticalAt r₀ c₀ ∧ c₀ ∈ κ`,
- `γ ∈ app r₀ γ ∧ ∀ α, κ ∈ α → α ∈ γ → app r₀ α = α`,
- **Lower Tower**: `∀ n : Nat, Ord (iterApp r₀ n c₀) ∧ iterApp r₀ n c₀ ∈ κ ∧ iterApp r₀ n c₀ ∈ iterApp r₀ (n + 1) c₀`,
- **Upper Tower**: `∀ n : Nat, Ord (iterApp r₀ n γ) ∧ κ ∈ iterApp r₀ n γ ∧ iterApp r₀ n γ ∈ ketonenSup κ ∧ iterApp r₀ n γ ∈ H ∧ iterApp r₀ n γ ∈ iterApp r₀ (n + 1) γ`. -/
theorem extendible_intI3_r0_fixes_ketonenSup {κ q c β : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (oβ : Ord β) :
    ∃ H r₀ c₀ γ,
      ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
      Elementary (vRank H) r₀ ∧
      app r₀ κ = κ ∧
      app r₀ (kRank κ κ) = kRank κ κ ∧
      app r₀ (ketonenSup κ) = ketonenSup κ ∧
      CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
      κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
      (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) ∧
      (∀ n : Nat, Ord (iterApp r₀ n c₀) ∧ iterApp r₀ n c₀ ∈ κ ∧
        iterApp r₀ n c₀ ∈ iterApp r₀ (n + 1) c₀) ∧
      (∀ n : Nat, Ord (iterApp r₀ n γ) ∧ κ ∈ iterApp r₀ n γ ∧
        iterApp r₀ n γ ∈ ketonenSup κ ∧ iterApp r₀ n γ ∈ H ∧
        iterApp r₀ n γ ∈ iterApp r₀ (n + 1) γ) := by
  obtain ⟨H, p₁, t₀, c₀, γ, oH, cH, hβH, hKSH, ep₁, cp₁, _, er₀, hfixκ, cr₀, hc₀κ,
    _, hκγ, _, hγKS, hγH, hγlt, hγfirst⟩ :=
    extendible_intI3_unconditional_second_crit_above_kappa he hq cqc hcκ oβ
  let r₀ := app p₁ t₀
  obtain ⟨hrk_fix, hKS_fix⟩ := oneExtendible_r0_fixes_ketonenSup he.1 oH ep₁ cp₁ er₀ hfixκ
  have hκH : κ ∈ H := (OneExtendible.props he.1 oH ep₁ cp₁).2.1
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hKSM : ketonenSup κ ∈ vRank H := ord_mem_vRank oH hKSH
  have hc₀_lt : c₀ ∈ app r₀ c₀ := by
    have hc₀H : c₀ ∈ H := oH.mem_trans hκH hc₀κ
    rcases ((er₀.vRank_props cH).1 c₀ hc₀H).2 with heq | hlt
    · exact (cr₀.2.1 heq.symm).elim
    · exact hlt
  have hlower : ∀ n : Nat, Ord (iterApp r₀ n c₀) ∧ iterApp r₀ n c₀ ∈ κ ∧
      iterApp r₀ n c₀ ∈ iterApp r₀ (n + 1) c₀ := by
    intro n
    induction n with
    | zero => exact ⟨cr₀.1, hc₀κ, hc₀_lt⟩
    | succ n ih =>
      obtain ⟨_, hnκ, hstep⟩ := ih
      have hnH : iterApp r₀ n c₀ ∈ H := oH.mem_trans hκH hnκ
      have hnM : iterApp r₀ n c₀ ∈ vRank H := ord_mem_vRank oH hnH
      have h1κ : iterApp r₀ (n + 1) c₀ ∈ κ := by
        have := (er₀.toElemEmb.preserves hnM hκM).mp hnκ
        rwa [hfixκ] at this
      have hsH : iterApp r₀ (n + 1) c₀ ∈ H := oH.mem_trans hκH h1κ
      have hsM : iterApp r₀ (n + 1) c₀ ∈ vRank H := ord_mem_vRank oH hsH
      have on1 : Ord (iterApp r₀ (n + 1) c₀) := oH.mem hsH
      have hstep1 : iterApp r₀ (n + 1) c₀ ∈ iterApp r₀ (n + 2) c₀ :=
        (er₀.toElemEmb.preserves hnM hsM).mp hstep
      exact ⟨on1, h1κ, hstep1⟩
  have hupper : ∀ n : Nat, Ord (iterApp r₀ n γ) ∧ κ ∈ iterApp r₀ n γ ∧
      iterApp r₀ n γ ∈ ketonenSup κ ∧ iterApp r₀ n γ ∈ H ∧
      iterApp r₀ n γ ∈ iterApp r₀ (n + 1) γ := by
    intro n
    induction n with
    | zero => exact ⟨oH.mem hγH, hκγ, hγKS, hγH, hγlt⟩
    | succ n ih =>
      obtain ⟨_, hκn, hnKS, hnH, hstep⟩ := ih
      have hnM : iterApp r₀ n γ ∈ vRank H := ord_mem_vRank oH hnH
      have hκ1 : κ ∈ iterApp r₀ (n + 1) γ := by
        have := (er₀.toElemEmb.preserves hκM hnM).mp hκn
        rwa [hfixκ] at this
      have h1KS : iterApp r₀ (n + 1) γ ∈ ketonenSup κ := by
        have := (er₀.toElemEmb.preserves hnM hKSM).mp hnKS
        rwa [hKS_fix] at this
      have h1H : iterApp r₀ (n + 1) γ ∈ H := oH.mem_trans hKSH h1KS
      have hsM : iterApp r₀ (n + 1) γ ∈ vRank H := ord_mem_vRank oH h1H
      have on1 : Ord (iterApp r₀ (n + 1) γ) := oH.mem h1H
      have hstep1 : iterApp r₀ (n + 1) γ ∈ iterApp r₀ (n + 2) γ :=
        (er₀.toElemEmb.preserves hnM hsM).mp hstep
      exact ⟨on1, hκ1, h1KS, h1H, hstep1⟩
  exact ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, hrk_fix, hKS_fix, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, hγfirst, hlower, hupper⟩

/-! ## Section 3: Theorem 2 — Two Disjoint `r₀`-Fixed Limit Ordinals `(λ₀, λ₁)` -/

/-- General pure-`ZF` construction of the `ω`-tower supremum `λ := ⋃_{n∈ω} r₀^n(a)`
inside `vRank H` for any ordinal `a ∈ B` with `app r₀ B = B`, `B ∈ H`, and `a ∈ app r₀ a`. -/
private theorem omegaTower_sup_props {H r₀ a B : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (oB : Ord B) (hBH : B ∈ H) (hfixB : app r₀ B = B)
    (haB : a ∈ B) (ha_lt : a ∈ app r₀ a) :
    let seq := omegaRec a (app r₀)
    let lam := un (repl (omega V) (app seq))
    Ord lam ∧ IsLimitOrd lam ∧ a ∈ lam ∧ lam ⊆ B ∧ lam ∈ H ∧
    (∀ n, n ∈ omega V → Ord (app seq n) ∧ app seq n ∈ B ∧ app seq n ∈ app seq (succ n) ∧
      app r₀ (app seq n) = app seq (succ n)) ∧
    app r₀ lam = lam ∧
    (∀ α, a ⊆ α → α ∈ lam → α ∈ app r₀ α) := by
  intro seq lam
  have oH : Ord H := cH.ord
  have hM : TransSet (vRank H) := trans_vRank oH
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hBM : B ∈ vRank H := ord_mem_vRank oH hBH
  have hωM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hr₀_df : T₁ (app r₀) := by definable
  have hseq_zero : app seq ∅ = a := omegaRec_zero hr₀_df
  have hseq_succ : ∀ n, n ∈ omega V → app seq (succ n) = app r₀ (app seq n) :=
    fun n hn => omegaRec_succ hr₀_df hn
  have hseq_props : ∀ n, n ∈ omega V →
      Ord (app seq n) ∧ app seq n ∈ B ∧ app seq n ∈ app seq (succ n) ∧
      app r₀ (app seq n) = app seq (succ n) :=
    omega_induction
      (fun n => Ord (app seq n) ∧ app seq n ∈ B ∧ app seq n ∈ app seq (succ n) ∧
        app r₀ (app seq n) = app seq (succ n))
      (by definable)
      (by
        rw [hseq_zero, hseq_succ ∅ empty_mem_omega, hseq_zero]
        exact ⟨oB.mem haB, haB, ha_lt, rfl⟩)
      (fun n hn ih => by
        obtain ⟨_, hnB, hstep, _⟩ := ih
        have hnH : app seq n ∈ H := oH.mem_trans hBH hnB
        have hnM : app seq n ∈ vRank H := ord_mem_vRank oH hnH
        have hsn_eq : app seq (succ n) = app r₀ (app seq n) := hseq_succ n hn
        have hsnB : app seq (succ n) ∈ B := by
          rw [hsn_eq]
          have := (er₀.toElemEmb.preserves hnM hBM).mp hnB
          rwa [hfixB] at this
        have hsnH : app seq (succ n) ∈ H := oH.mem_trans hBH hsnB
        have hsnM : app seq (succ n) ∈ vRank H := ord_mem_vRank oH hsnH
        have osn : Ord (app seq (succ n)) := oB.mem hsnB
        have hssn_eq : app seq (succ (succ n)) = app r₀ (app seq (succ n)) :=
          hseq_succ (succ n) ((omega_least V).1.2 n hn)
        have hstep1 : app seq (succ n) ∈ app seq (succ (succ n)) := by
          rw [hssn_eq]
          have h := (er₀.toElemEmb.preserves hnM hsnM).mp hstep
          rwa [← hsn_eq] at h
        exact ⟨osn, hsnB, hstep1, hssn_eq.symm⟩)
  have oLam : Ord lam := by
    constructor
    · intro x hx y hy
      obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
      exact mem_un.mpr ⟨app seq n, hu, (hseq_props n hn).1.1 x hxu y hy⟩
    · intro x hx
      obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
      exact ((hseq_props n hn).1.mem hxu).1
  have hseq_mem_lam : ∀ n, n ∈ omega V → app seq n ∈ lam := fun n hn =>
    mem_un.mpr ⟨app seq (succ n),
      (mem_repl (by definable)).mpr ⟨succ n, (omega_least V).1.2 n hn, rfl⟩,
      (hseq_props n hn).2.2.1⟩
  have ha_mem_lam : a ∈ lam := hseq_zero ▸ hseq_mem_lam ∅ empty_mem_omega
  have hlam_sub_B : lam ⊆ B := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
    exact oB.1 _ (hseq_props n hn).2.1 x hxu
  have hlam_in_H : lam ∈ H := by
    rcases (oLam.subset_iff oB).mp hlam_sub_B with hlt | heq
    · exact oH.mem_trans hBH hlt
    · rwa [heq]
  have hlam_lim : IsLimitOrd lam := by
    refine ⟨oLam, ?_, ?_⟩
    · rcases (oB.mem haB).trichotomy ord_empty with h | h | h
      · exact (not_mem_empty _ h).elim
      · exact h ▸ ha_mem_lam
      · exact oLam.mem_trans ha_mem_lam h
    · intro β hβ
      obtain ⟨u, hu, hβu⟩ := mem_un.mp hβ
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
      have hsub : succ β ⊆ app seq n := by
        intro z hz
        rcases mem_succ.mp hz with hlt | rfl
        · exact (hseq_props n hn).1.1 β hβu z hlt
        · exact hβu
      exact oLam.subset_mem (oLam.mem hβ).succ (hseq_mem_lam n hn) hsub
  have hseq_fun : IsFun (graph (omega V) (app seq)) (omega V) B :=
    isFun_graph (by definable) (fun n hn => (hseq_props n hn).2.1)
  let seqG := graph (omega V) (app seq)
  have hseqM : seqG ∈ vRank H :=
    hM _ (vRank_limit_funcs oH cH.omega_mem cH.limit hωM hBM) seqG (mem_funcs.mpr hseq_fun)
  have hlamM : lam ∈ vRank H := ord_mem_vRank oH hlam_in_H
  have happ_seqG : ∀ n, n ∈ omega V → app seqG n = app seq n :=
    fun n hn => app_graph (by definable) hn
  have hfix_lam : app r₀ lam = lam := by
    let pSup : V → V → V → V → Prop := fun M ω f s =>
      (∀ α, α ∈ s → ∃ n, n ∈ ω ∧ ∃ y, y ∈ M ∧ op n y ∈ f ∧ α ∈ y) ∧
      (∀ α, α ∈ M → (∃ n, n ∈ ω ∧ ∃ y, y ∈ M ∧ op n y ∈ f ∧ α ∈ y) → α ∈ s)
    have dpSup : UP IsVModel (Ctx.nil V).more.more.more (fun M i => pSup M i.1.1.2 i.1.2 i.2) :=
      .and
        (UP.ball (fun _ hM => IsVModel.trans hM) .last
          (UP.bex (fun _ hM => IsVModel.trans hM) UT.last.old.old.old
            (UP.ex (.and (UP.opMem (fun _ hM => IsVModel.trans hM) UT.last.old .last UT.last.old.old.old.old)
                         (UP.mem UT.last.old.old .last)))))
        (UP.all (UP.imp
          (UP.bex (fun _ hM => IsVModel.trans hM) UT.last.old.old.old
            (UP.ex (.and (UP.opMem (fun _ hM => IsVModel.trans hM) UT.last.old .last UT.last.old.old.old.old)
                         (UP.mem UT.last.old.old .last))))
          (UP.mem .last UT.last.old)))
    have hsrc : pSup (vRank H) (omega V) seqG lam := by
      refine ⟨fun α hα => ?_, fun α _ ⟨n, hn, y, _, hny, hαy⟩ => ?_⟩
      · obtain ⟨y, hy, hαy⟩ := mem_un.mp hα
        obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hy
        have hyM : app seq n ∈ vRank H := hM _ hBM _ (hseq_props n hn).2.1
        exact ⟨n, hn, app seq n, hyM, hseq_fun.op_mem.mpr ⟨hn, (happ_seqG n hn).symm⟩, hαy⟩
      · have hy_eq : y = app seq n := (hseq_fun.op_mem.mp hny).2.trans (happ_seqG n hn)
        exact mem_un.mpr ⟨y, hy_eq ▸ (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, hαy⟩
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
    obtain ⟨φ, hφ⟩ := dpSup.compile hn
    have hiM : InM (vRank H) (Γ := (Ctx.nil V).more.more.more) ((((), omega V), seqG), lam) :=
      (((InM.nil _ ()).more hωM).more hseqM).more hlamM
    have hiN : InM (vRank H) (Γ := (Ctx.nil V).more.more.more)
        ((((), app r₀ (omega V)), app r₀ seqG), app r₀ lam) :=
      (((InM.nil _ ()).more (er₀.1.app hωM)).more (er₀.1.app hseqM)).more (er₀.1.app hlamM)
    have hvM : ∀ k, v ((((), omega V), seqG), lam) k ∈ vRank H := fun k => match k with
      | ⟨0, _⟩ => hωM | ⟨1, _⟩ => hseqM | ⟨2, _⟩ => hlamM
    have h3 := er₀.2 φ (v ((((), omega V), seqG), lam)) hvM
    have hfun : (fun k => app r₀ (v ((((), omega V), seqG), lam) k)) =
        v ((((), app r₀ (omega V)), app r₀ seqG), app r₀ lam) := by
      funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [hfun] at h3
    have himg := ((hφ _ hMH _ hiM).symm.trans (h3.trans (hφ _ hMH _ hiN))).mp hsrc
    rw [elementary_fixes_omega cH er₀] at himg
    have happ_seq_img : ∀ n, n ∈ omega V → ∀ y, y ∈ vRank H → op n y ∈ app r₀ seqG → y = app seq (succ n) := by
      intro n hn y hyM hny
      have h_op_src : op n (app seq n) ∈ seqG := hseq_fun.op_mem.mpr ⟨hn, (happ_seqG n hn).symm⟩
      have hnM : n ∈ vRank H := hM _ hωM n hn
      have hy0M : app seq n ∈ vRank H := hM _ hBM _ (hseq_props n hn).2.1
      have h_op_img : op (app r₀ n) (app r₀ (app seq n)) ∈ app r₀ seqG :=
        (UP.emb3 (p := fun _ a b c => op a b ∈ c)
          (UP.opMem (fun _ hM => hM.trans) UT.last.old.old UT.last.old .last)
          hMH hMH er₀.toElemEmb hnM hy0M hseqM).mp h_op_src
      rw [elementary_fixes_nat cH er₀ n hn, (hseq_props n hn).2.2.2] at h_op_img
      let pUniq : V → V → Prop := fun M f =>
        ∀ a, a ∈ M → ∀ b₁, b₁ ∈ M → ∀ b₂, b₂ ∈ M → op a b₁ ∈ f → op a b₂ ∈ f → b₁ = b₂
      have dpUniq : UP IsVModel (Ctx.nil V).more (fun M i => pUniq M i.2) :=
        UP.all (UP.all (UP.all (UP.imp
          (UP.opMem (fun _ hM => hM.trans) UT.last.old.old UT.last.old UT.last.old.old.old)
          (UP.imp
            (UP.opMem (fun _ hM => hM.trans) UT.last.old.old .last UT.last.old.old.old)
            (UP.eq UT.last.old .last)))))
      have hu := (UP.emb1 dpUniq hMH hMH er₀.toElemEmb hseqM).mp
        (fun a _ b₁ _ b₂ _ h1 h2 => (hseq_fun.op_mem.mp h1).2.trans (hseq_fun.op_mem.mp h2).2.symm)
      have hsnM : app seq (succ n) ∈ vRank H :=
        hM _ hBM _ (hseq_props (succ n) ((omega_least V).1.2 n hn)).2.1
      exact hu n hnM y hyM (app seq (succ n)) hsnM hny h_op_img
    apply ext; intro α
    constructor
    · intro hα
      obtain ⟨n, hn, y, hyM, hny, hαy⟩ := himg.1 α hα
      rw [happ_seq_img n hn y hyM hny] at hαy
      exact oLam.mem_trans (hseq_mem_lam (succ n) ((omega_least V).1.2 n hn)) hαy
    · intro hα
      have hαM := hM _ hlamM α hα
      obtain ⟨u, hu, hαu⟩ := mem_un.mp hα
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
      have hnM : n ∈ vRank H := hM _ hωM n hn
      have hy0M : app seq n ∈ vRank H := hM _ hBM _ (hseq_props n hn).2.1
      have h_op_img : op n (app seq (succ n)) ∈ app r₀ seqG := by
        have h := (UP.emb3 (p := fun _ a b c => op a b ∈ c)
          (UP.opMem (fun _ hM => hM.trans) UT.last.old.old UT.last.old .last)
          hMH hMH er₀.toElemEmb hnM hy0M hseqM).mp (hseq_fun.op_mem.mpr ⟨hn, (happ_seqG n hn).symm⟩)
        rwa [elementary_fixes_nat cH er₀ n hn, (hseq_props n hn).2.2.2] at h
      have hα_succ : α ∈ app seq (succ n) :=
        (hseq_props (succ n) ((omega_least V).1.2 n hn)).1.1 _ (hseq_props n hn).2.2.1 α hαu
      have hsnM : app seq (succ n) ∈ vRank H :=
        hM _ hBM _ (hseq_props (succ n) ((omega_least V).1.2 n hn)).2.1
      exact himg.2 α hαM ⟨n, hn, app seq (succ n), hsnM, h_op_img, hα_succ⟩
  have hmoved : ∀ α, a ⊆ α → α ∈ lam → α ∈ app r₀ α := by
    intro α haα hαlam
    have oα : Ord α := oLam.mem hαlam
    let S := sep (omega V) (fun n => α ∈ app seq n)
    have dS : D₁ (fun n => α ∈ app seq n) := by definable
    obtain ⟨u, hu, hαu⟩ := mem_un.mp hαlam
    obtain ⟨n₀, hn₀, rfl⟩ := (mem_repl (by definable)).mp hu
    have hS_ne : S ≠ ∅ := neEmpty_of_mem ((mem_sep dS).mpr ⟨hn₀, hαu⟩)
    obtain ⟨n, hnS, hn_min⟩ := ord_omega.minimal (fun _ h => ((mem_sep dS).mp h).1) hS_ne
    obtain ⟨hnω, hαn⟩ := (mem_sep dS).mp hnS
    rcases omega_zero_or_succ hnω with rfl | ⟨m, hmω, rfl⟩
    · rw [hseq_zero] at hαn
      exact (mem_not_self α (haα α hαn)).elim
    · have hm_not : α ∉ app seq m := fun h =>
        mem_not_self m (hn_min m ((mem_sep dS).mpr ⟨hmω, h⟩) m (self_mem_succ m))
      have hmM : app seq m ∈ vRank H := hM _ hBM _ (hseq_props m hmω).2.1
      have hαM : α ∈ vRank H := hM _ hlamM α hαlam
      have hr_m_sub : app seq (succ m) ⊆ app r₀ α := by
        rw [← (hseq_props m hmω).2.2.2]
        have hr_oα : Ord (app r₀ α) :=
          (UP.emb1 (C := IsVModel) (UP.ord (fun _ hM => IsVModel.trans hM) .last)
            hMH hMH er₀.toElemEmb hαM).mp oα
        rcases (hseq_props m hmω).1.trichotomy oα with hlt | heq | hgt
        · have := (er₀.toElemEmb.preserves hmM hαM).mp hlt
          exact fun z hz => hr_oα.1 _ this z hz
        · rw [heq]; exact fun _ hz => hz
        · exact (hm_not hgt).elim
      exact hr_m_sub α hαn
  exact ⟨oLam, hlam_lim, ha_mem_lam, hlam_sub_B, hlam_in_H, hseq_props, hfix_lam, hmoved⟩

/-- **Theorem 2 (`extendible_intI3_forces_two_disjoint_crit_sup_limits`)**:
Under `ChoicelessExtendible κ + IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`),
for every ordinal `β`, there exist `H > β` (`ClosedRank H`), `r₀ : vRank H ≺ vRank H`,
`c₀ ∈ κ`, `γ ∈ (κ, ketonenSup κ)` such that for the two pure-`ZF` `ω`-tower suprema:
- `λ₀ := un (repl (omega V) (app (omegaRec c₀ (app r₀))))`
- `λ₁ := un (repl (omega V) (app (omegaRec γ (app r₀))))`
we have:
- (a) `Ord λ₀ ∧ IsLimitOrd λ₀ ∧ λ₀ ⊆ κ ∧ λ₀ ∈ H ∧ c₀ ∈ λ₀ ∧ app r₀ λ₀ = λ₀`,
- (b) `Ord λ₁ ∧ IsLimitOrd λ₁ ∧ κ ∈ λ₁ ∧ λ₁ ⊆ ketonenSup κ ∧ λ₁ ∈ H ∧ λ₀ ∈ λ₁ ∧ γ ∈ λ₁ ∧ app r₀ λ₁ = λ₁`,
- (c) `r₀` restricts to nontrivial elementary self-embeddings of **both** `vRank λ₀` and `vRank λ₁`,
      AND moves **every** ordinal in `[γ, λ₁)` strictly upward (`∀ α, γ ⊆ α → α ∈ λ₁ → α ∈ app r₀ α`)! -/
theorem extendible_intI3_forces_two_disjoint_crit_sup_limits {κ q c β : V}
    (he : ChoicelessExtendible κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ)
    (oβ : Ord β) :
    ∃ H r₀ c₀ γ,
      ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
      Elementary (vRank H) r₀ ∧
      app r₀ κ = κ ∧ app r₀ (ketonenSup κ) = ketonenSup κ ∧
      CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
      κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
      let lam0 := un (repl (omega V) (app (omegaRec c₀ (app r₀))))
      let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
      Ord lam0 ∧ IsLimitOrd lam0 ∧ lam0 ⊆ κ ∧ lam0 ∈ H ∧ c₀ ∈ lam0 ∧ app r₀ lam0 = lam0 ∧
      Ord lam1 ∧ IsLimitOrd lam1 ∧ κ ∈ lam1 ∧ lam1 ⊆ ketonenSup κ ∧ lam1 ∈ H ∧ lam0 ∈ lam1 ∧
      γ ∈ lam1 ∧ app r₀ lam1 = lam1 ∧
      Elementary (vRank lam0) (graph (vRank lam0) (app r₀)) ∧
      CriticalAt (graph (vRank lam0) (app r₀)) c₀ ∧
      Elementary (vRank lam1) (graph (vRank lam1) (app r₀)) ∧
      app (graph (vRank lam1) (app r₀)) κ = κ ∧
      CriticalAt (graph (vRank lam1) (app r₀)) c₀ ∧
      γ ∈ app (graph (vRank lam1) (app r₀)) γ ∧
      (∀ α, γ ⊆ α → α ∈ lam1 → α ∈ app r₀ α) := by
  obtain ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, _, hKS_fix, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt, _, _, _⟩ :=
    extendible_intI3_r0_fixes_ketonenSup he hq cqc hcκ oβ
  have oH : Ord H := cH.ord
  have oκ : Ord κ := he.1
  have oKS : Ord (ketonenSup κ) := oH.mem hKSH
  have hκH : κ ∈ H := oH.subset_mem oκ hKSH (by
    have cκ := he.closedRank
    exact kappa_sub_ketonenSup oκ (cκ.thin.kwf oκ))
  have hc₀_lt : c₀ ∈ app r₀ c₀ := by
    have hc₀H : c₀ ∈ H := oH.mem_trans hκH hc₀κ
    rcases ((er₀.vRank_props cH).1 c₀ hc₀H).2 with heq | hlt
    · exact (cr₀.2.1 heq.symm).elim
    · exact hlt
  obtain ⟨olam0, hlim₀, hc₀lam0, hlam0κ, hlam0H, _, hfixlam0, _⟩ :=
    omegaTower_sup_props cH er₀ oκ hκH hfixκ hc₀κ hc₀_lt
  obtain ⟨olam1, hlim₁, hγlam1, hlam1KS, hlam1H, _, hfixlam1, hmoved₁⟩ :=
    omegaTower_sup_props cH er₀ oKS hKSH hKS_fix hγKS hγlt
  let lam0 := un (repl (omega V) (app (omegaRec c₀ (app r₀))))
  let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
  have hκlam1 : κ ∈ lam1 := olam1.mem_trans hγlam1 hκγ
  have hlam0lam1 : lam0 ∈ lam1 := olam1.subset_mem olam0 hκlam1 hlam0κ
  obtain ⟨er₀_l0, happ0⟩ := elementary_restrict_fixed_rank cH er₀ olam0 hlam0H hfixlam0
  obtain ⟨er₀_l1, happ1⟩ := elementary_restrict_fixed_rank cH er₀ olam1 hlam1H hfixlam1
  have hcrit0 : CriticalAt (graph (vRank lam0) (app r₀)) c₀ := by
    refine ⟨cr₀.1, ?_, fun x hx => ?_⟩
    · rw [happ0 c₀ (ord_mem_vRank olam0 hc₀lam0)]; exact cr₀.2.1
    · rw [happ0 x (ord_mem_vRank olam0 (olam0.mem_trans hc₀lam0 hx))]; exact cr₀.2.2 x hx
  have hκ_fix1 : app (graph (vRank lam1) (app r₀)) κ = κ := by
    rw [happ1 κ (ord_mem_vRank olam1 hκlam1)]; exact hfixκ
  have hcrit1 : CriticalAt (graph (vRank lam1) (app r₀)) c₀ := by
    have hc₀lam1 : c₀ ∈ lam1 := olam1.mem_trans hlam0lam1 hc₀lam0
    refine ⟨cr₀.1, ?_, fun x hx => ?_⟩
    · rw [happ1 c₀ (ord_mem_vRank olam1 hc₀lam1)]; exact cr₀.2.1
    · rw [happ1 x (ord_mem_vRank olam1 (olam1.mem_trans hc₀lam1 hx))]; exact cr₀.2.2 x hx
  have hγ_lt1 : γ ∈ app (graph (vRank lam1) (app r₀)) γ := by
    rw [happ1 γ (ord_mem_vRank olam1 hγlam1)]; exact hγlt
  exact ⟨H, r₀, c₀, γ, cH, hβH, hKSH, er₀, hfixκ, hKS_fix, cr₀, hc₀κ,
    hκγ, hγKS, hγH, hγlt,
    olam0, hlim₀, hlam0κ, hlam0H, hc₀lam0, hfixlam0,
    olam1, hlim₁, hκlam1, hlam1KS, hlam1H, hlam0lam1, hγlam1, hfixlam1,
    er₀_l0, hcrit0, er₀_l1, hκ_fix1, hcrit1, hγ_lt1, hmoved₁⟩

/-! ## Section 4: Theorem 3 — Pure-`ZF` Rigidity Refutations (`⊢ False`) -/

private theorem upper_seq_ord_and_mem_H {H r₀ γ : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀) (hγH : γ ∈ H) :
    ∀ n, n ∈ omega V → Ord (app (omegaRec γ (app r₀)) n) ∧ app (omegaRec γ (app r₀)) n ∈ H :=
  omega_induction (fun n => Ord (app (omegaRec γ (app r₀)) n) ∧ app (omegaRec γ (app r₀)) n ∈ H)
    (by definable)
    (by rw [omegaRec_zero (by definable)]; exact ⟨cH.ord.mem hγH, hγH⟩)
    (fun n hn ih => by
      rw [omegaRec_succ (by definable) hn]
      have hM : TransSet (vRank H) := trans_vRank cH.ord
      have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
      have hnM : app (omegaRec γ (app r₀)) n ∈ vRank H := ord_mem_vRank cH.ord ih.2
      have ho : Ord (app r₀ (app (omegaRec γ (app r₀)) n)) :=
        (UP.emb1 (C := IsVModel) (UP.ord (fun _ hM => IsVModel.trans hM) .last)
          hMH hMH er₀.toElemEmb hnM).mp ih.1
      exact ⟨ho, ord_of_mem_vRank cH.ord ho (er₀.1.app hnM)⟩)

/-- **Theorem 3(a) (`no_r0_fixed_ord_in_upper_tower_interval`, `⊢ False`)**:
No ordinal `α ∈ [γ, lam1)` is fixed by `r₀`. -/
theorem no_r0_fixed_ord_in_upper_tower_interval {H r₀ γ α : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hγH : γ ∈ H) (_hγ_lt : γ ∈ app r₀ γ)
    (hγα : γ ⊆ α) (hαlam1 : α ∈ un (repl (omega V) (app (omegaRec γ (app r₀)))))
    (hfixα : app r₀ α = α) :
    False := by
  have oH : Ord H := cH.ord
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  let seq := omegaRec γ (app r₀)
  have hseq_zero : app seq ∅ = γ := omegaRec_zero (by definable)
  have hseq_succ : ∀ n, n ∈ omega V → app seq (succ n) = app r₀ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hseq_OH : ∀ n, n ∈ omega V → Ord (app seq n) ∧ app seq n ∈ H :=
    upper_seq_ord_and_mem_H cH er₀ hγH
  let S := sep (omega V) (fun n => α ∈ app seq n)
  have dS : D₁ (fun n => α ∈ app seq n) := by definable
  obtain ⟨u, hu, hαu⟩ := mem_un.mp hαlam1
  obtain ⟨n₀, hn₀, rfl⟩ := (mem_repl (by definable)).mp hu
  have hS0 : n₀ ∈ S := (mem_sep dS).mpr ⟨hn₀, hαu⟩
  obtain ⟨n, hnS, hn_min⟩ := ord_omega.minimal (fun _ h => ((mem_sep dS).mp h).1)
    (neEmpty_of_mem hS0)
  obtain ⟨hnω, hαn⟩ := (mem_sep dS).mp hnS
  have oα : Ord α := (hseq_OH n hnω).1.mem hαn
  have hαH : α ∈ H := oH.mem_trans (hseq_OH n hnω).2 hαn
  rcases omega_zero_or_succ hnω with rfl | ⟨m, hmω, rfl⟩
  · rw [hseq_zero] at hαn
    exact (mem_not_self α (hγα α hαn)).elim
  · have hm_not : α ∉ app seq m := fun h =>
      mem_not_self m (hn_min m ((mem_sep dS).mpr ⟨hmω, h⟩) m (self_mem_succ m))
    have hmM : app seq m ∈ vRank H := ord_mem_vRank oH (hseq_OH m hmω).2
    have hαM : α ∈ vRank H := ord_mem_vRank oH hαH
    have hr_m_sub : app seq (succ m) ⊆ app r₀ α := by
      rw [hseq_succ m hmω]
      have hr_oα : Ord (app r₀ α) :=
        (UP.emb1 (C := IsVModel) (UP.ord (fun _ hM => IsVModel.trans hM) .last)
          hMH hMH er₀.toElemEmb hαM).mp oα
      rcases (hseq_OH m hmω).1.trichotomy oα with hlt | heq | hgt
      · have := (er₀.toElemEmb.preserves hmM hαM).mp hlt
        exact fun z hz => hr_oα.1 _ this z hz
      · rw [heq]; exact fun _ hz => hz
      · exact (hm_not hgt).elim
    have hlt : α ∈ app r₀ α := hr_m_sub α hαn
    rw [hfixα] at hlt
    exact mem_not_self α hlt

/-- **Theorem 3(b) (`no_extendible_intI3_with_r0_fixed_param_defining_upper_tower`, `⊢ False`)**:
No `r₀`-fixed parameter `p ∈ vRank H` can uniquely define any ordinal `α ∈ [γ, lam1)`
(in particular, any term `iterApp r₀ n γ` of the upper critical tower) via a first-order
formula `φ` over `vRank H`. -/
theorem no_extendible_intI3_with_r0_fixed_param_defining_upper_tower {H r₀ γ p α : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ)
    (hγα : γ ⊆ α) (hαlam1 : α ∈ un (repl (omega V) (app (omegaRec γ (app r₀)))))
    (hpM : p ∈ vRank H) (hfixp : app r₀ p = p)
    (φ : Formula (Option Unit))
    (hdef : ∀ x, x ∈ vRank H → (φ.sat (vRank H) (extendEnv (fun _ => p) x) ↔ x = α)) :
    False := by
  have oH : Ord H := cH.ord
  have hαH : α ∈ H := by
    obtain ⟨u, hu, hαu⟩ := mem_un.mp hαlam1
    obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hu
    exact oH.mem_trans (upper_seq_ord_and_mem_H cH er₀ hγH n hn).2 hαu
  have hαM : α ∈ vRank H := ord_mem_vRank oH hαH
  have hsat_src : φ.sat (vRank H) (extendEnv (fun _ => p) α) := (hdef α hαM).mpr rfl
  have hsat_img := (er₀.2 φ (extendEnv (fun _ => p) α) (fun | none => hαM | some _ => hpM)).mp hsat_src
  have heq_env : (fun i : Option Unit => app r₀ (extendEnv (fun _ : Unit => p) α i)) =
      extendEnv (fun _ : Unit => p) (app r₀ α) := by
    funext i; cases i with
    | none => rfl
    | some _ => exact hfixp
  rw [heq_env] at hsat_img
  have hfixα : app r₀ α = α := (hdef (app r₀ α) (er₀.1.app hαM)).mp hsat_img
  exact no_r0_fixed_ord_in_upper_tower_interval cH er₀ hγH hγ_lt hγα hαlam1 hfixα

/-- **Theorem 3(c) (`no_extendible_intI3_with_r0_fixed_nonempty_subset_of_upper_tower_interval`, `⊢ False`)**:
No nonempty `S ∈ vRank H` consisting of ordinals in `[γ, lam1)` can be fixed by `r₀` (`app r₀ S = S`). -/
theorem no_extendible_intI3_with_r0_fixed_nonempty_subset_of_upper_tower_interval {H r₀ γ S : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ)
    (hSM : S ∈ vRank H) (hSne : S ≠ ∅)
    (hSsub : ∀ α, α ∈ S → γ ⊆ α ∧ α ∈ un (repl (omega V) (app (omegaRec γ (app r₀)))))
    (hfixS : app r₀ S = S) :
    False := by
  have hM : TransSet (vRank H) := trans_vRank cH.ord
  have hseq_OH := upper_seq_ord_and_mem_H cH er₀ hγH
  have olam1 : Ord (un (repl (omega V) (app (omegaRec γ (app r₀))))) := by
    constructor
    · intro x hx y hy
      obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
      obtain ⟨m, hm, rfl⟩ := (mem_repl (by definable)).mp hu
      exact mem_un.mpr ⟨_, hu, (hseq_OH m hm).1.1 x hxu y hy⟩
    · intro x hx
      obtain ⟨u, hu, hxu⟩ := mem_un.mp hx
      obtain ⟨m, hm, rfl⟩ := (mem_repl (by definable)).mp hu
      exact ((hseq_OH m hm).1.mem hxu).1
  obtain ⟨α, hαS, hα_min⟩ := olam1.minimal (fun x hx => (hSsub x hx).2) hSne
  have hαM : α ∈ vRank H := hM _ hSM α hαS
  let φ : Formula (Option Unit) :=
    .and (.mem none (some ()))
         (.all (.imp (.mem none (some (some ()))) (.neg (.mem none (some none)))))
  have hdef : ∀ x, x ∈ vRank H → (φ.sat (vRank H) (extendEnv (fun _ => S) x) ↔ x = α) := by
    intro x hxM
    simp only [φ, Formula.sat, Formula.sat_imp, extendEnv]
    constructor
    · rintro ⟨hxS, hxmin⟩
      have ox : Ord x := olam1.mem (hSsub x hxS).2
      have oα : Ord α := olam1.mem (hSsub α hαS).2
      rcases ox.trichotomy oα with hlt | heq | hgt
      · exact (mem_not_self x (hα_min x hxS x hlt)).elim
      · exact heq
      · exact (hxmin α hαM hαS hgt).elim
    · rintro rfl
      refine ⟨hαS, fun y _ hyS hyα => ?_⟩
      exact mem_not_self y (hα_min y hyS y hyα)
  exact no_extendible_intI3_with_r0_fixed_param_defining_upper_tower
    cH er₀ hγH hγ_lt (hSsub α hαS).1 (hSsub α hαS).2 hSM hfixS φ hdef

/-- **Theorem 3(d) (`no_extendible_intI3_with_finite_upper_tower_orbit`, `⊢ False`)**:
There is no nonempty finite `r₀`-invariant orbit `S ∈ vRank H` inside `[γ, lam1)` — in fact,
even any `r₀`-fixed nonempty subset `S ∈ vRank H` of `[γ, lam1)` is impossible (zero `AC`, zero `DC`!). -/
theorem no_extendible_intI3_with_finite_upper_tower_orbit {H r₀ γ S : V}
    (cH : ClosedRank H) (er₀ : Elementary (vRank H) r₀)
    (hγH : γ ∈ H) (hγ_lt : γ ∈ app r₀ γ)
    (hSM : S ∈ vRank H) (hSne : S ≠ ∅)
    (hSsub : ∀ α, α ∈ S → γ ⊆ α ∧ α ∈ un (repl (omega V) (app (omegaRec γ (app r₀)))))
    (hfixS : app r₀ S = S) :
    False :=
  no_extendible_intI3_with_r0_fixed_nonempty_subset_of_upper_tower_interval
    cH er₀ hγH hγ_lt hSM hSne hSsub hfixS

/-! ## Section 5: End-to-End `Bk.ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.oneExtendible_r0_fixes_ketonenSup
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p r₀ : V, Ord κ → Ord H →
      ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank H) r₀ → app r₀ κ = κ →
      app r₀ (kRank κ κ) = kRank κ κ ∧ app r₀ (ketonenSup κ) = ketonenSup κ :=
  letI := m.modelsZF.interface
  fun _ _ _ _ oκ oH ep cp er₀ hfixκ =>
    Bk.oneExtendible_r0_fixes_ketonenSup oκ oH ep cp er₀ hfixκ

theorem ModelsZFAxioms.extendible_intI3_r0_fixes_ketonenSup
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c β : V,
      ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      Ord β →
      ∃ H r₀ c₀ γ,
        ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
        Elementary (vRank H) r₀ ∧
        app r₀ κ = κ ∧
        app r₀ (kRank κ κ) = kRank κ κ ∧
        app r₀ (ketonenSup κ) = ketonenSup κ ∧
        CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
        κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
        (∀ α, κ ∈ α → α ∈ γ → app r₀ α = α) ∧
        (∀ n : Nat, Ord (iterApp r₀ n c₀) ∧ iterApp r₀ n c₀ ∈ κ ∧
          iterApp r₀ n c₀ ∈ iterApp r₀ (n + 1) c₀) ∧
        (∀ n : Nat, Ord (iterApp r₀ n γ) ∧ κ ∈ iterApp r₀ n γ ∧
          iterApp r₀ n γ ∈ ketonenSup κ ∧ iterApp r₀ n γ ∈ H ∧
          iterApp r₀ n γ ∈ iterApp r₀ (n + 1) γ) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ he hq cqc hcκ oβ =>
    Bk.extendible_intI3_r0_fixes_ketonenSup he hq cqc hcκ oβ

theorem ModelsZFAxioms.extendible_intI3_forces_two_disjoint_crit_sup_limits
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ q c β : V,
      ChoicelessExtendible κ →
      IsIntElem (vRank κ) q → CriticalAt q c → c ∈ κ →
      Ord β →
      ∃ H r₀ c₀ γ,
        ClosedRank H ∧ β ∈ H ∧ ketonenSup κ ∈ H ∧
        Elementary (vRank H) r₀ ∧
        app r₀ κ = κ ∧ app r₀ (ketonenSup κ) = ketonenSup κ ∧
        CriticalAt r₀ c₀ ∧ c₀ ∈ κ ∧
        κ ∈ γ ∧ γ ∈ ketonenSup κ ∧ γ ∈ H ∧ γ ∈ app r₀ γ ∧
        let lam0 := un (repl (omega V) (app (omegaRec c₀ (app r₀))))
        let lam1 := un (repl (omega V) (app (omegaRec γ (app r₀))))
        Ord lam0 ∧ IsLimitOrd lam0 ∧ lam0 ⊆ κ ∧ lam0 ∈ H ∧ c₀ ∈ lam0 ∧ app r₀ lam0 = lam0 ∧
        Ord lam1 ∧ IsLimitOrd lam1 ∧ κ ∈ lam1 ∧ lam1 ⊆ ketonenSup κ ∧ lam1 ∈ H ∧ lam0 ∈ lam1 ∧
        γ ∈ lam1 ∧ app r₀ lam1 = lam1 ∧
        Elementary (vRank lam0) (graph (vRank lam0) (app r₀)) ∧
        CriticalAt (graph (vRank lam0) (app r₀)) c₀ ∧
        Elementary (vRank lam1) (graph (vRank lam1) (app r₀)) ∧
        app (graph (vRank lam1) (app r₀)) κ = κ ∧
        CriticalAt (graph (vRank lam1) (app r₀)) c₀ ∧
        γ ∈ app (graph (vRank lam1) (app r₀)) γ ∧
        (∀ α, γ ⊆ α → α ∈ lam1 → α ∈ app r₀ α) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ he hq cqc hcκ oβ =>
    Bk.extendible_intI3_forces_two_disjoint_crit_sup_limits he hq cqc hcκ oβ

theorem ModelsZFAxioms.no_r0_fixed_ord_in_upper_tower_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ γ α : V, ClosedRank H → Elementary (vRank H) r₀ →
      γ ∈ H → γ ∈ app r₀ γ →
      γ ⊆ α → α ∈ un (repl (omega V) (app (omegaRec γ (app r₀)))) →
      app r₀ α = α → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ cH er₀ hγH hγ_lt hγα hαlam1 hfixα =>
    Bk.no_r0_fixed_ord_in_upper_tower_interval cH er₀ hγH hγ_lt hγα hαlam1 hfixα

theorem ModelsZFAxioms.no_extendible_intI3_with_r0_fixed_param_defining_upper_tower
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ γ p α : V, ClosedRank H → Elementary (vRank H) r₀ →
      γ ∈ H → γ ∈ app r₀ γ →
      γ ⊆ α → α ∈ un (repl (omega V) (app (omegaRec γ (app r₀)))) →
      p ∈ vRank H → app r₀ p = p →
      ∀ φ : Formula (Option Unit),
      (∀ x, x ∈ vRank H → (φ.sat (vRank H) (extendEnv (fun _ => p) x) ↔ x = α)) →
      False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ cH er₀ hγH hγ_lt hγα hαlam1 hpM hfixp φ hdef =>
    Bk.no_extendible_intI3_with_r0_fixed_param_defining_upper_tower
      cH er₀ hγH hγ_lt hγα hαlam1 hpM hfixp φ hdef

theorem ModelsZFAxioms.no_extendible_intI3_with_r0_fixed_nonempty_subset_of_upper_tower_interval
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ γ S : V, ClosedRank H → Elementary (vRank H) r₀ →
      γ ∈ H → γ ∈ app r₀ γ →
      S ∈ vRank H → S ≠ ∅ →
      (∀ α, α ∈ S → γ ⊆ α ∧ α ∈ un (repl (omega V) (app (omegaRec γ (app r₀))))) →
      app r₀ S = S → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ cH er₀ hγH hγ_lt hSM hSne hSsub hfixS =>
    Bk.no_extendible_intI3_with_r0_fixed_nonempty_subset_of_upper_tower_interval
      cH er₀ hγH hγ_lt hSM hSne hSsub hfixS

theorem ModelsZFAxioms.no_extendible_intI3_with_finite_upper_tower_orbit
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ H r₀ γ S : V, ClosedRank H → Elementary (vRank H) r₀ →
      γ ∈ H → γ ∈ app r₀ γ →
      S ∈ vRank H → S ≠ ∅ →
      (∀ α, α ∈ S → γ ⊆ α ∧ α ∈ un (repl (omega V) (app (omegaRec γ (app r₀))))) →
      app r₀ S = S → False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ cH er₀ hγH hγ_lt hSM hSne hSsub hfixS =>
    Bk.no_extendible_intI3_with_finite_upper_tower_orbit
      cH er₀ hγH hγ_lt hSM hSne hSsub hfixS

end ExtendibleIntI3DoubleTowerAndKetonenSupCliff
end
end Bk
