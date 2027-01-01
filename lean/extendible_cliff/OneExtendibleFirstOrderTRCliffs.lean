import OneExtendibleDyadicSyndeticThickCliff

/-!
# End-to-End First-Order `ZF` Uniform `FirstOrderTR` / `FirstOrderTR0` Rank-`+1`/`+2` Cliffs, Bare `p(q)` Stretching Equivalence, & `orbitCeiling` 1-Shift Minimal-Element Stabilization

Built directly on top of `OneExtendibleDyadicSyndeticThickCliff.lean` (`[ZF V]` and
`Bk.ModelsZFAxioms V`), marking **Wave 51 Gen-154** (`v2.49.0-gen154`, `LW-470`..`LW-472`,
**470th Structural Lemma Milestone**, **12th `extendible_cliff/` end-to-end first-order `ZF`
module**, 87th Adversarial Audit Report) across **all first-order models of `ZF`**
(**zero `AC`, zero `DC`**, fully compatible with externally nonstandard `omega V`):

1. **Uniform First-Order Totally Reinhardt Hierarchy (`FirstOrderTR α` & `FirstOrderTR0 α`)
   and Zero-Extra-Hypothesis `+1` / `+2` Cliffs (`no_1extendible_firstOrderTR_succ` &
   `no_1extendible_firstOrderTR0_succ_succ`):**
   - `FirstOrderTR α`: every subset `A ⊆ vRank α` is preserved (`∀ x ∈ vRank α, x ∈ A ↔ q(x) ∈ A`)
     by some `q : V_α ≺ V_α` with `CriticalAt q c` and `c ∈ α`.
   - `FirstOrderTR0 α`: every element `z ∈ vRank α` is fixed (`app q z = z`) by some
     `q : V_α ≺ V_α` with `CriticalAt q c` and `c ∈ α`.
   - For **every** ordinal `β` (`Ord β`), any `q : V_{β+1} ≺ V_{β+1}` **automatically** fixes
     `vRank β` (the unique `⊆`-maximum set in `V_{β+1}`) and fixes `β` (the unique `⊆`-maximum
     ordinal in `V_{β+1}`), forcing any `c ∈ succ β` with `CriticalAt q c` into `c ∈ β` and
     restricting `q` via `elementary_restrict_submodel` to `q₀ := graph (vRank β) (app q) : V_β ≺ V_β`.
   - Yields the uniform pure-`ZF` ladder
     `FirstOrderTR0 (succ (succ κ)) → FirstOrderTR (succ κ) → TR2Minus κ`,
     refuting **`OneExtendible κ ∧ FirstOrderTR (succ κ) ⊢ False`** and
     **`OneExtendible κ ∧ FirstOrderTR0 (succ (succ κ)) ⊢ False`** with **zero** auxiliary
     `app q κ = κ` or `c ∈ κ` premises (sharply separating them from the open tier
     `FirstOrderTR0 (succ κ) → FirstOrderTR κ → FirstOrderTR0 κ` one rank below).

2. **Exact First-Order `ZF` Bare-Push Seed/Kappa Stretching Equivalence
   (`oneExtendible_bare_push_fixes_seed_iff` & `oneExtendible_bare_push_fixes_kappa_iff`):**
   Formalizes the 87th Adversarial Audit (`LW-471` Audit 2) across all models of `ZF`: for any
   1-extendible witness `(κ, H, p)` and any `SmallRowGood κ (smallRecord κ) t` (in particular any
   `Elementary (vRank κ) q`), `r := app p t` satisfies for every `n ∈ omega V`:
   **`app r (app (oneExtSeed κ p) n) = app (oneExtSeed κ p) n ↔ movedSet t κ ∉ app (oneExtSeries κ p) n`**
   (and at `n = ∅`, **`app r κ = κ ↔ movedSet t κ ∉ app (oneExtSeries κ p) ∅`**, while
   **`κ ∈ app r κ ↔ movedSet t κ ∈ app (oneExtSeries κ p) ∅`**), explaining why bare 0-step
   pushing `p(q)` stretches `κ` whenever `movedSet q κ ∈ D_0`.

3. **`orbitCeiling`-Grounded 1-Shift Minimal-Element Stabilization on `V_H`
   (`oneExtendible_orbitCeiling_shift_stabilizes`):**
   For any 1-extendible witness `(κ, H, p)`, any `et : Elementary (vRank H) t`, and any `β ∈ H`,
   at the `t`-fixed orbit ceiling `η := orbitCeiling t β ∈ H` (`app t η = η` via
   `oneExtendible_target_orbit_ceiling`), the restricted endomorphism
   `u_η := graph (vRank η) (app t)` maps `vRank η → vRank η` (avoiding Role B's non-fixed cut
   codomain-escape trap `LW-471`), its `t`-iterate sequence `g_η := iterOrdSeq t u_η` lies inside
   `vRank H` and obeys the 1-shift law `app (app t g_η) n = app g_η (succ n)`, and the
   cofinally-moved ordinal set `I_η ⊆ η` satisfies `app t I_η = I_η`, forcing `I_η = ∅` and
   proving **`∀ α ∈ η, ∃ N ∈ omega V, ∀ n ∈ omega V, N ⊆ n → app (app g_η n) α = α`**
   (in particular stabilizing `β` itself with **zero `AC`/`DC`**!).
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

private theorem isVM_tr154 (M : V) (h : IsVModel M) : TransSet M := h.trans

private theorem ElemEmb.v_opMem154 {M N e f x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    op x y ∈ f ↔ op (app e x) (app e y) ∈ app e f :=
  UP.emb3 (p := fun _ a b g => op a b ∈ g)
    (UP.opMem isVM_tr154 UT.last.old.old UT.last.old .last) hM hN ee hx hy hf

private theorem ElemEmb.v_fun154 {M N e f a b : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (ha : a ∈ M) (hb : b ∈ M) :
    IsFun f a b ↔ IsFun (app e f) (app e a) (app e b) :=
  UP.emb3 (p := fun _ u v w => IsFun u v w)
    (UP.isFun isVM_tr154 UT.last.old.old UT.last.old .last) hM hN ee hf ha hb

/-! ## 1. Submodel Relativization & Automatic Top-Rank / Top-Ordinal Fixity on `vRank (succ β)` -/

/-- General `Formula` relativization to an internal transitive submodel `M ∈ N`. -/
theorem formula_relativize_exists {M N : V} (hN : TransSet N) (hMN : M ∈ N) :
    ∀ {ι : Type} (φ : Formula ι), ∃ ψ : Formula (Option ι),
      ∀ (v : ι → V), (∀ i, v i ∈ M) →
        (φ.sat M v ↔ ψ.sat N (extendEnv v M)) := by
  intro ι φ
  induction φ with
  | mem a b => exact ⟨.mem (some a) (some b), fun _ _ => Iff.rfl⟩
  | eq a b => exact ⟨.eq (some a) (some b), fun _ _ => Iff.rfl⟩
  | neg a iha =>
    obtain ⟨ψ, hψ⟩ := iha
    exact ⟨ψ.neg, fun v hv => not_congr (hψ v hv)⟩
  | and a b iha ihb =>
    obtain ⟨ψa, hψa⟩ := iha
    obtain ⟨ψb, hψb⟩ := ihb
    exact ⟨ψa.and ψb, fun v hv => and_congr (hψa v hv) (hψb v hv)⟩
  | all a iha =>
    obtain ⟨ψ, hψ⟩ := iha
    have hstep : ∀ {β : Type} (a' : Formula (Option β)) (ψ' : Formula (Option (Option β)))
        (_hψ' : ∀ (v : Option β → V), (∀ i, v i ∈ M) →
          (a'.sat M v ↔ ψ'.sat N (extendEnv v M))),
        ∃ χ : Formula (Option β), ∀ (v : β → V), (∀ i, v i ∈ M) →
          ((Formula.all a').sat M v ↔ χ.sat N (extendEnv v M)) := by
      intro β a' ψ' hψ'
      let swap : Option (Option β) → Option (Option β) := fun o =>
        match o with
        | none => some none
        | some none => none
        | some (some i) => some (some i)
      refine ⟨Formula.all ((Formula.mem none (some none)).imp (ψ'.mapVar swap)), fun v hv => ?_⟩
      simp only [Formula.sat, Formula.sat_imp, Formula.sat_mapVar]
      constructor
      · intro hall x _ hxM
        have hext : (fun o => extendEnv (extendEnv v M) x (swap o)) =
            extendEnv (extendEnv v x) M := by
          funext o; cases o with | none => rfl | some o2 => cases o2 <;> rfl
        rw [hext]
        exact (hψ' (extendEnv v x) (fun o => match o with | none => hxM | some i => hv i)).mp
          (hall x hxM)
      · intro hall x hxM
        have hxN : x ∈ N := hN M hMN x hxM
        have hext : (fun o => extendEnv (extendEnv v M) x (swap o)) =
            extendEnv (extendEnv v x) M := by
          funext o; cases o with | none => rfl | some o2 => cases o2 <;> rfl
        have h1 := hall x hxN hxM
        rw [hext] at h1
        exact (hψ' (extendEnv v x) (fun o => match o with | none => hxM | some i => hv i)).mpr h1
    exact hstep a ψ hψ

/-- Any elementary self-embedding `q : N ≺ N` on a transitive set `N` fixing `M ∈ N`
    restricts to an elementary self-embedding `graph M (app q) : M ≺ M`. -/
theorem elementary_restrict_submodel {M N q : V}
    (hN : TransSet N) (hMN : M ∈ N)
    (eq : Elementary N q) (hqM : app q M = M) :
    Elementary M (graph M (app q)) := by
  let q0 := graph M (app q)
  have dq : T₁ (app q) := by definable
  have hq0_app : ∀ x, x ∈ M → app q0 x = app q x := fun _ hx => app_graph dq hx
  have hq0_closed : ∀ x, x ∈ M → app q x ∈ M := fun x hx => by
    have h1 := (eq.toElemEmb.preserves (hN M hMN x hx) hMN).mp hx
    rwa [hqM] at h1
  refine ⟨isFun_graph dq hq0_closed, fun φ v hv => ?_⟩
  obtain ⟨ψ, hψ⟩ := formula_relativize_exists hN hMN φ
  have h1 := hψ v hv
  have h2 := hψ (fun i => app q0 (v i))
    (fun i => hq0_app (v i) (hv i) ▸ hq0_closed (v i) (hv i))
  have h3 := eq.toElemEmb.2 ψ (extendEnv v M) (fun o => match o with
    | none => hMN
    | some i => hN M hMN _ (hv i))
  have hfun : (fun o => app q (extendEnv v M o)) =
      extendEnv (fun i => app q0 (v i)) M := by
    funext o; cases o with
    | none => exact hqM
    | some i => exact (hq0_app (v i) (hv i)).symm
  rw [hfun] at h3
  exact h1.trans (h3.trans h2.symm)

/-- For **every** ordinal `β` (`Ord β`), any `q : V_{β+1} ≺ V_{β+1}` automatically fixes
    `vRank β` (the unique `⊆`-maximum element of `vRank (succ β) = pow (vRank β)`). -/
theorem elem_vRank_succ_fixes_vRank_ord {β q : V}
    (oβ : Ord β) (eq : Elementary (vRank (succ β)) q) :
    app q (vRank β) = vRank β := by
  have hM1 : TransSet (vRank (succ β)) := trans_vRank oβ.succ
  have hv0M : vRank β ∈ vRank (succ β) := vRank_mem_vRank_succ oβ
  have ee := eq.toElemEmb
  let maxSetF : Formula Unit := Formula.all (subSatF none (some ()))
  have hsat : maxSetF.sat (vRank (succ β)) (fun _ => vRank β) := by
    simp only [maxSetF, Formula.sat]
    intro y hy
    exact (subSatF_spec hM1 (x := none) (y := some ())
      (v := extendEnv (fun _ => vRank β) y) hy).mpr ((mem_vRank_succ_iff oβ).mp hy)
  have hqsat := (ee.2 maxSetF (fun _ => vRank β) (fun _ => hv0M)).mp hsat
  simp only [maxSetF, Formula.sat] at hqsat
  have h_sub1 : vRank β ⊆ app q (vRank β) :=
    (subSatF_spec hM1 (x := none) (y := some ())
      (v := extendEnv (fun _ => app q (vRank β)) (vRank β)) hv0M).mp (hqsat (vRank β) hv0M)
  have h_sub2 : app q (vRank β) ⊆ vRank β :=
    (mem_vRank_succ_iff oβ).mp (ee.1.app hv0M)
  exact ext fun z => ⟨h_sub2 z, h_sub1 z⟩

/-- For **every** ordinal `β` (`Ord β`), any `q : V_{β+1} ≺ V_{β+1}` automatically fixes `β`
    (the unique `⊆`-maximum ordinal in `vRank (succ β)`), and every critical point `c ∈ succ β`
    lies strictly below `β` (`c ∈ β`). -/
theorem elem_vRank_succ_fixes_ord_and_crit_lt {β q c : V}
    (oβ : Ord β) (eq : Elementary (vRank (succ β)) q)
    (cqc : CriticalAt q c) (hc : c ∈ succ β) :
    app q β = β ∧ c ∈ β := by
  have hM1 : TransSet (vRank (succ β)) := trans_vRank oβ.succ
  have ee := eq.toElemEmb
  have hβM : β ∈ vRank (succ β) := (mem_vRank_succ_iff oβ).mpr (ord_sub_vRank oβ)
  let maxOrdF : Formula Unit :=
    (ordSatF ()).and (Formula.all ((ordSatF none).imp (subSatF none (some ()))))
  have hsat : maxOrdF.sat (vRank (succ β)) (fun _ => β) := by
    simp only [maxOrdF, Formula.sat, Formula.sat_imp]
    refine ⟨(ordSatF_spec hM1 hβM).mpr oβ, fun γ hγ hord => ?_⟩
    have oγ : Ord γ := (ordSatF_spec hM1 hγ).mp hord
    have hsub : γ ⊆ β := fun z hz => ord_of_mem_vRank oβ (oγ.mem hz)
      ((mem_vRank_succ_iff oβ).mp hγ z hz)
    exact (subSatF_spec hM1 (x := none) (y := some ())
      (v := extendEnv (fun _ => β) γ) hγ).mpr hsub
  have hqsat := (ee.2 maxOrdF (fun _ => β) (fun _ => hβM)).mp hsat
  simp only [maxOrdF, Formula.sat, Formula.sat_imp] at hqsat
  have oqβ : Ord (app q β) := (ordSatF_spec hM1 (ee.1.app hβM)).mp hqsat.1
  have hβ_sub_qβ : β ⊆ app q β :=
    (subSatF_spec hM1 (x := none) (y := some ())
      (v := extendEnv (fun _ => app q β) β) hβM).mp
      (hqsat.2 β hβM ((ordSatF_spec hM1 hβM).mpr oβ))
  have hqβ_sub_β : app q β ⊆ β := fun z hz =>
    ord_of_mem_vRank oβ (oqβ.mem hz) ((mem_vRank_succ_iff oβ).mp (ee.1.app hβM) z hz)
  have hqβ : app q β = β := ext fun z => ⟨hqβ_sub_β z, hβ_sub_qβ z⟩
  have hcβ : c ∈ β := by
    rcases mem_succ.mp hc with hlt | heq
    · exact hlt
    · exact (cqc.2.1 (heq ▸ hqβ)).elim
  exact ⟨hqβ, hcβ⟩

/-! ## 2. Uniform First-Order `FirstOrderTR` / `FirstOrderTR0` Hierarchy & `+1` / `+2` Cliffs -/

/-- Uniform first-order Totally Reinhardt predicate at rank `α`:
    every subset `A ⊆ vRank α` (`A ∈ V_{α+1}`) is preserved by some `q : V_α ≺ V_α`
    with `CriticalAt q c` and `c ∈ α` (so `FirstOrderTR κ` is `(V_κ, V_{κ+1}) ⊨ KM + TR`). -/
def FirstOrderTR (α : V) : Prop :=
  ∀ A, A ⊆ vRank α →
    ∃ q c, Elementary (vRank α) q ∧ CriticalAt q c ∧ c ∈ α ∧
      ∀ x, x ∈ vRank α → (x ∈ A ↔ app q x ∈ A)

/-- Uniform internal-element-fixing first-order Totally Reinhardt predicate at rank `α`:
    every element `z ∈ vRank α` is fixed by some `q : V_α ≺ V_α` with `CriticalAt q c` and `c ∈ α`. -/
def FirstOrderTR0 (α : V) : Prop :=
  ∀ z, z ∈ vRank α →
    ∃ q c, Elementary (vRank α) q ∧ CriticalAt q c ∧ c ∈ α ∧ app q z = z

/-- `FirstOrderTR α → FirstOrderTR0 α` for every `α` (via singleton `A = {z} ⊆ vRank α`). -/
theorem firstOrderTR_imp_firstOrderTR0 {α : V} (h : FirstOrderTR α) : FirstOrderTR0 α := by
  intro z hz
  have hA : up z z ⊆ vRank α := fun w hw => by
    rcases mem_up.mp hw with rfl | rfl <;> exact hz
  obtain ⟨q, c, eq, cqc, hc, hpres⟩ := h (up z z) hA
  have hqz : app q z ∈ up z z := (hpres z hz).mp (mem_up.mpr (.inl rfl))
  have heq : app q z = z := by rcases mem_up.mp hqz with h1 | h1 <;> exact h1
  exact ⟨q, c, eq, cqc, hc, heq⟩

/-- **Uniform Step-Down Law (`firstOrderTR0_succ_imp_firstOrderTR`):**
    For **every** ordinal `β` (`Ord β`), `FirstOrderTR0 (succ β) → FirstOrderTR β` with **zero**
    auxiliary critical-point or rank-fixity assumptions! -/
theorem firstOrderTR0_succ_imp_firstOrderTR {β : V}
    (oβ : Ord β) (h : FirstOrderTR0 (succ β)) : FirstOrderTR β := by
  intro A hA
  have hAM1 : A ∈ vRank (succ β) := (mem_vRank_succ_iff oβ).mpr hA
  obtain ⟨q, c, eq, cqc, hc, hqA⟩ := h A hAM1
  have hM1 : TransSet (vRank (succ β)) := trans_vRank oβ.succ
  have hv0M : vRank β ∈ vRank (succ β) := vRank_mem_vRank_succ oβ
  have hqv0 : app q (vRank β) = vRank β := elem_vRank_succ_fixes_vRank_ord oβ eq
  have ⟨_, hcβ⟩ := elem_vRank_succ_fixes_ord_and_crit_lt oβ eq cqc hc
  let q0 := graph (vRank β) (app q)
  have dq : T₁ (app q) := by definable
  have hq0_app : ∀ x, x ∈ vRank β → app q0 x = app q x := fun _ hx => app_graph dq hx
  have eq0 : Elementary (vRank β) q0 := elementary_restrict_submodel hM1 hv0M eq hqv0
  have cqc0 : CriticalAt q0 c := by
    refine ⟨cqc.1, ?_, ?_⟩
    · rw [hq0_app c (ord_mem_vRank oβ hcβ)]; exact cqc.2.1
    · intro x hx
      rw [hq0_app x (ord_mem_vRank oβ (oβ.mem_trans hcβ hx))]
      exact cqc.2.2 x hx
  refine ⟨q0, c, eq0, cqc0, hcβ, fun x hx => ?_⟩
  rw [hq0_app x hx]
  have hxM1 : x ∈ vRank (succ β) := hM1 (vRank β) hv0M x hx
  have hiff := eq.toElemEmb.preserves hxM1 hAM1
  rwa [hqA] at hiff

/-- Restriction step from `Elementary (vRank (succ κ)) q` to `Elementary (vRank κ) q0`
    identifying `app q A = liftFun κ q0 A` for every `A ⊆ κ`. -/
theorem firstOrderTR_succ_step_to_liftFun {κ q c : V}
    (cκ : ClosedRank κ) (eq : Elementary (vRank (succ κ)) q)
    (cqc : CriticalAt q c) (hc : c ∈ succ κ) :
    let q0 := graph (vRank κ) (app q)
    Elementary (vRank κ) q0 ∧ CriticalAt q0 c ∧ c ∈ κ ∧
      ∀ A, A ⊆ κ → app q A = liftFun κ q0 A := by
  have hM1 : TransSet (vRank (succ κ)) := trans_vRank cκ.ord.succ
  have hv0M : vRank κ ∈ vRank (succ κ) := vRank_mem_vRank_succ cκ.ord
  have hqv0 : app q (vRank κ) = vRank κ := elem_vRank_succ_fixes_vRank_ord cκ.ord eq
  have ⟨hqκ, hcκ⟩ := elem_vRank_succ_fixes_ord_and_crit_lt cκ.ord eq cqc hc
  let q0 := graph (vRank κ) (app q)
  have dq : T₁ (app q) := by definable
  have hq0_app : ∀ x, x ∈ vRank κ → app q0 x = app q x := fun _ hx => app_graph dq hx
  have eq0 : Elementary (vRank κ) q0 := elementary_restrict_submodel hM1 hv0M eq hqv0
  have cqc0 : CriticalAt q0 c := by
    refine ⟨cqc.1, ?_, ?_⟩
    · rw [hq0_app c (ord_mem_vRank cκ.ord hcκ)]; exact cqc.2.1
    · intro x hx
      rw [hq0_app x (ord_mem_vRank cκ.ord (cκ.ord.mem_trans hcκ hx))]
      exact cqc.2.2 x hx
  have hlift : ∀ A, A ⊆ κ → app q A = liftFun κ q0 A := by
    intro A hA
    have hAM : A ∈ vRank (succ κ) :=
      (mem_vRank_succ_iff cκ.ord).mpr (fun z hz => ord_mem_vRank cκ.ord (hA z hz))
    have hqA_sub : app q A ⊆ κ := by
      have h := (eq.toElemEmb.sub_iff hM1 hM1 hAM
        ((mem_vRank_succ_iff cκ.ord).mpr (ord_sub_vRank cκ.ord))).mp hA
      rwa [hqκ] at h
    apply ext; intro x
    rw [mem_liftFun]
    constructor
    · intro hx
      have hxκ : x ∈ κ := hqA_sub x hx
      have hsx : succ x ∈ κ := cκ.limit x hxκ
      have hsxM : succ x ∈ vRank (succ κ) := ord_mem_vRank cκ.ord.succ (mem_succ.mpr (.inl hsx))
      have hcapM : cap A (succ x) ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2
          (ord_mem_vRank cκ.ord hsx) (fun _ h => (mem_cap.mp h).2)
      have hcapM1 : cap A (succ x) ∈ vRank (succ κ) := hM1 (vRank κ) hv0M _ hcapM
      have hqsx_ge : x ∈ app q (succ x) := by
        have hxM : x ∈ vRank κ := ord_mem_vRank cκ.ord hxκ
        have h_ord_le : x = app q0 x ∨ x ∈ app q0 x := ((eq0.vRank_props cκ).1 x hxκ).2
        have hx_le_qx : x = app q x ∨ x ∈ app q x := by
          rw [hq0_app x hxM] at h_ord_le; exact h_ord_le
        have hqx_lt : app q x ∈ app q (succ x) :=
          (eq.toElemEmb.preserves (hM1 _ hv0M _ hxM) hsxM).mp (self_mem_succ x)
        have hqox : Ord (app q (succ x)) :=
          (eq.toElemEmb.ord_iff hM1 hM1 hsxM).mp (cκ.ord.mem hsx)
        rcases hx_le_qx with heq | hlt
        · exact Eq.rec (motive := fun z _ => z ∈ app q (succ x)) hqx_lt heq.symm
        · exact hqox.1 (app q x) hqx_lt x hlt
      let env3 : Option (Option Unit) → V :=
        extendEnv (extendEnv (fun _ => cap A (succ x)) A) (succ x)
      let capF : Formula (Option (Option Unit)) :=
        Formula.all
          (((Formula.mem none (some (some (some ())))).imp
              ((Formula.mem none (some (some none))).and (Formula.mem none (some none)))).and
           (((Formula.mem none (some (some none))).and (Formula.mem none (some none))).imp
              (Formula.mem none (some (some (some ()))))))
      have hsat : capF.sat (vRank (succ κ)) env3 := by
        simp only [capF, Formula.sat, Formula.sat_imp]
        exact fun z _ => ⟨fun hz => mem_cap.mp hz, fun hz => mem_cap.mpr hz⟩
      have hqsat := (eq.toElemEmb.2 capF env3 (fun o => by
        cases o with
        | none => exact hsxM
        | some o2 => cases o2 with
          | none => exact hAM
          | some _ => exact hcapM1)).mp hsat
      simp only [capF, Formula.sat, Formula.sat_imp] at hqsat
      refine ⟨succ x, hsx, ?_⟩
      rw [hq0_app (cap A (succ x)) hcapM]
      exact (hqsat x (ord_mem_vRank cκ.ord.succ (mem_succ.mpr (.inl hxκ)))).2 ⟨hx, hqsx_ge⟩
    · rintro ⟨ξ, hξ, hxξ⟩
      have hξM : ξ ∈ vRank κ := ord_mem_vRank cκ.ord hξ
      have hcapM : cap A ξ ∈ vRank κ :=
        (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2 hξM (fun _ h => (mem_cap.mp h).2)
      rw [hq0_app (cap A ξ) hcapM] at hxξ
      have hsub : cap A ξ ⊆ A := fun _ h => (mem_cap.mp h).1
      exact (eq.toElemEmb.sub_iff hM1 hM1 (hM1 _ hv0M _ hcapM) hAM).mp hsub x hxξ
  exact ⟨eq0, cqc0, hcκ, hlift⟩

/-- `FirstOrderTR (succ κ) → TR2Minus κ` for every `ClosedRank κ`. -/
theorem firstOrderTR_succ_to_TR2Minus {κ : V}
    (cκ : ClosedRank κ) (htr : FirstOrderTR (succ κ)) : TR2Minus κ := by
  intro S hS
  have hS_v1 : S ⊆ vRank (succ κ) := fun A hAS =>
    (mem_vRank_succ_iff cκ.ord).mpr fun x hx =>
      ord_mem_vRank cκ.ord ((mem_pow.mp (hS A hAS)) x hx)
  obtain ⟨q, c, eq, cqc, hc, hpres⟩ := htr S hS_v1
  obtain ⟨eq0, cqc0, hcκ, hlift⟩ := firstOrderTR_succ_step_to_liftFun cκ eq cqc hc
  refine ⟨graph (vRank κ) (app q), c, eq0, cqc0, hcκ, fun A hApow => ?_⟩
  have hAM1 : A ∈ vRank (succ κ) :=
    (mem_vRank_succ_iff cκ.ord).mpr fun x hx => ord_mem_vRank cκ.ord ((mem_pow.mp hApow) x hx)
  rw [← hlift A (mem_pow.mp hApow)]
  exact hpres A hAM1

/-- **First-Order `ZF` Theorem 1A (`no_1extendible_firstOrderTR_succ`):**
    No 1-extendible cardinal `κ` satisfies `FirstOrderTR (succ κ)` (`⊢ False` in pure `ZF`,
    with **zero** auxiliary `app q κ = κ` or `c ∈ κ` assumptions). -/
theorem no_1extendible_firstOrderTR_succ (κ : V) :
    ¬ (OneExtendible κ ∧ FirstOrderTR (succ κ)) := by
  rintro ⟨⟨oκ, H, p, oH, ep, cp⟩, htr⟩
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  exact no_1extendible_TR2 κ ⟨⟨oκ, H, p, oH, ep, cp⟩, firstOrderTR_succ_to_TR2Minus cκ htr⟩

/-- **First-Order `ZF` Theorem 1B (`no_1extendible_firstOrderTR0_succ_succ`):**
    No 1-extendible cardinal `κ` satisfies `FirstOrderTR0 (succ (succ κ))` (`⊢ False` in pure `ZF`,
    strengthening `no_1extendible_P2_fixing` by dropping both `app q κ = κ` and `c ∈ κ`). -/
theorem no_1extendible_firstOrderTR0_succ_succ (κ : V) :
    ¬ (OneExtendible κ ∧ FirstOrderTR0 (succ (succ κ))) := by
  rintro ⟨h1, htr0⟩
  have oκ : Ord κ := h1.1
  exact no_1extendible_firstOrderTR_succ κ
    ⟨h1, firstOrderTR0_succ_imp_firstOrderTR oκ.succ htr0⟩

/-! ## 3. Exact First-Order `ZF` Bare-Push Stretching Equivalence (Audit 2 in `[ZF V]`) -/

/-- General ordinal fixity vs. `trace` characterization for any `SmallRowGood` map `t` on `vRank κ`
    pushed along `p : V_{κ+1} ≺ V_{H+1}`: for every `y ∈ H`,
    `app (app p t) y = y ↔ movedSet t κ ∉ trace p κ y` and
    `y ∈ app (app p t) y ↔ movedSet t κ ∈ trace p κ y`. -/
theorem oneExtendible_bare_push_fixes_ord_iff {κ H p t y : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (htFun : IsFun t (vRank κ) (vRank κ))
    (htGood : SmallRowGood κ (smallRecord κ) t) (hy : y ∈ H) :
    (app (app p t) y = y ↔ movedSet t κ ∉ trace p κ y) ∧
    (y ∈ app (app p t) y ↔ movedSet t κ ∈ trace p κ y) := by
  obtain ⟨hpκ, _, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hHM : H ∈ vRank (succ H) := ord_mem_vRank oH.succ (self_mem_succ H)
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
    exact (isMovedSetM_iff hMH hrM hHM (ep.1.app hmvM) hrFun (fun _ h => ord_mem_vRank oH h)).mp h1
  have h_mem_tr : movedSet t κ ∈ trace p κ y ↔ y ∈ app r y := by
    rw [mem_trace, hp_moved]
    constructor
    · rintro ⟨_, hymv⟩
      exact (mem_movedSet.mp hymv).2
    · intro hlt
      exact ⟨movedSet_sub t κ, mem_movedSet.mpr ⟨hy, hlt⟩⟩
  have h_fix_iff : app r y = y ↔ movedSet t κ ∉ trace p κ y := by
    rw [h_mem_tr]
    constructor
    · intro heq hlt
      rw [heq] at hlt
      exact mem_not_self y hlt
    · intro hnot
      rcases (hrGood.2.1 y hy).2 with heq | hlt
      · exact heq.symm
      · exact (hnot hlt).elim
  exact ⟨h_fix_iff, h_mem_tr.symm⟩

/-- **First-Order `ZF` Theorem 2A (`oneExtendible_bare_push_fixes_seed_iff`):**
    For every `n ∈ omega V`, `app (app p t) (app (oneExtSeed κ p) n) = app (oneExtSeed κ p) n`
    holds **if and only if** `movedSet t κ ∉ app (oneExtSeries κ p) n`. -/
theorem oneExtendible_bare_push_fixes_seed_iff {κ H p t n : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (htFun : IsFun t (vRank κ) (vRank κ))
    (htGood : SmallRowGood κ (smallRecord κ) t) (hn : n ∈ omega V) :
    (app (app p t) (app (oneExtSeed κ p) n) = app (oneExtSeed κ p) n ↔
      movedSet t κ ∉ app (oneExtSeries κ p) n) ∧
    (app (oneExtSeed κ p) n ∈ app (app p t) (app (oneExtSeed κ p) n) ↔
      movedSet t κ ∈ app (oneExtSeries κ p) n) := by
  obtain ⟨_, _, hb_in, hs_app, _, _, _, _⟩ := oneExtSeries_spec oκ oH ep cp
  rw [hs_app n hn]
  exact oneExtendible_bare_push_fixes_ord_iff oκ oH ep cp htFun htGood (hb_in n hn)

/-- **First-Order `ZF` Theorem 2B (`oneExtendible_bare_push_fixes_kappa_iff`):**
    At `n = ∅` (`b_0 = κ`), bare 0-step pushing `r := app p q` of any `eq : Elementary (vRank κ) q`
    fixes `κ` iff `movedSet q κ ∉ D_0 = app (oneExtSeries κ p) ∅`, and stretches `κ` strictly
    upward (`κ ∈ app r κ`) iff `movedSet q κ ∈ D_0`! -/
theorem oneExtendible_bare_push_fixes_kappa_iff {κ H p q : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) :
    (app (app p q) κ = κ ↔ movedSet q κ ∉ app (oneExtSeries κ p) ∅) ∧
    (κ ∈ app (app p q) κ ↔ movedSet q κ ∈ app (oneExtSeries κ p) ∅) := by
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨_, hb0, _, _, _, _, _, _⟩ := oneExtSeries_spec oκ oH ep cp
  have h0 := oneExtendible_bare_push_fixes_seed_iff oκ oH ep cp eq.1 (eq.smallRowGood cκ)
    empty_mem_omega
  rwa [hb0] at h0

/-! ## 4. `orbitCeiling` 1-Shift Minimal-Element Stabilization on `V_H` -/

/-- `t`-iterate endomorphism tower `g_η(n) = t^n(t ↾ V_η)` at a `t`-fixed cut `η = orbitCeiling t β`. -/
def fixedCutIterTower (t η : V) : V :=
  iterOrdSeq t (graph (vRank η) (app t))

/-- Cofinally-moved ordinal subset `I_η ⊆ η` along `g_η = fixedCutIterTower t η`. -/
def cofinalMovedInCut (t η : V) : V :=
  sep η (fun α => ∀ N, N ∈ omega V →
    ∃ n, n ∈ omega V ∧ N ⊆ n ∧ app (app (fixedCutIterTower t η) n) α ≠ α)

/-- **First-Order `ZF` Theorem 3 (`oneExtendible_orbitCeiling_shift_stabilizes`):**
    At any 1-extendible witness `(κ, H, p)`, for any `et : Elementary (vRank H) t` and `β ∈ H`,
    letting `η := orbitCeiling t β` (`Ord η ∧ η ∈ H ∧ β ∈ η ∧ app t η = η`) and
    `g_η := fixedCutIterTower t η`:
    1. `g_η ∈ vRank H` and `∀ n ∈ omega V, IsFun (app g_η n) (vRank η) (vRank η)`,
    2. `∀ n ∈ omega V, app (app t g_η) n = app g_η (succ n)` (exact 1-shift law inside `V_H`),
    3. `cofinalMovedInCut t η = ∅` (zero ordinals below `η` move cofinally often),
    4. **`∀ α ∈ η, ∃ N ∈ omega V, ∀ n ∈ omega V, N ⊆ n → app (app g_η n) α = α`**
       (and in particular `∃ N ∈ omega V, ∀ n ∈ omega V, N ⊆ n → app (app g_η n) β = β`,
       proved in pure `ZF` with **zero `AC` and zero `DC`**!). -/
theorem oneExtendible_orbitCeiling_shift_stabilizes {κ H p t β : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (et : Elementary (vRank H) t) (hβ : β ∈ H) :
    let η := orbitCeiling t β
    let gη := fixedCutIterTower t η
    gη ∈ vRank H ∧
    (∀ n, n ∈ omega V → IsFun (app gη n) (vRank η) (vRank η)) ∧
    (∀ n, n ∈ omega V → app (app t gη) n = app gη (succ n)) ∧
    cofinalMovedInCut t η = ∅ ∧
    (∀ α, α ∈ η → ∃ N, N ∈ omega V ∧ ∀ n, n ∈ omega V → N ⊆ n → app (app gη n) α = α) ∧
    (∃ N, N ∈ omega V ∧ ∀ n, n ∈ omega V → N ⊆ n → app (app gη n) β = β) := by
  obtain ⟨_, _, _, _, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oη, hηH, hβη, htη⟩ := oneExtendible_target_orbit_ceiling oκ oH ep cp et hβ
  let η := orbitCeiling t β
  change Ord η at oη
  change η ∈ H at hηH
  change β ∈ η at hβη
  change app t η = η at htη
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have ee : ElemEmb (vRank H) (vRank H) t := et.toElemEmb
  obtain ⟨_, hω_fix, hω_map⟩ := et.vRank_props cH
  have dt : T₁ (app t) := by definable
  -- 1. `t` fixes `vRank η ∈ vRank H`:
  have hηM : η ∈ vRank H := ord_mem_vRank oH hηH
  have hvηM : vRank η ∈ vRank H := vRank_mem_vRank oH hηH
  have htvη : app t (vRank η) = vRank η := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hMH hMH ee hηM hvηM).mp
      ((isVRankM_iff hMH oη hηM hvηM).mpr rfl)
    rw [htη] at h1
    exact (isVRankM_iff hMH oη hηM (ee.1.app hvηM)).mp h1
  -- 2. `u_η := graph (vRank η) (app t)` maps `vRank η → vRank η` and every `app g_η n` does too:
  let uη := graph (vRank η) (app t)
  have huη_closed : ∀ x, x ∈ vRank η → app t x ∈ vRank η := fun x hx => by
    have hxM : x ∈ vRank H := hMH.trans _ hvηM x hx
    have h1 := (ee.preserves hxM hvηM).mp hx
    rwa [htvη] at h1
  have huη_fun : IsFun uη (vRank η) (vRank η) := isFun_graph dt huη_closed
  have hvηB : InBase (vRank H) (vRank η) := ⟨H, cH, .inl rfl, hvηM⟩
  let Fη := funcs (vRank η) (vRank η)
  have hFηB : InBase (vRank H) Fη := hvηB.funcs hvηB
  let gη := fixedCutIterTower t η
  have dEndo : D₁ (fun n => IsFun (app gη n) (vRank η) (vRank η)) := by
    unfold gη fixedCutIterTower iterOrdSeq; definable
  have hall_endo : ∀ n, n ∈ omega V → IsFun (app gη n) (vRank η) (vRank η) := by
    refine omega_induction _ dEndo ?_ ?_
    · unfold gη fixedCutIterTower iterOrdSeq
      rw [omegaRec_zero dt]
      exact huη_fun
    · intro n hn ihn
      unfold gη fixedCutIterTower iterOrdSeq
      rw [omegaRec_succ dt hn]
      have hgnM : app gη n ∈ vRank H := (hvηB.fun_inBase hvηB ihn).mem
      have h1 := (ee.v_fun154 hMH hMH hgnM hvηM hvηM).mp ihn
      rwa [htvη] at h1
  -- 3. `g_η : omega V → F_η` lies inside `vRank H` and obeys `app (app t g_η) n = app g_η (succ n)`:
  have hgη_fun : IsFun gη (omega V) Fη := by
    refine ⟨?_, fun n hn => mem_funcs.mpr (hall_endo n hn)⟩
    unfold gη fixedCutIterTower iterOrdSeq omegaRec recGraph
    apply ext; intro z
    rw [mem_graph (by definable), mem_graph (by definable)]
    exact exists_congr fun x => and_congr_right fun hx => by
      rw [app_graph (by definable) hx]
  have hωB : InBase (vRank H) (omega V) := InBase.omega hMH
  have hgηM : gη ∈ vRank H := (hωB.fun_inBase hFηB hgη_fun).mem
  have hωM : omega V ∈ vRank H := hωB.mem
  have hFηM : Fη ∈ vRank H := hFηB.mem
  have htg_fun : IsFun (app t gη) (omega V) (app t Fη) := by
    have h1 := (ee.v_fun154 hMH hMH hgηM hωM hFηM).mp hgη_fun
    rwa [hω_map] at h1
  have hshift : ∀ n, n ∈ omega V → app (app t gη) n = app gη (succ n) := by
    intro n hn
    have hnM : n ∈ vRank H := hMH.trans _ hωM n hn
    have hgnM : app gη n ∈ vRank H := hMH.trans _ hFηM _ (hgη_fun.app hn)
    have hop1 := (ee.v_opMem154 hMH hMH hgηM hnM hgnM).mp (hgη_fun.op_mem.mpr ⟨hn, rfl⟩)
    rw [hω_fix n hn] at hop1
    have h1 : app t (app gη n) = app (app t gη) n := (htg_fun.op_mem.mp hop1).2
    have h2 : app gη (succ n) = app t (app gη n) := omegaRec_succ dt hn
    exact h1.symm.trans h2.symm
  -- 4. Prove `app t I_η = I_η` for `I_η := cofinalMovedInCut t η ∈ vRank H` via `UP.emb3`:
  let Iη := cofinalMovedInCut t η
  have dIpred : D₁ (fun α => ∀ N, N ∈ omega V →
      ∃ n, n ∈ omega V ∧ N ⊆ n ∧ app (app gη n) α ≠ α) := by
    unfold gη fixedCutIterTower iterOrdSeq; definable
  have hIη_sub : Iη ⊆ η := fun _ h => ((mem_sep dIpred).mp h).1
  have hIηM : Iη ∈ vRank H := hMH.sub_closed hηM hIη_sub
  let StepP : V → V → V → Prop := fun M g0 α0 =>
    ∃ ω0, ω0 ∈ M ∧ ω0 = omega V ∧
      ∀ N, N ∈ ω0 → ∃ n, n ∈ ω0 ∧ N ⊆ n ∧
        ∃ fn, fn ∈ M ∧ op n fn ∈ g0 ∧ ∃ y, y ∈ M ∧ op α0 y ∈ fn ∧ y ≠ α0
  let CofMovEq3 : V → V → V → V → Prop := fun M η0 g0 I0 =>
    (∀ α, α ∈ I0 → α ∈ η0 ∧ StepP M g0 α) ∧
    (∀ α, α ∈ η0 → StepP M g0 α → α ∈ I0)
  have dStep3 : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M idx => StepP M idx.1.1.2 idx.2) :=
    .ex (.and (UP.isOmega isVM_tr154 .last)
      (UP.ball isVM_tr154 .last
        (UP.bex isVM_tr154 UT.last.old
          (.and (UT.sub isVM_tr154 UT.last.old .last)
            (.ex (.and (UP.opMem isVM_tr154 UT.last.old .last UT.last.old.old.old.old.old.old)
              (.ex (.and (UP.opMem isVM_tr154 UT.last.old.old.old.old.old .last UT.last.old)
                (.neg (.eq .last UT.last.old.old.old.old.old))))))))))
  have dCofMovEq3 : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => CofMovEq3 M idx.1.1.2 idx.1.2 idx.2) :=
    .and
      (UP.ball isVM_tr154 .last (.and (.mem .last UT.last.old.old.old) dStep3))
      (UP.ball isVM_tr154 UT.last.old.old (.imp dStep3 (.mem .last UT.last.old)))
  have hHold : CofMovEq3 (vRank H) η gη Iη := by
    constructor
    · intro α hαI
      obtain ⟨hαη, hmov⟩ := (mem_sep dIpred).mp hαI
      refine ⟨hαη, omega V, hωM, rfl, fun N hN => ?_⟩
      obtain ⟨n, hn, hNn, hne⟩ := hmov N hN
      have hfn := hall_endo n hn
      have hfnM : app gη n ∈ vRank H := hMH.trans _ hFηM _ (hgη_fun.app hn)
      have hαvη : α ∈ vRank η := ord_mem_vRank oη hαη
      have hyM : app (app gη n) α ∈ vRank H := hMH.trans _ hvηM _ (hfn.app hαvη)
      exact ⟨n, hn, hNn, app gη n, hfnM, hgη_fun.op_mem.mpr ⟨hn, rfl⟩,
        app (app gη n) α, hyM, hfn.op_mem.mpr ⟨hαvη, rfl⟩, hne⟩
    · intro α hαη ⟨_, _, hωeq, hmov⟩
      rw [hωeq] at hmov
      refine (mem_sep dIpred).mpr ⟨hαη, fun N hN => ?_⟩
      obtain ⟨n, hn, hNn, fn, _, hnf, y, _, hαy, hne⟩ := hmov N hN
      have hfneq : fn = app gη n := (hgη_fun.op_mem.mp hnf).2
      rw [hfneq] at hαy
      have hyeq : y = app (app gη n) α := ((hall_endo n hn).op_mem.mp hαy).2
      rw [hyeq] at hne
      exact ⟨n, hn, hNn, hne⟩
  have hHold_t : CofMovEq3 (vRank H) (app t η) (app t gη) (app t Iη) :=
    (UP.emb3 dCofMovEq3 hMH hMH ee hηM hgηM hIηM).mp hHold
  rw [htη] at hHold_t
  have htIη_eq : app t Iη = Iη := by
    apply ext; intro α
    constructor
    · intro hαtI
      obtain ⟨hαη, _, _, hωeq, hmov⟩ := hHold_t.1 α hαtI
      rw [hωeq] at hmov
      refine (mem_sep dIpred).mpr ⟨hαη, fun N hN => ?_⟩
      obtain ⟨n, hn, hNn, fn, _, hnf, y, _, hαy, hne⟩ := hmov N hN
      have hfneq : fn = app (app t gη) n := (htg_fun.op_mem.mp hnf).2
      rw [hfneq, hshift n hn] at hαy
      have hsn : succ n ∈ omega V := succ_mem_omega hn
      have hyeq : y = app (app gη (succ n)) α := ((hall_endo (succ n) hsn).op_mem.mp hαy).2
      rw [hyeq] at hne
      have hNsn : N ⊆ succ n := fun z hz => mem_succ.mpr (.inl (hNn z hz))
      exact ⟨succ n, hsn, hNsn, hne⟩
    · intro hαI
      obtain ⟨hαη, hmov⟩ := (mem_sep dIpred).mp hαI
      refine hHold_t.2 α hαη ⟨omega V, hωM, rfl, fun N hN => ?_⟩
      have hsN : succ N ∈ omega V := succ_mem_omega hN
      obtain ⟨n, hn, hsNn, hne⟩ := hmov (succ N) hsN
      rcases omega_zero_or_succ hn with rfl | ⟨m, hm, rfl⟩
      · exact (not_mem_empty N (hsNn N (self_mem_succ N))).elim
      · have hNm : N ⊆ m := by
          have om := ord_of_mem_omega hm
          intro z hz
          have hzs : z ∈ succ m := hsNn z (mem_succ.mpr (.inl hz))
          rcases mem_succ.mp hzs with hzm | hzeq
          · exact hzm
          · have hzm_in_N : m ∈ N := hzeq ▸ hz
            have hNm_mem : N ∈ succ m := hsNn N (self_mem_succ N)
            rcases mem_succ.mp hNm_mem with hNlt | hNeq
            · exact (mem_not_self m (om.mem_trans hNlt hzm_in_N)).elim
            · exact (mem_not_self m (hNeq ▸ hzm_in_N)).elim
        have hsm : succ m ∈ omega V := succ_mem_omega hm
        have hfn := hall_endo (succ m) hsm
        have hfnM : app gη (succ m) ∈ vRank H := hMH.trans _ hFηM _ (hgη_fun.app hsm)
        have hαvη : α ∈ vRank η := ord_mem_vRank oη hαη
        have hyM : app (app gη (succ m)) α ∈ vRank H := hMH.trans _ hvηM _ (hfn.app hαvη)
        have hop_tg : op m (app gη (succ m)) ∈ app t gη := by
          rw [← hshift m hm]
          exact htg_fun.op_mem.mpr ⟨hm, rfl⟩
        exact ⟨m, hm, hNm, app gη (succ m), hfnM, hop_tg,
          app (app gη (succ m)) α, hyM, hfn.op_mem.mpr ⟨hαvη, rfl⟩, hne⟩
  -- 5. Deduce `I_η = ∅` from `app t I_η = I_η` via the least element `α₀ := first I_η`:
  have hIη_empty : Iη = ∅ := by
    apply Classical.byContradiction
    intro hne
    have hα0_mem : first Iη ∈ Iη := first_mem oη hIη_sub hne
    let α0 := first Iη
    change α0 ∈ Iη at hα0_mem
    have hα0_η : α0 ∈ η := hIη_sub α0 hα0_mem
    have hα0M : α0 ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hηH hα0_η)
    have hmin : ∀ γ, γ ∈ Iη → α0 ⊆ γ := by
      obtain ⟨z, hz, hzmin⟩ := oη.minimal hIη_sub hne
      have hfeq : α0 = z := by
        apply desc_eq (p := fun y => y ∈ Iη ∧ ∀ u, u ∈ Iη → y ⊆ u) ⟨hz, hzmin⟩
        intro y hy
        exact ext fun u => ⟨hy.2 z hz u, hzmin y hy.1 u⟩
      rw [hfeq]; exact hzmin
    let LeastM : V → V → V → Prop := fun _ I0 a0 =>
      a0 ∈ I0 ∧ ∀ z, z ∈ I0 → a0 ⊆ z
    have dLeastM : UP IsVModel (Ctx.nil V).more.more (fun M idx => LeastM M idx.1.2 idx.2) :=
      .and (.mem .last UT.last.old)
        (UP.ball isVM_tr154 UT.last.old (UT.sub isVM_tr154 UT.last.old .last))
    have hLeast_t : LeastM (vRank H) (app t Iη) (app t α0) :=
      (UP.emb2 dLeastM hMH hMH ee hIηM hα0M).mp ⟨hα0_mem, hmin⟩
    rw [htIη_eq] at hLeast_t
    have htα0 : app t α0 = α0 :=
      ext fun z => ⟨hLeast_t.2 α0 hα0_mem z, hmin (app t α0) hLeast_t.1 z⟩
    have hα0_vη : α0 ∈ vRank η := ord_mem_vRank oη hα0_η
    have dFix0 : D₁ (fun n => app (app gη n) α0 = α0) := by
      unfold gη fixedCutIterTower iterOrdSeq; definable
    have hall_fix0 : ∀ n, n ∈ omega V → app (app gη n) α0 = α0 := by
      refine omega_induction _ dFix0 ?_ ?_
      · unfold gη fixedCutIterTower iterOrdSeq
        rw [omegaRec_zero dt]
        exact (app_graph dt hα0_vη).trans htα0
      · intro n hn ihn
        have hfn := hall_endo n hn
        have hfnM : app gη n ∈ vRank H := hMH.trans _ hFηM _ (hgη_fun.app hn)
        have hsn : succ n ∈ omega V := succ_mem_omega hn
        have htfn : IsFun (app t (app gη n)) (vRank η) (vRank η) := by
          have heq : app gη (succ n) = app t (app gη n) := omegaRec_succ dt hn
          rw [← heq]; exact hall_endo (succ n) hsn
        have hop1 := (ee.v_opMem154 hMH hMH hfnM hα0M hα0M).mp
          (hfn.op_mem.mpr ⟨hα0_vη, ihn.symm⟩)
        rw [htα0] at hop1
        have heq1 : app (app t (app gη n)) α0 = α0 := (htfn.op_mem.mp hop1).2.symm
        have heq2 : app gη (succ n) = app t (app gη n) := omegaRec_succ dt hn
        rw [heq2]; exact heq1
    obtain ⟨_, hmov0⟩ := (mem_sep dIpred).mp hα0_mem
    obtain ⟨n, hn, _, hne0⟩ := hmov0 ∅ empty_mem_omega
    exact hne0 (hall_fix0 n hn)
  -- 6. Every `α ∈ η` stabilizes past some threshold `N ∈ omega V`:
  have hstab_all : ∀ α, α ∈ η →
      ∃ N, N ∈ omega V ∧ ∀ n, n ∈ omega V → N ⊆ n → app (app gη n) α = α := by
    intro α hαη
    apply Classical.byContradiction
    intro hno
    have hαI : α ∈ Iη := by
      refine (mem_sep dIpred).mpr ⟨hαη, fun N hN => ?_⟩
      apply Classical.byContradiction
      intro hnoN
      apply hno
      refine ⟨N, hN, fun n hn hNn => ?_⟩
      apply Classical.byContradiction
      intro hne_n
      exact hnoN ⟨n, hn, hNn, hne_n⟩
    rw [hIη_empty] at hαI
    exact not_mem_empty α hαI
  exact ⟨hgηM, hall_endo, hshift, hIη_empty, hstab_all, hstab_all β hβη⟩

end

/-! ## 5. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.firstOrderTR0_succ_imp_firstOrderTR {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ β : V, Ord β → FirstOrderTR0 (succ β) → FirstOrderTR β := by
  letI := m.modelsZF.interface
  intro β oβ h
  exact _root_.Bk.firstOrderTR0_succ_imp_firstOrderTR oβ h

theorem ModelsZFAxioms.no_1extendible_firstOrderTR_succ {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ : V, ¬ (OneExtendible κ ∧ FirstOrderTR (succ κ)) := by
  letI := m.modelsZF.interface
  exact _root_.Bk.no_1extendible_firstOrderTR_succ

theorem ModelsZFAxioms.no_1extendible_firstOrderTR0_succ_succ {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ : V, ¬ (OneExtendible κ ∧ FirstOrderTR0 (succ (succ κ))) := by
  letI := m.modelsZF.interface
  exact _root_.Bk.no_1extendible_firstOrderTR0_succ_succ

theorem ModelsZFAxioms.oneExtendible_bare_push_fixes_kappa_iff {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank κ) q →
      (app (app p q) κ = κ ↔ movedSet q κ ∉ app (oneExtSeries κ p) ∅) ∧
      (κ ∈ app (app p q) κ ↔ movedSet q κ ∈ app (oneExtSeries κ p) ∅) := by
  letI := m.modelsZF.interface
  intro κ H p q oκ oH ep cp eq
  exact _root_.Bk.oneExtendible_bare_push_fixes_kappa_iff oκ oH ep cp eq

theorem ModelsZFAxioms.oneExtendible_orbitCeiling_shift_stabilizes {V : Type} [Membership V V]
    (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p t β : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank H) t → β ∈ H →
      let η := orbitCeiling t β
      let gη := fixedCutIterTower t η
      gη ∈ vRank H ∧
      (∀ n, n ∈ omega V → IsFun (app gη n) (vRank η) (vRank η)) ∧
      (∀ n, n ∈ omega V → app (app t gη) n = app gη (succ n)) ∧
      cofinalMovedInCut t η = ∅ ∧
      (∀ α, α ∈ η → ∃ N, N ∈ omega V ∧ ∀ n, n ∈ omega V → N ⊆ n → app (app gη n) α = α) ∧
      (∃ N, N ∈ omega V ∧ ∀ n, n ∈ omega V → N ⊆ n → app (app gη n) β = β) := by
  letI := m.modelsZF.interface
  intro κ H p t β oκ oH ep cp et hβ
  exact _root_.Bk.oneExtendible_orbitCeiling_shift_stabilizes oκ oH ep cp et hβ

end Bk
