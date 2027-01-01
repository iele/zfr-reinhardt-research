import OneExtendibleTRLaverBinaryOpHomAndNonInvertibleEndoCliff

/-!
# Pure-`ZF` Wave 114: Single `1-ext(κ, H, p)` Witness `r₀`-Fixed Involution Rigidity,
# Finite-Period Positive-Shift Refutation, `dSeq` Strict Order-Preservation,
# Order-Reversing/Regressive Refutation, & Retract-Collapse Refutation Cliff!
(`Wave 114 Gen-224`, `Track LII` — Historic 65th `extendible_cliff/` Module)

65th `extendible_cliff/` End-to-End First-Order `ZF` Module
(`OneExtendibleTRLaverInvolutionAndOrderPreservingEndoCliff.lean`).
All theorems hold over arbitrary first-order models `[ZF V]` / `Bk.ModelsZFAxioms V`
of choiceless `ZF` (**zero `AC`, zero `DC`, zero `WO`, zero `TR`, zero `UA`,
zero `ChoicelessExtendible` — only a SINGLE `1-ext(κ, H, p)` witness!**):

From a single `1-ext(κ, H, p)` witness (`Ord κ`, `Ord H`,
`ElemEmb (vRank (succ κ)) (vRank (succ H)) p`, `CriticalAt p κ`) and
`IsIntElem (vRank κ) q` (`CriticalAt q c`, `c ∈ κ`), let
`r₀ := app p t₀`, `uSeq := iterOrdSeq r₀ (trace p κ κ)`,
`ρ n := app (kRank κ κ) (app uSeq n)`, `σ_O := un (repl (omega V) ρ)`,
`σ_ω := sigmaOPlusOmega σ_O`, `σ_sq := sigmaOPlusOmegaSq σ_O`,
`eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))`,
`dSeq := iterOrdSeq r₀ δstar`,
`LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))`, and
`MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))`.

We prove in pure `ZF`:
1. **`oneExtendible_intI3_r0_fixed_involution_in_laver_orbit_must_be_identity`** (Theorem 1):
   For ANY `r₀`-fixed endomorphism `f ∈ vRank H` and `k : Nat` with
   `app f (seq ∅) = seq k` AND `app f (app f (seq ∅)) = seq ∅`,
   prove `k = 0 ∧ ∀ n ∈ omega V, app f (seq n) = seq n` simultaneously across all
   four Laver orbits (`eSeq, dSeq, LSeq, MSeq`).
2. **`no_1extendible_intI3_with_r0_fixed_nontrivial_involution_in_laver_orbit`**
   (Theorem 2, `⊢ False`):
   Refutes any `r₀`-fixed endomorphism `f ∈ vRank H` with `app f (seq ∅) = seq (k + 1)`
   AND `app f (app f (seq n)) = seq n` at any `n ∈ omega V` on any of the four
   Laver orbits (`eSeq, dSeq, LSeq, MSeq`).
3. **`no_1extendible_intI3_with_r0_fixed_finite_period_pos_shift_endo_on_laver_orbit`**
   (Theorem 3, `⊢ False`):
   For `iterApp224 f` (`0 => id`, `p + 1 => fun x => app f (iterApp224 f p x)`),
   ANY `p k : Nat`, and any `r₀`-fixed endomorphism `f ∈ vRank H` with
   `app f (seq ∅) = seq (k + 1)`, proves
   `iterApp224 f (p + 1) (seq n) = seq (n + (p + 1) * (k + 1))` and refutes
   `iterApp224 f (p + 1) (seq n) = seq n` at ANY `n ∈ omega V` across all four
   Laver orbits (`eSeq, dSeq, LSeq, MSeq`).
4. **`oneExtendible_intI3_r0_fixed_shift_endo_strictly_order_preserving_on_dSeq`**
   (Theorem 4):
   For ANY `k : Nat` and `r₀`-fixed endomorphism `f ∈ vRank H` with
   `app f (dSeq ∅) = dSeq k`, proves that for all `m, n ∈ omega V`,
   `m ∈ n → app f (dSeq m) ∈ app f (dSeq n)` AND
   `(k = 0 → app f (dSeq n) = dSeq n) ∧ (∀ k', k = k' + 1 → dSeq n ∈ app f (dSeq n))`.
5. **`no_1extendible_intI3_with_r0_fixed_order_reversing_or_regressive_shift_endo_on_dSeq`**
   (Theorem 5, `⊢ False`):
   Refutes any `r₀`-fixed endomorphism `f ∈ vRank H` with `app f (dSeq ∅) = dSeq k`
   that EITHER reverses `∈`-order (`∃ m n ∈ omega V, m ∈ n ∧ app f (dSeq n) ∈ app f (dSeq m)`)
   OR is strictly regressive (`∃ n ∈ omega V, app f (dSeq n) ∈ dSeq n`) on `dSeq`.
6. **`no_1extendible_intI3_with_r0_fixed_retract_collapsing_laver_orbit_to_base`**
   (Theorem 6, `⊢ False`):
   Refutes any `r₀`-fixed endomorphism `f ∈ vRank H` fixing `seq ∅` while collapsing
   any `seq (succ n)` (`n ∈ omega V`) back to `seq ∅` on any of the four Laver
   orbits (`eSeq, dSeq, LSeq, MSeq`).
7. **`Bk.ModelsZFAxioms.*` lifts** for all six public theorems (`12/12` exported theorems).
-/

set_option autoImplicit false

namespace Bk
noncomputable section

/-- `iterApp224 f p x` applies `app f` `p` times to `x`. -/
def iterApp224 {V : Type} [ZF V] (f : V) : Nat → V → V
  | 0, x => x
  | p + 1, x => app f (iterApp224 f p x)

section OneExtendibleTRLaverInvolutionAndOrderPreservingEndoCliff

variable {V : Type} [ZF V]

/-! ## Section 0: Iterated Successor Arithmetic on `omega V` -/

/-- `iterSucc224 k x` computes `x + k` inside `omega V`. -/
private def iterSucc224 : Nat → V → V
  | 0, x => x
  | k + 1, x => succ (iterSucc224 k x)

private theorem iterSucc224_mem_omega (k : Nat) {n : V} (hn : n ∈ omega V) :
    iterSucc224 k n ∈ omega V := by
  induction k with
  | zero => exact hn
  | succ k ih => exact succ_mem_omega ih

private theorem iterSucc224_succ (k : Nat) (n : V) :
    iterSucc224 k (succ n) = succ (iterSucc224 k n) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterSucc224, ih]

private theorem iterSucc224_add (j k : Nat) (n : V) :
    iterSucc224 j (iterSucc224 k n) = iterSucc224 (j + k) n := by
  induction j with
  | zero => simp [iterSucc224]
  | succ j ih => simp [iterSucc224, Nat.succ_add, ih]

private theorem iterSucc224_comm (j k : Nat) (n : V) :
    iterSucc224 j (iterSucc224 k n) = iterSucc224 k (iterSucc224 j n) := by
  rw [iterSucc224_add, iterSucc224_add, Nat.add_comm]

private theorem iterSucc224_pos_mem (k : Nat) {n : V} (hn : n ∈ omega V) :
    n ∈ iterSucc224 (k + 1) n := by
  induction k with
  | zero => exact self_mem_succ n
  | succ k ih =>
    have o_n : Ord n := ord_omega.mem hn
    have o_cur : Ord (iterSucc224 (k + 1) n) := ord_omega.mem (iterSucc224_mem_omega (k + 1) hn)
    exact mem_succ.mpr (Or.inl ih)

private theorem iterSucc224_definable (k : Nat) :
    T₁ (fun x : V => iterSucc224 k x) := by
  induction k with
  | zero => exact fun dx => dx
  | succ k ih =>
    have hs : T₁ (succ (V := V)) := by definable
    exact fun {_ _} dx => hs (ih dx)

private theorem nat_rec_eq_iterSucc224 (k : Nat) (x : V) :
    Nat.rec x (fun _ => succ) k = iterSucc224 k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg succ ih

/-! ## Section 1: Elementary-Embedding Helpers over `vRank H` -/

private theorem isVM_tr224 (M : V) (hM : IsVModel M) : TransSet M := hM.trans

private theorem up_emb1_224 {p : V → V → Prop}
    (dp : UP IsVModel (Ctx.nil V).more (fun M i => p M i.2))
    {H r x : V} (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) :
    p (vRank H) x ↔ p (vRank H) (app r x) := by
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  let v : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
  have hn : NamesU (Γ := (Ctx.nil V).more) v := by
    constructor; rintro _ (rfl | ⟨_, h, _⟩)
    · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
    · exact h.elim
  obtain ⟨φ, hφ⟩ := dp.compile hn
  have h1 := hφ _ hMH ((), x) ((InM.nil _ ()).more hx)
  have h2 := hφ _ hMH ((), app r x) ((InM.nil _ ()).more (er.1.app hx))
  have h3 := er.2 φ (fun _ => x) (fun _ => hx)
  exact h1.symm.trans (h3.trans h2)

private theorem up_emb2_224 {p : V → V → V → Prop}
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

private theorem up_emb3_224 {p : V → V → V → V → Prop}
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

private theorem elem_fixes_empty_224 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r ∅ = ∅ := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h0M : (∅ : V) ∈ vRank H := ord_mem_vRank cH.ord (cH.ord.mem_trans cH.omega_mem empty_mem_omega)
  have dp : UP IsVModel (Ctx.nil V).more (fun M i => ∀ z, z ∈ M → z ∉ i.2) :=
    UP.all (UP.neg (UP.mem .last UT.last.old))
  have hno := (up_emb1_224 (p := fun M x => ∀ z, z ∈ M → z ∉ x) dp cH er h0M).mp
    (fun z _ hz => not_mem_empty z hz)
  exact ext fun z => ⟨fun hz => (hno z (hTH _ (er.1.app h0M) z hz) hz).elim,
    fun hz => (not_mem_empty z hz).elim⟩

private theorem elem_fixes_succ_224 {H r a : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (ha : a ∈ vRank H) (hsa : succ a ∈ vRank H) :
    app r (succ a) = succ (app r a) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔ z ∈ i.1.2 ∨ z = i.1.2)) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))
  have h := (up_emb2_224 (p := fun M a' b' => ∀ z, z ∈ M → (z ∈ b' ↔ z ∈ a' ∨ z = a'))
    dp cH er ha hsa).mp (fun z _ => mem_succ)
  refine ext fun z => ⟨fun hz => (h z (hTH _ (er.1.app hsa) z hz)).mp hz |> mem_succ.mpr,
    fun hz => ?_⟩
  have hzM : z ∈ vRank H := by
    rcases mem_succ.mp hz with h' | rfl
    · exact hTH _ (er.1.app ha) z h'
    · exact er.1.app ha
  exact (h z hzM).mpr (mem_succ.mp hz)

private theorem elem_fixes_mem_omega_224 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : ∀ n, n ∈ omega V → app r n = n := by
  have oH : Ord H := cH.ord
  refine omega_induction (fun n => app r n = n) (by definable) (elem_fixes_empty_224 cH er) ?_
  intro n hn ih
  have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
  have hsnM : succ n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem (succ_mem_omega hn))
  rw [elem_fixes_succ_224 cH er hnM hsnM, ih]

private theorem elem_fixes_omega_224 {H r : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) : app r (omega V) = omega V := by
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hfixn := elem_fixes_mem_omega_224 cH er
  have hsub1 : omega V ⊆ app r (omega V) := fun n hn => by
    have hnM : n ∈ vRank H := ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)
    have h := (up_emb2_224 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hnM hwM).mp hn
    rwa [hfixn n hn] at h
  have hord_rw : Ord (app r (omega V)) := by
    have h := (up_emb1_224 (UP.isOrdM (Γ := (Ctx.nil V).more) (x := fun _ i => i.2) .last)
      cH er hwM).mp ((isOrdM_iff hTH hwM).mpr ord_omega)
    exact (isOrdM_iff hTH (er.1.app hwM)).mp h
  have hlim_rw : ∀ x, x ∈ app r (omega V) →
      (∀ z, z ∈ vRank H → z ∉ x) ∨ ∃ y, y ∈ app r (omega V) ∧ x = succ y := by
    have dp : UP IsVModel (Ctx.nil V).more
        (fun M i => ∀ x, x ∈ i.2 →
          (∀ z, z ∈ M → z ∉ x) ∨
          ∃ y, y ∈ M ∧ y ∈ i.2 ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y)) :=
      UP.ball isVM_tr224 .last
        (UP.or
          (UP.all (UP.neg (UP.mem .last UT.last.old)))
          (UP.ex (UP.and (UP.mem .last UT.last.old.old)
            (UP.all (UP.iff (UP.mem .last UT.last.old.old)
              (UP.or (UP.mem .last UT.last.old) (UP.eq .last UT.last.old)))))))
    have hrw := (up_emb1_224
      (p := fun M w => ∀ x, x ∈ w →
        (∀ z, z ∈ M → z ∉ x) ∨
        ∃ y, y ∈ M ∧ y ∈ w ∧ ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y ∨ z = y))
      dp cH er hwM).mp fun x hx => by
        rcases omega_zero_or_succ hx with rfl | ⟨y, hy, rfl⟩
        · exact Or.inl fun z _ => not_mem_empty z
        · exact Or.inr ⟨y, hTH _ hwM _ hy, hy, fun z _ => mem_succ⟩
    intro x hx
    rcases hrw x hx with h0 | ⟨y, hyM, hyw, heq⟩
    · left; exact h0
    · right
      refine ⟨y, hyw, ext fun z => ⟨fun hz => mem_succ.mpr
        ((heq z (hTH _ (hTH _ (er.1.app hwM) x hx) z hz)).mp hz), fun hz => ?_⟩⟩
      have hzM : z ∈ vRank H := by
        rcases mem_succ.mp hz with h' | rfl
        · exact hTH _ hyM z h'
        · exact hyM
      exact (heq z hzM).mpr (mem_succ.mp hz)
  rcases hord_rw.trichotomy ord_omega with hlt | heq | hgt
  · exact (mem_not_self _ (hsub1 _ hlt)).elim
  · exact heq
  · exfalso
    let S := sep (app r (omega V)) (fun x => x ∉ omega V)
    have hSne : S ≠ ∅ := fun h => by
      have : omega V ∈ S := (mem_sep (by definable)).mpr ⟨hgt, mem_not_self _⟩
      exact not_mem_empty _ (h ▸ this)
    obtain ⟨m, hmS, hmin⟩ := foundation hSne
    obtain ⟨hmw, hm_not⟩ := (mem_sep (by definable)).mp hmS
    rcases hlim_rw m hmw with h0 | ⟨y, hyw, rfl⟩
    · have hm0 : m = ∅ := ext fun z =>
        ⟨fun hz => (h0 z (hTH _ (hTH _ (er.1.app hwM) m hmw) z hz) hz).elim,
         fun hz => (not_mem_empty z hz).elim⟩
      exact hm_not (hm0 ▸ empty_mem_omega)
    · have hy_in : y ∈ omega V := Classical.byContradiction fun hy_not =>
        hmin y (self_mem_succ y) ((mem_sep (by definable)).mpr ⟨hyw, hy_not⟩)
      exact hm_not (succ_mem_omega hy_in)

private theorem elem_app_eq_224 {H r f x y : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hf : f ∈ vRank H) (hx : x ∈ vRank H) (hy : y ∈ vRank H)
    (hmem : op x y ∈ f)
    (huniq : ∀ z, z ∈ vRank H → op x z ∈ f → z = y) :
    app (app r f) (app r x) = app r y := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have h1 : op (app r x) (app r y) ∈ app r f :=
    (up_emb3_224 (p := fun M f' x' y' => op x' y' ∈ f')
      (UP.opMem isVM_tr224 UT.last.old .last UT.last.old.old) cH er hf hx hy).mp hmem
  have h2 : ∀ z, z ∈ vRank H → op (app r x) z ∈ app r f → z = app r y :=
    (up_emb3_224 (p := fun M f' x' y' => ∀ z, z ∈ M → op x' z ∈ f' → z = y')
      (UP.all (UP.imp (UP.opMem isVM_tr224 UT.last.old.old .last UT.last.old.old.old)
        (UP.eq .last UT.last.old))) cH er hf hx hy).mp huniq
  refine desc_eq h1 fun z hz => ?_
  have hopM : op (app r x) z ∈ vRank H := hTH _ (er.1.app hf) _ hz
  have hpM : up (app r x) z ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  have hzM : z ∈ vRank H := hTH _ hpM _ (mem_up.mpr (Or.inr rfl))
  exact h2 z hzM hz

private theorem elem_op_mem_iff_224 {H r x y f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (hx : x ∈ vRank H) (hy : y ∈ vRank H) (hf : f ∈ vRank H) :
    op x y ∈ f ↔ op (app r x) (app r y) ∈ app r f :=
  up_emb3_224 (p := fun _ x' y' f' => op x' y' ∈ f')
    (UP.opMem isVM_tr224 UT.last.old.old UT.last.old .last) cH er hx hy hf

private theorem elem_preserves_op_eq_224 {H r a b : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r)
    (ha : a ∈ vRank H) (hb : b ∈ vRank H) (hop : op a b ∈ vRank H) :
    app r (op a b) = op (app r a) (app r b) := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have dp : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ z, z ∈ M → (z ∈ i.2 ↔
        (∀ w, w ∈ M → (w ∈ z ↔ w = i.1.1.2)) ∨
        (∀ w, w ∈ M → (w ∈ z ↔ w = i.1.1.2 ∨ w = i.1.2)))) :=
    UP.all (UP.iff (UP.mem .last UT.last.old)
      (UP.or
        (UP.all (UP.iff (UP.mem .last UT.last.old) (UP.eq .last UT.last.old.old.old.old)))
        (UP.all (UP.iff (UP.mem .last UT.last.old)
          (UP.or (UP.eq .last UT.last.old.old.old.old) (UP.eq .last UT.last.old.old.old))))))
  have hsrc : ∀ z, z ∈ vRank H → (z ∈ op a b ↔
      (∀ w, w ∈ vRank H → (w ∈ z ↔ w = a)) ∨
      (∀ w, w ∈ vRank H → (w ∈ z ↔ w = a ∨ w = b))) := by
    intro z hz
    constructor
    · intro hzm
      rcases mem_up.mp hzm with rfl | rfl
      · exact Or.inl fun w _ => mem_up.trans (by simp)
      · exact Or.inr fun w _ => mem_up
    · rintro (h1 | h2)
      · have hzeq : z = up a a := ext fun w =>
          ⟨fun hw => mem_up.mpr (Or.inl ((h1 w (hTH _ hz w hw)).mp hw)),
           fun hw => by
             rcases mem_up.mp hw with hw' | hw' <;> exact (h1 w (hw' ▸ ha)).mpr hw'⟩
        exact hzeq ▸ mem_up.mpr (Or.inl rfl)
      · have hzeq : z = up a b := ext fun w =>
          ⟨fun hw => mem_up.mpr ((h2 w (hTH _ hz w hw)).mp hw),
           fun hw => by
             rcases mem_up.mp hw with hw' | hw'
             · exact (h2 w (hw' ▸ ha)).mpr (Or.inl hw')
             · exact (h2 w (hw' ▸ hb)).mpr (Or.inr hw')⟩
        exact hzeq ▸ mem_up.mpr (Or.inr rfl)
  have htgt := (up_emb3_224
    (p := fun M a' b' p' => ∀ z, z ∈ M → (z ∈ p' ↔
      (∀ w, w ∈ M → (w ∈ z ↔ w = a')) ∨
      (∀ w, w ∈ M → (w ∈ z ↔ w = a' ∨ w = b'))))
    dp cH er ha hb hop).mp hsrc
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  have hra : app r a ∈ vRank H := er.1.app ha
  have hrb : app r b ∈ vRank H := er.1.app hb
  have hrop : app r (op a b) ∈ vRank H := er.1.app hop
  have hu1 : up (app r a) (app r a) ∈ vRank H := hcl.2.1 hra hra
  have hu2 : up (app r a) (app r b) ∈ vRank H := hcl.2.1 hra hrb
  refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · rcases (htgt z (hTH _ hrop z hz)).mp hz with h1 | h2
    · have hzeq : z = up (app r a) (app r a) := ext fun w =>
        ⟨fun hw => mem_up.mpr (Or.inl ((h1 w (hTH _ (hTH _ hrop z hz) w hw)).mp hw)),
         fun hw => by
           rcases mem_up.mp hw with hw' | hw' <;> exact (h1 w (hw' ▸ hra)).mpr hw'⟩
      exact hzeq ▸ mem_up.mpr (Or.inl rfl)
    · have hzeq : z = up (app r a) (app r b) := ext fun w =>
        ⟨fun hw => mem_up.mpr ((h2 w (hTH _ (hTH _ hrop z hz) w hw)).mp hw),
         fun hw => by
           rcases mem_up.mp hw with hw' | hw'
           · exact (h2 w (hw' ▸ hra)).mpr (Or.inl hw')
           · exact (h2 w (hw' ▸ hrb)).mpr (Or.inr hw')⟩
      exact hzeq ▸ mem_up.mpr (Or.inr rfl)
  · rcases mem_up.mp hz with rfl | rfl
    · exact (htgt _ hu1).mpr (Or.inl fun w _ => mem_up.trans (by simp))
    · exact (htgt _ hu2).mpr (Or.inr fun w _ => mem_up)

private theorem elem_app_mem_vRank_of_mem_224 {H f x y : V} (cH : ClosedRank H)
    (hf : f ∈ vRank H) (hmem : op x y ∈ f) : y ∈ vRank H := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  have hopM : op x y ∈ vRank H := hTH _ hf _ hmem
  have hpM : up x y ∈ vRank H := hTH _ hopM _ (mem_up.mpr (Or.inr rfl))
  exact hTH _ hpM _ (mem_up.mpr (Or.inr rfl))

private theorem op_mem_vRank_224 {H a b : V} (cH : ClosedRank H)
    (ha : a ∈ vRank H) (hb : b ∈ vRank H) : op a b ∈ vRank H := by
  have hcl := vRank_limit_closed cH.ord cH.omega_mem cH.limit
  exact hcl.2.1 (hcl.2.1 ha ha) (hcl.2.1 ha hb)

private theorem elementary_restrict_fixed_rank_224 {H r lam : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (olam : Ord lam) (hlamH : lam ∈ H) (hfix : app r lam = lam) :
    let r' := graph (vRank lam) (app r)
    IsFun r' (vRank lam) (vRank lam) ∧
    (∀ x, x ∈ vRank lam → app r' x = app r x) ∧
    app r (vRank lam) = vRank lam := by
  intro r'
  have hMH : IsVModel (vRank H) := Or.inl ⟨H, cH, rfl⟩
  have hM : TransSet (vRank H) := trans_vRank cH.ord
  have hlamM : lam ∈ vRank H := ord_mem_vRank cH.ord hlamH
  have hVlamM : vRank lam ∈ vRank H := vRank_mem_vRank cH.ord hlamH
  have hr_Vlam : app r (vRank lam) = vRank lam := by
    have h1 := (up_emb2_224 (UP.isVRankM UT.last.old .last) cH er hlamM hVlamM).mp
      ((isVRankM_iff hMH olam hlamM hVlamM).mpr rfl)
    rw [hfix] at h1
    exact (isVRankM_iff hMH olam (hfix ▸ er.1.app hlamM) (er.1.app hVlamM)).mp h1
  have hr'_fun : IsFun r' (vRank lam) (vRank lam) := by
    refine isFun_graph (by definable) fun x hx => ?_
    have hxM : x ∈ vRank H := hM _ hVlamM x hx
    have hmem : app r x ∈ app r (vRank lam) := (er.toElemEmb.preserves hxM hVlamM).mp hx
    rwa [hr_Vlam] at hmem
  exact ⟨hr'_fun, fun _ hx => app_graph (by definable) hx, hr_Vlam⟩

/-! ## Section 2: `σ_O`, `σ_ω`, `σ_sq` Closure & Strict Injectivity of All Four Laver Orbits -/

private theorem sigmaO_props_224
    {κ H p t₀ : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (er₀ : Elementary (vRank H) (app p t₀)) (hfixκ : app (app p t₀) κ = κ)
    (hstep : ∀ n, n ∈ omega V →
      app (iterOrdSeq (app p t₀) (trace p κ κ)) (succ n) =
        app (app p t₀) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n))
    (hmem_all : ∀ n, n ∈ omega V →
      app (iterOrdSeq (app p t₀) (trace p κ κ)) n ∈ KW κ κ)
    (hasc : ∀ n, n ∈ omega V →
      app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) n) ∈
        app (kRank κ κ) (app (iterOrdSeq (app p t₀) (trace p κ κ)) (succ n))) :
    let r₀ := app p t₀
    let uSeq := iterOrdSeq r₀ (trace p κ κ)
    let ρ := fun n => app (kRank κ κ) (app uSeq n)
    let σ_O := un (repl (omega V) ρ)
    Ord σ_O ∧ σ_O ∈ H ∧ IsLimitOrd σ_O ∧ app r₀ σ_O = σ_O ∧
    (∀ n, n ∈ omega V → ρ n ∈ σ_O) ∧
    (∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n)) := by
  intro r₀ uSeq ρ σ_O
  obtain ⟨_, hκH, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨oKS, hKSH, hmemKS⟩ := oneExtendible_ketonenSup_ord_and_mem_target oκ oH ep cp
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
  have hρ_KS : ∀ n, n ∈ omega V → ρ n ∈ ketonenSup κ := fun n hn => hmemKS _ (hmem_all n hn)
  have hρ_ord : ∀ n, n ∈ omega V → Ord (ρ n) := fun n hn => oKS.mem (hρ_KS n hn)
  have hρ_shift : ∀ n, n ∈ omega V → app r₀ (ρ n) = ρ (succ n) := fun n hn => by
    have hu_kw : app uSeq n ∈ KW κ κ := hmem_all n hn
    have huM : app uSeq n ∈ vRank H := hTH _ hKWκM _ hu_kw
    have hρM : ρ n ∈ vRank H := hTH _ hKSM _ (hρ_KS n hn)
    have h := elem_app_eq_224 cH er₀ hrkM huM hρM (hrk_fun.op_mem.mpr ⟨hu_kw, rfl⟩)
      (fun z _ hz => (hrk_fun.op_mem.mp hz).2)
    rw [hrk_fix, ← hstep n hn] at h
    exact h.symm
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
  have hσVH : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hρ_mem_σ : ∀ n, n ∈ omega V → ρ n ∈ σ_O := fun n hn =>
    (hσ_iff (ρ n)).mpr ⟨succ n, succ_mem_omega hn, hasc n hn⟩
  have h0_mem_σ : (∅ : V) ∈ σ_O :=
    oσ.1 _ (hρ_mem_σ ∅ empty_mem_omega) _ (by
      have oρ0 : Ord (ρ ∅) := hρ_ord ∅ empty_mem_omega
      rcases oρ0.trichotomy (ord_omega.mem empty_mem_omega) with h | h | h
      · exact (not_mem_empty _ h).elim
      · exfalso
        have h0f : app r₀ ∅ = ∅ := elem_fixes_empty_224 cH er₀
        have : app r₀ (ρ ∅) = ρ ∅ := by rw [← h] at h0f; exact h0f
        have hlt : ρ ∅ ∈ ρ (succ ∅) := hasc ∅ empty_mem_omega
        rw [← hρ_shift ∅ empty_mem_omega, this] at hlt
        exact mem_not_self _ hlt
      · exact h)
  have hsucc_mem_σ : ∀ α, α ∈ σ_O → succ α ∈ σ_O := by
    intro α hα
    obtain ⟨n, hn, hαn⟩ := (hσ_iff α).mp hα
    have oα : Ord α := oσ.mem hα
    have hρn_ord : Ord (ρ n) := hρ_ord n hn
    have hsub : succ α ⊆ ρ n := fun z hz => by
      rcases mem_succ.mp hz with h | rfl
      · exact hρn_ord.1 α hαn z h
      · exact hαn
    have hlt : succ α ∈ ρ (succ n) := by
      rcases oα.succ.trichotomy hρn_ord with h | h | h
      · exact (hρ_ord (succ n) (succ_mem_omega hn)).1 _ (hasc n hn) _ h
      · exact h ▸ hasc n hn
      · exact (mem_not_self _ (hsub _ h)).elim
    exact (hσ_iff (succ α)).mpr ⟨succ n, succ_mem_omega hn, hlt⟩
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hgρ_fun : IsFun (graph (omega V) ρ) (omega V) σ_O := isFun_graph dρ hρ_mem_σ
  have hgρM : graph (omega V) ρ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hσVH) _ (mem_funcs.mpr hgρ_fun)
  have hfixω : app r₀ (omega V) = omega V := elem_fixes_omega_224 cH er₀
  have hσ_fix : app r₀ σ_O = σ_O := by
    have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ β, β ∈ i.2 →
          ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
      UP.ball isVM_tr224 .last
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr224 UT.last.old .last UT.last.old.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    have hfwd_src : ∀ β, β ∈ σ_O →
        ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) ρ ∧ β ∈ y := by
      intro β hβ
      obtain ⟨n, hn, hβn⟩ := (hσ_iff β).mp hβ
      exact ⟨n, hTH _ hwM _ hn, hn, ρ n, hTH _ hσVH _ (hρ_mem_σ n hn),
        hgρ_fun.op_mem.mpr ⟨hn, (app_graph dρ hn).symm⟩, hβn⟩
    have hfwd := (up_emb3_224
      (p := fun M w' g' σ' => ∀ β, β ∈ σ' →
        ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ β ∈ y)
      dpFwd cH er₀ hwM hgρM hσVH).mp hfwd_src
    rw [hfixω] at hfwd
    refine ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
    · obtain ⟨n, _, hn, y, hyM, hony, hβy⟩ := hfwd β hβ
      have hnM : n ∈ vRank H := hTH _ hwM _ hn
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r₀ (graph (omega V) ρ) → z = app r₀ (ρ n) := by
        have h := (up_emb3_224
          (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
          (UP.all (UP.imp (UP.opMem isVM_tr224 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))) cH er₀ hgρM hnM hρnM).mp
          (fun z _ hz => (hgρ_fun.op_mem.mp hz).2.trans (app_graph dρ hn))
        rwa [elem_fixes_mem_omega_224 cH er₀ n hn] at h
      have hyeq : y = ρ (succ n) := (huniq y hyM hony).trans (hρ_shift n hn)
      exact (hσ_iff β).mpr ⟨succ n, succ_mem_omega hn, hyeq ▸ hβy⟩
    · obtain ⟨n, hn, hβn⟩ := (hσ_iff β).mp hβ
      have hρnM : ρ n ∈ vRank H := hTH _ hσVH _ (hρ_mem_σ n hn)
      have hsub : ρ n ⊆ σ_O := fun γ hγ => (hσ_iff γ).mpr ⟨n, hn, hγ⟩
      have hsub_r : app r₀ (ρ n) ⊆ app r₀ σ_O :=
        (up_emb2_224 (UP.isSubM UT.last.old .last) cH er₀ hρnM hσVH).mp
          ((isSubM_iff hTH hρnM).mpr hsub)
        |> (isSubM_iff hTH (er₀.1.app hρnM)).mp
      rw [hρ_shift n hn] at hsub_r
      have hβ_lt : β ∈ ρ (succ n) :=
        (hρ_ord (succ n) (succ_mem_omega hn)).1 _ (hasc n hn) _ hβn
      exact hsub_r β hβ_lt
  exact ⟨oσ, hσH, ⟨oσ, h0_mem_σ, hsucc_mem_σ⟩, hσ_fix, hρ_mem_σ, hρ_shift⟩

private theorem sigmaOPlusOmega_def_224 : T₁ (sigmaOPlusOmega (V := V)) := by
  unfold sigmaOPlusOmega; definable

private theorem sigmaOPlusOmega_props_224 {α : V} (oα : Ord α) :
    Ord (sigmaOPlusOmega α) ∧
    IsLimitOrd (sigmaOPlusOmega α) ∧
    α ∈ sigmaOPlusOmega α ∧
    (∀ x, x ∈ sigmaOPlusOmega α ↔ ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec α succ) n) := by
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hord_n : ∀ n, n ∈ omega V → Ord (app seq n) :=
    omega_induction (fun n => Ord (app seq n)) (by definable)
      (by rw [h0]; exact oα)
      (fun n hn ih => by rw [hs n hn]; exact ih.succ)
  have hiff : ∀ x, x ∈ sigmaOPlusOmega α ↔ ∃ n, n ∈ omega V ∧ x ∈ app seq n := fun x => by
    unfold sigmaOPlusOmega
    constructor
    · intro hx
      obtain ⟨s, hs', hxs⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hs'
      exact ⟨n, hn, hxs⟩
    · rintro ⟨n, hn, hxn⟩
      exact mem_un.mpr ⟨app seq n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, hxn⟩
  have hord : Ord (sigmaOPlusOmega α) := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hiff y).mpr ⟨n, hn, (hord_n n hn).1 x hxn y hy⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hord_n n hn).2 x hxn a ha b hb
  have hα_mem : α ∈ sigmaOPlusOmega α :=
    (hiff α).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, by
      rw [hs ∅ empty_mem_omega, h0]; exact self_mem_succ α⟩
  have h0_mem : (∅ : V) ∈ sigmaOPlusOmega α := by
    rcases oα.trichotomy (ord_omega.mem empty_mem_omega) with h | h | h
    · exact (not_mem_empty _ h).elim
    · exact h ▸ hα_mem
    · exact hord.1 α hα_mem ∅ h
  have hsucc_mem : ∀ x, x ∈ sigmaOPlusOmega α → succ x ∈ sigmaOPlusOmega α := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
    have hsn := succ_mem_omega hn
    have hsub : succ x ⊆ app seq n := fun z hz => by
      rcases mem_succ.mp hz with hz' | rfl
      · exact (hord_n n hn).1 x hxn z hz'
      · exact hxn
    have hlt : succ x ∈ app seq (succ n) := by
      rw [hs n hn]
      rcases ((hord_n n hn).mem hxn).succ.trichotomy (hord_n n hn) with h | h | h
      · exact mem_succ.mpr (Or.inl h)
      · exact mem_succ.mpr (Or.inr h)
      · exact (mem_not_self _ (hsub _ h)).elim
    exact (hiff (succ x)).mpr ⟨succ n, hsn, hlt⟩
  exact ⟨hord, ⟨hord, h0_mem, hsucc_mem⟩, hα_mem, hiff⟩

private theorem sigmaOPlusOmegaSq_props_224 {α : V} (oα : Ord α) :
    Ord (sigmaOPlusOmegaSq α) ∧
    IsLimitOrd (sigmaOPlusOmegaSq α) ∧
    α ∈ sigmaOPlusOmegaSq α ∧
    sigmaOPlusOmega α ∈ sigmaOPlusOmegaSq α ∧
    (∀ x, x ∈ sigmaOPlusOmegaSq α ↔
      ∃ n, n ∈ omega V ∧ x ∈ app (omegaRec α sigmaOPlusOmega) n) := by
  let seq := omegaRec α sigmaOPlusOmega
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_224
  have h0 : app seq ∅ = α := omegaRec_zero dSO
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
    fun n hn => omegaRec_succ dSO hn
  have hord_n : ∀ n, n ∈ omega V → Ord (app seq n) :=
    omega_induction (fun n => Ord (app seq n)) (by definable)
      (by rw [h0]; exact oα)
      (fun n hn ih => by rw [hs n hn]; exact (sigmaOPlusOmega_props_224 ih).1)
  have hiff : ∀ x, x ∈ sigmaOPlusOmegaSq α ↔ ∃ n, n ∈ omega V ∧ x ∈ app seq n := fun x => by
    unfold sigmaOPlusOmegaSq
    constructor
    · intro hx
      obtain ⟨s, hs', hxs⟩ := mem_un.mp hx
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by definable)).mp hs'
      exact ⟨n, hn, hxs⟩
    · rintro ⟨n, hn, hxn⟩
      exact mem_un.mpr ⟨app seq n, (mem_repl (by definable)).mpr ⟨n, hn, rfl⟩, hxn⟩
  have hord : Ord (sigmaOPlusOmegaSq α) := by
    refine ⟨fun x hx y hy => ?_, fun x hx a ha b hb => ?_⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hiff y).mpr ⟨n, hn, (hord_n n hn).1 x hxn y hy⟩
    · obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
      exact (hord_n n hn).2 x hxn a ha b hb
  have h1 : app seq (succ ∅) = sigmaOPlusOmega α := by
    rw [hs ∅ empty_mem_omega, h0]
  have hα_mem : α ∈ sigmaOPlusOmegaSq α :=
    (hiff α).mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, by
      rw [h1]; exact (sigmaOPlusOmega_props_224 oα).2.2.1⟩
  have hSO_mem : sigmaOPlusOmega α ∈ sigmaOPlusOmegaSq α :=
    (hiff (sigmaOPlusOmega α)).mpr
      ⟨succ (succ ∅), succ_mem_omega (succ_mem_omega empty_mem_omega), by
        rw [hs (succ ∅) (succ_mem_omega empty_mem_omega), h1]
        exact (sigmaOPlusOmega_props_224 (sigmaOPlusOmega_props_224 oα).1).2.2.1⟩
  have h0_mem : (∅ : V) ∈ sigmaOPlusOmegaSq α :=
    hord.1 (sigmaOPlusOmega α) hSO_mem ∅ (sigmaOPlusOmega_props_224 oα).2.1.2.1
  have hsucc_mem : ∀ x, x ∈ sigmaOPlusOmegaSq α → succ x ∈ sigmaOPlusOmegaSq α := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := (hiff x).mp hx
    have hsn := succ_mem_omega hn
    have o_sn := hord_n n hn
    have ⟨o_ssn, hlim_ssn, h_in_ssn, _⟩ := sigmaOPlusOmega_props_224 o_sn
    exact (hiff (succ x)).mpr ⟨succ n, hsn, by
      rw [hs n hn]; exact hlim_ssn.2.2 x (o_ssn.1 _ h_in_ssn x hxn)⟩
  exact ⟨hord, ⟨hord, h0_mem, hsucc_mem⟩, hα_mem, hSO_mem, hiff⟩

private theorem op_mem_vRank_of_limit_224 {lam a b : V}
    (olam : Ord lam) (hlim : IsLimitOrd lam)
    (ha : a ∈ vRank lam) (hb : b ∈ vRank lam) :
    op a b ∈ vRank lam := by
  have hmem_lim : ∀ x, x ∈ vRank lam → ∃ α, α ∈ lam ∧ x ∈ vRank α := fun x hx => by
    rw [vRank_eq olam] at hx
    obtain ⟨y, hy, hxy⟩ := mem_un.mp hx
    obtain ⟨α, hα, rfl⟩ := (mem_repl (by definable)).mp hy
    exact ⟨succ α, hlim.2.2 α hα, by rwa [vRank_succ (olam.mem hα)]⟩
  obtain ⟨α, hα, haα⟩ := hmem_lim a ha
  obtain ⟨β, hβ, hbβ⟩ := hmem_lim b hb
  have oα : Ord α := olam.mem hα
  have oβ : Ord β := olam.mem hβ
  have hex : ∃ γ, γ ∈ lam ∧ a ∈ vRank γ ∧ b ∈ vRank γ := by
    rcases oα.trichotomy oβ with hlt | heq | hgt
    · exact ⟨β, hβ, vRank_mono_mem oβ hlt a haα, hbβ⟩
    · exact ⟨α, hα, haα, heq ▸ hbβ⟩
    · exact ⟨α, hα, haα, vRank_mono_mem oα hgt b hbβ⟩
  obtain ⟨γ, hγ, haγ, hbγ⟩ := hex
  have oγ : Ord γ := olam.mem hγ
  have hsγ : succ γ ∈ lam := hlim.2.2 γ hγ
  have hssγ : succ (succ γ) ∈ lam := hlim.2.2 (succ γ) hsγ
  have hsa_mem : up a a ∈ vRank (succ γ) := by
    rw [vRank_succ oγ]
    exact mem_pow.mpr fun z hz => by rcases mem_up.mp hz with rfl | rfl <;> exact haγ
  have hpab_mem : up a b ∈ vRank (succ γ) := by
    rw [vRank_succ oγ]
    exact mem_pow.mpr fun z hz => by rcases mem_up.mp hz with rfl | rfl; exact haγ; exact hbγ
  have hop_mem : op a b ∈ vRank (succ (succ γ)) := by
    rw [vRank_succ oγ.succ]
    exact mem_pow.mpr fun z hz => by rcases mem_up.mp hz with rfl | rfl; exact hsa_mem; exact hpab_mem
  exact vRank_mono_mem olam hssγ _ hop_mem

private theorem fun_mem_vRank_succ_of_limit_224 {α f : V}
    (oα : Ord α) (hlim : IsLimitOrd α) (hf : IsFun f (vRank α) (vRank α)) :
    f ∈ vRank (succ α) := by
  rw [vRank_succ oα]
  refine mem_pow.mpr fun z hz => ?_
  rw [hf.1] at hz
  obtain ⟨a, ha, rfl⟩ := (mem_graph (by definable)).mp hz
  exact op_mem_vRank_of_limit_224 oα hlim ha (hf.app ha)

private theorem oneExtendible_src_closed_plus_omega_224 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ κ → sigmaOPlusOmega α ∈ κ := by
  obtain ⟨hpκ, _, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hω_κ : omega V ∈ κ := cκ.omega_mem
  have hω_VK : omega V ∈ vRank (succ κ) :=
    ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hω_κ)
  have hκ_VK : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hMK : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  intro α hακ
  have oα : Ord α := oκ.mem hακ
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hmem_κ : ∀ n, n ∈ omega V → app seq n ∈ κ :=
    omega_induction (fun n => app seq n ∈ κ) (by definable)
      (by rw [h0]; exact hακ)
      (fun n hn ih => by rw [hs n hn]; exact cκ.limit _ ih)
  have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_224 oα
  have hsub_κ : sigmaOPlusOmega α ⊆ κ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
    exact oκ.1 _ (hmem_κ n hn) x hxn
  rcases oSO.trichotomy oκ with hlt | heq | hgt
  · exact hlt
  · exfalso
    let s := graph (omega V) (app seq)
    have hs_sub : s ⊆ vRank κ := fun z hz => by
      obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
      exact op_mem_vRank_of_limit_224 oκ ⟨oκ, oκ.mem_trans hω_κ empty_mem_omega, cκ.limit⟩
        (ord_mem_vRank oκ (oκ.mem_trans hω_κ hn))
        (ord_mem_vRank oκ (hmem_κ n hn))
    have hs_VK : s ∈ vRank (succ κ) := by rw [vRank_succ oκ]; exact mem_pow.mpr hs_sub
    have hcov : ∀ x, x ∈ κ → ∃ n, n ∈ vRank (succ κ) ∧ n ∈ omega V ∧
        ∃ y, y ∈ vRank (succ κ) ∧ op n y ∈ s ∧ x ∈ y := by
      intro x hx
      rw [← heq] at hx
      obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
      have hnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hω_κ hn))
      have hyVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (hmem_κ n hn))
      exact ⟨n, hnVK, hn, app seq n, hyVK,
        (isFun_graph (by definable) hmem_κ).op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hxn⟩
    have dpCov : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ x, x ∈ i.1.1.2 → ∃ n, n ∈ M ∧ n ∈ i.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.2 ∧ x ∈ y) :=
      UP.ball isVM_tr224 UT.last.old.old
        (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
          (UP.ex (UP.and (UP.opMem isVM_tr224 UT.last.old .last UT.last.old.old.old)
            (UP.mem UT.last.old.old .last)))))
    let v3 : (Ctx.nil V).more.more.more.I → Fin 3 → V := fun i k =>
      match k with | ⟨0, _⟩ => i.1.1.2 | ⟨1, _⟩ => i.1.2 | ⟨2, _⟩ => i.2
    have hn3 : NamesU (Γ := (Ctx.nil V).more.more.more) v3 := by
      constructor
      rintro _ (rfl | ⟨_, h1, rfl⟩)
      · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
      · rcases h1 with rfl | ⟨_, h2, rfl⟩
        · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
        · rcases h2 with rfl | ⟨_, h3, _⟩
          · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
          · exact h3.elim
    obtain ⟨φ, hφ⟩ := dpCov.compile hn3
    have h3cov := ep.2 φ (v3 ((((), κ), omega V), s)) (fun k =>
      match k with | ⟨0, _⟩ => hκ_VK | ⟨1, _⟩ => hω_VK | ⟨2, _⟩ => hs_VK)
    have hfun_cov : (fun k => app p (v3 ((((), κ), omega V), s) k)) =
        v3 ((((), app p κ), app p (omega V)), app p s) := by
      funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [hfun_cov] at h3cov
    have hres := ((hφ _ hMK ((((), κ), omega V), s)
      ((((InM.nil _ ()).more hκ_VK).more hω_VK).more hs_VK)).symm.trans
      (h3cov.trans
      (hφ _ hMH ((((), app p κ), app p (omega V)), app p s)
        ((((InM.nil _ ()).more (ep.1.app hκ_VK)).more (ep.1.app hω_VK)).more (ep.1.app hs_VK))))).mp hcov
    have hpω : app p (omega V) = omega V := cp.2.2 (omega V) hω_κ
    rw [hpκ, hpω] at hres
    obtain ⟨n, _, hn, y, hyVH, hony, hκy⟩ := hres κ (OneExtendible.props oκ oH ep cp).2.1
    have hnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hω_κ hn))
    have hρnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (hmem_κ n hn))
    have huniq : ∀ z, z ∈ vRank (succ H) → op n z ∈ app p s → z = app p (app seq n) := by
      have dpU : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
        UP.all (UP.imp (UP.opMem isVM_tr224 UT.last.old.old .last UT.last.old.old.old)
          (UP.eq .last UT.last.old))
      obtain ⟨φU, hφU⟩ := dpU.compile hn3
      have h3U := ep.2 φU (v3 ((((), s), n), app seq n)) (fun k =>
        match k with | ⟨0, _⟩ => hs_VK | ⟨1, _⟩ => hnVK | ⟨2, _⟩ => hρnVK)
      have hfun_U : (fun k => app p (v3 ((((), s), n), app seq n) k)) =
          v3 ((((), app p s), app p n), app p (app seq n)) := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [hfun_U] at h3U
      have h := ((hφU _ hMK ((((), s), n), app seq n)
        ((((InM.nil _ ()).more hs_VK).more hnVK).more hρnVK)).symm.trans
        (h3U.trans
        (hφU _ hMH ((((), app p s), app p n), app p (app seq n))
          ((((InM.nil _ ()).more (ep.1.app hs_VK)).more (ep.1.app hnVK)).more (ep.1.app hρnVK))))).mp
        (fun z _ hz => ((isFun_graph (by definable) hmem_κ).op_mem.mp hz).2.trans (app_graph (by definable) hn))
      rwa [cp.2.2 n (oκ.mem_trans hω_κ hn)] at h
    have hyeq : y = app seq n := by
      rw [huniq y hyVH hony, cp.2.2 (app seq n) (hmem_κ n hn)]
    rw [hyeq] at hκy
    exact mem_not_self _ (oκ.mem_trans (hmem_κ n hn) hκy)
  · exact (mem_not_self _ (hsub_κ _ hgt)).elim

private theorem oneExtendible_target_closed_plus_omega_224 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ H → sigmaOPlusOmega α ∈ H := by
  have hκ_cl := oneExtendible_src_closed_plus_omega_224 oκ oH ep cp
  obtain ⟨hpκ, _, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hTH : TransSet (vRank (succ H)) := trans_vRank oH.succ
  have hκ_VK : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hMK : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hsrc : ∀ α, α ∈ κ → ∃ μ, μ ∈ vRank (succ κ) ∧ μ ∈ κ ∧
      IsOrdM (vRank (succ κ)) μ ∧ α ∈ μ ∧
      ∀ β, β ∈ μ → ∃ sβ, sβ ∈ vRank (succ κ) ∧ sβ ∈ μ ∧
        ∀ z, z ∈ vRank (succ κ) → (z ∈ sβ ↔ z ∈ β ∨ z = β) := by
    intro α hακ
    have oα : Ord α := oκ.mem hακ
    have ⟨oSO, hlimSO, hαSO, _⟩ := sigmaOPlusOmega_props_224 oα
    have hSOκ : sigmaOPlusOmega α ∈ κ := hκ_cl α hακ
    have hSO_VK : sigmaOPlusOmega α ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hSOκ)
    refine ⟨sigmaOPlusOmega α, hSO_VK, hSOκ,
      (isOrdM_iff (trans_vRank oκ.succ) hSO_VK).mpr oSO, hαSO, ?_⟩
    intro β hβ
    have hsβ : succ β ∈ sigmaOPlusOmega α := hlimSO.2.2 β hβ
    have hsβ_VK : succ β ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.1 _ hSOκ _ hsβ))
    exact ⟨succ β, hsβ_VK, hsβ, fun _ _ => mem_succ⟩
  have dpLim : UP IsVModel (Ctx.nil V).more
      (fun M i => ∀ α, α ∈ i.2 → ∃ μ, μ ∈ M ∧ μ ∈ i.2 ∧
        IsOrdM M μ ∧ α ∈ μ ∧
        ∀ β, β ∈ μ → ∃ sβ, sβ ∈ M ∧ sβ ∈ μ ∧
          ∀ z, z ∈ M → (z ∈ sβ ↔ z ∈ β ∨ z = β)) :=
    UP.ball isVM_tr224 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.and (UP.isOrdM .last)
          (UP.and (UP.mem UT.last.old .last)
            (UP.ball isVM_tr224 .last
              (UP.ex (UP.and (UP.mem .last UT.last.old.old)
                (UP.all (UP.iff (UP.mem .last UT.last.old)
                  (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old)))))))))))
  let v1 : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
  have hn1 : NamesU (Γ := (Ctx.nil V).more) v1 := by
    constructor; rintro _ (rfl | ⟨_, h, _⟩)
    · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
    · exact h.elim
  obtain ⟨φL, hφL⟩ := dpLim.compile hn1
  have htgt := ((hφL _ hMK ((), κ) ((InM.nil _ ()).more hκ_VK)).symm.trans
    ((ep.2 φL (fun _ => κ) (fun _ => hκ_VK)).trans
    (hφL _ hMH ((), app p κ) ((InM.nil _ ()).more (ep.1.app hκ_VK))))).mp hsrc
  rw [hpκ] at htgt
  intro α hαH
  have oα : Ord α := oH.mem hαH
  obtain ⟨μ, hμVH, hμH, hordM_μ, hαμ, hsucc_μ⟩ := htgt α hαH
  have oμ : Ord μ := (isOrdM_iff hTH hμVH).mp hordM_μ
  have hsucc_real : ∀ β, β ∈ μ → succ β ∈ μ := fun β hβ => by
    obtain ⟨sβ, hsβVH, hsβμ, heq⟩ := hsucc_μ β hβ
    have hsβ_eq : sβ = succ β := ext fun z =>
      ⟨fun hz => mem_succ.mpr ((heq z (hTH _ hsβVH z hz)).mp hz),
       fun hz => (heq z (by
         rcases mem_succ.mp hz with h' | rfl
         · exact hTH _ (hTH _ hμVH β hβ) z h'
         · exact hTH _ hμVH z hβ)).mpr (mem_succ.mp hz)⟩
    rwa [← hsβ_eq]
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hmem_μ : ∀ n, n ∈ omega V → app seq n ∈ μ :=
    omega_induction (fun n => app seq n ∈ μ) (by definable)
      (by rw [h0]; exact hαμ)
      (fun n hn ih => by rw [hs n hn]; exact hsucc_real _ ih)
  have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_224 oα
  have hsub_μ : sigmaOPlusOmega α ⊆ μ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
    exact oμ.1 _ (hmem_μ n hn) x hxn
  rcases oSO.trichotomy oμ with hlt | heq | hgt
  · exact oH.1 _ hμH _ hlt
  · exact heq ▸ hμH
  · exact (mem_not_self _ (hsub_μ _ hgt)).elim

private theorem oneExtendible_target_closed_plus_omega_sq_224 {κ H p : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ) :
    ∀ α, α ∈ H → sigmaOPlusOmegaSq α ∈ H := by
  have hκ_cl_ω := oneExtendible_src_closed_plus_omega_224 oκ oH ep cp
  have hH_cl_ω := oneExtendible_target_closed_plus_omega_224 oκ oH ep cp
  obtain ⟨hpκ, _, _, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_224
  have hTH : TransSet (vRank (succ H)) := trans_vRank oH.succ
  have hω_κ : omega V ∈ κ := cκ.omega_mem
  have hω_VK : omega V ∈ vRank (succ κ) :=
    ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hω_κ)
  have hκ_VK : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  have hMK : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκ_cl_sq : ∀ α, α ∈ κ → sigmaOPlusOmegaSq α ∈ κ := by
    intro α hακ
    have oα : Ord α := oκ.mem hακ
    let seq := omegaRec α sigmaOPlusOmega
    have h0 : app seq ∅ = α := omegaRec_zero dSO
    have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
      fun n hn => omegaRec_succ dSO hn
    have hmem_κ : ∀ n, n ∈ omega V → app seq n ∈ κ :=
      omega_induction (fun n => app seq n ∈ κ) (by definable)
        (by rw [h0]; exact hακ)
        (fun n hn ih => by rw [hs n hn]; exact hκ_cl_ω _ ih)
    have ⟨oSq, _, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_224 oα
    have hsub_κ : sigmaOPlusOmegaSq α ⊆ κ := fun x hx => by
      obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
      exact oκ.1 _ (hmem_κ n hn) x hxn
    rcases oSq.trichotomy oκ with hlt | heq | hgt
    · exact hlt
    · exfalso
      let s := graph (omega V) (app seq)
      have hs_sub : s ⊆ vRank κ := fun z hz => by
        obtain ⟨n, hn, rfl⟩ := (mem_graph (by definable)).mp hz
        exact op_mem_vRank_of_limit_224 oκ ⟨oκ, oκ.mem_trans hω_κ empty_mem_omega, cκ.limit⟩
          (ord_mem_vRank oκ (oκ.mem_trans hω_κ hn))
          (ord_mem_vRank oκ (hmem_κ n hn))
      have hs_VK : s ∈ vRank (succ κ) := by rw [vRank_succ oκ]; exact mem_pow.mpr hs_sub
      have hcov : ∀ x, x ∈ κ → ∃ n, n ∈ vRank (succ κ) ∧ n ∈ omega V ∧
          ∃ y, y ∈ vRank (succ κ) ∧ op n y ∈ s ∧ x ∈ y := by
        intro x hx
        rw [← heq] at hx
        obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
        have hnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hω_κ hn))
        have hyVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (hmem_κ n hn))
        exact ⟨n, hnVK, hn, app seq n, hyVK,
          (isFun_graph (by definable) hmem_κ).op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hxn⟩
      have dpCov : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ x, x ∈ i.1.1.2 → ∃ n, n ∈ M ∧ n ∈ i.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.2 ∧ x ∈ y) :=
        UP.ball isVM_tr224 UT.last.old.old
          (UP.ex (UP.and (UP.mem .last UT.last.old.old.old)
            (UP.ex (UP.and (UP.opMem isVM_tr224 UT.last.old .last UT.last.old.old.old)
              (UP.mem UT.last.old.old .last)))))
      let v3 : (Ctx.nil V).more.more.more.I → Fin 3 → V := fun i k =>
        match k with | ⟨0, _⟩ => i.1.1.2 | ⟨1, _⟩ => i.1.2 | ⟨2, _⟩ => i.2
      have hn3 : NamesU (Γ := (Ctx.nil V).more.more.more) v3 := by
        constructor
        rintro _ (rfl | ⟨_, h1, rfl⟩)
        · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
        · rcases h1 with rfl | ⟨_, h2, rfl⟩
          · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
          · rcases h2 with rfl | ⟨_, h3, _⟩
            · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
            · exact h3.elim
      obtain ⟨φ, hφ⟩ := dpCov.compile hn3
      have h3cov := ep.2 φ (v3 ((((), κ), omega V), s)) (fun k =>
        match k with | ⟨0, _⟩ => hκ_VK | ⟨1, _⟩ => hω_VK | ⟨2, _⟩ => hs_VK)
      have hfun_cov : (fun k => app p (v3 ((((), κ), omega V), s) k)) =
          v3 ((((), app p κ), app p (omega V)), app p s) := by
        funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [hfun_cov] at h3cov
      have hres := ((hφ _ hMK ((((), κ), omega V), s)
        ((((InM.nil _ ()).more hκ_VK).more hω_VK).more hs_VK)).symm.trans
        (h3cov.trans
        (hφ _ hMH ((((), app p κ), app p (omega V)), app p s)
          ((((InM.nil _ ()).more (ep.1.app hκ_VK)).more (ep.1.app hω_VK)).more (ep.1.app hs_VK))))).mp hcov
      have hpω : app p (omega V) = omega V := cp.2.2 (omega V) hω_κ
      rw [hpκ, hpω] at hres
      obtain ⟨n, _, hn, y, hyVH, hony, hκy⟩ := hres κ (OneExtendible.props oκ oH ep cp).2.1
      have hnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.mem_trans hω_κ hn))
      have hρnVK := ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (hmem_κ n hn))
      have huniq : ∀ z, z ∈ vRank (succ H) → op n z ∈ app p s → z = app p (app seq n) := by
        have dpU : UP IsVModel (Ctx.nil V).more.more.more
            (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
          UP.all (UP.imp (UP.opMem isVM_tr224 UT.last.old.old .last UT.last.old.old.old)
            (UP.eq .last UT.last.old))
        obtain ⟨φU, hφU⟩ := dpU.compile hn3
        have h3U := ep.2 φU (v3 ((((), s), n), app seq n)) (fun k =>
          match k with | ⟨0, _⟩ => hs_VK | ⟨1, _⟩ => hnVK | ⟨2, _⟩ => hρnVK)
        have hfun_U : (fun k => app p (v3 ((((), s), n), app seq n) k)) =
            v3 ((((), app p s), app p n), app p (app seq n)) := by
          funext k; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        rw [hfun_U] at h3U
        have h := ((hφU _ hMK ((((), s), n), app seq n)
          ((((InM.nil _ ()).more hs_VK).more hnVK).more hρnVK)).symm.trans
          (h3U.trans
          (hφU _ hMH ((((), app p s), app p n), app p (app seq n))
            ((((InM.nil _ ()).more (ep.1.app hs_VK)).more (ep.1.app hnVK)).more (ep.1.app hρnVK))))).mp
          (fun z _ hz => ((isFun_graph (by definable) hmem_κ).op_mem.mp hz).2.trans (app_graph (by definable) hn))
        rw [cp.2.2 n (oκ.mem_trans hω_κ hn)] at h
        exact h
      have hyeq : y = app seq n := (huniq y hyVH hony).trans (cp.2.2 (app seq n) (hmem_κ n hn))
      rw [hyeq] at hκy
      exact mem_not_self _ (oκ.1 _ (hmem_κ n hn) _ hκy)
    · exact (mem_not_self _ (hsub_κ _ hgt)).elim
  have hsrc : ∀ α, α ∈ κ → ∃ μ, μ ∈ vRank (succ κ) ∧ μ ∈ κ ∧
      IsOrdM (vRank (succ κ)) μ ∧ α ∈ μ ∧
      ∀ β, β ∈ μ → ∃ ν, ν ∈ vRank (succ κ) ∧ ν ∈ μ ∧
        IsOrdM (vRank (succ κ)) ν ∧ β ∈ ν ∧
        ∀ γ, γ ∈ ν → ∃ sγ, sγ ∈ vRank (succ κ) ∧ sγ ∈ ν ∧
          ∀ z, z ∈ vRank (succ κ) → (z ∈ sγ ↔ z ∈ γ ∨ z = γ) := by
    intro α hακ
    have oα : Ord α := oκ.mem hακ
    have ⟨oSq, _, hαSq, _, _⟩ := sigmaOPlusOmegaSq_props_224 oα
    have hSqκ : sigmaOPlusOmegaSq α ∈ κ := hκ_cl_sq α hακ
    have hSq_VK : sigmaOPlusOmegaSq α ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) hSqκ)
    refine ⟨sigmaOPlusOmegaSq α, hSq_VK, hSqκ,
      (isOrdM_iff (trans_vRank oκ.succ) hSq_VK).mpr oSq, hαSq, ?_⟩
    intro β hβ
    have oβ : Ord β := oSq.mem hβ
    have ⟨oSO, hlimSO, hβSO, _⟩ := sigmaOPlusOmega_props_224 oβ
    have hSO_Sq : sigmaOPlusOmega β ∈ sigmaOPlusOmegaSq α := by
      have ⟨_, _, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_224 oα
      obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
      let seq := omegaRec α sigmaOPlusOmega
      have hs : ∀ k, k ∈ omega V → app seq (succ k) = sigmaOPlusOmega (app seq k) :=
        fun k hk => omegaRec_succ dSO hk
      have o_n : Ord (app seq n) := omega_induction (fun k => Ord (app seq k)) (by definable)
        (by unfold seq; rw [omegaRec_zero dSO]; exact oα)
        (fun k hk ih => by rw [hs k hk]; exact (sigmaOPlusOmega_props_224 ih).1) n hn
      have hsub : sigmaOPlusOmega β ⊆ sigmaOPlusOmega (app seq n) := fun x hx => by
        obtain ⟨k, hk, hxk⟩ := (sigmaOPlusOmega_props_224 oβ).2.2.2 x |>.mp hx
        have hle : ∀ j, j ∈ omega V → app (omegaRec β succ) j ∈ app (omegaRec (app seq n) succ) j :=
          omega_induction (fun j => app (omegaRec β succ) j ∈ app (omegaRec (app seq n) succ) j)
            (by definable)
            (by rw [omegaRec_zero (by definable), omegaRec_zero (by definable)]; exact hβn)
            (fun j hj ih => by
              rw [omegaRec_succ (by definable) hj, omegaRec_succ (by definable) hj]
              have oj : Ord (app (omegaRec (app seq n) succ) j) :=
                omega_induction (fun m => Ord (app (omegaRec (app seq n) succ) m)) (by definable)
                  (by rw [omegaRec_zero (by definable)]; exact o_n)
                  (fun m hm ihm => by rw [omegaRec_succ (by definable) hm]; exact ihm.succ) j hj
              have ob : Ord (app (omegaRec β succ) j) :=
                omega_induction (fun m => Ord (app (omegaRec β succ) m)) (by definable)
                  (by rw [omegaRec_zero (by definable)]; exact oβ)
                  (fun m hm ihm => by rw [omegaRec_succ (by definable) hm]; exact ihm.succ) j hj
              rcases ob.succ.trichotomy oj.succ with h | h | h
              · exact h
              · exfalso
                have hmem_s : app (omegaRec (app seq n) succ) j ∈ succ (app (omegaRec β succ) j) :=
                  h.symm ▸ self_mem_succ _
                rcases mem_succ.mp hmem_s with hlt | heq
                · exact mem_not_self _ (oj.1 _ ih _ hlt)
                · exact mem_not_self _ (heq ▸ ih)
              · exact (mem_not_self _ (ob.succ.1 _ h _ (mem_succ.mpr (Or.inr rfl)) |>
                  fun h' => by
                    rcases mem_succ.mp h' with h'' | heq
                    · exact oj.1 _ ih _ h''
                    · exact heq ▸ ih)).elim)
        exact ((sigmaOPlusOmega_props_224 o_n).2.2.2 x).mpr
          ⟨k, hk, (omega_induction (fun m => Ord (app (omegaRec (app seq n) succ) m)) (by definable)
            (by rw [omegaRec_zero (by definable)]; exact o_n)
            (fun m hm ihm => by rw [omegaRec_succ (by definable) hm]; exact ihm.succ) k hk).1
            _ (hle k hk) x hxk⟩
      have hs1_in : app seq (succ n) ∈ sigmaOPlusOmegaSq α :=
        (hSq_iff _).mpr ⟨succ (succ n), succ_mem_omega (succ_mem_omega hn), by
          rw [hs (succ n) (succ_mem_omega hn)]
          exact (sigmaOPlusOmega_props_224 (by rw [hs n hn]; exact (sigmaOPlusOmega_props_224 o_n).1)).2.2.1⟩
      rw [hs n hn] at hs1_in
      rcases oSO.trichotomy (sigmaOPlusOmega_props_224 o_n).1 with hlt | heq | hgt
      · exact oSq.1 _ hs1_in _ hlt
      · exact heq ▸ hs1_in
      · exact (mem_not_self _ (hsub _ hgt)).elim
    have hSO_VK : sigmaOPlusOmega β ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ) (oκ.1 _ hSqκ _ hSO_Sq))
    refine ⟨sigmaOPlusOmega β, hSO_VK, hSO_Sq,
      (isOrdM_iff (trans_vRank oκ.succ) hSO_VK).mpr oSO, hβSO, ?_⟩
    intro γ hγ
    have hsγ : succ γ ∈ sigmaOPlusOmega β := hlimSO.2.2 γ hγ
    have hsγ_VK : succ γ ∈ vRank (succ κ) :=
      ord_mem_vRank oκ.succ (oκ.succ.mem_trans (self_mem_succ κ)
        (oκ.1 _ hSqκ _ (oSq.1 _ hSO_Sq _ hsγ)))
    exact ⟨succ γ, hsγ_VK, hsγ, fun _ _ => mem_succ⟩
  have dpSq : UP IsVModel (Ctx.nil V).more
      (fun M i => ∀ α, α ∈ i.2 → ∃ μ, μ ∈ M ∧ μ ∈ i.2 ∧
        IsOrdM M μ ∧ α ∈ μ ∧
        ∀ β, β ∈ μ → ∃ ν, ν ∈ M ∧ ν ∈ μ ∧
          IsOrdM M ν ∧ β ∈ ν ∧
          ∀ γ, γ ∈ ν → ∃ sγ, sγ ∈ M ∧ sγ ∈ ν ∧
            ∀ z, z ∈ M → (z ∈ sγ ↔ z ∈ γ ∨ z = γ)) :=
    UP.ball isVM_tr224 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
        (UP.and (UP.isOrdM .last)
          (UP.and (UP.mem UT.last.old .last)
            (UP.ball isVM_tr224 .last
              (UP.ex (UP.and (UP.mem .last UT.last.old.old)
                (UP.and (UP.isOrdM .last)
                  (UP.and (UP.mem UT.last.old .last)
                    (UP.ball isVM_tr224 .last
                      (UP.ex (UP.and (UP.mem .last UT.last.old.old)
                        (UP.all (UP.iff (UP.mem .last UT.last.old)
                          (UP.or (UP.mem .last UT.last.old.old) (UP.eq .last UT.last.old.old))))))))))))))))
  let v1 : (Ctx.nil V).more.I → Fin 1 → V := fun i _ => i.2
  have hn1 : NamesU (Γ := (Ctx.nil V).more) v1 := by
    constructor; rintro _ (rfl | ⟨_, h, _⟩)
    · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
    · exact h.elim
  obtain ⟨φS, hφS⟩ := dpSq.compile hn1
  have htgt := ((hφS _ hMK ((), κ) ((InM.nil _ ()).more hκ_VK)).symm.trans
    ((ep.2 φS (fun _ => κ) (fun _ => hκ_VK)).trans
    (hφS _ hMH ((), app p κ) ((InM.nil _ ()).more (ep.1.app hκ_VK))))).mp hsrc
  rw [hpκ] at htgt
  intro α hαH
  have oα : Ord α := oH.mem hαH
  obtain ⟨μ, hμVH, hμH, hordM_μ, hαμ, hcl_μ⟩ := htgt α hαH
  have oμ : Ord μ := (isOrdM_iff hTH hμVH).mp hordM_μ
  have hSO_in_μ : ∀ β, β ∈ μ → sigmaOPlusOmega β ∈ μ := fun β hβ => by
    obtain ⟨ν, hνVH, hνμ, hordM_ν, hβν, hsucc_ν⟩ := hcl_μ β hβ
    have oν : Ord ν := (isOrdM_iff hTH hνVH).mp hordM_ν
    have hsucc_real : ∀ γ, γ ∈ ν → succ γ ∈ ν := fun γ hγ => by
      obtain ⟨sγ, hsγVH, hsγν, heq⟩ := hsucc_ν γ hγ
      have hsγ_eq : sγ = succ γ := ext fun z =>
        ⟨fun hz => mem_succ.mpr ((heq z (hTH _ hsγVH z hz)).mp hz),
         fun hz => (heq z (by
           rcases mem_succ.mp hz with h' | rfl
           · exact hTH _ (hTH _ hνVH γ hγ) z h'
           · exact hTH _ hνVH z hγ)).mpr (mem_succ.mp hz)⟩
      rwa [← hsγ_eq]
    have oβ : Ord β := oμ.mem hβ
    let s := omegaRec β succ
    have hm_ν : ∀ n, n ∈ omega V → app s n ∈ ν :=
      omega_induction (fun n => app s n ∈ ν) (by definable)
        (by unfold s; rw [omegaRec_zero (by definable)]; exact hβν)
        (fun n hn ih => by unfold s; rw [omegaRec_succ (by definable) hn]; exact hsucc_real _ ih)
    have ⟨oSO, _, _, hSO_iff⟩ := sigmaOPlusOmega_props_224 oβ
    have hsub_ν : sigmaOPlusOmega β ⊆ ν := fun x hx => by
      obtain ⟨n, hn, hxn⟩ := (hSO_iff x).mp hx
      exact oν.1 _ (hm_ν n hn) x hxn
    rcases oSO.trichotomy oν with hlt | heq | hgt
    · exact oμ.1 _ hνμ _ hlt
    · exact heq ▸ hνμ
    · exact (mem_not_self _ (hsub_ν _ hgt)).elim
  let seq := omegaRec α sigmaOPlusOmega
  have hmem_μ : ∀ n, n ∈ omega V → app seq n ∈ μ :=
    omega_induction (fun n => app seq n ∈ μ) (by definable)
      (by unfold seq; rw [omegaRec_zero dSO]; exact hαμ)
      (fun n hn ih => by unfold seq; rw [omegaRec_succ dSO hn]; exact hSO_in_μ _ ih)
  have ⟨oSq, _, _, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_224 oα
  have hsub_μ : sigmaOPlusOmegaSq α ⊆ μ := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := (hSq_iff x).mp hx
    exact oμ.1 _ (hmem_μ n hn) x hxn
  rcases oSq.trichotomy oμ with hlt | heq | hgt
  · exact oH.1 _ hμH _ hlt
  · exact heq ▸ hμH
  · exact (mem_not_self _ (hsub_μ _ hgt)).elim

private theorem r0_fixes_sigmaOPlusOmega_224 {H r α : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oα : Ord α) (_hαH : α ∈ H) (hα'H : sigmaOPlusOmega α ∈ H) (hα_fix : app r α = α) :
    app r (sigmaOPlusOmega α) = sigmaOPlusOmega α := by
  let α' := sigmaOPlusOmega α
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have ⟨_, _, hα_in_α', hα'_iff⟩ := sigmaOPlusOmega_props_224 oα
  let seq := omegaRec α succ
  have h0 : app seq ∅ = α := omegaRec_zero (by definable)
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = succ (app seq n) :=
    fun n hn => omegaRec_succ (by definable) hn
  have hmem_α' : ∀ n, n ∈ omega V → app seq n ∈ α' :=
    omega_induction (fun n => app seq n ∈ α') (by definable)
      (by rw [h0]; exact hα_in_α')
      (fun n hn ih => by
        have ⟨_, hlim, _, _⟩ := sigmaOPlusOmega_props_224 oα
        rw [hs n hn]; exact hlim.2.2 _ ih)
  have hfix_n : ∀ n, n ∈ omega V → app r (app seq n) = app seq n :=
    omega_induction (fun n => app r (app seq n) = app seq n) (by definable)
      (by rw [h0]; exact hα_fix)
      (fun n hn ih => by
        rw [hs n hn]
        have hmH : app seq n ∈ H := oH.mem_trans hα'H (hmem_α' n hn)
        have hsmH : succ (app seq n) ∈ H := cH.limit _ hmH
        rw [elem_fixes_succ_224 cH er (ord_mem_vRank oH hmH) (ord_mem_vRank oH hsmH), ih])
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hα'M : α' ∈ vRank H := ord_mem_vRank oH hα'H
  have hg_fun : IsFun (graph (omega V) (app seq)) (omega V) α' := isFun_graph (by definable) hmem_α'
  have hgM : graph (omega V) (app seq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hα'M) _ (mem_funcs.mpr hg_fun)
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_224 cH er
  have hfwd_src : ∀ β, β ∈ α' →
      ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) (app seq) ∧ β ∈ y := by
    intro β hβ
    obtain ⟨n, hn, hβn⟩ := (hα'_iff β).mp hβ
    exact ⟨n, hTH _ hwM _ hn, hn, app seq n, hTH _ hα'M _ (hmem_α' n hn),
      hg_fun.op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hβn⟩
  have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ β, β ∈ i.2 →
        ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
    UP.ball isVM_tr224 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP.ex (UP.and (UP.opMem isVM_tr224 UT.last.old .last UT.last.old.old.old.old)
          (UP.mem UT.last.old.old .last)))))
  have hfwd := (up_emb3_224
    (p := fun M w' g' α'' => ∀ β, β ∈ α'' →
      ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ β ∈ y)
    dpFwd cH er hwM hgM hα'M).mp hfwd_src
  rw [hfixω] at hfwd
  refine ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
  · obtain ⟨n, _, hn, y, hyM, hony, hβy⟩ := hfwd β hβ
    have hnM : n ∈ vRank H := hTH _ hwM _ hn
    have hsnM : app seq n ∈ vRank H := hTH _ hα'M _ (hmem_α' n hn)
    have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r (graph (omega V) (app seq)) → z = app r (app seq n) := by
      have dpU : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
        UP.all (UP.imp (UP.opMem isVM_tr224 UT.last.old.old .last UT.last.old.old.old)
          (UP.eq .last UT.last.old))
      have h := (up_emb3_224
        (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
        dpU cH er hgM hnM hsnM).mp
        (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph (by definable) hn))
      rwa [elem_fixes_mem_omega_224 cH er n hn] at h
    have hyeq : y = app seq n := (huniq y hyM hony).trans (hfix_n n hn)
    exact (hα'_iff β).mpr ⟨n, hn, hyeq ▸ hβy⟩
  · obtain ⟨n, hn, hβn⟩ := (hα'_iff β).mp hβ
    have hsnM : app seq n ∈ vRank H := hTH _ hα'M _ (hmem_α' n hn)
    have hsub : app seq n ⊆ α' := fun γ hγ => (hα'_iff γ).mpr ⟨n, hn, hγ⟩
    have hsub_r : app r (app seq n) ⊆ app r α' :=
      (up_emb2_224 (UP.isSubM UT.last.old .last) cH er hsnM hα'M).mp
        ((isSubM_iff hTH hsnM).mpr hsub)
      |> (isSubM_iff hTH (er.1.app hsnM)).mp
    rw [hfix_n n hn] at hsub_r
    exact hsub_r β hβn

private theorem r0_fixes_sigmaOPlusOmegaSq_224 {H r α : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (oα : Ord α) (_hαH : α ∈ H) (hSqH : sigmaOPlusOmegaSq α ∈ H) (hα_fix : app r α = α)
    (hcl_H : ∀ β, β ∈ H → sigmaOPlusOmega β ∈ H) :
    app r (sigmaOPlusOmegaSq α) = sigmaOPlusOmegaSq α := by
  let αSq := sigmaOPlusOmegaSq α
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have dSO : T₁ (sigmaOPlusOmega (V := V)) := sigmaOPlusOmega_def_224
  have ⟨_, _, hα_in_Sq, _, hSq_iff⟩ := sigmaOPlusOmegaSq_props_224 oα
  let seq := omegaRec α sigmaOPlusOmega
  have h0 : app seq ∅ = α := omegaRec_zero dSO
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = sigmaOPlusOmega (app seq n) :=
    fun n hn => omegaRec_succ dSO hn
  have hord_n : ∀ n, n ∈ omega V → Ord (app seq n) :=
    omega_induction (fun n => Ord (app seq n)) (by definable)
      (by rw [h0]; exact oα)
      (fun n hn ih => by rw [hs n hn]; exact (sigmaOPlusOmega_props_224 ih).1)
  have hmem_Sq : ∀ n, n ∈ omega V → app seq n ∈ αSq :=
    omega_induction (fun n => app seq n ∈ αSq) (by definable)
      (by rw [h0]; exact hα_in_Sq)
      (fun n hn _ => by
        have o_n := hord_n n hn
        exact (hSq_iff _).mpr ⟨succ (succ n), succ_mem_omega (succ_mem_omega hn), by
          rw [hs (succ n) (succ_mem_omega hn), hs n hn]
          exact (sigmaOPlusOmega_props_224 (sigmaOPlusOmega_props_224 o_n).1).2.2.1⟩)
  have hfix_n : ∀ n, n ∈ omega V → app r (app seq n) = app seq n :=
    omega_induction (fun n => app r (app seq n) = app seq n) (by definable)
      (by rw [h0]; exact hα_fix)
      (fun n hn ih => by
        rw [hs n hn]
        have hmH : app seq n ∈ H := oH.mem_trans hSqH (hmem_Sq n hn)
        have hsmH : sigmaOPlusOmega (app seq n) ∈ H := hcl_H _ hmH
        exact r0_fixes_sigmaOPlusOmega_224 cH er (hord_n n hn) hmH hsmH ih)
  have hwM : omega V ∈ vRank H := ord_mem_vRank oH cH.omega_mem
  have hSqM : αSq ∈ vRank H := ord_mem_vRank oH hSqH
  have hg_fun : IsFun (graph (omega V) (app seq)) (omega V) αSq := isFun_graph (by definable) hmem_Sq
  have hgM : graph (omega V) (app seq) ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hwM hSqM) _ (mem_funcs.mpr hg_fun)
  have hfixω : app r (omega V) = omega V := elem_fixes_omega_224 cH er
  have hfwd_src : ∀ β, β ∈ αSq →
      ∃ n, n ∈ vRank H ∧ n ∈ omega V ∧ ∃ y, y ∈ vRank H ∧ op n y ∈ graph (omega V) (app seq) ∧ β ∈ y := by
    intro β hβ
    obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
    exact ⟨n, hTH _ hwM _ hn, hn, app seq n, hTH _ hSqM _ (hmem_Sq n hn),
      hg_fun.op_mem.mpr ⟨hn, (app_graph (by definable) hn).symm⟩, hβn⟩
  have dpFwd : UP IsVModel (Ctx.nil V).more.more.more
      (fun M i => ∀ β, β ∈ i.2 →
        ∃ n, n ∈ M ∧ n ∈ i.1.1.2 ∧ ∃ y, y ∈ M ∧ op n y ∈ i.1.2 ∧ β ∈ y) :=
    UP.ball isVM_tr224 .last
      (UP.ex (UP.and (UP.mem .last UT.last.old.old.old.old)
        (UP.ex (UP.and (UP.opMem isVM_tr224 UT.last.old .last UT.last.old.old.old.old)
          (UP.mem UT.last.old.old .last)))))
  have hfwd := (up_emb3_224
    (p := fun M w' g' α'' => ∀ β, β ∈ α'' →
      ∃ n, n ∈ M ∧ n ∈ w' ∧ ∃ y, y ∈ M ∧ op n y ∈ g' ∧ β ∈ y)
    dpFwd cH er hwM hgM hSqM).mp hfwd_src
  rw [hfixω] at hfwd
  refine ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩
  · obtain ⟨n, _, hn, y, hyM, hony, hβy⟩ := hfwd β hβ
    have hnM : n ∈ vRank H := hTH _ hwM _ hn
    have hsnM : app seq n ∈ vRank H := hTH _ hSqM _ (hmem_Sq n hn)
    have huniq : ∀ z, z ∈ vRank H → op n z ∈ app r (graph (omega V) (app seq)) → z = app r (app seq n) := by
      have dpU : UP IsVModel (Ctx.nil V).more.more.more
          (fun M i => ∀ z, z ∈ M → op i.1.2 z ∈ i.1.1.2 → z = i.2) :=
        UP.all (UP.imp (UP.opMem isVM_tr224 UT.last.old.old .last UT.last.old.old.old)
          (UP.eq .last UT.last.old))
      have h := (up_emb3_224
        (p := fun M g' n' y' => ∀ z, z ∈ M → op n' z ∈ g' → z = y')
        dpU cH er hgM hnM hsnM).mp
        (fun z _ hz => (hg_fun.op_mem.mp hz).2.trans (app_graph (by definable) hn))
      rwa [elem_fixes_mem_omega_224 cH er n hn] at h
    have hyeq : y = app seq n := (huniq y hyM hony).trans (hfix_n n hn)
    exact (hSq_iff β).mpr ⟨n, hn, hyeq ▸ hβy⟩
  · obtain ⟨n, hn, hβn⟩ := (hSq_iff β).mp hβ
    have hsnM : app seq n ∈ vRank H := hTH _ hSqM _ (hmem_Sq n hn)
    have hsub : app seq n ⊆ αSq := fun γ hγ => (hSq_iff γ).mpr ⟨n, hn, hγ⟩
    have hsub_r : app r (app seq n) ⊆ app r αSq :=
      (up_emb2_224 (UP.isSubM UT.last.old .last) cH er hsnM hSqM).mp
        ((isSubM_iff hTH hsnM).mpr hsub)
      |> (isSubM_iff hTH (er.1.app hsnM)).mp
    rw [hfix_n n hn] at hsub_r
    exact hsub_r β hβn

private theorem iterOrdSeq_mem_vRank_224 {H r z₀ : V} (_cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hz₀ : z₀ ∈ vRank H) :
    ∀ n, n ∈ omega V → app (iterOrdSeq r z₀) n ∈ vRank H := by
  let seq := iterOrdSeq r z₀
  have dr : T₁ (app r) := by definable
  have h0 : app seq ∅ = z₀ := by unfold seq iterOrdSeq; exact omegaRec_zero dr
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = app r (app seq n) := fun n hn => by
    unfold seq iterOrdSeq; exact omegaRec_succ dr hn
  exact omega_induction (fun n => app seq n ∈ vRank H) (by unfold seq iterOrdSeq; definable)
    (by rw [h0]; exact hz₀)
    (fun n hn ih => by rw [hs n hn]; exact er.1.app ih)

private theorem iterOrdSeq_mem_fixed_224 {H r D z₀ : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hDM : D ∈ vRank H) (hDfix : app r D = D) (hz₀D : z₀ ∈ D) :
    ∀ n, n ∈ omega V → app (iterOrdSeq r z₀) n ∈ D := by
  have hTH : TransSet (vRank H) := trans_vRank cH.ord
  let seq := iterOrdSeq r z₀
  have dr : T₁ (app r) := by definable
  have h0 : app seq ∅ = z₀ := by unfold seq iterOrdSeq; exact omegaRec_zero dr
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = app r (app seq n) := fun n hn => by
    unfold seq iterOrdSeq; exact omegaRec_succ dr hn
  refine omega_induction (fun n => app seq n ∈ D) (by unfold seq iterOrdSeq; definable)
    (by rw [h0]; exact hz₀D) ?_
  intro n hn ih
  rw [hs n hn]
  have hM : app seq n ∈ vRank H := hTH _ hDM _ ih
  have h := (up_emb2_224 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er hM hDM).mp ih
  rwa [hDfix] at h

/-- Strict monotonicity (in `∈`) and injectivity of the ordinal orbit `dSeq = iterOrdSeq r δstar`,
proved purely via `foundation` and elementarity of `r`. -/
private theorem dSeq_strict_mono_and_inj_224 {H r κ σ_O δstar : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hκH : κ ∈ H) (hfixκ : app r κ = κ)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H) (hσ_fix : app r σ_O = σ_O)
    (hδσ : δstar ∈ σ_O) (hκδ : κ ⊆ δstar) (hmov : app r δstar ≠ δstar) :
    let dSeq := iterOrdSeq r δstar
    (∀ n, n ∈ omega V → app dSeq n ∈ σ_O) ∧
    (∀ n, n ∈ omega V → κ ⊆ app dSeq n) ∧
    (∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n)) ∧
    (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app dSeq m ∈ app dSeq n) ∧
    (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app dSeq m ≠ app dSeq n) := by
  intro dSeq
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have dr : T₁ (app r) := by definable
  have hd0 : app dSeq ∅ = δstar := by unfold dSeq iterOrdSeq; exact omegaRec_zero dr
  have hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r (app dSeq n) := fun n hn => by
    unfold dSeq iterOrdSeq; exact omegaRec_succ dr hn
  have hσM : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  have hδM : δstar ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH hδσ)
  have hd_in_σ : ∀ n, n ∈ omega V → app dSeq n ∈ σ_O :=
    iterOrdSeq_mem_fixed_224 cH er hσM hσ_fix hδσ
  have hd_M : ∀ n, n ∈ omega V → app dSeq n ∈ vRank H := fun n hn =>
    hTH _ hσM _ (hd_in_σ n hn)
  have hd_κ : ∀ n, n ∈ omega V → κ ⊆ app dSeq n :=
    omega_induction (fun n => κ ⊆ app dSeq n) (by unfold dSeq iterOrdSeq; definable)
      (by rw [hd0]; exact hκδ)
      (fun n hn ih => by
        rw [hds n hn]
        have h := (up_emb2_224 (UP.isSubM UT.last.old .last) cH er hκM (hd_M n hn)).mp
          ((isSubM_iff hTH hκM).mpr ih)
        rw [hfixκ] at h
        exact (isSubM_iff hTH (hfixκ ▸ er.1.app hκM)).mp h)
  have oδ : Ord δstar := oσ.mem hδσ
  have orδ : Ord (app r δstar) := oσ.mem (by
    have := hd_in_σ (succ ∅) (succ_mem_omega empty_mem_omega)
    rwa [hds ∅ empty_mem_omega, hd0] at this)
  have hlt0 : δstar ∈ app r δstar := by
    rcases oδ.trichotomy orδ with hlt | heq | hgt
    · exact hlt
    · exact (hmov heq.symm).elim
    · exfalso
      have hdesc : ∀ n, n ∈ omega V → app dSeq (succ n) ∈ app dSeq n :=
        omega_induction (fun n => app dSeq (succ n) ∈ app dSeq n)
          (by unfold dSeq iterOrdSeq; definable)
          (by rw [hds ∅ empty_mem_omega, hd0]; exact hgt)
          (fun n hn ih => by
            rw [hds (succ n) (succ_mem_omega hn), hds n hn]
            have h := (up_emb2_224 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er
              (hd_M (succ n) (succ_mem_omega hn)) (hd_M n hn)).mp ih
            rwa [hds n hn] at h)
      let A := repl (omega V) (app dSeq)
      have hAne : A ≠ ∅ := fun h => by
        have hmem0 : app dSeq ∅ ∈ A :=
          (mem_repl (by unfold dSeq iterOrdSeq; definable)).mpr ⟨∅, empty_mem_omega, rfl⟩
        exact not_mem_empty (app dSeq ∅) (h ▸ hmem0)
      obtain ⟨m, hmA, hmin⟩ := foundation hAne
      obtain ⟨n, hn, rfl⟩ := (mem_repl (by unfold dSeq iterOrdSeq; definable)).mp hmA
      exact hmin (app dSeq (succ n)) (hdesc n hn)
        ((mem_repl (by unfold dSeq iterOrdSeq; definable)).mpr ⟨succ n, succ_mem_omega hn, rfl⟩)
  have hstep_lt : ∀ n, n ∈ omega V → app dSeq n ∈ app dSeq (succ n) :=
    omega_induction (fun n => app dSeq n ∈ app dSeq (succ n))
      (by unfold dSeq iterOrdSeq; definable)
      (by rw [hds ∅ empty_mem_omega, hd0]; exact hlt0)
      (fun n hn ih => by
        rw [hds (succ n) (succ_mem_omega hn), hds n hn]
        have h := (up_emb2_224 (p := fun _ a b => a ∈ b) (.mem UT.last.old .last) cH er
          (hd_M n hn) (hd_M (succ n) (succ_mem_omega hn))).mp ih
        rwa [hds n hn] at h)
  have hmono : ∀ n, n ∈ omega V → ∀ m, m ∈ omega V → m ∈ n → app dSeq m ∈ app dSeq n :=
    omega_induction (fun n => ∀ m, m ∈ omega V → m ∈ n → app dSeq m ∈ app dSeq n)
      (by unfold dSeq iterOrdSeq; definable)
      (fun _ _ hm => (not_mem_empty _ hm).elim)
      (fun n hn ih m hm hmsn => by
        rcases mem_succ.mp hmsn with hlt | rfl
        · exact (oσ.mem (hd_in_σ (succ n) (succ_mem_omega hn))).1 _ (hstep_lt n hn) _ (ih m hm hlt)
        · exact hstep_lt m hm)
  exact ⟨hd_in_σ, hd_κ, hstep_lt, fun m hm n hn hmn => hmono n hn m hm hmn,
    fun m hm n hn hmn heq => mem_not_self _ (heq ▸ hmono n hn m hm hmn)⟩

/-- Pairwise distinctness of the function orbit `fSeq = iterOrdSeq r (graph (vRank lam) (app r))`,
proved cleanly from `dSeq` being strictly increasing and `δstar` being the `∈`-minimal
`r`-moved ordinal in `σ_O` above `κ`. -/
private theorem restrict_graph_orbit_inj_224 {H r κ σ_O lam δstar : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hκH : κ ∈ H) (hfixκ : app r κ = κ)
    (oσ : Ord σ_O) (hσH : σ_O ∈ H) (hσ_fix : app r σ_O = σ_O)
    (olam : Ord lam) (hσ_sub_lam : σ_O ⊆ lam)
    (hδσ : δstar ∈ σ_O) (hκδ : κ ⊆ δstar) (hmov : app r δstar ≠ δstar)
    (hmin : ∀ y, y ∈ δstar → y ∉ sep σ_O (fun δ => κ ⊆ δ ∧ app r δ ≠ δ))
    (hf₀F : IsFun (graph (vRank lam) (app r)) (vRank lam) (vRank lam))
    (hf₀M : graph (vRank lam) (app r) ∈ vRank H) :
    let fSeq := iterOrdSeq r (graph (vRank lam) (app r))
    ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app fSeq m ≠ app fSeq n := by
  intro fSeq
  let dSeq := iterOrdSeq r δstar
  let f₀ := graph (vRank lam) (app r)
  have oH : Ord H := cH.ord
  have hTH : TransSet (vRank H) := trans_vRank oH
  have dr : T₁ (app r) := by definable
  have hf0 : app fSeq ∅ = f₀ := by unfold fSeq iterOrdSeq; exact omegaRec_zero dr
  have hfs : ∀ n, n ∈ omega V → app fSeq (succ n) = app r (app fSeq n) := fun n hn => by
    unfold fSeq iterOrdSeq; exact omegaRec_succ dr hn
  have hd0 : app dSeq ∅ = δstar := by unfold dSeq iterOrdSeq; exact omegaRec_zero dr
  have hds : ∀ n, n ∈ omega V → app dSeq (succ n) = app r (app dSeq n) := fun n hn => by
    unfold dSeq iterOrdSeq; exact omegaRec_succ dr hn
  have hσM : σ_O ∈ vRank H := ord_mem_vRank oH hσH
  have hκM : κ ∈ vRank H := ord_mem_vRank oH hκH
  obtain ⟨hd_in_σ, _, _, hd_mono, _⟩ :=
    dSeq_strict_mono_and_inj_224 cH er hκH hfixκ oσ hσH hσ_fix hδσ hκδ hmov
  have hf_M : ∀ n, n ∈ omega V → app fSeq n ∈ vRank H :=
    iterOrdSeq_mem_vRank_224 cH er hf₀M
  have hd_M : ∀ n, n ∈ omega V → app dSeq n ∈ vRank H := fun n hn =>
    hTH _ hσM _ (hd_in_σ n hn)
  have hfix_below_0 : ∀ α, α ∈ δstar → κ ⊆ α → op α α ∈ f₀ := fun α hα hκα => by
    have hα_in_σ : α ∈ σ_O := oσ.1 δstar hδσ α hα
    have hfixα : app r α = α := Classical.byContradiction fun hne =>
      hmin α hα ((mem_sep (by definable)).mpr ⟨hα_in_σ, hκα, hne⟩)
    refine hf₀F.op_mem.mpr ⟨ord_mem_vRank olam (hσ_sub_lam α hα_in_σ), ?_⟩
    rw [app_graph (by definable) (ord_mem_vRank olam (hσ_sub_lam α hα_in_σ)), hfixα]
  have hnot_fix_0 : op δstar δstar ∉ f₀ := fun hmem => by
    have h := (hf₀F.op_mem.mp hmem).2
    rw [app_graph (by definable) (ord_mem_vRank olam (hσ_sub_lam δstar hδσ))] at h
    exact hmov h.symm
  have hfix_below : ∀ n, n ∈ omega V → ∀ α, α ∈ app dSeq n → κ ⊆ α → op α α ∈ app fSeq n := by
    refine omega_induction (fun n => ∀ α, α ∈ app dSeq n → κ ⊆ α → op α α ∈ app fSeq n)
      (by unfold fSeq dSeq iterOrdSeq; definable)
      (by rw [hd0, hf0]; exact hfix_below_0) ?_
    intro n hn ih
    rw [hds n hn, hfs n hn]
    have dpFix : UP IsVModel (Ctx.nil V).more.more.more
        (fun M i => ∀ α, α ∈ i.1.1.2 →
          (∀ z, z ∈ i.1.2 → z ∈ α) → op α α ∈ i.2) :=
      UP.ball isVM_tr224 UT.last.old.old
        (UP.imp
          (UP.ball isVM_tr224 UT.last.old.old (UP.mem .last UT.last.old))
          (UP.opMem isVM_tr224 .last .last UT.last.old))
    have htgt := (up_emb3_224
      (p := fun M δ' κ' f' => ∀ α, α ∈ δ' → (∀ z, z ∈ κ' → z ∈ α) → op α α ∈ f')
      dpFix cH er (hd_M n hn) hκM (hf_M n hn)).mp ih
    rwa [hfixκ] at htgt
  have hnot_fix : ∀ n, n ∈ omega V → op (app dSeq n) (app dSeq n) ∉ app fSeq n := by
    refine omega_induction (fun n => op (app dSeq n) (app dSeq n) ∉ app fSeq n)
      (by unfold fSeq dSeq iterOrdSeq; definable)
      (by rw [hd0, hf0]; exact hnot_fix_0) ?_
    intro n hn ih hmem
    rw [hds n hn, hfs n hn] at hmem
    exact ih ((elem_op_mem_iff_224 cH er (hd_M n hn) (hd_M n hn) (hf_M n hn)).mpr hmem)
  intro m hm n hn hmn heq
  have hlt : app dSeq m ∈ app dSeq n := hd_mono m hm n hn hmn
  have hκm : κ ⊆ app dSeq m :=
    (dSeq_strict_mono_and_inj_224 cH er hκH hfixκ oσ hσH hσ_fix hδσ hκδ hmov).2.1 m hm
  have hmem : op (app dSeq m) (app dSeq m) ∈ app fSeq n := hfix_below n hn (app dSeq m) hlt hκm
  rw [← heq] at hmem
  exact hnot_fix m hm hmem

/-! ## Section 3: Generic Pure-`ZF` Lemmas (`Wave 112 Gen-224`) -/

/-- **Generic `k`-shift rigidity**: for any `r`-fixed endomorphism `f ∈ vRank H` well-defined
& single-valued along the orbit with `app f (seq ∅) = seq (iterSucc224 k ∅)`,
`app f (seq n) = seq (iterSucc224 k n)` for all `n ∈ omega V`. -/
private theorem r0_fixed_endo_k_shift_eq_224 {H r z₀ f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hz₀ : z₀ ∈ vRank H)
    (hfM : f ∈ vRank H) (hffix : app r f = f) (k : Nat)
    (h0 : app f (app (iterOrdSeq r z₀) ∅) = app (iterOrdSeq r z₀) (iterSucc224 k ∅))
    (hmem : ∀ n, n ∈ omega V →
      op (app (iterOrdSeq r z₀) n) (app f (app (iterOrdSeq r z₀) n)) ∈ f)
    (huniq : ∀ n, n ∈ omega V → ∀ z, z ∈ vRank H →
      op (app (iterOrdSeq r z₀) n) z ∈ f → z = app f (app (iterOrdSeq r z₀) n)) :
    ∀ n, n ∈ omega V →
      app f (app (iterOrdSeq r z₀) n) = app (iterOrdSeq r z₀) (iterSucc224 k n) := by
  let seq := iterOrdSeq r z₀
  have dr : T₁ (app r) := by definable
  have hs : ∀ n, n ∈ omega V → app seq (succ n) = app r (app seq n) := fun n hn => by
    unfold seq iterOrdSeq; exact omegaRec_succ dr hn
  have hmem_seq : ∀ n, n ∈ omega V → app seq n ∈ vRank H :=
    iterOrdSeq_mem_vRank_224 cH er hz₀
  have hkdef : T₁ (fun x : V => iterSucc224 k x) := iterSucc224_definable k
  refine omega_induction
    (fun n => app f (app seq n) = app seq (iterSucc224 k n))
    (by
      have dseq : T₁ (fun x : V => app seq x) := by unfold seq iterOrdSeq; definable
      have df : T₁ (fun x : V => app f x) := by definable
      have h1 : T₁ (fun x : V => app seq (iterSucc224 k x)) := fun {_ _} dx => dseq (hkdef dx)
      exact fun {_ _} dx => DP.eq (df (dseq dx)) (h1 dx))
    h0 ?_
  intro n hn ih
  have hnM : app seq n ∈ vRank H := hmem_seq n hn
  have hyM : app f (app seq n) ∈ vRank H := elem_app_mem_vRank_of_mem_224 cH hfM (hmem n hn)
  have hsh := elem_app_eq_224 cH er hfM hnM hyM (hmem n hn) (huniq n hn)
  rw [hffix, ← hs n hn] at hsh
  rw [hsh, ih, ← hs (iterSucc224 k n) (iterSucc224_mem_omega k hn), ← iterSucc224_succ k n]


/-- For every `n ∈ omega V` and `k : Nat`, `∅ ∈ n + (k + 1)`. -/
private theorem empty_mem_iterSucc224_pos (k : Nat) {n : V} (hn : n ∈ omega V) :
    (∅ : V) ∈ iterSucc224 (k + 1) n := by
  have h1 : ∀ m, m ∈ omega V → (∅ : V) ∈ succ m :=
    omega_induction (fun m => (∅ : V) ∈ succ m) (by definable)
      (self_mem_succ ∅) (fun _ _ ih => mem_succ.mpr (Or.inl ih))
  induction k with
  | zero => exact h1 n hn
  | succ k ih => exact mem_succ.mpr (Or.inl ih)



/-! ## Section 3b: Generic Wave 114 Rigidity Lemmas -/

private theorem succ_mem_succ_of_mem_omega_224 {m n : V} (hm : m ∈ omega V) (hn : n ∈ omega V)
    (hmn : m ∈ n) : succ m ∈ succ n := by
  have om : Ord m := ord_omega.mem hm
  have on : Ord n := ord_omega.mem hn
  rcases om.succ.trichotomy on with h | h | h
  · exact mem_succ.mpr (Or.inl h)
  · exact mem_succ.mpr (Or.inr h)
  · exfalso
    rcases mem_succ.mp h with h1 | h2
    · exact mem_not_self m (om.mem_trans h1 hmn)
    · rw [← h2] at hmn
      exact mem_not_self n hmn

private theorem iterSucc224_mono (k : Nat) {m n : V} (hm : m ∈ omega V) (hn : n ∈ omega V)
    (hmn : m ∈ n) : iterSucc224 k m ∈ iterSucc224 k n := by
  induction k with
  | zero => exact hmn
  | succ k ih =>
    exact succ_mem_succ_of_mem_omega_224
      (iterSucc224_mem_omega k hm) (iterSucc224_mem_omega k hn) ih

/-- **Generic Theorem 1 (`Wave 114 Gen-224`)**:
An `r`-fixed endomorphism `f ∈ vRank H` with `app f (seq ∅) = seq k` and
`app f (app f (seq ∅)) = seq ∅` along a strictly injective orbit `seq` must satisfy
`k = 0 ∧ ∀ n ∈ omega V, app f (seq n) = seq n`. -/
private theorem r0_fixed_involution_must_be_id_224 {H r z₀ f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hz₀ : z₀ ∈ vRank H)
    (hinj : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n →
      app (iterOrdSeq r z₀) m ≠ app (iterOrdSeq r z₀) n)
    (hfM : f ∈ vRank H) (hffix : app r f = f) (k : Nat)
    (h0 : app f (app (iterOrdSeq r z₀) ∅) = app (iterOrdSeq r z₀) (iterSucc224 k ∅))
    (hmem : ∀ n, n ∈ omega V →
      op (app (iterOrdSeq r z₀) n) (app f (app (iterOrdSeq r z₀) n)) ∈ f)
    (huniq : ∀ n, n ∈ omega V → ∀ z, z ∈ vRank H →
      op (app (iterOrdSeq r z₀) n) z ∈ f → z = app f (app (iterOrdSeq r z₀) n))
    (hinv : app f (app f (app (iterOrdSeq r z₀) ∅)) = app (iterOrdSeq r z₀) ∅) :
    k = 0 ∧ ∀ n, n ∈ omega V → app f (app (iterOrdSeq r z₀) n) = app (iterOrdSeq r z₀) n := by
  have hfeq := r0_fixed_endo_k_shift_eq_224 cH er hz₀ hfM hffix k h0 hmem huniq
  have hk0 : k = 0 := by
    cases k with
    | zero => rfl
    | succ k' =>
      exfalso
      have hff : app f (app f (app (iterOrdSeq r z₀) ∅)) =
          app (iterOrdSeq r z₀) (iterSucc224 ((k' + 1) + (k' + 1)) ∅) := by
        rw [h0, hfeq _ (iterSucc224_mem_omega (k' + 1) empty_mem_omega), iterSucc224_add]
      rw [hinv] at hff
      have hpos : (∅ : V) ∈ iterSucc224 ((k' + 1) + (k' + 1)) (∅ : V) := by
        have hadd : (k' + 1) + (k' + 1) = ((k' + k') + 1) + 1 := by omega
        rw [hadd]
        exact empty_mem_iterSucc224_pos ((k' + k') + 1) empty_mem_omega
      exact hinj (∅ : V) empty_mem_omega _ (iterSucc224_mem_omega ((k' + 1) + (k' + 1)) empty_mem_omega)
        hpos hff
  refine ⟨hk0, ?_⟩
  subst hk0
  intro n hn
  simpa [iterSucc224] using hfeq n hn

/-- **Generic Theorem 2 (`Wave 114 Gen-224`, `⊢ False`)**:
Refutes any `r`-fixed endomorphism `f ∈ vRank H` with `app f (seq ∅) = seq (k + 1)` and
`app f (app f (seq n)) = seq n` at any `n ∈ omega V`. -/
private theorem no_r0_fixed_nontrivial_involution_224 {H r z₀ f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hz₀ : z₀ ∈ vRank H)
    (hinj : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n →
      app (iterOrdSeq r z₀) m ≠ app (iterOrdSeq r z₀) n)
    (hfM : f ∈ vRank H) (hffix : app r f = f) (k : Nat)
    (h0 : app f (app (iterOrdSeq r z₀) ∅) = app (iterOrdSeq r z₀) (iterSucc224 (k + 1) ∅))
    (hmem : ∀ n, n ∈ omega V →
      op (app (iterOrdSeq r z₀) n) (app f (app (iterOrdSeq r z₀) n)) ∈ f)
    (huniq : ∀ n, n ∈ omega V → ∀ z, z ∈ vRank H →
      op (app (iterOrdSeq r z₀) n) z ∈ f → z = app f (app (iterOrdSeq r z₀) n))
    {n : V} (hn : n ∈ omega V)
    (hinv : app f (app f (app (iterOrdSeq r z₀) n)) = app (iterOrdSeq r z₀) n) : False := by
  have hfeq := r0_fixed_endo_k_shift_eq_224 cH er hz₀ hfM hffix (k + 1) h0 hmem huniq
  have hff : app f (app f (app (iterOrdSeq r z₀) n)) =
      app (iterOrdSeq r z₀) (iterSucc224 ((k + 1) + (k + 1)) n) := by
    rw [hfeq n hn, hfeq _ (iterSucc224_mem_omega (k + 1) hn), iterSucc224_add]
  rw [hinv] at hff
  have hpos : n ∈ iterSucc224 ((k + 1) + (k + 1)) n := by
    have hadd : (k + 1) + (k + 1) = (k + k + 1) + 1 := by omega
    rw [hadd]
    exact iterSucc224_pos_mem (k + k + 1) hn
  exact hinj n hn _ (iterSucc224_mem_omega ((k + 1) + (k + 1)) hn) hpos hff

/-- **Generic Theorem 3 (`Wave 114 Gen-224`)**:
For any `p k : Nat` and `r`-fixed endomorphism `f ∈ vRank H` with `app f (seq ∅) = seq (k + 1)`,
proves `iterApp224 f (p + 1) (seq n) = seq (n + (p + 1) * (k + 1))` and refutes
`iterApp224 f (p + 1) (seq n) = seq n` at any `n ∈ omega V`. -/
private theorem r0_fixed_iterApp_and_no_finite_period_224 {H r z₀ f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hz₀ : z₀ ∈ vRank H)
    (hinj : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n →
      app (iterOrdSeq r z₀) m ≠ app (iterOrdSeq r z₀) n)
    (hfM : f ∈ vRank H) (hffix : app r f = f) (p k : Nat)
    (h0 : app f (app (iterOrdSeq r z₀) ∅) = app (iterOrdSeq r z₀) (iterSucc224 (k + 1) ∅))
    (hmem : ∀ n, n ∈ omega V →
      op (app (iterOrdSeq r z₀) n) (app f (app (iterOrdSeq r z₀) n)) ∈ f)
    (huniq : ∀ n, n ∈ omega V → ∀ z, z ∈ vRank H →
      op (app (iterOrdSeq r z₀) n) z ∈ f → z = app f (app (iterOrdSeq r z₀) n)) :
    (∀ n, n ∈ omega V →
      iterApp224 f (p + 1) (app (iterOrdSeq r z₀) n) =
        app (iterOrdSeq r z₀) (iterSucc224 ((p + 1) * (k + 1)) n)) ∧
    (∀ n, n ∈ omega V →
      iterApp224 f (p + 1) (app (iterOrdSeq r z₀) n) = app (iterOrdSeq r z₀) n → False) := by
  have hfeq := r0_fixed_endo_k_shift_eq_224 cH er hz₀ hfM hffix (k + 1) h0 hmem huniq
  have hiter : ∀ m, ∀ n, n ∈ omega V →
      iterApp224 f m (app (iterOrdSeq r z₀) n) =
        app (iterOrdSeq r z₀) (iterSucc224 (m * (k + 1)) n) := by
    intro m
    induction m with
    | zero =>
      intro n _
      simp [iterApp224, iterSucc224]
    | succ m ih =>
      intro n hn
      change app f (iterApp224 f m (app (iterOrdSeq r z₀) n)) = _
      rw [ih n hn, hfeq _ (iterSucc224_mem_omega (m * (k + 1)) hn), iterSucc224_add]
      have hmul : (k + 1) + m * (k + 1) = (m + 1) * (k + 1) := by
        rw [Nat.succ_mul, Nat.add_comm]
      rw [hmul]
  refine ⟨hiter (p + 1), ?_⟩
  intro n hn heq
  rw [hiter (p + 1) n hn] at heq
  have hpos_nat : (p + 1) * (k + 1) = (p * (k + 1) + k) + 1 := by
    rw [Nat.succ_mul]; omega
  have hpos : n ∈ iterSucc224 ((p + 1) * (k + 1)) n := by
    rw [hpos_nat]
    exact iterSucc224_pos_mem (p * (k + 1) + k) hn
  exact hinj n hn _ (iterSucc224_mem_omega ((p + 1) * (k + 1)) hn) hpos heq.symm

/-- **Generic Theorem 4 (`Wave 114 Gen-224`)**:
Strict order-preservation and inflationarity on `dSeq` for any `r`-fixed `k`-shift
endomorphism `f ∈ vRank H`. -/
private theorem r0_fixed_dSeq_strictly_order_preserving_224 {H r σ_O δstar f : V}
    (cH : ClosedRank H) (er : Elementary (vRank H) r)
    (hδM : δstar ∈ vRank H)
    (hd_mono : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n →
      app (iterOrdSeq r δstar) m ∈ app (iterOrdSeq r δstar) n)
    (hfM : f ∈ vRank H) (hffix : app r f = f) (k : Nat)
    (h0 : app f (app (iterOrdSeq r δstar) ∅) = app (iterOrdSeq r δstar) (iterSucc224 k ∅))
    (hmem : ∀ n, n ∈ omega V →
      op (app (iterOrdSeq r δstar) n) (app f (app (iterOrdSeq r δstar) n)) ∈ f)
    (huniq : ∀ n, n ∈ omega V → ∀ z, z ∈ vRank H →
      op (app (iterOrdSeq r δstar) n) z ∈ f → z = app f (app (iterOrdSeq r δstar) n)) :
    let _ := σ_O
    (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n →
      app f (app (iterOrdSeq r δstar) m) ∈ app f (app (iterOrdSeq r δstar) n)) ∧
    (k = 0 → ∀ n, n ∈ omega V → app f (app (iterOrdSeq r δstar) n) = app (iterOrdSeq r δstar) n) ∧
    (∀ k', k = k' + 1 → ∀ n, n ∈ omega V →
      app (iterOrdSeq r δstar) n ∈ app f (app (iterOrdSeq r δstar) n)) := by
  have hfeq := r0_fixed_endo_k_shift_eq_224 cH er hδM hfM hffix k h0 hmem huniq
  refine ⟨?_, ?_, ?_⟩
  · intro m hm n hn hmn
    rw [hfeq m hm, hfeq n hn]
    exact hd_mono _ (iterSucc224_mem_omega k hm) _ (iterSucc224_mem_omega k hn)
      (iterSucc224_mono k hm hn hmn)
  · intro hk0 n hn
    subst hk0
    simpa [iterSucc224] using hfeq n hn
  · intro k' hk n hn
    subst hk
    rw [hfeq n hn]
    exact hd_mono n hn _ (iterSucc224_mem_omega (k' + 1) hn) (iterSucc224_pos_mem k' hn)

/-- **Generic Theorem 6 (`Wave 114 Gen-224`, `⊢ False`)**:
Refutes any `r`-fixed endomorphism `f ∈ vRank H` fixing `seq ∅` while collapsing
any `seq (succ n)` (`n ∈ omega V`) back to `seq ∅` along a strictly injective orbit `seq`. -/
private theorem no_r0_fixed_retract_collapsing_orbit_224 {H r z₀ f : V} (cH : ClosedRank H)
    (er : Elementary (vRank H) r) (hz₀ : z₀ ∈ vRank H)
    (hinj : ∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n →
      app (iterOrdSeq r z₀) m ≠ app (iterOrdSeq r z₀) n)
    (hfM : f ∈ vRank H) (hffix : app r f = f)
    (h0 : app f (app (iterOrdSeq r z₀) ∅) = app (iterOrdSeq r z₀) ∅)
    (hmem : ∀ n, n ∈ omega V →
      op (app (iterOrdSeq r z₀) n) (app f (app (iterOrdSeq r z₀) n)) ∈ f)
    (huniq : ∀ n, n ∈ omega V → ∀ z, z ∈ vRank H →
      op (app (iterOrdSeq r z₀) n) z ∈ f → z = app f (app (iterOrdSeq r z₀) n))
    {n : V} (hn : n ∈ omega V)
    (hcol : app f (app (iterOrdSeq r z₀) (succ n)) = app (iterOrdSeq r z₀) ∅) : False := by
  have hfeq := r0_fixed_endo_k_shift_eq_224 cH er hz₀ hfM hffix 0 h0 hmem huniq
  have heq : app (iterOrdSeq r z₀) (succ n) = app (iterOrdSeq r z₀) ∅ := by
    have h1 := hfeq (succ n) (succ_mem_omega hn)
    simpa [iterSucc224] using h1.symm.trans hcol
  have hpos : (∅ : V) ∈ succ n := empty_mem_iterSucc224_pos 0 hn
  exact hinj ∅ empty_mem_omega (succ n) (succ_mem_omega hn) hpos heq.symm

/-! ## Section 4: Master Setup & Public Theorems 1–6 (`Wave 114 Gen-224`) -/

private theorem oneExtendible_w114_setup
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let e₀ := graph (vRank σ_O) (app r₀)
      let L₀ := graph (vRank σ_ω) (app r₀)
      let M₀ := graph (vRank σ_sq) (app r₀)
      let eSeq := iterOrdSeq r₀ e₀
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ L₀
      let MSeq := iterOrdSeq r₀ M₀
      ClosedRank H ∧
      Elementary (vRank H) r₀ ∧
      Ord σ_O ∧
      e₀ ∈ vRank H ∧ δstar ∈ vRank H ∧ L₀ ∈ vRank H ∧ M₀ ∈ vRank H ∧
      (∀ n, n ∈ omega V → app dSeq n ∈ σ_O) ∧
      (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app dSeq m ∈ app dSeq n) ∧
      (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app eSeq m ≠ app eSeq n) ∧
      (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app dSeq m ≠ app dSeq n) ∧
      (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app LSeq m ≠ app LSeq n) ∧
      (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app MSeq m ≠ app MSeq n) := by
  obtain ⟨_, hκH, _, _, cH⟩ := OneExtendible.props oκ oH ep cp
  obtain ⟨t₀, x₀, et₀, hx₀κ, hmov₀, hfixκ, _, hstep, hmem_all, _, hasc, _, _⟩ :=
    oneExtendible_intI3_forces_strict_pow2_omega_chain oκ oH ep cp hq cqc hcκ
  let r₀ := app p t₀
  let uSeq := iterOrdSeq r₀ (trace p κ κ)
  let ρ : V → V := fun n => app (kRank κ κ) (app uSeq n)
  let σ_O : V := un (repl (omega V) ρ)
  let σ_ω : V := sigmaOPlusOmega σ_O
  let σ_sq : V := sigmaOPlusOmegaSq σ_O
  let e₀ : V := graph (vRank σ_O) (app r₀)
  let L₀ : V := graph (vRank σ_ω) (app r₀)
  let M₀ : V := graph (vRank σ_sq) (app r₀)
  have er₀ : Elementary (vRank H) r₀ := oneExtendible_push_elementary oκ oH ep cp et₀
  have hTH : TransSet (vRank H) := trans_vRank oH
  have dr₀ : T₁ (app r₀) := by definable
  obtain ⟨oσ, hσH, hlimσ, hσ_fix, hρ_mem_σ, hρ_shift⟩ :=
    sigmaO_props_224 oκ oH ep cp er₀ hfixκ hstep (fun n hn => (hmem_all n hn).1) hasc
  have hcl_H : ∀ α, α ∈ H → sigmaOPlusOmega α ∈ H :=
    oneExtendible_target_closed_plus_omega_224 oκ oH ep cp
  have hcl_sq_H : ∀ α, α ∈ H → sigmaOPlusOmegaSq α ∈ H :=
    oneExtendible_target_closed_plus_omega_sq_224 oκ oH ep cp
  have hσωH : σ_ω ∈ H := hcl_H σ_O hσH
  have hσsqH : σ_sq ∈ H := hcl_sq_H σ_O hσH
  have ⟨oσω, hlimσω, hσ_in_σω, _⟩ := sigmaOPlusOmega_props_224 oσ
  have ⟨oσsq, _, hσ_in_σsq, hσω_in_σsq, _⟩ := sigmaOPlusOmegaSq_props_224 oσ
  have hσω_fix : app r₀ σ_ω = σ_ω :=
    r0_fixes_sigmaOPlusOmega_224 cH er₀ oσ hσH hσωH hσ_fix
  have hσsq_fix : app r₀ σ_sq = σ_sq :=
    r0_fixes_sigmaOPlusOmegaSq_224 cH er₀ oσ hσH hσsqH hσ_fix hcl_H
  obtain ⟨he₀F, _, _⟩ := elementary_restrict_fixed_rank_224 cH er₀ oσ hσH hσ_fix
  obtain ⟨hL₀F, _, _⟩ := elementary_restrict_fixed_rank_224 cH er₀ oσω hσωH hσω_fix
  obtain ⟨hM₀F, _, _⟩ := elementary_restrict_fixed_rank_224 cH er₀ oσsq hσsqH hσsq_fix
  have hVσsqM : vRank σ_sq ∈ vRank H := vRank_mem_vRank oH hσsqH
  have hsuccσH : succ σ_O ∈ H := cH.limit σ_O hσH
  have hVsuccσM : vRank (succ σ_O) ∈ vRank H := vRank_mem_vRank oH hsuccσH
  have he₀M : e₀ ∈ vRank H :=
    hTH _ hVsuccσM _ (fun_mem_vRank_succ_of_limit_224 oσ hlimσ he₀F)
  have hL₀M : L₀ ∈ vRank H := by
    have hL₀_in_Vsuccσω : L₀ ∈ vRank (succ σ_ω) :=
      fun_mem_vRank_succ_of_limit_224 oσω hlimσω hL₀F
    have hsucc_in_σsq : succ σ_ω ∈ σ_sq := (sigmaOPlusOmegaSq_props_224 oσ).2.1.2.2 σ_ω hσω_in_σsq
    exact hTH _ hVσsqM _ (vRank_mono_mem oσsq hsucc_in_σsq L₀ hL₀_in_Vsuccσω)
  have hM₀M : M₀ ∈ vRank H :=
    hTH _ (vRank_limit_funcs oH cH.omega_mem cH.limit hVσsqM hVσsqM) M₀ (mem_funcs.mpr hM₀F)
  have hκ_sub_ρ0 : κ ⊆ ρ ∅ := by
    have h := oneExtendible_kappa_sub_kRank_trace oκ oH ep cp
    have hu0 : app uSeq ∅ = trace p κ κ := by
      unfold uSeq iterOrdSeq; rw [omegaRec_zero dr₀]
    simpa [ρ, hu0] using h
  let S := sep σ_O (fun δ => κ ⊆ δ ∧ app r₀ δ ≠ δ)
  have hρ0_S : ρ ∅ ∈ S := (mem_sep (by definable)).mpr
    ⟨hρ_mem_σ ∅ empty_mem_omega, hκ_sub_ρ0, fun heq => by
      have h1 : app r₀ (ρ ∅) = ρ (succ ∅) := hρ_shift ∅ empty_mem_omega
      rw [heq] at h1
      have hlt : ρ ∅ ∈ ρ (succ ∅) := hasc ∅ empty_mem_omega
      rw [← h1] at hlt
      exact mem_not_self (ρ ∅) hlt⟩
  have hSne : S ≠ ∅ := fun h => not_mem_empty (ρ ∅) (h ▸ hρ0_S)
  obtain ⟨δstar, hδS, hδmin⟩ := foundation hSne
  obtain ⟨hδσ, hκδ, hδmov⟩ := (mem_sep (by definable)).mp hδS
  have hδM : δstar ∈ vRank H := ord_mem_vRank oH (oH.mem_trans hσH hδσ)
  have hσ_sub_σω : σ_O ⊆ σ_ω := fun x hx => oσω.1 _ hσ_in_σω x hx
  have hσ_sub_σsq : σ_O ⊆ σ_sq := fun x hx => oσsq.1 _ hσ_in_σsq x hx
  have hE_inj := restrict_graph_orbit_inj_224 cH er₀ hκH hfixκ oσ hσH hσ_fix oσ
    (fun _ h => h) hδσ hκδ hδmov hδmin he₀F he₀M
  obtain ⟨hd_in_σ, _, _, hd_mono, hD_inj⟩ :=
    dSeq_strict_mono_and_inj_224 cH er₀ hκH hfixκ oσ hσH hσ_fix hδσ hκδ hδmov
  have hL_inj := restrict_graph_orbit_inj_224 cH er₀ hκH hfixκ oσ hσH hσ_fix oσω
    hσ_sub_σω hδσ hκδ hδmov hδmin hL₀F hL₀M
  have hM_inj := restrict_graph_orbit_inj_224 cH er₀ hκH hfixκ oσ hσH hσ_fix oσsq
    hσ_sub_σsq hδσ hκδ hδmov hδmin hM₀F hM₀M
  exact ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ,
    he₀M, hδM, hL₀M, hM₀M, hd_in_σ, hd_mono, hE_inj, hD_inj, hL_inj, hM_inj⟩

/-- **Theorem 1 (`Wave 114 Gen-224`)**:
For ANY `r₀`-fixed endomorphism `f ∈ vRank H` and `k : Nat` with `app f (seq ∅) = seq k`
AND `app f (app f (seq ∅)) = seq ∅`, proves `k = 0 ∧ ∀ n ∈ omega V, app f (seq n) = seq n`
simultaneously across all four Laver orbits (`eSeq, dSeq, LSeq, MSeq`). -/
theorem oneExtendible_intI3_r0_fixed_involution_in_laver_orbit_must_be_identity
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
      ∀ (k : Nat) f, f ∈ vRank H → app r₀ f = f →
        (app f (app eSeq ∅) = app eSeq (Nat.rec ∅ (fun _ => succ) k) →
          (∀ n, n ∈ omega V → op (app eSeq n) (app f (app eSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app eSeq n) z ∈ f → z = app f (app eSeq n)) →
          app f (app f (app eSeq ∅)) = app eSeq ∅ →
          k = 0 ∧ ∀ n, n ∈ omega V → app f (app eSeq n) = app eSeq n) ∧
        (app f (app dSeq ∅) = app dSeq (Nat.rec ∅ (fun _ => succ) k) →
          (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
          app f (app f (app dSeq ∅)) = app dSeq ∅ →
          k = 0 ∧ ∀ n, n ∈ omega V → app f (app dSeq n) = app dSeq n) ∧
        (app f (app LSeq ∅) = app LSeq (Nat.rec ∅ (fun _ => succ) k) →
          (∀ n, n ∈ omega V → op (app LSeq n) (app f (app LSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app LSeq n) z ∈ f → z = app f (app LSeq n)) →
          app f (app f (app LSeq ∅)) = app LSeq ∅ →
          k = 0 ∧ ∀ n, n ∈ omega V → app f (app LSeq n) = app LSeq n) ∧
        (app f (app MSeq ∅) = app MSeq (Nat.rec ∅ (fun _ => succ) k) →
          (∀ n, n ∈ omega V → op (app MSeq n) (app f (app MSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app MSeq n) z ∈ f → z = app f (app MSeq n)) →
          app f (app f (app MSeq ∅)) = app MSeq ∅ →
          k = 0 ∧ ∀ n, n ∈ omega V → app f (app MSeq n) = app MSeq n) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _,
    he₀M, hδM, hL₀M, hM₀M, _, _, hE_inj, hD_inj, hL_inj, hM_inj⟩ :=
    oneExtendible_w114_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun k f hfM hffix => ?_⟩
  simp only [nat_rec_eq_iterSucc224]
  exact ⟨fun h0 hm hu hi => r0_fixed_involution_must_be_id_224 cH er₀ he₀M hE_inj hfM hffix k h0 hm hu hi,
         fun h0 hm hu hi => r0_fixed_involution_must_be_id_224 cH er₀ hδM hD_inj hfM hffix k h0 hm hu hi,
         fun h0 hm hu hi => r0_fixed_involution_must_be_id_224 cH er₀ hL₀M hL_inj hfM hffix k h0 hm hu hi,
         fun h0 hm hu hi => r0_fixed_involution_must_be_id_224 cH er₀ hM₀M hM_inj hfM hffix k h0 hm hu hi⟩

/-- **Theorem 2 (`Wave 114 Gen-224`, `⊢ False`)**:
Refutes any `r₀`-fixed endomorphism `f ∈ vRank H` with `app f (seq ∅) = seq (k + 1)` AND
`app f (app f (seq n)) = seq n` at any `n ∈ omega V` on any of the four Laver orbits
(`eSeq, dSeq, LSeq, MSeq`). -/
theorem no_1extendible_intI3_with_r0_fixed_nontrivial_involution_in_laver_orbit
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
      ∀ (k : Nat) f, f ∈ vRank H → app r₀ f = f →
        (app f (app eSeq ∅) = app eSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
          (∀ n, n ∈ omega V → op (app eSeq n) (app f (app eSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app eSeq n) z ∈ f → z = app f (app eSeq n)) →
          ∀ n, n ∈ omega V → app f (app f (app eSeq n)) = app eSeq n → False) ∧
        (app f (app dSeq ∅) = app dSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
          (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
          ∀ n, n ∈ omega V → app f (app f (app dSeq n)) = app dSeq n → False) ∧
        (app f (app LSeq ∅) = app LSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
          (∀ n, n ∈ omega V → op (app LSeq n) (app f (app LSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app LSeq n) z ∈ f → z = app f (app LSeq n)) →
          ∀ n, n ∈ omega V → app f (app f (app LSeq n)) = app LSeq n → False) ∧
        (app f (app MSeq ∅) = app MSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
          (∀ n, n ∈ omega V → op (app MSeq n) (app f (app MSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app MSeq n) z ∈ f → z = app f (app MSeq n)) →
          ∀ n, n ∈ omega V → app f (app f (app MSeq n)) = app MSeq n → False) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _,
    he₀M, hδM, hL₀M, hM₀M, _, _, hE_inj, hD_inj, hL_inj, hM_inj⟩ :=
    oneExtendible_w114_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun k f hfM hffix => ?_⟩
  simp only [nat_rec_eq_iterSucc224]
  exact ⟨fun h0 hm hu _ hn hi => no_r0_fixed_nontrivial_involution_224 cH er₀ he₀M hE_inj hfM hffix k h0 hm hu hn hi,
         fun h0 hm hu _ hn hi => no_r0_fixed_nontrivial_involution_224 cH er₀ hδM hD_inj hfM hffix k h0 hm hu hn hi,
         fun h0 hm hu _ hn hi => no_r0_fixed_nontrivial_involution_224 cH er₀ hL₀M hL_inj hfM hffix k h0 hm hu hn hi,
         fun h0 hm hu _ hn hi => no_r0_fixed_nontrivial_involution_224 cH er₀ hM₀M hM_inj hfM hffix k h0 hm hu hn hi⟩

/-- **Theorem 3 (`Wave 114 Gen-224`, `⊢ False`)**:
For ANY `p k : Nat` and `r₀`-fixed endomorphism `f ∈ vRank H` with `app f (seq ∅) = seq (k + 1)`,
proves `iterApp224 f (p + 1) (seq n) = seq (n + (p + 1) * (k + 1))` AND refutes
`iterApp224 f (p + 1) (seq n) = seq n` at ANY `n ∈ omega V` across all four Laver orbits
(`eSeq, dSeq, LSeq, MSeq`). -/
theorem no_1extendible_intI3_with_r0_fixed_finite_period_pos_shift_endo_on_laver_orbit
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
      ∀ (m k : Nat) f, f ∈ vRank H → app r₀ f = f →
        (app f (app eSeq ∅) = app eSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
          (∀ n, n ∈ omega V → op (app eSeq n) (app f (app eSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app eSeq n) z ∈ f → z = app f (app eSeq n)) →
          (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app eSeq n) =
            app eSeq (Nat.rec n (fun _ => succ) ((m + 1) * (k + 1)))) ∧
          (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app eSeq n) = app eSeq n → False)) ∧
        (app f (app dSeq ∅) = app dSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
          (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
          (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app dSeq n) =
            app dSeq (Nat.rec n (fun _ => succ) ((m + 1) * (k + 1)))) ∧
          (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app dSeq n) = app dSeq n → False)) ∧
        (app f (app LSeq ∅) = app LSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
          (∀ n, n ∈ omega V → op (app LSeq n) (app f (app LSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app LSeq n) z ∈ f → z = app f (app LSeq n)) →
          (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app LSeq n) =
            app LSeq (Nat.rec n (fun _ => succ) ((m + 1) * (k + 1)))) ∧
          (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app LSeq n) = app LSeq n → False)) ∧
        (app f (app MSeq ∅) = app MSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
          (∀ n, n ∈ omega V → op (app MSeq n) (app f (app MSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app MSeq n) z ∈ f → z = app f (app MSeq n)) →
          (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app MSeq n) =
            app MSeq (Nat.rec n (fun _ => succ) ((m + 1) * (k + 1)))) ∧
          (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app MSeq n) = app MSeq n → False)) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _,
    he₀M, hδM, hL₀M, hM₀M, _, _, hE_inj, hD_inj, hL_inj, hM_inj⟩ :=
    oneExtendible_w114_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun m k f hfM hffix => ?_⟩
  simp only [nat_rec_eq_iterSucc224]
  exact ⟨fun h0 hm hu => r0_fixed_iterApp_and_no_finite_period_224 cH er₀ he₀M hE_inj hfM hffix m k h0 hm hu,
         fun h0 hm hu => r0_fixed_iterApp_and_no_finite_period_224 cH er₀ hδM hD_inj hfM hffix m k h0 hm hu,
         fun h0 hm hu => r0_fixed_iterApp_and_no_finite_period_224 cH er₀ hL₀M hL_inj hfM hffix m k h0 hm hu,
         fun h0 hm hu => r0_fixed_iterApp_and_no_finite_period_224 cH er₀ hM₀M hM_inj hfM hffix m k h0 hm hu⟩

/-- **Theorem 4 (`Wave 114 Gen-224`)**:
For ANY `k : Nat` and `r₀`-fixed endomorphism `f ∈ vRank H` with `app f (dSeq ∅) = dSeq k`,
proves strict `∈`-order preservation and inflationarity on `dSeq`. -/
theorem oneExtendible_intI3_r0_fixed_shift_endo_strictly_order_preserving_on_dSeq
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let dSeq := iterOrdSeq r₀ δstar
      ∀ (k : Nat) f, f ∈ vRank H → app r₀ f = f →
        app f (app dSeq ∅) = app dSeq (Nat.rec ∅ (fun _ => succ) k) →
        (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
        (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
        (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app f (app dSeq m) ∈ app f (app dSeq n)) ∧
        (k = 0 → ∀ n, n ∈ omega V → app f (app dSeq n) = app dSeq n) ∧
        (∀ k', k = k' + 1 → ∀ n, n ∈ omega V → app dSeq n ∈ app f (app dSeq n)) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _,
    _, hδM, _, _, _, hd_mono, _, _, _, _⟩ :=
    oneExtendible_w114_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun k f hfM hffix h0 hm hu => ?_⟩
  rw [nat_rec_eq_iterSucc224] at h0
  exact r0_fixed_dSeq_strictly_order_preserving_224 (σ_O := ∅) cH er₀ hδM hd_mono hfM hffix k h0 hm hu

/-- **Theorem 5 (`Wave 114 Gen-224`, `⊢ False`)**:
Refutes any `r₀`-fixed endomorphism `f ∈ vRank H` with `app f (dSeq ∅) = dSeq k` that EITHER
reverses `∈`-order OR is strictly regressive on `dSeq`. -/
theorem no_1extendible_intI3_with_r0_fixed_order_reversing_or_regressive_shift_endo_on_dSeq
    {κ H p q c : V} (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (hq : IsIntElem (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∃ t₀ x₀ δstar,
      Elementary (vRank κ) t₀ ∧
      x₀ ∈ κ ∧ app t₀ x₀ ≠ x₀ ∧
      app (app p t₀) κ = κ ∧
      let r₀ := app p t₀
      let dSeq := iterOrdSeq r₀ δstar
      ∀ (k : Nat) f, f ∈ vRank H → app r₀ f = f →
        app f (app dSeq ∅) = app dSeq (Nat.rec ∅ (fun _ => succ) k) →
        (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
        (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
        ((∃ m, m ∈ omega V ∧ ∃ n, n ∈ omega V ∧ m ∈ n ∧ app f (app dSeq n) ∈ app f (app dSeq m)) ∨
         (∃ n, n ∈ omega V ∧ app f (app dSeq n) ∈ app dSeq n)) →
        False := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, oσ,
    _, hδM, _, _, hd_in_σ, hd_mono, _, _, _, _⟩ :=
    oneExtendible_w114_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun k f hfM hffix h0 hm hu hbad => ?_⟩
  rw [nat_rec_eq_iterSucc224] at h0
  obtain ⟨hpres, hzero, hpos⟩ :=
    r0_fixed_dSeq_strictly_order_preserving_224 (σ_O := ∅) cH er₀ hδM hd_mono hfM hffix k h0 hm hu
  have hfeq := r0_fixed_endo_k_shift_eq_224 cH er₀ hδM hfM hffix k h0 hm hu
  rcases hbad with ⟨m, hmω, n, hnω, hmn, hrev⟩ | ⟨n, hnω, hreg⟩
  · have hlt : app f (app (iterOrdSeq (app p t₀) δstar) m) ∈
        app f (app (iterOrdSeq (app p t₀) δstar) n) := hpres m hmω n hnω hmn
    have ho_m : Ord (app f (app (iterOrdSeq (app p t₀) δstar) m)) := by
      rw [hfeq m hmω]; exact oσ.mem (hd_in_σ _ (iterSucc224_mem_omega k hmω))
    exact mem_not_self _ (ho_m.mem_trans hrev hlt)
  · cases k with
    | zero =>
      rw [hzero rfl n hnω] at hreg
      exact mem_not_self _ hreg
    | succ k' =>
      have hlt : app (iterOrdSeq (app p t₀) δstar) n ∈
          app f (app (iterOrdSeq (app p t₀) δstar) n) := hpos k' rfl n hnω
      have ho_n : Ord (app (iterOrdSeq (app p t₀) δstar) n) := oσ.mem (hd_in_σ n hnω)
      exact mem_not_self _ (ho_n.mem_trans hreg hlt)

/-- **Theorem 6 (`Wave 114 Gen-224`, `⊢ False`)**:
Refutes any `r₀`-fixed endomorphism `f ∈ vRank H` fixing `seq ∅` while collapsing any
`seq (succ n)` (`n ∈ omega V`) back to `seq ∅` on any of the four Laver orbits
(`eSeq, dSeq, LSeq, MSeq`). -/
theorem no_1extendible_intI3_with_r0_fixed_retract_collapsing_laver_orbit_to_base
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
      let σ_ω := sigmaOPlusOmega σ_O
      let σ_sq := sigmaOPlusOmegaSq σ_O
      let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
      let dSeq := iterOrdSeq r₀ δstar
      let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
      let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
      ∀ f, f ∈ vRank H → app r₀ f = f →
        (app f (app eSeq ∅) = app eSeq ∅ →
          (∀ n, n ∈ omega V → op (app eSeq n) (app f (app eSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app eSeq n) z ∈ f → z = app f (app eSeq n)) →
          ∀ n, n ∈ omega V → app f (app eSeq (succ n)) = app eSeq ∅ → False) ∧
        (app f (app dSeq ∅) = app dSeq ∅ →
          (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
          ∀ n, n ∈ omega V → app f (app dSeq (succ n)) = app dSeq ∅ → False) ∧
        (app f (app LSeq ∅) = app LSeq ∅ →
          (∀ n, n ∈ omega V → op (app LSeq n) (app f (app LSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app LSeq n) z ∈ f → z = app f (app LSeq n)) →
          ∀ n, n ∈ omega V → app f (app LSeq (succ n)) = app LSeq ∅ → False) ∧
        (app f (app MSeq ∅) = app MSeq ∅ →
          (∀ n, n ∈ omega V → op (app MSeq n) (app f (app MSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app MSeq n) z ∈ f → z = app f (app MSeq n)) →
          ∀ n, n ∈ omega V → app f (app MSeq (succ n)) = app MSeq ∅ → False) := by
  obtain ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, cH, er₀, _,
    he₀M, hδM, hL₀M, hM₀M, _, _, hE_inj, hD_inj, hL_inj, hM_inj⟩ :=
    oneExtendible_w114_setup oκ oH ep cp hq cqc hcκ
  refine ⟨t₀, x₀, δstar, et₀, hx₀κ, hmov₀, hfixκ, fun f hfM hffix => ?_⟩
  exact ⟨fun h0 hm hu _ hn hcol => no_r0_fixed_retract_collapsing_orbit_224 cH er₀ he₀M hE_inj hfM hffix h0 hm hu hn hcol,
         fun h0 hm hu _ hn hcol => no_r0_fixed_retract_collapsing_orbit_224 cH er₀ hδM hD_inj hfM hffix h0 hm hu hn hcol,
         fun h0 hm hu _ hn hcol => no_r0_fixed_retract_collapsing_orbit_224 cH er₀ hL₀M hL_inj hfM hffix h0 hm hu hn hcol,
         fun h0 hm hu _ hn hcol => no_r0_fixed_retract_collapsing_orbit_224 cH er₀ hM₀M hM_inj hfM hffix h0 hm hu hn hcol⟩

end OneExtendibleTRLaverInvolutionAndOrderPreservingEndoCliff

/-! ## Section 5: `Bk.ModelsZFAxioms.*` Lifts -/

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_involution_in_laver_orbit_must_be_identity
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
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
        ∀ (k : Nat) f, f ∈ vRank H → app r₀ f = f →
          (app f (app eSeq ∅) = app eSeq (Nat.rec ∅ (fun _ => succ) k) →
            (∀ n, n ∈ omega V → op (app eSeq n) (app f (app eSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app eSeq n) z ∈ f → z = app f (app eSeq n)) →
            app f (app f (app eSeq ∅)) = app eSeq ∅ →
            k = 0 ∧ ∀ n, n ∈ omega V → app f (app eSeq n) = app eSeq n) ∧
          (app f (app dSeq ∅) = app dSeq (Nat.rec ∅ (fun _ => succ) k) →
            (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
            app f (app f (app dSeq ∅)) = app dSeq ∅ →
            k = 0 ∧ ∀ n, n ∈ omega V → app f (app dSeq n) = app dSeq n) ∧
          (app f (app LSeq ∅) = app LSeq (Nat.rec ∅ (fun _ => succ) k) →
            (∀ n, n ∈ omega V → op (app LSeq n) (app f (app LSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app LSeq n) z ∈ f → z = app f (app LSeq n)) →
            app f (app f (app LSeq ∅)) = app LSeq ∅ →
            k = 0 ∧ ∀ n, n ∈ omega V → app f (app LSeq n) = app LSeq n) ∧
          (app f (app MSeq ∅) = app MSeq (Nat.rec ∅ (fun _ => succ) k) →
            (∀ n, n ∈ omega V → op (app MSeq n) (app f (app MSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app MSeq n) z ∈ f → z = app f (app MSeq n)) →
            app f (app f (app MSeq ∅)) = app MSeq ∅ →
            k = 0 ∧ ∀ n, n ∈ omega V → app f (app MSeq n) = app MSeq n) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_involution_in_laver_orbit_must_be_identity oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_nontrivial_involution_in_laver_orbit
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
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
        ∀ (k : Nat) f, f ∈ vRank H → app r₀ f = f →
          (app f (app eSeq ∅) = app eSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
            (∀ n, n ∈ omega V → op (app eSeq n) (app f (app eSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app eSeq n) z ∈ f → z = app f (app eSeq n)) →
            ∀ n, n ∈ omega V → app f (app f (app eSeq n)) = app eSeq n → False) ∧
          (app f (app dSeq ∅) = app dSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
            (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
            ∀ n, n ∈ omega V → app f (app f (app dSeq n)) = app dSeq n → False) ∧
          (app f (app LSeq ∅) = app LSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
            (∀ n, n ∈ omega V → op (app LSeq n) (app f (app LSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app LSeq n) z ∈ f → z = app f (app LSeq n)) →
            ∀ n, n ∈ omega V → app f (app f (app LSeq n)) = app LSeq n → False) ∧
          (app f (app MSeq ∅) = app MSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
            (∀ n, n ∈ omega V → op (app MSeq n) (app f (app MSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app MSeq n) z ∈ f → z = app f (app MSeq n)) →
            ∀ n, n ∈ omega V → app f (app f (app MSeq n)) = app MSeq n → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_nontrivial_involution_in_laver_orbit oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_finite_period_pos_shift_endo_on_laver_orbit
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
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
        ∀ (m k : Nat) f, f ∈ vRank H → app r₀ f = f →
          (app f (app eSeq ∅) = app eSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
            (∀ n, n ∈ omega V → op (app eSeq n) (app f (app eSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app eSeq n) z ∈ f → z = app f (app eSeq n)) →
            (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app eSeq n) =
              app eSeq (Nat.rec n (fun _ => succ) ((m + 1) * (k + 1)))) ∧
            (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app eSeq n) = app eSeq n → False)) ∧
          (app f (app dSeq ∅) = app dSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
            (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
            (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app dSeq n) =
              app dSeq (Nat.rec n (fun _ => succ) ((m + 1) * (k + 1)))) ∧
            (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app dSeq n) = app dSeq n → False)) ∧
          (app f (app LSeq ∅) = app LSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
            (∀ n, n ∈ omega V → op (app LSeq n) (app f (app LSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app LSeq n) z ∈ f → z = app f (app LSeq n)) →
            (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app LSeq n) =
              app LSeq (Nat.rec n (fun _ => succ) ((m + 1) * (k + 1)))) ∧
            (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app LSeq n) = app LSeq n → False)) ∧
          (app f (app MSeq ∅) = app MSeq (Nat.rec ∅ (fun _ => succ) (k + 1)) →
            (∀ n, n ∈ omega V → op (app MSeq n) (app f (app MSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app MSeq n) z ∈ f → z = app f (app MSeq n)) →
            (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app MSeq n) =
              app MSeq (Nat.rec n (fun _ => succ) ((m + 1) * (k + 1)))) ∧
            (∀ n, n ∈ omega V → iterApp224 f (m + 1) (app MSeq n) = app MSeq n → False)) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_finite_period_pos_shift_endo_on_laver_orbit oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_intI3_r0_fixed_shift_endo_strictly_order_preserving_on_dSeq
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
        let dSeq := iterOrdSeq r₀ δstar
        ∀ (k : Nat) f, f ∈ vRank H → app r₀ f = f →
          app f (app dSeq ∅) = app dSeq (Nat.rec ∅ (fun _ => succ) k) →
          (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
          (∀ m, m ∈ omega V → ∀ n, n ∈ omega V → m ∈ n → app f (app dSeq m) ∈ app f (app dSeq n)) ∧
          (k = 0 → ∀ n, n ∈ omega V → app f (app dSeq n) = app dSeq n) ∧
          (∀ k', k = k' + 1 → ∀ n, n ∈ omega V → app dSeq n ∈ app f (app dSeq n)) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.oneExtendible_intI3_r0_fixed_shift_endo_strictly_order_preserving_on_dSeq oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_order_reversing_or_regressive_shift_endo_on_dSeq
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
        let dSeq := iterOrdSeq r₀ δstar
        ∀ (k : Nat) f, f ∈ vRank H → app r₀ f = f →
          app f (app dSeq ∅) = app dSeq (Nat.rec ∅ (fun _ => succ) k) →
          (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
          (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
          ((∃ m, m ∈ omega V ∧ ∃ n, n ∈ omega V ∧ m ∈ n ∧ app f (app dSeq n) ∈ app f (app dSeq m)) ∨
           (∃ n, n ∈ omega V ∧ app f (app dSeq n) ∈ app dSeq n)) →
          False :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_order_reversing_or_regressive_shift_endo_on_dSeq oκ oH ep cp hq cqc hcκ

theorem ModelsZFAxioms.no_1extendible_intI3_with_r0_fixed_retract_collapsing_laver_orbit_to_base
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
        let σ_ω := sigmaOPlusOmega σ_O
        let σ_sq := sigmaOPlusOmegaSq σ_O
        let eSeq := iterOrdSeq r₀ (graph (vRank σ_O) (app r₀))
        let dSeq := iterOrdSeq r₀ δstar
        let LSeq := iterOrdSeq r₀ (graph (vRank σ_ω) (app r₀))
        let MSeq := iterOrdSeq r₀ (graph (vRank σ_sq) (app r₀))
        ∀ f, f ∈ vRank H → app r₀ f = f →
          (app f (app eSeq ∅) = app eSeq ∅ →
            (∀ n, n ∈ omega V → op (app eSeq n) (app f (app eSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app eSeq n) z ∈ f → z = app f (app eSeq n)) →
            ∀ n, n ∈ omega V → app f (app eSeq (succ n)) = app eSeq ∅ → False) ∧
          (app f (app dSeq ∅) = app dSeq ∅ →
            (∀ n, n ∈ omega V → op (app dSeq n) (app f (app dSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app dSeq n) z ∈ f → z = app f (app dSeq n)) →
            ∀ n, n ∈ omega V → app f (app dSeq (succ n)) = app dSeq ∅ → False) ∧
          (app f (app LSeq ∅) = app LSeq ∅ →
            (∀ n, n ∈ omega V → op (app LSeq n) (app f (app LSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app LSeq n) z ∈ f → z = app f (app LSeq n)) →
            ∀ n, n ∈ omega V → app f (app LSeq (succ n)) = app LSeq ∅ → False) ∧
          (app f (app MSeq ∅) = app MSeq ∅ →
            (∀ n, n ∈ omega V → op (app MSeq n) (app f (app MSeq n)) ∈ f) →
            (∀ n, n ∈ omega V → ∀ z, z ∈ vRank H → op (app MSeq n) z ∈ f → z = app f (app MSeq n)) →
            ∀ n, n ∈ omega V → app f (app MSeq (succ n)) = app MSeq ∅ → False) :=
  letI := m.modelsZF.interface
  fun _ _ _ _ _ oκ oH ep cp hq cqc hcκ =>
    Bk.no_1extendible_intI3_with_r0_fixed_retract_collapsing_laver_orbit_to_base oκ oH ep cp hq cqc hcκ

end
end Bk
