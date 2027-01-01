import OneExtendibleFirstOrderTRCliffs

/-!
# End-to-End First-Order `ZF` `q`-Fixed-Cut Self-Lift `selfLiftFixed`, Unconditional `hInhab` Discharge ($0 < x_1 < x_2 < \dots < x_\infty \le \lambda(q) < \kappa$), Unbounded Stabilization Clock, & Zero-Choice Seed/Series Strict Aperiodicity

Built directly on top of `OneExtendibleFirstOrderTRCliffs.lean` (`[ZF V]` and `Bk.ModelsZFAxioms V`),
marking our **Historic `v2.50.0` & 240th Total Lean 4 Module Milestone** (`Wave 51 Gen-155`,
`v2.50.0-gen155`, `LW-473`..`LW-475`, **13th `extendible_cliff/` end-to-end first-order `ZF`
module**, 88th Adversarial Audit Report) across **all first-order models of `ZF`**
(**zero `AC`, zero `DC`**, fully compatible with externally nonstandard `omega V`):

1. **`Formula.sat_df` & `up3_step_iter_holds`
   (Universal `UP IsVModel` $\to$ `D₁` Compilation & `omega_induction` Engine):**
   Proves by structural induction on `Bk.Formula` that internal model satisfaction `φ.sat M v` is
   always first-order definable (`DP`), enabling every `UP IsVModel` invariant on `vRank κ` to
   propagate across all `n ∈ omega V` (including nonstandard `omega V`) under `iterOrdSeq q` in a
   single reusable lemma.

2. **`limitOrbitCeiling` & `selfLiftFixed_smallRowGood_and_crit`
   (Bypassing Both Non-Fixed Cut Escape `LW-471` and `cf = ω^V` Non-`ClosedRank` Vacuity `LW-474`):**
   - `limitOrbitCeiling q ξ := sup_{m ∈ ω^V} F^m(bin ξ ω^V)` (`F(α) = app q (succ α)`) produces for
     every `ξ ∈ κ` a genuine **`q`-fixed limit ordinal `η ∈ qFixedCuts κ q`** strictly above both
     `ξ` and `omega V` (even above `λ(q)` where `q` may fix `ξ`).
   - Gluing `selfLiftFixed κ q n := ⋃_{η ∈ qFixedCuts κ q} app (fixedCutIterTower q η) n` and
     transferring the unguarded relational invariant `CutSmallGoodM` via `up3_step_iter_holds`
     proves **`SmallRowGood κ (smallRecord κ) (selfLiftFixed κ q n)`** and
     **`CriticalAt (selfLiftFixed κ q n) (app (iterOrdSeq q c) n)`** for **every `n ∈ omega V`**.

3. **`selfLiftFlat` Single-`UP.emb2` Push, Unconditional `hInhab` Discharge, & Unbounded Clock
   (`oneExtendible_i3_prefix_inhabited` & `oneExtendible_i3_unbounded_stabilization_clock`):**
   Packing `(n, x) ↦ app (selfLiftFixed κ q n) x` into a single subset `selfLiftFlat κ q ⊆ vRank κ`
   (`∈ vRank (succ κ)`) and pushing `(κ, selfLiftFlat κ q)` in **one `UP.emb2` call** along
   `p : V_{κ+1} ≺ V_{H+1}` transfers `limitOrbitCeiling` 1-shift stabilization directly from `κ`
   to `H` (zero `Elementary (vRank H) (app p q)` needed!), proving from `OneExtendible κ` + **one
   single `q : V_κ ≺ V_κ` (`crit(q) < κ`)**:
   - **`∀ N ∈ omega V, prefixSmallRowMoves κ (smallRecord κ) (oneExtSeries κ p) N ≠ ∅`**
     (discharging `hInhab` across `Gen-148`, `Gen-149`, and `Gen-150`!),
   - **Unconditional strict climb** `0 < x_1 < x_2 < ... < x_∞ ⊆ rankSup q c < κ`,
   - **Mandatory unbounded stabilization clock** (`¬ ∃ N_* ∈ ω^V` fixing all seeds `b_i`).

4. **Addition-Free Orbit Collision Collapse & Zero-Choice Seed/Series Strict Aperiodicity
   (`omegaRec_collision_collapse_zf` & `oneExtendible_i3_seed_and_series_aperiodic`):**
   Pure `omega_induction` proves `∀ m n ∈ omega V, m ∈ n → app (oneExtSeed κ p) m ≠ app (oneExtSeed κ p) n`
   and `app (oneExtSeries κ p) m ≠ app (oneExtSeries κ p) n` with **zero `AC` and zero `DC`**.
-/

set_option autoImplicit false

namespace Bk
noncomputable section
variable {V : Type} [ZF V]

private theorem isVM_tr155 (M : V) (h : IsVModel M) : TransSet M := h.trans

private theorem ElemEmb.v_opMem155 {M N e f x y : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    op x y ∈ f ↔ op (app e x) (app e y) ∈ app e f :=
  UP.emb3 (p := fun _ a b g => op a b ∈ g)
    (UP.opMem isVM_tr155 UT.last.old.old UT.last.old .last) hM hN ee hx hy hf

private theorem ElemEmb.v_fun155 {M N e f a b : V} (hM : IsVModel M) (hN : IsVModel N)
    (ee : ElemEmb M N e) (hf : f ∈ M) (ha : a ∈ M) (hb : b ∈ M) :
    IsFun f a b ↔ IsFun (app e f) (app e a) (app e b) :=
  UP.emb3 (p := fun _ u v w => IsFun u v w)
    (UP.isFun isVM_tr155 UT.last.old.old UT.last.old .last) hM hN ee hf ha hb

/-! ## 1. Universal `Formula.sat_df` & `UP IsVModel` `omega_induction` Transfer Engine -/

/-- Structural induction on `Bk.Formula`: internal model satisfaction `φ.sat M v` is always `DP`. -/
theorem Formula.sat_df {α : Type} (φ : Formula α) :
    ∀ {Γ : Ctx V} (M : Γ.I → V) (_dM : DT Γ M) (v : α → Γ.I → V) (_dv : ∀ a, DT Γ (v a)),
      DP Γ (fun i => φ.sat (M i) (fun a => v a i)) := by
  induction φ with
  | eq a b =>
    intro Γ _ _ v dv
    exact .eq (dv a) (dv b)
  | mem a b =>
    intro Γ _ _ v dv
    exact .mem (dv a) (dv b)
  | neg φ₁ ih =>
    intro Γ M dM v dv
    exact .neg (ih M dM v dv)
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro Γ M dM v dv
    exact .and (ih₁ M dM v dv) (ih₂ M dM v dv)
  | all φ₁ ih =>
    intro Γ M dM v dv
    refine .all (.imp (.mem DT.last dM.old) ?_)
    have h1 := ih (Γ := Γ.more) (fun j => M j.1) dM.old
      (fun o j => match o with | none => j.2 | some a => v a j.1)
      (fun o => match o with | none => DT.last | some a => (dv a).old)
    have hcongr : ∀ j : Γ.more.I,
        (φ₁.sat (M j.1) (fun o => match o with | none => j.2 | some a => v a j.1)) =
        (φ₁.sat (M j.1) (extendEnv (fun a => v a j.1) j.2)) := by
      intro j
      have hf : (fun o => match o with | none => j.2 | some a => v a j.1) =
          extendEnv (fun a => v a j.1) j.2 := by
        funext o; cases o <;> rfl
      rw [hf]
    simpa only [hcongr] using h1

/-- Universal 3-parameter `UP IsVModel` iteration transfer along `eq : Elementary (vRank γ) q`:
    any `UP IsVModel` relation `P (vRank γ) (a_n) (b_n) (w_n)` on `iterOrdSeq q` trajectories
    inside `vRank γ` (`ClosedRank γ`) that holds at `n = ∅` holds for **all `n ∈ omega V`**. -/
theorem up3_step_iter_holds {γ q a0 b0 w0 : V}
    {P : V → V → V → V → Prop}
    (cγ : ClosedRank γ) (eq : Elementary (vRank γ) q)
    (dP : UP IsVModel (Ctx.nil V).more.more.more (fun M idx => P M idx.1.1.2 idx.1.2 idx.2))
    (ha_in : ∀ n, n ∈ omega V → app (iterOrdSeq q a0) n ∈ vRank γ)
    (hb_in : ∀ n, n ∈ omega V → app (iterOrdSeq q b0) n ∈ vRank γ)
    (hw_in : ∀ n, n ∈ omega V → app (iterOrdSeq q w0) n ∈ vRank γ)
    (hbase : P (vRank γ) a0 b0 w0) :
    ∀ n, n ∈ omega V →
      P (vRank γ) (app (iterOrdSeq q a0) n) (app (iterOrdSeq q b0) n) (app (iterOrdSeq q w0) n) := by
  have hM : IsVModel (vRank γ) := Or.inl ⟨γ, cγ, rfl⟩
  have ee : ElemEmb (vRank γ) (vRank γ) q := eq.toElemEmb
  have dq : T₁ (app q) := by definable
  let v3 : (Ctx.nil V).more.more.more.I → Fin 3 → V := fun idx k =>
    match k with | ⟨0, _⟩ => idx.1.1.2 | ⟨1, _⟩ => idx.1.2 | ⟨2, _⟩ => idx.2
  have hn3 : NamesU (Γ := (Ctx.nil V).more.more.more) v3 := by
    constructor
    rintro _ (rfl | ⟨_, h1, rfl⟩)
    · exact ⟨⟨2, by omega⟩, fun _ => rfl⟩
    · rcases h1 with rfl | ⟨_, h2, rfl⟩
      · exact ⟨⟨1, by omega⟩, fun _ => rfl⟩
      · rcases h2 with rfl | ⟨_, h3, _⟩
        · exact ⟨⟨0, by omega⟩, fun _ => rfl⟩
        · exact h3.elim
  obtain ⟨φ, hφ⟩ := dP.compile hn3
  let envAt : V → Fin 3 → V := fun n k =>
    match k with
    | ⟨0, _⟩ => app (iterOrdSeq q a0) n
    | ⟨1, _⟩ => app (iterOrdSeq q b0) n
    | ⟨2, _⟩ => app (iterOrdSeq q w0) n
  have dSat : D₁ (fun n => φ.sat (vRank γ) (envAt n)) := by
    intro Γ x dx
    refine Formula.sat_df φ (fun _ => vRank γ) (.par (vRank γ))
      (fun k i => envAt (x i) k) (fun k => ?_)
    match k with
    | ⟨0, _⟩ => dsimp only [envAt]; exact app_df (.par (iterOrdSeq q a0)) dx
    | ⟨1, _⟩ => dsimp only [envAt]; exact app_df (.par (iterOrdSeq q b0)) dx
    | ⟨2, _⟩ => dsimp only [envAt]; exact app_df (.par (iterOrdSeq q w0)) dx
  have hSatAll : ∀ n, n ∈ omega V → φ.sat (vRank γ) (envAt n) := by
    refine omega_induction _ dSat ?_ ?_
    · have hi0 : InM (vRank γ) (Γ := (Ctx.nil V).more.more.more) ((((), a0), b0), w0) := by
        have ha0M := ha_in ∅ empty_mem_omega
        have hb0M := hb_in ∅ empty_mem_omega
        have hw0M := hw_in ∅ empty_mem_omega
        unfold iterOrdSeq at ha0M hb0M hw0M
        rw [omegaRec_zero dq] at ha0M hb0M hw0M
        exact (((InM.nil _ ()).more ha0M).more hb0M).more hw0M
      have hfeq : envAt ∅ = v3 ((((), a0), b0), w0) := by
        funext k; match k with
        | ⟨0, _⟩ => exact omegaRec_zero dq
        | ⟨1, _⟩ => exact omegaRec_zero dq
        | ⟨2, _⟩ => exact omegaRec_zero dq
      rw [hfeq]
      exact (hφ (vRank γ) hM _ hi0).mpr hbase
    · intro n hn ihn
      have hvM : ∀ k, envAt n k ∈ vRank γ := fun k => match k with
        | ⟨0, _⟩ => ha_in n hn
        | ⟨1, _⟩ => hb_in n hn
        | ⟨2, _⟩ => hw_in n hn
      have hstep := (ee.2 φ (envAt n) hvM).mp ihn
      have hfeq : (fun k => app q (envAt n k)) = envAt (succ n) := by
        funext k; match k with
        | ⟨0, _⟩ => exact (omegaRec_succ dq hn).symm
        | ⟨1, _⟩ => exact (omegaRec_succ dq hn).symm
        | ⟨2, _⟩ => exact (omegaRec_succ dq hn).symm
      rwa [hfeq] at hstep
  intro n hn
  have hin : InM (vRank γ) (Γ := (Ctx.nil V).more.more.more)
      ((((), app (iterOrdSeq q a0) n), app (iterOrdSeq q b0) n), app (iterOrdSeq q w0) n) :=
    (((InM.nil _ ()).more (ha_in n hn)).more (hb_in n hn)).more (hw_in n hn)
  exact (hφ (vRank γ) hM _ hin).mp (hSatAll n hn)

/-! ## 2. Strictly Ascending `q`-Fixed Limit Cuts `limitOrbitCeiling` -/

/-- Strictly climbing orbit `h_0 = bin ξ (omega V)`, `h_{m+1} = app q (succ h_m)`. -/
def limitOrbitSeq (q ξ : V) : V :=
  omegaRec (bin ξ (omega V)) (fun α => app q (succ α))

/-- `q`-fixed limit ordinal ceiling `sup_{m ∈ ω^V} h_m` strictly above `ξ` and `omega V`. -/
def limitOrbitCeiling (q ξ : V) : V :=
  un (repl (omega V) (app (limitOrbitSeq q ξ)))

/-- Ordinal binary union `bin α β` of two ordinals in `γ` is an ordinal in `γ` dominating both. -/
theorem ord_bin_in_of_mem {γ α β : V} (oγ : Ord γ) (hα : α ∈ γ) (hβ : β ∈ γ) :
    Ord (bin α β) ∧ bin α β ∈ γ ∧ α ⊆ bin α β ∧ β ⊆ bin α β := by
  have oα : Ord α := oγ.mem hα
  have oβ : Ord β := oγ.mem hβ
  have hsubL : α ⊆ bin α β := fun _ hz => mem_bin.mpr (.inl hz)
  have hsubR : β ⊆ bin α β := fun _ hz => mem_bin.mpr (.inr hz)
  rcases oα.trichotomy oβ with hlt | rfl | hgt
  · have heq : bin α β = β := ext fun z => by
      rw [mem_bin]
      exact ⟨fun hz => hz.elim (fun hza => oβ.mem_trans hlt hza) id, Or.inr⟩
    rw [heq]; exact ⟨oβ, hβ, fun z hz => oβ.mem_trans hlt hz, fun _ hz => hz⟩
  · have heq : bin α α = α := ext fun z => by rw [mem_bin, or_self]
    rw [heq]; exact ⟨oα, hα, fun _ hz => hz, fun _ hz => hz⟩
  · have heq : bin α β = α := ext fun z => by
      rw [mem_bin]
      exact ⟨fun hz => hz.elim id (fun hzb => oα.mem_trans hgt hzb), Or.inl⟩
    rw [heq]; exact ⟨oα, hα, fun _ hz => hz, fun z hz => oα.mem_trans hgt hz⟩

/-- For any `ω^V`-regular `ClosedRank γ`, `eq : Elementary (vRank γ) q`, and `ξ ∈ γ`,
    `η := limitOrbitCeiling q ξ` is a **`q`-fixed limit ordinal in `γ` strictly above `ξ`
    and `omega V`**! -/
theorem limitOrbitCeiling_props {γ q ξ : V}
    (cγ : ClosedRank γ)
    (hωReg : ∀ g, IsFun g (omega V) γ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ γ)
    (eq : Elementary (vRank γ) q) (hξ : ξ ∈ γ) :
    let η := limitOrbitCeiling q ξ
    Ord η ∧ η ∈ γ ∧ ξ ∈ η ∧ omega V ∈ η ∧ (∀ α, α ∈ η → succ α ∈ η) ∧ app q η = η := by
  have hM : IsVModel (vRank γ) := Or.inl ⟨γ, cγ, rfl⟩
  have ee : ElemEmb (vRank γ) (vRank γ) q := eq.toElemEmb
  obtain ⟨hinc, hω_fix, hω_map⟩ := eq.vRank_props cγ
  obtain ⟨_, h0γ, hξ_sub0, hω_sub0⟩ := ord_bin_in_of_mem cγ.ord hξ cγ.omega_mem
  let F : V → V := fun α => app q (succ α)
  have dF : T₁ F := by unfold F; definable
  let h := limitOrbitSeq q ξ
  have dh : T₁ (app h) := by definable
  -- 1. Every `app h m ∈ γ` and `app h m ∈ app h (succ m)`:
  have dIn : D₁ (fun m => app h m ∈ γ) := by unfold h limitOrbitSeq; definable
  have hall_in : ∀ m, m ∈ omega V → app h m ∈ γ := by
    refine omega_induction _ dIn ?_ ?_
    · unfold h limitOrbitSeq; rw [omegaRec_zero dF]; exact h0γ
    · intro m hm ihm
      unfold h limitOrbitSeq
      rw [omegaRec_succ dF hm]
      exact (hinc (succ (app h m)) (cγ.limit _ ihm)).1
  have hstep_lt : ∀ m, m ∈ omega V → app h m ∈ app h (succ m) := by
    intro m hm
    have hmγ := hall_in m hm
    have hsmγ : succ (app h m) ∈ γ := cγ.limit _ hmγ
    have h1 : app h (succ m) = app q (succ (app h m)) := omegaRec_succ dF hm
    rw [h1]
    rcases (hinc (succ (app h m)) hsmγ).2 with heq | hlt
    · rw [← heq]; exact self_mem_succ _
    · exact (cγ.ord.mem (hinc _ hsmγ).1).mem_trans hlt (self_mem_succ _)
  -- 2. `h : omega V → γ` has supremum `η ∈ γ`:
  have hh_fun : IsFun h (omega V) γ := by
    refine ⟨?_, hall_in⟩
    unfold h limitOrbitSeq omegaRec recGraph
    apply ext; intro z
    rw [mem_graph (by definable), mem_graph (by definable)]
    exact exists_congr fun x => and_congr_right fun hx => by
      rw [app_graph (by definable) hx]
  obtain ⟨oη, hηγ⟩ := hωReg h hh_fun
  let η := limitOrbitCeiling q ξ
  change Ord η at oη
  change η ∈ γ at hηγ
  -- 3. `ξ ∈ η`, `omega V ∈ η`, and `η` is a limit ordinal:
  have h_in_η : ∀ m, m ∈ omega V → app h m ∈ η := by
    intro m hm
    exact mem_un.mpr ⟨app h (succ m), (mem_repl dh).mpr ⟨succ m, succ_mem_omega hm, rfl⟩,
      hstep_lt m hm⟩
  have h0_in_η : bin ξ (omega V) ∈ η := by
    have h0eq : app h ∅ = bin ξ (omega V) := omegaRec_zero dF
    rw [← h0eq]; exact h_in_η ∅ empty_mem_omega
  have hξ_η : ξ ∈ η := oη.subset_mem (cγ.ord.mem hξ) h0_in_η hξ_sub0
  have hω_η : omega V ∈ η := oη.subset_mem ord_omega h0_in_η hω_sub0
  have hlim_η : ∀ α, α ∈ η → succ α ∈ η := by
    intro α hα
    obtain ⟨y, hy, hαy⟩ := mem_un.mp hα
    obtain ⟨m, hm, rfl⟩ := (mem_repl dh).mp hy
    have oy : Ord (app h m) := cγ.ord.mem (hall_in m hm)
    have hsα_sub : succ α ⊆ app h m := by
      intro z hz
      rcases mem_succ.mp hz with hlt | rfl
      · exact oy.mem_trans hαy hlt
      · exact hαy
    exact oη.subset_mem (oη.mem hα).succ (h_in_η m hm) hsα_sub
  -- 4. `h : omega V → η` lies in `vRank γ` and `app q η = η`:
  have hh_fun_η : IsFun h (omega V) η := ⟨hh_fun.1, h_in_η⟩
  have hωB : InBase (vRank γ) (omega V) := InBase.omega hM
  have hηB : InBase (vRank γ) η := ⟨γ, cγ, .inl rfl, ord_mem_vRank cγ.ord hηγ⟩
  have hhM : h ∈ vRank γ := (hωB.fun_inBase hηB hh_fun_η).mem
  have hωM : omega V ∈ vRank γ := hωB.mem
  have hηM : η ∈ vRank γ := hηB.mem
  have hqh_fun : IsFun (app q h) (omega V) (app q η) := by
    have h1 := (ee.v_fun155 hM hM hhM hωM hηM).mp hh_fun_η
    rwa [hω_map] at h1
  have hqh_lt : ∀ m, m ∈ omega V → app (app q h) m ∈ app h (succ m) := by
    intro m hm
    have hmM : m ∈ vRank γ := hM.trans _ hωM m hm
    have hhmM : app h m ∈ vRank γ := hM.trans _ hηM _ (h_in_η m hm)
    have hop1 := (ee.v_opMem155 hM hM hhM hmM hhmM).mp (hh_fun_η.op_mem.mpr ⟨hm, rfl⟩)
    rw [hω_fix m hm] at hop1
    have heq1 : app (app q h) m = app q (app h m) := (hqh_fun.op_mem.mp hop1).2.symm
    rw [heq1]
    have h2 : app h (succ m) = app q (succ (app h m)) := omegaRec_succ dF hm
    rw [h2]
    have hsmM : succ (app h m) ∈ vRank γ := ord_mem_vRank cγ.ord (cγ.limit _ (hall_in m hm))
    exact (ee.preserves hhmM hsmM).mp (self_mem_succ _)
  let SupM : V → V → V → V → Prop := fun M ω0 fn u =>
    ∀ z, z ∈ u → ∃ m, m ∈ ω0 ∧ ∃ y, y ∈ M ∧ op m y ∈ fn ∧ z ∈ y
  have dSupM : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => SupM M idx.1.1.2 idx.1.2 idx.2) :=
    UP.ball isVM_tr155 .last
      (UP.bex isVM_tr155 UT.last.old.old.old
        (.ex (.and (UP.opMem isVM_tr155 UT.last.old .last UT.last.old.old.old.old)
          (.mem UT.last.old.old .last))))
  have hSup_hold : SupM (vRank γ) (omega V) h η := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_un.mp hz
    obtain ⟨m, hm, rfl⟩ := (mem_repl dh).mp hy
    exact ⟨m, hm, app h m, hM.trans _ hηM _ (h_in_η m hm), hh_fun_η.op_mem.mpr ⟨hm, rfl⟩, hzy⟩
  have hSup_q := (UP.emb3 dSupM hM hM ee hωM hhM hηM).mp hSup_hold
  rw [hω_map] at hSup_q
  have hqη_sub : app q η ⊆ η := by
    intro z hz
    obtain ⟨m, hm, y, _, hmy, hzy⟩ := hSup_q z hz
    have hyeq : y = app (app q h) m := (hqh_fun.op_mem.mp hmy).2
    rw [hyeq] at hzy
    have ho_s : Ord (app h (succ m)) := cγ.ord.mem (hall_in (succ m) (succ_mem_omega hm))
    exact mem_un.mpr ⟨app h (succ m), (mem_repl dh).mpr ⟨succ m, succ_mem_omega hm, rfl⟩,
      ho_s.mem_trans (hqh_lt m hm) hzy⟩
  rcases (hinc η hηγ).2 with heq | hlt
  · exact ⟨oη, hηγ, hξ_η, hω_η, hlim_η, heq.symm⟩
  · exact (mem_not_self η (hqη_sub η hlt)).elim

/-! ## 3. `qFixedCuts`, `selfLiftFixed`, `SmallRowGood` Closure, & `CriticalAt` -/

/-- Set of all `q`-fixed ordinals below `κ`. -/
def qFixedCuts (κ q : V) : V :=
  sep κ (fun η => app q η = η)

/-- Piecewise-glued `n`-th self-lift `⋃_{η ∈ qFixedCuts κ q} q^n(q ↾ V_η)`. -/
def selfLiftFixed (κ q n : V) : V :=
  un (repl (qFixedCuts κ q) (fun η => app (fixedCutIterTower q η) n))

theorem mem_qFixedCuts {κ q η : V} :
    η ∈ qFixedCuts κ q ↔ η ∈ κ ∧ app q η = η :=
  mem_sep (by definable)

/-- Unguarded relational `SmallTestsM ∧ SmallRespectsM` invariant on a `q`-fixed cut `η`. -/
def CutSmallGoodM (M η G w : V) : Prop :=
  ∀ k, k ∈ η → op k k ∈ w → SmallTestsM M k w ∧ SmallRespectsM M G k w

theorem UP.cutSmallGoodM {Γ : Ctx V} {η G w : V → Γ.I → V}
    (dη : UT IsVModel Γ η) (dG : UT IsVModel Γ G) (dw : UT IsVModel Γ w) :
    UP IsVModel Γ (fun M i => CutSmallGoodM M (η M i) (G M i) (w M i)) := by
  have hCT : ∀ M : V, IsVModel M → TransSet M := fun _ m => m.trans
  exact UP.ball hCT dη (.imp (UP.opMem hCT .last .last dw.old)
    (.and (UP.smallTestsM .last dw.old) (UP.smallRespectsM dG.old .last dw.old)))

/-- Per-cut endomorphism and coherence properties of `fixedCutIterTower q η`. -/
theorem fixedCutIterTower_endo_and_mono {κ q : V}
    (cκ : ClosedRank κ) (eq : Elementary (vRank κ) q) :
    (∀ η, η ∈ qFixedCuts κ q →
      app q (vRank η) = vRank η ∧
      ∀ n, n ∈ omega V →
        IsFun (app (fixedCutIterTower q η) n) (vRank η) (vRank η) ∧
        app (fixedCutIterTower q η) n ∈ vRank κ) ∧
    (∀ η₁ η₂, η₁ ∈ qFixedCuts κ q → η₂ ∈ qFixedCuts κ q → η₁ ⊆ η₂ →
      ∀ n, n ∈ omega V →
        app (fixedCutIterTower q η₁) n ⊆ app (fixedCutIterTower q η₂) n) := by
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  have dq : T₁ (app q) := by definable
  have h1 : ∀ η, η ∈ qFixedCuts κ q →
      app q (vRank η) = vRank η ∧
      ∀ n, n ∈ omega V →
        IsFun (app (fixedCutIterTower q η) n) (vRank η) (vRank η) ∧
        app (fixedCutIterTower q η) n ∈ vRank κ := by
    intro η hηC
    obtain ⟨hηκ, hqη⟩ := mem_qFixedCuts.mp hηC
    have oη : Ord η := cκ.ord.mem hηκ
    have hηM : η ∈ vRank κ := ord_mem_vRank cκ.ord hηκ
    have hvηM : vRank η ∈ vRank κ := vRank_mem_vRank cκ.ord hηκ
    have hqvη : app q (vRank η) = vRank η := by
      have h := (UP.emb2 (UP.isVRankM UT.last.old .last) hM hM ee hηM hvηM).mp
        ((isVRankM_iff hM oη hηM hvηM).mpr rfl)
      rw [hqη] at h
      exact (isVRankM_iff hM oη hηM (ee.1.app hvηM)).mp h
    have hvηB : InBase (vRank κ) (vRank η) := ⟨κ, cκ, .inl rfl, hvηM⟩
    have hu_closed : ∀ x, x ∈ vRank η → app q x ∈ vRank η := fun x hx => by
      have h := (ee.preserves (hM.trans _ hvηM x hx) hvηM).mp hx
      rwa [hqvη] at h
    have hu_fun : IsFun (graph (vRank η) (app q)) (vRank η) (vRank η) :=
      isFun_graph dq hu_closed
    have dEndo : D₁ (fun n => IsFun (app (fixedCutIterTower q η) n) (vRank η) (vRank η)) := by
      unfold fixedCutIterTower iterOrdSeq; definable
    have hall : ∀ n, n ∈ omega V → IsFun (app (fixedCutIterTower q η) n) (vRank η) (vRank η) := by
      refine omega_induction _ dEndo ?_ ?_
      · unfold fixedCutIterTower iterOrdSeq; rw [omegaRec_zero dq]; exact hu_fun
      · intro n hn ihn
        unfold fixedCutIterTower iterOrdSeq
        rw [omegaRec_succ dq hn]
        have hgnM : app (fixedCutIterTower q η) n ∈ vRank κ := (hvηB.fun_inBase hvηB ihn).mem
        have h := (ee.v_fun155 hM hM hgnM hvηM hvηM).mp ihn
        rwa [hqvη] at h
    exact ⟨hqvη, fun n hn => ⟨hall n hn, (hvηB.fun_inBase hvηB (hall n hn)).mem⟩⟩
  refine ⟨h1, ?_⟩
  intro η₁ η₂ h1C h2C h12
  have o1 : Ord η₁ := cκ.ord.mem (mem_qFixedCuts.mp h1C).1
  have o2 : Ord η₂ := cκ.ord.mem (mem_qFixedCuts.mp h2C).1
  have dSub : D₁ (fun n =>
      app (fixedCutIterTower q η₁) n ⊆ app (fixedCutIterTower q η₂) n) := by
    unfold fixedCutIterTower iterOrdSeq; definable
  refine omega_induction _ dSub ?_ ?_
  · unfold fixedCutIterTower iterOrdSeq
    rw [omegaRec_zero dq, omegaRec_zero dq]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (mem_graph dq).mp hz
    exact (mem_graph dq).mpr ⟨x, vRank_mono_sub o1 o2 h12 x hx, rfl⟩
  · intro n hn ihn
    unfold fixedCutIterTower iterOrdSeq
    rw [omegaRec_succ dq hn, omegaRec_succ dq hn]
    have hw1M := ((h1 η₁ h1C).2 n hn).2
    have hw2M := ((h1 η₂ h2C).2 n hn).2
    exact (ee.sub_iff hM.trans hM.trans hw1M hw2M).mp ihn

/-- Total function and cut-agreement law for `selfLiftFixed κ q n` across all `n ∈ omega V`. -/
theorem selfLiftFixed_isFun_and_eval {κ q : V}
    (cκ : ClosedRank κ)
    (hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ)
    (eq : Elementary (vRank κ) q) :
    ∀ n, n ∈ omega V →
      IsFun (selfLiftFixed κ q n) (vRank κ) (vRank κ) ∧
      ∀ η, η ∈ qFixedCuts κ q → ∀ x, x ∈ vRank η →
        app (selfLiftFixed κ q n) x = app (app (fixedCutIterTower q η) n) x := by
  obtain ⟨hendo, hmono⟩ := fixedCutIterTower_endo_and_mono cκ eq
  intro n hn
  let fn : V → V := fun η => app (fixedCutIterTower q η) n
  have dfn : T₁ fn := by unfold fn fixedCutIterTower iterOrdSeq; definable
  have hmem_iff : ∀ z, z ∈ selfLiftFixed κ q n ↔
      ∃ η, η ∈ qFixedCuts κ q ∧ z ∈ app (fixedCutIterTower q η) n := by
    intro z
    unfold selfLiftFixed
    rw [mem_un]
    constructor
    · rintro ⟨w, hw, hzw⟩
      obtain ⟨η, hη, rfl⟩ := (mem_repl dfn).mp hw
      exact ⟨η, hη, hzw⟩
    · rintro ⟨η, hη, hzw⟩
      exact ⟨fn η, (mem_repl dfn).mpr ⟨η, hη, rfl⟩, hzw⟩
  have hop_iff : ∀ x y, op x y ∈ selfLiftFixed κ q n ↔
      ∃ η, η ∈ qFixedCuts κ q ∧ x ∈ vRank η ∧ y = app (app (fixedCutIterTower q η) n) x := by
    intro x y
    rw [hmem_iff]
    constructor
    · rintro ⟨η, hη, hxy⟩
      obtain ⟨hx, hy⟩ := ((hendo η hη).2 n hn).1.op_mem.mp hxy
      exact ⟨η, hη, hx, hy⟩
    · rintro ⟨η, hη, hx, rfl⟩
      exact ⟨η, hη, ((hendo η hη).2 n hn).1.op_mem.mpr ⟨hx, rfl⟩⟩
  have hcoh : ∀ η₁ η₂ x, η₁ ∈ qFixedCuts κ q → η₂ ∈ qFixedCuts κ q →
      x ∈ vRank η₁ → x ∈ vRank η₂ →
      app (app (fixedCutIterTower q η₁) n) x = app (app (fixedCutIterTower q η₂) n) x := by
    intro η₁ η₂ x h1C h2C hx1 hx2
    have o1 : Ord η₁ := cκ.ord.mem (mem_qFixedCuts.mp h1C).1
    have o2 : Ord η₂ := cκ.ord.mem (mem_qFixedCuts.mp h2C).1
    have hf1 := ((hendo η₁ h1C).2 n hn).1
    have hf2 := ((hendo η₂ h2C).2 n hn).1
    rcases o1.trichotomy o2 with hlt | rfl | hgt
    · have hsub := hmono η₁ η₂ h1C h2C (o2.mem_subset hlt) n hn
      exact (hf2.op_mem.mp (hsub _ (hf1.op_mem.mpr ⟨hx1, rfl⟩))).2
    · rfl
    · have hsub := hmono η₂ η₁ h2C h1C (o1.mem_subset hgt) n hn
      exact (hf1.op_mem.mp (hsub _ (hf2.op_mem.mpr ⟨hx2, rfl⟩))).2.symm
  have heval_η : ∀ η, η ∈ qFixedCuts κ q → ∀ x, x ∈ vRank η →
      app (selfLiftFixed κ q n) x = app (app (fixedCutIterTower q η) n) x := by
    intro η hηC x hxη
    let y0 := app (app (fixedCutIterTower q η) n) x
    have hy0 : op x y0 ∈ selfLiftFixed κ q n := (hop_iff x y0).mpr ⟨η, hηC, hxη, rfl⟩
    exact desc_eq (p := fun y => op x y ∈ selfLiftFixed κ q n) hy0 (fun y hy => by
      obtain ⟨ηa, haC, hxa, rfl⟩ := (hop_iff x y).mp hy
      exact hcoh ηa η x haC hηC hxa hxη)
  have hfun : IsFun (selfLiftFixed κ q n) (vRank κ) (vRank κ) := by
    refine ⟨ext (fun z => ?_), ?_⟩
    · rw [mem_graph (by definable)]
      constructor
      · intro hz
        obtain ⟨η, hη, hzw⟩ := (hmem_iff z).mp hz
        obtain ⟨x, hx, rfl⟩ := ((hendo η hη).2 n hn).1.mem.mp hzw
        refine ⟨x, vRank_mono_mem cκ.ord (mem_qFixedCuts.mp hη).1 x hx, ?_⟩
        rw [heval_η η hη x hx]
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨ξ, hξ, hxsub⟩ := (mem_vRank_iff cκ.ord).mp hx
        have hsξ : succ ξ ∈ κ := cκ.limit ξ hξ
        have hxv : x ∈ vRank (succ ξ) := (mem_vRank_succ_iff (cκ.ord.mem hξ)).mpr hxsub
        obtain ⟨oη, hηκ, hsξη, _, _, hqη⟩ := limitOrbitCeiling_props cκ hωReg eq hsξ
        let η := limitOrbitCeiling q (succ ξ)
        have hηC : η ∈ qFixedCuts κ q := mem_qFixedCuts.mpr ⟨hηκ, hqη⟩
        have hxη : x ∈ vRank η := vRank_mono_mem oη hsξη x hxv
        rw [heval_η η hηC x hxη]
        exact (hop_iff x _).mpr ⟨η, hηC, hxη, rfl⟩
    · intro x hx
      obtain ⟨ξ, hξ, hxsub⟩ := (mem_vRank_iff cκ.ord).mp hx
      have hsξ : succ ξ ∈ κ := cκ.limit ξ hξ
      have hxv : x ∈ vRank (succ ξ) := (mem_vRank_succ_iff (cκ.ord.mem hξ)).mpr hxsub
      obtain ⟨oη, hηκ, hsξη, _, _, hqη⟩ := limitOrbitCeiling_props cκ hωReg eq hsξ
      let η := limitOrbitCeiling q (succ ξ)
      have hηC : η ∈ qFixedCuts κ q := mem_qFixedCuts.mpr ⟨hηκ, hqη⟩
      have hxη : x ∈ vRank η := vRank_mono_mem oη hsξη x hxv
      rw [heval_η η hηC x hxη]
      exact vRank_mono_mem cκ.ord hηκ _ (((hendo η hηC).2 n hn).1.app hxη)
  exact ⟨hfun, heval_η⟩

/-- **Master `SmallRowGood` & `CriticalAt` Theorem (`selfLiftFixed_smallRowGood_and_crit`):**
    For every `n ∈ omega V`, `t_n := selfLiftFixed κ q n` satisfies:
    1. `SmallRowGood κ (smallRecord κ) t_n`, and
    2. `CriticalAt t_n (app (iterOrdSeq q c) n)` with `app (iterOrdSeq q c) n ∈ rankSup q c ∈ κ`! -/
theorem selfLiftFixed_smallRowGood_and_crit {κ q c : V}
    (cκ : ClosedRank κ)
    (hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    Ord (rankSup q c) ∧ rankSup q c ∈ κ ∧
    ∀ n, n ∈ omega V →
      let tn := selfLiftFixed κ q n
      let cn := app (iterOrdSeq q c) n
      IsFun tn (vRank κ) (vRank κ) ∧
      SmallRowGood κ (smallRecord κ) tn ∧
      CriticalAt tn cn ∧
      cn ∈ rankSup q c := by
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  have dq : T₁ (app q) := by definable
  obtain ⟨hendo, _⟩ := fixedCutIterTower_endo_and_mono cκ eq
  have heval_all := selfLiftFixed_isFun_and_eval cκ hωReg eq
  -- 1. `rankSup q c ∈ κ` and `c_n ∈ rankSup q c` for every `n ∈ omega V`:
  obtain ⟨hc_in_κ, oLam, hLamκ, _, _⟩ := closedRank_iterOrdSup_fixed cκ hωReg eq hcκ
  change Ord (rankSup q c) at oLam
  change rankSup q c ∈ κ at hLamκ
  have hc_lt_next : ∀ n, n ∈ omega V → app (iterOrdSeq q c) n ∈ app (iterOrdSeq q c) (succ n) := by
    have dLt : D₁ (fun n => app (iterOrdSeq q c) n ∈ app (iterOrdSeq q c) (succ n)) := by
      unfold iterOrdSeq; definable
    refine omega_induction _ dLt ?_ ?_
    · unfold iterOrdSeq
      rw [omegaRec_zero dq, omegaRec_succ dq empty_mem_omega, omegaRec_zero dq]
      rcases ((eq.vRank_props cκ).1 c hcκ).2 with heq | hlt
      · exact (cqc.2.1 heq.symm).elim
      · exact hlt
    · intro n hn ihn
      have h1 : app (iterOrdSeq q c) (succ n) = app q (app (iterOrdSeq q c) n) :=
        omegaRec_succ dq hn
      have h2 : app (iterOrdSeq q c) (succ (succ n)) = app q (app (iterOrdSeq q c) (succ n)) :=
        omegaRec_succ dq (succ_mem_omega hn)
      rw [h1, h2]
      exact (ee.preserves (ord_mem_vRank cκ.ord (hc_in_κ n hn))
        (ord_mem_vRank cκ.ord (hc_in_κ (succ n) (succ_mem_omega hn)))).mp ihn
  have hc_in_Lam : ∀ n, n ∈ omega V → app (iterOrdSeq q c) n ∈ rankSup q c := by
    intro n hn
    have dseq : T₁ (app (iterOrdSeq q c)) := by definable
    exact mem_un.mpr ⟨app (iterOrdSeq q c) (succ n),
      (mem_repl dseq).mpr ⟨succ n, succ_mem_omega hn, rfl⟩, hc_lt_next n hn⟩
  -- 2. For any `q`-fixed limit cut `η > omega V`, `CutSmallGoodM` & ordinal climb & `CritOnCutM`
  --    hold across all `n ∈ omega V` via `up3_step_iter_holds`:
  have hqGood : SmallRowGood κ (smallRecord κ) q := eq.smallRowGood cκ
  have hCutProps : ∀ η, η ∈ qFixedCuts κ q → omega V ∈ η → (∀ α, α ∈ η → succ α ∈ η) →
      ∀ n, n ∈ omega V →
        let wn := app (fixedCutIterTower q η) n
        (∀ x, x ∈ η → app wn x ∈ η ∧ (x = app wn x ∨ x ∈ app wn x)) ∧
        CutSmallGoodM (vRank κ) η (smallRecord η) wn := by
    intro η hηC hωη hlimη
    obtain ⟨hηκ, hqη⟩ := mem_qFixedCuts.mp hηC
    have oη : Ord η := cκ.ord.mem hηκ
    have hηB : InBase (vRank κ) η := ⟨κ, cκ, .inl rfl, ord_mem_vRank cκ.ord hηκ⟩
    have hGηB : InBase (vRank κ) (smallRecord η) := smallRecord_inBase hM hηB oη
    have hηM : η ∈ vRank κ := hηB.mem
    have hGηM : smallRecord η ∈ vRank κ := hGηB.mem
    have hqGη : app q (smallRecord η) = smallRecord η := by
      have h := (UP.emb2 (UP.isSmallRecordM UT.last.old .last) hM hM ee hηM hGηM).mp
        ((isSmallRecordM_iff hM oη hηM hGηM hGηM).mpr rfl)
      rw [hqη] at h
      exact (isSmallRecordM_iff hM oη hηM (ee.1.app hGηM) hGηM).mp h
    have ha_eq : ∀ n, n ∈ omega V → app (iterOrdSeq q η) n = η := by
      refine omega_induction _ (by unfold iterOrdSeq; definable) (omegaRec_zero dq) ?_
      intro n hn ihn
      unfold iterOrdSeq at ihn ⊢
      rw [omegaRec_succ dq hn, ihn, hqη]
    have hb_eq : ∀ n, n ∈ omega V → app (iterOrdSeq q (smallRecord η)) n = smallRecord η := by
      refine omega_induction _ (by unfold iterOrdSeq; definable) (omegaRec_zero dq) ?_
      intro n hn ihn
      unfold iterOrdSeq at ihn ⊢
      rw [omegaRec_succ dq hn, ihn, hqGη]
    let InvP : V → V → V → V → Prop := fun M η0 G0 w0 =>
      (∀ x, x ∈ η0 → ∀ y, y ∈ M → op x y ∈ w0 → y ∈ η0 ∧ (x = y ∨ x ∈ y)) ∧
      CutSmallGoodM M η0 G0 w0
    have dInvP : UP IsVModel (Ctx.nil V).more.more.more
        (fun M idx => InvP M idx.1.1.2 idx.1.2 idx.2) :=
      .and
        (UP.ball isVM_tr155 UT.last.old.old
          (.all (.imp (UP.opMem isVM_tr155 UT.last.old .last UT.last.old.old)
            (.and (.mem .last UT.last.old.old.old.old)
              (.or (.eq UT.last.old .last) (.mem UT.last.old .last))))))
        (UP.cutSmallGoodM UT.last.old.old UT.last.old .last)
    let u0 := graph (vRank η) (app q)
    have hu0_fun : IsFun u0 (vRank η) (vRank η) := by
      have h0 := ((hendo η hηC).2 ∅ empty_mem_omega).1
      unfold fixedCutIterTower iterOrdSeq at h0
      rwa [omegaRec_zero dq] at h0
    have hu0_sub_q : u0 ⊆ q := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := (mem_graph dq).mp hz
      exact eq.1.op_mem.mpr ⟨vRank_mono_mem cκ.ord hηκ x hx, rfl⟩
    -- Base `n = ∅` for `InvP (vRank κ) η (smallRecord η) u0`:
    have hbase : InvP (vRank κ) η (smallRecord η) u0 := by
      constructor
      · intro x hx y _ hxy
        have hyeq : y = app u0 x := (hu0_fun.op_mem.mp hxy).2
        have hu0x : app u0 x = app q x := app_graph dq (ord_mem_vRank oη hx)
        rw [hyeq, hu0x]
        have hqx_η : app q x ∈ η := by
          have h1 := (ee.preserves (ord_mem_vRank cκ.ord (cκ.ord.mem_trans hηκ hx)) hηM).mp hx
          rwa [hqη] at h1
        exact ⟨hqx_η, (hqGood.2.1 x (cκ.ord.mem_trans hηκ hx)).2⟩
      · intro k hkη hopk
        have hkκ : k ∈ κ := cκ.ord.mem_trans hηκ hkη
        have hqk : app q k = k := (eq.1.op_mem.mp (hu0_sub_q _ hopk)).2.symm
        obtain ⟨hqTests, hqResp⟩ := hqGood.2.2 cκ k hkκ hqk
        have hkB : InBase (vRank κ) k := ⟨κ, cκ, .inl rfl, ord_mem_vRank cκ.ord hkκ⟩
        have hclη := vRank_limit_closed oη hωη hlimη
        have hkVη : k ∈ vRank η := ord_mem_vRank oη hkη
        have hp2Vη : pow (pow k) ∈ vRank η := hclη.2.2.2.1 (hclη.2.2.2.1 hkVη)
        have hListVη : funcs (omega V) (pow (pow k)) ∈ vRank η :=
          vRank_limit_funcs oη hωη hlimη (ord_mem_vRank oη hωη) hp2Vη
        -- Transfer `SmallTests k q` → `SmallTestsM (vRank κ) k u0`:
        have hTests_u0 : SmallTestsM (vRank κ) k u0 := by
          intro thM
          have th : Thin k := (thinM_iff hM hkB).mp thM
          obtain ⟨hqA, hqB⟩ := hqTests th
          refine ⟨fun D _ hDM => ?_, fun s _ hsM ⟨_, _, rfl, hall⟩ => ?_⟩
          · have hD : D ∈ KW k k := (inKWM_iff hM hkB hkB).mp hDM
            have hDVη : D ∈ vRank η := trans_vRank oη _ hp2Vη D (KW_sub k k D hD)
            obtain ⟨hml, hqDkw, hkrEq⟩ := hqA D hD
            -- `MoveLawsM (vRank κ) u0 k D` from `MoveLaws q k D` via `u0 ⊆ q` and `op k k ∈ u0`:
            have hml_u0 : MoveLawsM (vRank κ) u0 k D := by
              obtain ⟨_, hmono, hpt, himg, htr, hcap, hd⟩ := hml
              have heq_q : ∀ u v, op u v ∈ u0 → v = app q u :=
                fun u v huv => (eq.1.op_mem.mp (hu0_sub_q _ huv)).2
              refine ⟨hopk, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro x hx px _ hpx; rw [heq_q x px hpx]; exact hmono x hx
              · intro A _ hA pA _ hpA x hx px _ hpx
                rw [heq_q A pA hpA, heq_q x px hpx]; exact hpt A hA x hx
              · intro A _ hA pA _ hpA; rw [heq_q A pA hpA]; exact himg A hA
              · intro x hx
                have hxB : InBase (vRank κ) x := InBase.of_mem hM hkB.mem hx
                obtain ⟨ho, hcapT, hdiffT, hfunT, hlessT⟩ := htr x hx
                refine ⟨fun eh _ heh => (heq_q k eh heh).symm ▸ ho, ?_, ?_, ?_, ?_⟩
                · intro A _ hA B _ hB C _ hC eA _ heA eB _ heB eC _ heC
                  rw [heq_q C eC heC, heq_q A eA heA, heq_q B eB heB, hC]; exact hcapT A B hA hB
                · intro A _ hA C _ hC ea _ hea eA _ heA eC _ heC
                  rw [heq_q C eC heC, heq_q x ea hea, heq_q A eA heA, hC]; exact hdiffT A hA
                · intro f _ hf ea _ hea eh _ heh ef _ hef
                  rw [heq_q f ef hef, heq_q x ea hea, heq_q k eh heh]; exact hfunT f hf
                · intro f hfM hf g hgM hg L hLM hL ea heaM hea ef hefM hef eg hegM heg eL _ heL
                  have hLeq : L = less x f g :=
                    (isLessRel_iff hM.trans hxB.mem hfM hgM hLM hf hg).mp hL
                  rw [heq_q L eL heL, heq_q x ea hea, heq_q f ef hef, heq_q g eg heg, hLeq,
                    hlessT f g hf hg]
                  have h1 : app q x ∈ vRank κ := heq_q x ea hea ▸ heaM
                  have h2 : app q f ∈ vRank κ := heq_q f ef hef ▸ hefM
                  have h3 : app q g ∈ vRank κ := heq_q g eg heg ▸ hegM
                  have h4 : less (app q x) (app q f) (app q g) ∈ vRank κ :=
                    hM.sub_closed h1 (fun _ hz => (mem_less.mp hz).1)
                  exact (isLessRel_iff hM.trans h1 h2 h3 h4 (hfunT f hf) (hfunT g hg)).mpr rfl
              · intro A _ hA x hx C _ hC pA _ hpA px _ hpx pC _ hpC
                rw [heq_q C pC hpC, heq_q A pA hpA, heq_q x px hpx, hC]; exact hcap A hA x hx
              · intro A _ hA pA _ hpA pD _ hpD
                rw [heq_q A pA hpA, heq_q D pD hpD]; exact hd A hA
            have hqDVη : app q D ∈ vRank η := by
              rw [← app_graph dq hDVη]; exact hu0_fun.app hDVη
            have hopD_u0 : op D (app q D) ∈ u0 := by
              have h1 := hu0_fun.op_mem.mpr ⟨hDVη, rfl⟩
              rwa [app_graph dq hDVη] at h1
            refine ⟨hml_u0,
              ⟨app q D, vRank_mono_mem cκ.ord hηκ _ hqDVη, hopD_u0,
                (inKWM_iff hM hkB hkB).mpr hqDkw⟩, ?_⟩
            intro kr hkrIn hkrDef rD _ hrD tD _ htD trD _ htrD
            have ok : Ord k := cκ.ord.mem hkκ
            have hkrFun : IsFun (kRank k k) (KW k k) κ :=
              (cκ.rank_mem_vRank ((vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2
                ((vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.1
                  ((vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.1
                    (ord_mem_vRank cκ.ord hkκ))) (KW_sub k k))
                (KRel_def k k) (th.kwf ok)).2
            have hkr_eq : kr = kRank k k := (isKRankM_iff hM hkB ok th hkrIn).mp hkrDef
            subst hkr_eq
            have hrDeq : rD = app (kRank k k) D := (hkrFun.op_mem.mp hrD).2
            have htDeq : tD = app q D := (eq.1.op_mem.mp (hu0_sub_q _ htD)).2
            have htrDeq : trD = app q rD := (eq.1.op_mem.mp (hu0_sub_q _ htrD)).2
            rw [htrDeq, hrDeq, htDeq, hkrEq]
            exact hkrFun.op_mem.mpr ⟨hqDkw, rfl⟩
          · have hs : ListAt k s := (listAtM_iff hM hkB).mp hsM
            have hsVη : s ∈ vRank η := trans_vRank oη _ hListVη s (mem_funcs.mpr hs)
            have hall' : ∀ n0, n0 ∈ omega V → app q (app s n0) = app s n0 := fun n0 hn0 => by
              have h1 : op n0 (app s n0) ∈ s := hs.op_mem.mpr ⟨hn0, rfl⟩
              have hsM' : s ∈ vRank κ := ((InBase.omega hM).fun_inBase hkB.pow.pow hs).mem
              exact (eq.1.op_mem.mp (hu0_sub_q _ (hall n0 hn0 (app s n0)
                (hM.val_mem hsM' h1) h1))).2.symm
            have hqs : app q s = s := hqB s hs hall'
            have hopS := hu0_fun.op_mem.mpr ⟨hsVη, rfl⟩
            rwa [app_graph dq hsVη, hqs] at hopS
        -- Transfer `SmallRespects (smallRecord κ) k q` → `SmallRespectsM (vRank κ) (smallRecord η) k u0`:
        have hResp_u0 : SmallRespectsM (vRank κ) (smallRecord η) k u0 := by
          intro s _ hsM hts R _ hR x _ hx hxk
          have hs : ListAt k s := (listAtM_iff hM hkB).mp hsM
          have hqs : app q s = s := (eq.1.op_mem.mp (hu0_sub_q _ hts)).2.symm
          have hRκ : op k R ∈ smallRecord κ := by
            rw [op_mem_smallRecord oη] at hR
            rw [op_mem_smallRecord cκ.ord]
            have hagr := smallRecord_agree oη cκ.ord k hkη hkκ
            rw [smallRecord_eq oη hkη, smallRecord_eq cκ.ord hkκ] at hagr
            exact ⟨hkκ, hR.2.trans hagr⟩
          have hqx : app q x = x := hqResp s hs hqs R hRκ x hx hxk
          have hxVη : x ∈ vRank η := ord_mem_vRank oη (oη.mem_trans hkη hxk)
          have hopx := hu0_fun.op_mem.mpr ⟨hxVη, rfl⟩
          rwa [app_graph dq hxVη, hqx] at hopx
        exact ⟨hTests_u0, hResp_u0⟩
    have hall_inv := up3_step_iter_holds cκ eq dInvP
      (fun m hm => by rw [ha_eq m hm]; exact hηM)
      (fun m hm => by rw [hb_eq m hm]; exact hGηM)
      (fun m hm => ((hendo η hηC).2 m hm).2)
      hbase
    intro n hn
    have hinv_n := hall_inv n hn
    rw [ha_eq n hn, hb_eq n hn] at hinv_n
    let wn := app (fixedCutIterTower q η) n
    have hwn_fun : IsFun wn (vRank η) (vRank η) := ((hendo η hηC).2 n hn).1
    refine ⟨fun x hx => ?_, hinv_n.2⟩
    have hxVη : x ∈ vRank η := ord_mem_vRank oη hx
    have hop_wx : op x (app wn x) ∈ wn := hwn_fun.op_mem.mpr ⟨hxVη, rfl⟩
    have hwnM : wn ∈ vRank κ := ((hendo η hηC).2 n hn).2
    exact hinv_n.1 x hx (app wn x) (hM.val_mem hwnM hop_wx) hop_wx
  -- 3. Critical point invariant on `η_c := limitOrbitCeiling q (rankSup q c)`:
  obtain ⟨oηc, hηcκ, hLam_ηc, _, _, hqηc⟩ := limitOrbitCeiling_props cκ hωReg eq hLamκ
  let ηc := limitOrbitCeiling q (rankSup q c)
  have hηcC : ηc ∈ qFixedCuts κ q := mem_qFixedCuts.mpr ⟨hηcκ, hqηc⟩
  have hηcM : ηc ∈ vRank κ := ord_mem_vRank cκ.ord hηcκ
  have ha_ηc : ∀ n, n ∈ omega V → app (iterOrdSeq q ηc) n = ηc := by
    refine omega_induction _ (by unfold iterOrdSeq; definable) (omegaRec_zero dq) ?_
    intro n hn ihn
    unfold iterOrdSeq at ihn ⊢
    rw [omegaRec_succ dq hn, ihn, hqηc]
  let CritP : V → V → V → V → Prop := fun M η0 c0 w0 =>
    c0 ∈ η0 ∧ (∃ y, y ∈ M ∧ op c0 y ∈ w0 ∧ c0 ∈ y) ∧ (∀ x, x ∈ c0 → op x x ∈ w0)
  have dCritP : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => CritP M idx.1.1.2 idx.1.2 idx.2) :=
    .and (.mem UT.last.old UT.last.old.old)
      (.and
        (.ex (.and (UP.opMem isVM_tr155 UT.last.old.old .last UT.last.old)
          (.mem UT.last.old.old .last)))
        (UP.ball isVM_tr155 UT.last.old (UP.opMem isVM_tr155 .last .last UT.last.old)))
  have hc_ηc : c ∈ ηc := oηc.mem_trans hLam_ηc (hc_in_Lam ∅ empty_mem_omega |> fun h => by
    unfold iterOrdSeq at h; rwa [omegaRec_zero dq] at h)
  have hbase_crit : CritP (vRank κ) ηc c (graph (vRank ηc) (app q)) := by
    have hu_c : IsFun (graph (vRank ηc) (app q)) (vRank ηc) (vRank ηc) := by
      have h0 := ((hendo ηc hηcC).2 ∅ empty_mem_omega).1
      unfold fixedCutIterTower iterOrdSeq at h0; rwa [omegaRec_zero dq] at h0
    have hcV : c ∈ vRank ηc := ord_mem_vRank oηc hc_ηc
    have hop_c := hu_c.op_mem.mpr ⟨hcV, rfl⟩
    rw [app_graph dq hcV] at hop_c
    have hqcM : app q c ∈ vRank κ := ee.1.app (ord_mem_vRank cκ.ord hcκ)
    have hc_lt_qc : c ∈ app q c := by
      rcases ((eq.vRank_props cκ).1 c hcκ).2 with heq | hlt
      · exact (cqc.2.1 heq.symm).elim
      · exact hlt
    refine ⟨hc_ηc, ⟨app q c, hqcM, hop_c, hc_lt_qc⟩, fun x hxc => ?_⟩
    have hxV : x ∈ vRank ηc := ord_mem_vRank oηc (oηc.mem_trans hc_ηc hxc)
    have hop_x := hu_c.op_mem.mpr ⟨hxV, rfl⟩
    rwa [app_graph dq hxV, cqc.2.2 x hxc] at hop_x
  have hall_crit := up3_step_iter_holds cκ eq dCritP
    (fun m hm => by rw [ha_ηc m hm]; exact hηcM)
    (fun m hm => ord_mem_vRank cκ.ord (hc_in_κ m hm))
    (fun m hm => ((hendo ηc hηcC).2 m hm).2)
    hbase_crit
  -- 4. Assemble all 4 conclusions for every `n ∈ omega V`:
  refine ⟨oLam, hLamκ, fun n hn => ?_⟩
  obtain ⟨htn_fun, heval_n⟩ := heval_all n hn
  let tn := selfLiftFixed κ q n
  let cn := app (iterOrdSeq q c) n
  -- CriticalAt `tn` `cn`:
  have hcrit_n := hall_crit n hn
  rw [ha_ηc n hn] at hcrit_n
  obtain ⟨hcn_ηc, ⟨y_c, _, hop_yc, hcn_lt⟩, hfix_below⟩ := hcrit_n
  have hwnc_fun : IsFun (app (fixedCutIterTower q ηc) n) (vRank ηc) (vRank ηc) :=
    ((hendo ηc hηcC).2 n hn).1
  have hcrit_tn : CriticalAt tn cn := by
    refine ⟨cκ.ord.mem (hc_in_κ n hn), ?_, fun x hxc => ?_⟩
    · rw [heval_n ηc hηcC cn (ord_mem_vRank oηc hcn_ηc)]
      have hy_eq : y_c = app (app (fixedCutIterTower q ηc) n) cn := (hwnc_fun.op_mem.mp hop_yc).2
      rw [← hy_eq]
      intro heq
      rw [heq] at hcn_lt
      exact mem_not_self cn hcn_lt
    · have hx_ηc : x ∈ ηc := oηc.mem_trans hcn_ηc hxc
      rw [heval_n ηc hηcC x (ord_mem_vRank oηc hx_ηc)]
      exact (hwnc_fun.op_mem.mp (hfix_below x hxc)).2.symm
  -- `SmallRowGood κ (smallRecord κ) tn`:
  have htn_good : SmallRowGood κ (smallRecord κ) tn := by
    refine ⟨htn_fun, fun x hxκ => ?_, fun _ k hkκ ht_fix_k => ?_⟩
    · obtain ⟨oη, hηκ, hxη, hωη, hlimη, hqη⟩ := limitOrbitCeiling_props cκ hωReg eq hxκ
      let η := limitOrbitCeiling q x
      have hηC : η ∈ qFixedCuts κ q := mem_qFixedCuts.mpr ⟨hηκ, hqη⟩
      have h1 := (hCutProps η hηC hωη hlimη n hn).1 x hxη
      rw [heval_n η hηC x (ord_mem_vRank oη hxη)]
      exact ⟨cκ.ord.mem_trans hηκ h1.1, h1.2⟩
    · -- Pick a `q`-fixed limit cut `η > k, omega V` that also bounds `kRank k k` when `Thin k`:
      have hkB : InBase (vRank κ) k := ⟨κ, cκ, .inl rfl, ord_mem_vRank cκ.ord hkκ⟩
      have hKWB : InBase (vRank κ) (KW k k) := hkB.pow.pow.sub (KW_sub k k)
      let kr0 := ifSet (Thin k) (kRank k k) ∅
      have hkr0M : kr0 ∈ vRank κ := by
        by_cases hth : Thin k
        · dsimp only [kr0]; rw [ifSet_pos hth]
          exact (hKWB.rank_of_wf (KRel_def k k) (hth.kwf (cκ.ord.mem hkκ))).mem
        · dsimp only [kr0]; rw [ifSet_neg hth]
          exact (vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).1
      obtain ⟨ρk, hρk, hkr0_sub⟩ := (mem_vRank_iff cκ.ord).mp hkr0M
      obtain ⟨_, hbase_in, hk_sub_b, hρ_sub_b⟩ := ord_bin_in_of_mem cκ.ord hkκ (cκ.limit ρk hρk)
      obtain ⟨oη, hηκ, hbase_η, hωη, hlimη, hqη⟩ := limitOrbitCeiling_props cκ hωReg eq hbase_in
      let η := limitOrbitCeiling q (bin k (succ ρk))
      have hηC : η ∈ qFixedCuts κ q := mem_qFixedCuts.mpr ⟨hηκ, hqη⟩
      have hkη : k ∈ η := oη.subset_mem (cκ.ord.mem hkκ) hbase_η hk_sub_b
      have hsρ_η : succ ρk ∈ η := oη.subset_mem (cκ.ord.mem hρk).succ hbase_η hρ_sub_b
      have hkr0_Vη : kr0 ∈ vRank η :=
        vRank_mono_mem oη hsρ_η kr0 ((mem_vRank_succ_iff (cκ.ord.mem hρk)).mpr hkr0_sub)
      let wn := app (fixedCutIterTower q η) n
      have hwn_fun : IsFun wn (vRank η) (vRank η) := ((hendo η hηC).2 n hn).1
      have hwnM : wn ∈ vRank κ := ((hendo η hηC).2 n hn).2
      have hkVη : k ∈ vRank η := ord_mem_vRank oη hkη
      have hwn_k : app wn k = k := by
        rw [← heval_n η hηC k hkVη]; exact ht_fix_k
      have hop_kk : op k k ∈ wn := hwn_fun.op_mem.mpr ⟨hkVη, hwn_k.symm⟩
      obtain ⟨hTestsM, hRespM⟩ := (hCutProps η hηC hωη hlimη n hn).2 k hkη hop_kk
      have hclη := vRank_limit_closed oη hωη hlimη
      have hp2Vη : pow (pow k) ∈ vRank η := hclη.2.2.2.1 (hclη.2.2.2.1 hkVη)
      have hListVη : funcs (omega V) (pow (pow k)) ∈ vRank η :=
        vRank_limit_funcs oη hωη hlimη (ord_mem_vRank oη hωη) hp2Vη
      have hop_wn : ∀ u, u ∈ vRank η → op u (app tn u) ∈ wn ∧ app tn u ∈ vRank κ := fun u hu => by
        have h1 : op u (app wn u) ∈ wn := hwn_fun.op_mem.mpr ⟨hu, rfl⟩
        rw [← heval_n η hηC u hu] at h1
        exact ⟨h1, hM.val_mem hwnM h1⟩
      -- Read off `SmallTests k tn` from `hTestsM`:
      have hTests_tn : SmallTests k tn := by
        intro th
        have ok : Ord k := cκ.ord.mem hkκ
        have hkrM : kRank k k ∈ vRank κ := (hKWB.rank_of_wf (KRel_def k k) (th.kwf ok)).mem
        have hkrFun : IsFun (kRank k k) (KW k k) κ :=
          (cκ.rank_mem_vRank ((vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.2
            ((vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.1
              ((vRank_limit_closed cκ.ord cκ.omega_mem cκ.limit).2.2.2.1
                (ord_mem_vRank cκ.ord hkκ))) (KW_sub k k))
            (KRel_def k k) (th.kwf ok)).2
        have hkr_Vη : kRank k k ∈ vRank η := by
          have heq_kr : kr0 = kRank k k := ifSet_pos th
          rwa [← heq_kr]
        obtain ⟨hA, hB⟩ := hTestsM ((thinM_iff hM hkB).mpr th)
        refine ⟨fun D hD => ?_, fun s hs hall => ?_⟩
        · have hDM : D ∈ vRank κ := hM.trans _ hKWB.mem D hD
          have hDVη : D ∈ vRank η := trans_vRank oη _ hp2Vη D (KW_sub k k D hD)
          obtain ⟨hmlM, ⟨tD, _, htDop, htDkw⟩, hkrP⟩ := hA D hDM ((inKWM_iff hM hkB hkB).mpr hD)
          have htDeq : tD = app tn D := by
            rw [heval_n η hηC D hDVη]; exact (hwn_fun.op_mem.mp htDop).2
          have htD_kw : app tn D ∈ KW k k := htDeq ▸ (inKWM_iff hM hkB hkB).mp htDkw
          -- Read off `MoveLaws tn k D` from `hmlM : MoveLawsM (vRank κ) wn k D`:
          have hml_tn : MoveLaws tn k D := by
            obtain ⟨_, h2, h3, h4, h5, h6, h7⟩ := hmlM
            have hpkVη : pow k ∈ vRank η := hclη.2.2.2.1 hkVη
            have hpowDη : ∀ x, x ∈ k → pow x ⊆ vRank η := fun x hx A hA =>
              hclη.2.2.2.2 hkVη (fun z hz => ok.mem_subset hx z ((mem_pow.mp hA) z hz))
            have hfunDη : ∀ x, x ∈ k → funcs x k ⊆ vRank η := fun x hx f hf =>
              trans_vRank oη _ (vRank_limit_funcs oη hωη hlimη
                (ord_mem_vRank oη (oη.mem_trans hkη hx)) hkVη) f hf
            refine ⟨ht_fix_k, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              have hxVη : x ∈ vRank η := ord_mem_vRank oη (oη.mem_trans hkη hx)
              exact h2 x hx _ (hop_wn x hxVη).2 (hop_wn x hxVη).1
            · intro A hA x hx
              have hAVη : A ∈ vRank η := hclη.2.2.2.2 hkVη hA
              have hxVη : x ∈ vRank η := ord_mem_vRank oη (oη.mem_trans hkη hx)
              exact h3 A (hM.sub_closed hkB.mem hA) hA _ (hop_wn A hAVη).2 (hop_wn A hAVη).1
                x hx _ (hop_wn x hxVη).2 (hop_wn x hxVη).1
            · intro A hA
              have hAVη : A ∈ vRank η := hclη.2.2.2.2 hkVη hA
              exact h4 A (hM.sub_closed hkB.mem hA) hA _ (hop_wn A hAVη).2 (hop_wn A hAVη).1
            · intro x hx
              have hxB : InBase (vRank κ) x := InBase.of_mem hM hkB.mem hx
              have hxVη : x ∈ vRank η := ord_mem_vRank oη (oη.mem_trans hkη hx)
              have htr_wn : TraceLaws wn k x :=
                (traceLawsM_iff hM hwnM hkB hxB hwn_fun hkVη hxVη (hpowDη x hx)
                  (hfunDη x hx)).mp (h5 x hx)
              obtain ⟨ho_w, hcap_w, hdiff_w, hfun_w, hless_w⟩ := htr_wn
              have hwk : app wn k = app tn k := (heval_n η hηC k hkVη).symm
              have hwx : app wn x = app tn x := (heval_n η hηC x hxVη).symm
              refine ⟨hwk ▸ ho_w, ?_, ?_, ?_, ?_⟩
              · intro A B hA hB
                have hAV : A ∈ vRank η := hpowDη x hx A (mem_pow.mpr hA)
                have hBV : B ∈ vRank η := hpowDη x hx B (mem_pow.mpr hB)
                have hCV : cap A B ∈ vRank η :=
                  hpowDη x hx _ (mem_pow.mpr fun z hz => hA z (mem_cap.mp hz).1)
                rw [heval_n η hηC _ hCV, heval_n η hηC A hAV, heval_n η hηC B hBV]
                exact hcap_w A B hA hB
              · intro A hA
                have hAV : A ∈ vRank η := hpowDη x hx A (mem_pow.mpr hA)
                have hDV' : diff x A ∈ vRank η :=
                  hpowDη x hx _ (mem_pow.mpr fun z hz => (mem_diff.mp hz).1)
                rw [heval_n η hηC _ hDV', heval_n η hηC x hxVη, heval_n η hηC A hAV]
                exact hdiff_w A hA
              · intro f hf
                have hfV : f ∈ vRank η := hfunDη x hx f (mem_funcs.mpr hf)
                rw [heval_n η hηC f hfV, heval_n η hηC x hxVη, heval_n η hηC k hkVη]
                exact hfun_w f hf
              · intro f g hf hg
                have hfV : f ∈ vRank η := hfunDη x hx f (mem_funcs.mpr hf)
                have hgV : g ∈ vRank η := hfunDη x hx g (mem_funcs.mpr hg)
                have hLV : less x f g ∈ vRank η :=
                  hpowDη x hx _ (mem_pow.mpr fun z hz => (mem_less.mp hz).1)
                rw [heval_n η hηC _ hLV, heval_n η hηC x hxVη, heval_n η hηC f hfV,
                  heval_n η hηC g hgV]
                exact hless_w f g hf hg
            · intro A hA x hx
              have hAVη : A ∈ vRank η := hclη.2.2.2.2 hkVη hA
              have hxVη : x ∈ vRank η := ord_mem_vRank oη (oη.mem_trans hkη hx)
              have hCVη : cap A x ∈ vRank η := hclη.2.2.2.2 hAVη (cap_left_sub A x)
              exact h6 A (hM.sub_closed hkB.mem hA) hA x hx (cap A x)
                (hM.sub_closed hkB.mem (fun z hz => hA z (mem_cap.mp hz).1)) rfl
                _ (hop_wn A hAVη).2 (hop_wn A hAVη).1 _ (hop_wn x hxVη).2 (hop_wn x hxVη).1
                _ (hop_wn _ hCVη).2 (hop_wn _ hCVη).1
            · intro A hA
              have hAVη : A ∈ vRank η := hclη.2.2.2.2 hkVη hA
              exact h7 A (hM.sub_closed hkB.mem hA) hA _ (hop_wn A hAVη).2 (hop_wn A hAVη).1
                _ (hop_wn D hDVη).2 (hop_wn D hDVη).1
          have hkr_op : op D (app (kRank k k) D) ∈ kRank k k := hkrFun.op_mem.mpr ⟨hD, rfl⟩
          have hrDVη : app (kRank k k) D ∈ vRank η := by
            have hop_in : op D (app (kRank k k) D) ∈ vRank η :=
              trans_vRank oη _ hkr_Vη _ hkr_op
            exact (up_parts (trans_vRank oη) (up_parts (trans_vRank oη) hop_in).2).2
          have hkr_res := hkrP (kRank k k) hkrM ((isKRankM_iff hM hkB ok th hkrM).mpr rfl)
            (app (kRank k k) D) (hM.val_mem hkrM hkr_op) hkr_op
            (app tn D) (hop_wn D hDVη).2 (hop_wn D hDVη).1
            (app tn (app (kRank k k) D)) (hop_wn _ hrDVη).2 (hop_wn _ hrDVη).1
          exact ⟨hml_tn, htD_kw, (hkrFun.op_mem.mp hkr_res).2⟩
        · have hsM : s ∈ vRank κ := ((InBase.omega hM).fun_inBase hkB.pow.pow hs).mem
          have hsVη : s ∈ vRank η := trans_vRank oη _ hListVη s (mem_funcs.mpr hs)
          have hopS := hB s hsM ((listAtM_iff hM hkB).mpr hs)
            ⟨omega V, (InBase.omega hM).mem, rfl, fun n0 hn0 D _ hD => by
              have hDeq : D = app s n0 := (hs.op_mem.mp hD).2
              rw [hDeq]
              have hDVη : app s n0 ∈ vRank η := trans_vRank oη _ hp2Vη _ (hs.app hn0)
              have hop1 := (hop_wn (app s n0) hDVη).1
              rwa [hall n0 hn0] at hop1⟩
          rw [heval_n η hηC s hsVη]
          exact (hwn_fun.op_mem.mp hopS).2.symm
      -- Read off `SmallRespects (smallRecord κ) k tn` from `hRespM`:
      have hResp_tn : SmallRespects (smallRecord κ) k tn := by
        intro s hs hts R hRκ x hx hxk
        have hsM : s ∈ vRank κ := ((InBase.omega hM).fun_inBase hkB.pow.pow hs).mem
        have hsVη : s ∈ vRank η := trans_vRank oη _ hListVη s (mem_funcs.mpr hs)
        have hRη : op k R ∈ smallRecord η := by
          rw [op_mem_smallRecord cκ.ord] at hRκ
          rw [op_mem_smallRecord oη]
          have hagr := smallRecord_agree cκ.ord oη k hkκ hkη
          rw [smallRecord_eq cκ.ord hkκ, smallRecord_eq oη hkη] at hagr
          exact ⟨hkη, hRκ.2.trans hagr⟩
        have hGηB : InBase (vRank κ) (smallRecord η) :=
          smallRecord_inBase hM ⟨κ, cκ, .inl rfl, ord_mem_vRank cκ.ord hηκ⟩ oη
        have hRM : R ∈ vRank κ := hM.val_mem hGηB.mem hRη
        have hxM : x ∈ vRank κ := hM.trans _ hkB.mem x hxk
        have hxVη : x ∈ vRank η := ord_mem_vRank oη (oη.mem_trans hkη hxk)
        have hopS : op s s ∈ wn := by
          have h1 := (hop_wn s hsVη).1
          rwa [hts] at h1
        have hopx := hRespM s hsM ((listAtM_iff hM hkB).mpr hs) hopS R hRM hRη x hxM hx hxk
        rw [heval_n η hηC x hxVη]
        exact (hwn_fun.op_mem.mp hopx).2.symm
      exact ⟨hTests_tn, hResp_tn⟩
  exact ⟨htn_fun, htn_good, hcrit_tn, hc_in_Lam n hn⟩

/-! ## 4. `selfLiftFlat` Single-`UP.emb2` Push, Unconditional `hInhab` Discharge, & Unbounded Clock -/

/-- Flattened relation `{(op n x, selfLiftFixed κ q n x) | n ∈ ω^V, x ∈ V_κ} ⊆ V_κ` (`∈ V_{κ+1}`). -/
def selfLiftFlat (κ q : V) : V :=
  un (repl (omega V) (fun n =>
    repl (vRank κ) (fun x => op (op n x) (app (selfLiftFixed κ q n) x))))

/-- Pointwise stabilization of every ordinal `β ∈ κ` along `selfLiftFixed κ q n` on `V_κ`. -/
theorem selfLiftFixed_stabilizes_below_kappa {κ q : V}
    (cκ : ClosedRank κ)
    (hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ)
    (eq : Elementary (vRank κ) q) :
    ∀ β, β ∈ κ → ∃ N, N ∈ omega V ∧ ∀ n, n ∈ omega V → N ⊆ n →
      app (selfLiftFixed κ q n) β = β := by
  have hM : IsVModel (vRank κ) := Or.inl ⟨κ, cκ, rfl⟩
  have ee : ElemEmb (vRank κ) (vRank κ) q := eq.toElemEmb
  obtain ⟨_, hω_fix, hω_map⟩ := eq.vRank_props cκ
  have dq : T₁ (app q) := by definable
  obtain ⟨hendo, _⟩ := fixedCutIterTower_endo_and_mono cκ eq
  have heval_all := selfLiftFixed_isFun_and_eval cκ hωReg eq
  intro β hβ
  obtain ⟨oη, hηκ, hβη, _, _, hqη⟩ := limitOrbitCeiling_props cκ hωReg eq hβ
  let η := limitOrbitCeiling q β
  have hηC : η ∈ qFixedCuts κ q := mem_qFixedCuts.mpr ⟨hηκ, hqη⟩
  have hηM : η ∈ vRank κ := ord_mem_vRank cκ.ord hηκ
  have hvηM : vRank η ∈ vRank κ := vRank_mem_vRank cκ.ord hηκ
  have hvηB : InBase (vRank κ) (vRank η) := ⟨κ, cκ, .inl rfl, hvηM⟩
  let Fη := funcs (vRank η) (vRank η)
  have hFηB : InBase (vRank κ) Fη := hvηB.funcs hvηB
  let gη := fixedCutIterTower q η
  have hall_endo : ∀ n, n ∈ omega V → IsFun (app gη n) (vRank η) (vRank η) :=
    fun n hn => ((hendo η hηC).2 n hn).1
  have hgη_fun : IsFun gη (omega V) Fη := by
    refine ⟨?_, fun n hn => mem_funcs.mpr (hall_endo n hn)⟩
    unfold gη fixedCutIterTower iterOrdSeq omegaRec recGraph
    apply ext; intro z
    rw [mem_graph (by definable), mem_graph (by definable)]
    exact exists_congr fun x => and_congr_right fun hx => by rw [app_graph (by definable) hx]
  have hωB : InBase (vRank κ) (omega V) := InBase.omega hM
  have hgηM : gη ∈ vRank κ := (hωB.fun_inBase hFηB hgη_fun).mem
  have hωM : omega V ∈ vRank κ := hωB.mem
  have hFηM : Fη ∈ vRank κ := hFηB.mem
  have hqg_fun : IsFun (app q gη) (omega V) (app q Fη) := by
    have h1 := (ee.v_fun155 hM hM hgηM hωM hFηM).mp hgη_fun
    rwa [hω_map] at h1
  have hshift : ∀ n, n ∈ omega V → app (app q gη) n = app gη (succ n) := by
    intro n hn
    have hnM : n ∈ vRank κ := hM.trans _ hωM n hn
    have hgnM : app gη n ∈ vRank κ := hM.trans _ hFηM _ (hgη_fun.app hn)
    have hop1 := (ee.v_opMem155 hM hM hgηM hnM hgnM).mp (hgη_fun.op_mem.mpr ⟨hn, rfl⟩)
    rw [hω_fix n hn] at hop1
    have h1 : app q (app gη n) = app (app q gη) n := (hqg_fun.op_mem.mp hop1).2
    have h2 : app gη (succ n) = app q (app gη n) := omegaRec_succ dq hn
    exact h1.symm.trans h2.symm
  let Iη := cofinalMovedInCut q η
  have dIpred : D₁ (fun α => ∀ N, N ∈ omega V →
      ∃ n, n ∈ omega V ∧ N ⊆ n ∧ app (app gη n) α ≠ α) := by
    unfold gη fixedCutIterTower iterOrdSeq; definable
  have hIη_sub : Iη ⊆ η := fun _ h => ((mem_sep dIpred).mp h).1
  have hIηM : Iη ∈ vRank κ := hM.sub_closed hηM hIη_sub
  let StepP : V → V → V → Prop := fun M g0 α0 =>
    ∃ ω0, ω0 ∈ M ∧ ω0 = omega V ∧
      ∀ N, N ∈ ω0 → ∃ n, n ∈ ω0 ∧ N ⊆ n ∧
        ∃ fn, fn ∈ M ∧ op n fn ∈ g0 ∧ ∃ y, y ∈ M ∧ op α0 y ∈ fn ∧ y ≠ α0
  let CofMovEq3 : V → V → V → V → Prop := fun M η0 g0 I0 =>
    (∀ α, α ∈ I0 → α ∈ η0 ∧ StepP M g0 α) ∧
    (∀ α, α ∈ η0 → StepP M g0 α → α ∈ I0)
  have dStep3 : UP IsVModel (Ctx.nil V).more.more.more.more
      (fun M idx => StepP M idx.1.1.2 idx.2) :=
    .ex (.and (UP.isOmega isVM_tr155 .last)
      (UP.ball isVM_tr155 .last
        (UP.bex isVM_tr155 UT.last.old
          (.and (UT.sub isVM_tr155 UT.last.old .last)
            (.ex (.and (UP.opMem isVM_tr155 UT.last.old .last UT.last.old.old.old.old.old.old)
              (.ex (.and (UP.opMem isVM_tr155 UT.last.old.old.old.old.old .last UT.last.old)
                (.neg (.eq .last UT.last.old.old.old.old.old))))))))))
  have dCofMovEq3 : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => CofMovEq3 M idx.1.1.2 idx.1.2 idx.2) :=
    .and
      (UP.ball isVM_tr155 .last (.and (.mem .last UT.last.old.old.old) dStep3))
      (UP.ball isVM_tr155 UT.last.old.old (.imp dStep3 (.mem .last UT.last.old)))
  have hHold : CofMovEq3 (vRank κ) η gη Iη := by
    constructor
    · intro α hαI
      obtain ⟨hαη, hmov⟩ := (mem_sep dIpred).mp hαI
      refine ⟨hαη, omega V, hωM, rfl, fun N hN => ?_⟩
      obtain ⟨n, hn, hNn, hne⟩ := hmov N hN
      have hfn := hall_endo n hn
      have hfnM : app gη n ∈ vRank κ := hM.trans _ hFηM _ (hgη_fun.app hn)
      have hαvη : α ∈ vRank η := ord_mem_vRank oη hαη
      have hyM : app (app gη n) α ∈ vRank κ := hM.trans _ hvηM _ (hfn.app hαvη)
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
  have hHold_q : CofMovEq3 (vRank κ) (app q η) (app q gη) (app q Iη) :=
    (UP.emb3 dCofMovEq3 hM hM ee hηM hgηM hIηM).mp hHold
  rw [hqη] at hHold_q
  have hqIη_eq : app q Iη = Iη := by
    apply ext; intro α
    constructor
    · intro hαqI
      obtain ⟨hαη, _, _, hωeq, hmov⟩ := hHold_q.1 α hαqI
      rw [hωeq] at hmov
      refine (mem_sep dIpred).mpr ⟨hαη, fun N hN => ?_⟩
      obtain ⟨n, hn, hNn, fn, _, hnf, y, _, hαy, hne⟩ := hmov N hN
      have hfneq : fn = app (app q gη) n := (hqg_fun.op_mem.mp hnf).2
      rw [hfneq, hshift n hn] at hαy
      have hsn : succ n ∈ omega V := succ_mem_omega hn
      have hyeq : y = app (app gη (succ n)) α := ((hall_endo (succ n) hsn).op_mem.mp hαy).2
      rw [hyeq] at hne
      exact ⟨succ n, hsn, fun z hz => mem_succ.mpr (.inl (hNn z hz)), hne⟩
    · intro hαI
      obtain ⟨hαη, hmov⟩ := (mem_sep dIpred).mp hαI
      refine hHold_q.2 α hαη ⟨omega V, hωM, rfl, fun N hN => ?_⟩
      obtain ⟨n, hn, hsNn, hne⟩ := hmov (succ N) (succ_mem_omega hN)
      rcases omega_zero_or_succ hn with rfl | ⟨m, hm, rfl⟩
      · exact (not_mem_empty N (hsNn N (self_mem_succ N))).elim
      · have hNm : N ⊆ m := by
          have om := ord_of_mem_omega hm
          intro z hz
          rcases mem_succ.mp (hsNn z (mem_succ.mpr (.inl hz))) with hzm | hzeq
          · exact hzm
          · have hzm_in_N : m ∈ N := hzeq ▸ hz
            rcases mem_succ.mp (hsNn N (self_mem_succ N)) with hNlt | hNeq
            · exact (mem_not_self m (om.mem_trans hNlt hzm_in_N)).elim
            · exact (mem_not_self m (hNeq ▸ hzm_in_N)).elim
        have hsm : succ m ∈ omega V := succ_mem_omega hm
        have hfn := hall_endo (succ m) hsm
        have hfnM : app gη (succ m) ∈ vRank κ := hM.trans _ hFηM _ (hgη_fun.app hsm)
        have hαvη : α ∈ vRank η := ord_mem_vRank oη hαη
        have hyM : app (app gη (succ m)) α ∈ vRank κ := hM.trans _ hvηM _ (hfn.app hαvη)
        have hop_qg : op m (app gη (succ m)) ∈ app q gη := by
          rw [← hshift m hm]; exact hqg_fun.op_mem.mpr ⟨hm, rfl⟩
        exact ⟨m, hm, hNm, app gη (succ m), hfnM, hop_qg,
          app (app gη (succ m)) α, hyM, hfn.op_mem.mpr ⟨hαvη, rfl⟩, hne⟩
  have hIη_empty : Iη = ∅ := by
    apply Classical.byContradiction; intro hne
    have hα0_mem : first Iη ∈ Iη := first_mem oη hIη_sub hne
    let α0 := first Iη
    have hα0_η : α0 ∈ η := hIη_sub α0 hα0_mem
    have hα0M : α0 ∈ vRank κ := ord_mem_vRank cκ.ord (cκ.ord.mem_trans hηκ hα0_η)
    have hmin : ∀ γ, γ ∈ Iη → α0 ⊆ γ := by
      obtain ⟨z, hz, hzmin⟩ := oη.minimal hIη_sub hne
      have hfeq : α0 = z := by
        apply desc_eq (p := fun y => y ∈ Iη ∧ ∀ u, u ∈ Iη → y ⊆ u) ⟨hz, hzmin⟩
        intro y hy; exact ext fun u => ⟨hy.2 z hz u, hzmin y hy.1 u⟩
      rw [hfeq]; exact hzmin
    let LeastM : V → V → V → Prop := fun _ I0 a0 => a0 ∈ I0 ∧ ∀ z, z ∈ I0 → a0 ⊆ z
    have dLeastM : UP IsVModel (Ctx.nil V).more.more (fun M idx => LeastM M idx.1.2 idx.2) :=
      .and (.mem .last UT.last.old)
        (UP.ball isVM_tr155 UT.last.old (UT.sub isVM_tr155 UT.last.old .last))
    have hLeast_q := (UP.emb2 dLeastM hM hM ee hIηM hα0M).mp ⟨hα0_mem, hmin⟩
    rw [hqIη_eq] at hLeast_q
    have hqα0 : app q α0 = α0 :=
      ext fun z => ⟨hLeast_q.2 α0 hα0_mem z, hmin (app q α0) hLeast_q.1 z⟩
    have hα0_vη : α0 ∈ vRank η := ord_mem_vRank oη hα0_η
    have dFix0 : D₁ (fun n => app (app gη n) α0 = α0) := by
      unfold gη fixedCutIterTower iterOrdSeq; definable
    have hall_fix0 : ∀ n, n ∈ omega V → app (app gη n) α0 = α0 := by
      refine omega_induction _ dFix0 ?_ ?_
      · unfold gη fixedCutIterTower iterOrdSeq; rw [omegaRec_zero dq]
        exact (app_graph dq hα0_vη).trans hqα0
      · intro n hn ihn
        have hfn := hall_endo n hn
        have hfnM : app gη n ∈ vRank κ := hM.trans _ hFηM _ (hgη_fun.app hn)
        have hsn : succ n ∈ omega V := succ_mem_omega hn
        have hqfn : IsFun (app q (app gη n)) (vRank η) (vRank η) := by
          have heq : app gη (succ n) = app q (app gη n) := omegaRec_succ dq hn
          rw [← heq]; exact hall_endo (succ n) hsn
        have hop1 := (ee.v_opMem155 hM hM hfnM hα0M hα0M).mp
          (hfn.op_mem.mpr ⟨hα0_vη, ihn.symm⟩)
        rw [hqα0] at hop1
        have heq1 : app (app q (app gη n)) α0 = α0 := (hqfn.op_mem.mp hop1).2.symm
        have heq2 : app gη (succ n) = app q (app gη n) := omegaRec_succ dq hn
        rw [heq2]; exact heq1
    obtain ⟨_, hmov0⟩ := (mem_sep dIpred).mp hα0_mem
    obtain ⟨n, hn, _, hne0⟩ := hmov0 ∅ empty_mem_omega
    exact hne0 (hall_fix0 n hn)
  have hβ_stab : ∃ N, N ∈ omega V ∧ ∀ n, n ∈ omega V → N ⊆ n → app (app gη n) β = β := by
    apply Classical.byContradiction; intro hno
    have hβI : β ∈ Iη := by
      refine (mem_sep dIpred).mpr ⟨hβη, fun N hN => ?_⟩
      apply Classical.byContradiction; intro hnoN
      apply hno; refine ⟨N, hN, fun n hn hNn => ?_⟩
      apply Classical.byContradiction; intro hne_n
      exact hnoN ⟨n, hn, hNn, hne_n⟩
    rw [hIη_empty] at hβI; exact not_mem_empty β hβI
  obtain ⟨N, hN, hN_fix⟩ := hβ_stab
  refine ⟨N, hN, fun n hn hNn => ?_⟩
  rw [(heval_all n hn).2 η hηC β (ord_mem_vRank oη hβη)]
  exact hN_fix n hn hNn

/-- Pushing `selfLiftFlat κ q ∈ vRank (succ κ)` via `ep` stabilizes every ordinal `β ∈ H`
    along `app p (selfLiftFixed κ q n)`! -/
theorem oneExtendible_pushed_selfLiftFixed_stabilizes {κ H p q : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) :
    ∀ β, β ∈ H → ∃ N, N ∈ omega V ∧ ∀ n, n ∈ omega V → N ⊆ n →
      app (app p (selfLiftFixed κ q n)) β = β := by
  obtain ⟨hpκ, _, hfixV, cκ, cH⟩ := OneExtendible.props oκ oH ep cp
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.2⟩
  have heval_all := selfLiftFixed_isFun_and_eval cκ hωReg eq
  have hMκ : IsVModel (vRank (succ κ)) := Or.inr ⟨κ, cκ, rfl⟩
  have hMH : IsVModel (vRank (succ H)) := Or.inr ⟨H, cH, rfl⟩
  have hκM : κ ∈ vRank (succ κ) := ord_mem_vRank oκ.succ (self_mem_succ κ)
  let Qf := selfLiftFlat κ q
  have dInner : ∀ n : V, T₁ (fun x => op (op n x) (app (selfLiftFixed κ q n) x)) := by
    intro n; unfold selfLiftFixed qFixedCuts fixedCutIterTower iterOrdSeq; definable
  have dOuter : T₁ (fun n =>
      repl (vRank κ) (fun x => op (op n x) (app (selfLiftFixed κ q n) x))) := by
    unfold selfLiftFixed qFixedCuts fixedCutIterTower iterOrdSeq; definable
  have hQf_mem : ∀ z, z ∈ Qf ↔
      ∃ n, n ∈ omega V ∧ ∃ x, x ∈ vRank κ ∧ z = op (op n x) (app (selfLiftFixed κ q n) x) := by
    intro z; unfold Qf selfLiftFlat; rw [mem_un]
    constructor
    · rintro ⟨w, hw, hzw⟩
      obtain ⟨n, hn, rfl⟩ := (mem_repl dOuter).mp hw
      obtain ⟨x, hx, rfl⟩ := (mem_repl (dInner n)).mp hzw
      exact ⟨n, hn, x, hx, rfl⟩
    · rintro ⟨n, hn, x, hx, rfl⟩
      exact ⟨_, (mem_repl dOuter).mpr ⟨n, hn, rfl⟩, (mem_repl (dInner n)).mpr ⟨x, hx, rfl⟩⟩
  have hQfM : Qf ∈ vRank (succ κ) := by
    refine (mem_vRank_succ_iff oκ).mpr fun z hz => ?_
    obtain ⟨n, hn, x, hx, rfl⟩ := (hQf_mem z).mp hz
    have hnV : n ∈ vRank κ := ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem hn)
    have hyV : app (selfLiftFixed κ q n) x ∈ vRank κ := (heval_all n hn).1.app hx
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit
      (vRank_limit_op oκ cκ.omega_mem cκ.limit hnV hx) hyV
  -- 1. Single `UP.emb2` transfer of `(κ, Qf)` to `(H, app p Qf)`:
  let StabFlatM : V → V → V → Prop := fun M κ0 Q0 =>
    ∀ β, β ∈ κ0 → ∃ ω0, ω0 ∈ M ∧ ω0 = omega V ∧
      ∃ N, N ∈ ω0 ∧ ∀ n, n ∈ ω0 → N ⊆ n →
        ∃ nx, nx ∈ M ∧ nx = op n β ∧ op nx β ∈ Q0
  have dStabFlatM : UP IsVModel (Ctx.nil V).more.more
      (fun M idx => StabFlatM M idx.1.2 idx.2) :=
    UP.ball isVM_tr155 UT.last.old
      (.ex (.and (UP.isOmega isVM_tr155 .last)
        (UP.bex isVM_tr155 .last
          (UP.ball isVM_tr155 UT.last.old
            (.imp (UT.sub isVM_tr155 UT.last.old .last)
              (.ex (.and (UP.isOp isVM_tr155 UT.last.old UT.last.old.old.old.old .last)
                (UP.opMem isVM_tr155 .last UT.last.old.old.old.old UT.last.old.old.old.old.old))))))))
  have hωMκ : omega V ∈ vRank (succ κ) :=
    vRank_mono_mem oκ.succ (self_mem_succ κ) _ (ord_mem_vRank oκ cκ.omega_mem)
  have hStab_κ : StabFlatM (vRank (succ κ)) κ Qf := by
    intro β hβ
    obtain ⟨N, hN, hfix⟩ := selfLiftFixed_stabilizes_below_kappa cκ hωReg eq β hβ
    refine ⟨omega V, hωMκ, rfl, N, hN, fun n hn hNn => ?_⟩
    have hnV : n ∈ vRank κ := ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem hn)
    have hβV : β ∈ vRank κ := ord_mem_vRank oκ hβ
    have hnxM : op n β ∈ vRank (succ κ) :=
      vRank_mono_mem oκ.succ (self_mem_succ κ) _ (vRank_limit_op oκ cκ.omega_mem cκ.limit hnV hβV)
    refine ⟨op n β, hnxM, rfl, ?_⟩
    refine (hQf_mem _).mpr ⟨n, hn, β, hβV, ?_⟩
    rw [hfix n hn hNn]
  have hStab_H : StabFlatM (vRank (succ H)) (app p κ) (app p Qf) :=
    (UP.emb2 dStabFlatM hMκ hMH ep hκM hQfM).mp hStab_κ
  rw [hpκ] at hStab_H
  -- 2. For each fixed `n ∈ omega V`, relate `app p Qf` at `op n β` to `app p (selfLiftFixed κ q n)`:
  let SliceM : V → V → V → V → Prop := fun M n0 qn0 Q0 =>
    ∀ x, x ∈ M → ∀ y, y ∈ M → ∀ nx, nx ∈ M → nx = op n0 x →
      (op nx y ∈ Q0 ↔ op x y ∈ qn0)
  have dSliceM : UP IsVModel (Ctx.nil V).more.more.more
      (fun M idx => SliceM M idx.1.1.2 idx.1.2 idx.2) :=
    .all (.all (.all (.imp (UP.isOp isVM_tr155 UT.last.old.old.old.old.old UT.last.old.old .last)
      (.iff (UP.opMem isVM_tr155 .last UT.last.old UT.last.old.old.old)
        (UP.opMem isVM_tr155 UT.last.old.old UT.last.old UT.last.old.old.old.old)))))
  intro β hβH
  obtain ⟨_, _, hωeq, N, hN, hN_fix⟩ := hStab_H β hβH
  rw [hωeq] at hN hN_fix
  refine ⟨N, hN, fun n hn hNn => ?_⟩
  obtain ⟨nx, _, hnx_eq, hop_Q⟩ := hN_fix n hn hNn
  rw [hnx_eq] at hop_Q
  let qn := selfLiftFixed κ q n
  have hqn_fun : IsFun qn (vRank κ) (vRank κ) := (heval_all n hn).1
  have hqnM : qn ∈ vRank (succ κ) := (mem_vRank_succ_iff oκ).mpr fun z hz => by
    obtain ⟨u, hu, rfl⟩ := hqn_fun.mem.mp hz
    exact vRank_limit_op oκ cκ.omega_mem cκ.limit hu (hqn_fun.app hu)
  have hnV : n ∈ vRank κ := ord_mem_vRank oκ (oκ.mem_trans cκ.omega_mem hn)
  have hnM : n ∈ vRank (succ κ) := vRank_mono_mem oκ.succ (self_mem_succ κ) n hnV
  have hSlice_κ : SliceM (vRank (succ κ)) n qn Qf := by
    intro x _ y _ nx0 _ hnx0
    rw [hnx0, hQf_mem]
    constructor
    · rintro ⟨n', _, x', hx', heq⟩
      have h1 := op_inj heq
      have h2 := op_inj h1.1
      rw [← h2.1, ← h2.2] at heq
      have hy_eq : y = app qn x := (op_inj heq).2
      exact hqn_fun.op_mem.mpr ⟨h2.2 ▸ hx', hy_eq⟩
    · intro hxy
      obtain ⟨hxV, hy_eq⟩ := hqn_fun.op_mem.mp hxy
      exact ⟨n, hn, x, hxV, by rw [hy_eq]⟩
  have hSlice_H : SliceM (vRank (succ H)) (app p n) (app p qn) (app p Qf) :=
    (UP.emb3 dSliceM hMκ hMH ep hnM hqnM hQfM).mp hSlice_κ
  rw [hfixV n hnV] at hSlice_H
  have hβMH : β ∈ vRank (succ H) :=
    vRank_mono_mem oH.succ (self_mem_succ H) β (ord_mem_vRank oH hβH)
  have hnxMH : op n β ∈ vRank (succ H) :=
    vRank_mono_mem oH.succ (self_mem_succ H) _
      (vRank_limit_op oH cH.omega_mem cH.limit
        (ord_mem_vRank oH (oH.mem_trans cH.omega_mem hn)) (ord_mem_vRank oH hβH))
  have hop_pqn : op β β ∈ app p qn := (hSlice_H β hβMH β hβMH (op n β) hnxMH rfl).mp hop_Q
  -- `app p qn` is a function `vRank H → vRank H` (via `SmallRowGood H` or `IsVRankM`):
  have hvκM : vRank κ ∈ vRank (succ κ) := vRank_mem_vRank_succ oκ
  have hvHM : vRank H ∈ vRank (succ H) := vRank_mem_vRank_succ oH
  have hp_vκ : app p (vRank κ) = vRank H := by
    have h1 := (UP.emb2 (UP.isVRankM UT.last.old .last) hMκ hMH ep hκM hvκM).mp
      ((isVRankM_iff hMκ oκ hκM hvκM).mpr rfl)
    rw [hpκ] at h1
    exact (isVRankM_iff hMH oH (ord_mem_vRank oH.succ (self_mem_succ H)) (ep.1.app hvκM)).mp h1
  have hpqn_fun : IsFun (app p qn) (vRank H) (vRank H) := by
    have h1 := (ep.v_fun155 hMκ hMH hqnM hvκM hvκM).mp hqn_fun
    rwa [hp_vκ] at h1
  exact (hpqn_fun.op_mem.mp hop_pqn).2.symm

/-- Choice-free finite-prefix simultaneous seed stabilization (`∀ N ∈ ω^V, ∃ M ∈ ω^V, ...`). -/
theorem oneExtendible_i3_prefix_seed_stabilizes {κ H p q : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) :
    ∀ N, N ∈ omega V → ∃ M, M ∈ omega V ∧ ∀ m, m ∈ N → ∀ n, n ∈ omega V → M ⊆ n →
      app (app p (selfLiftFixed κ q n)) (app (oneExtSeed κ p) m) = app (oneExtSeed κ p) m := by
  obtain ⟨_, _, hb_in, _, _, _, _, _⟩ := oneExtSeries_spec oκ oH ep cp
  have dP : D₁ (fun (N : V) => ∃ (M : V), M ∈ omega V ∧
      ∀ (m : V), m ∈ N → ∀ (n : V), n ∈ omega V → (∀ (z : V), z ∈ M → z ∈ n) →
      app (app p (selfLiftFixed κ q n)) (app (oneExtSeed κ p) m) = app (oneExtSeed κ p) m) := by
    unfold selfLiftFixed qFixedCuts fixedCutIterTower iterOrdSeq oneExtSeed; definable
  refine omega_induction _ dP ?_ ?_
  · exact ⟨∅, empty_mem_omega, fun m hm => (not_mem_empty m hm).elim⟩
  · intro N hN ⟨M₁, hM₁, hfix₁⟩
    obtain ⟨M₂, hM₂, hfix₂⟩ :=
      oneExtendible_pushed_selfLiftFixed_stabilizes oκ oH ep cp eq _ (hb_in N hN)
    obtain ⟨_, hMω, h1sub, h2sub⟩ := ord_bin_in_of_mem ord_omega hM₁ hM₂
    refine ⟨bin M₁ M₂, hMω, fun m hm n hn hMn => ?_⟩
    rcases mem_succ.mp hm with hlt | rfl
    · exact hfix₁ m hlt n hn (fun z hz => hMn z (h1sub z hz))
    · exact hfix₂ n hn (fun z hz => hMn z (h2sub z hz))

/-- **First-Order `ZF` Theorem 1 (`oneExtendible_i3_prefix_inhabited`):**
    At any 1-extendible witness `(κ, H, p)` above **even one single nontrivial rank-into-rank
    embedding `q : V_κ ≺ V_κ` (`CriticalAt q c`, `c ∈ κ`)**, every finite prefix `N ∈ omega V`
    admits a `SmallRowGood` move witness below `rankSup q c ∈ κ` — **unconditionally discharging
    `hInhab` across `Gen-148`, `Gen-149`, and `Gen-150`**! -/
theorem oneExtendible_i3_prefix_inhabited {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ∀ N, N ∈ omega V →
      ∃ x, x ∈ rankSup q c ∧
        x ∈ prefixSmallRowMoves κ (smallRecord κ) (oneExtSeries κ p) N := by
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.2⟩
  obtain ⟨_, hLamκ, hgood_all⟩ := selfLiftFixed_smallRowGood_and_crit cκ hωReg eq cqc hcκ
  have hstab := oneExtendible_i3_prefix_seed_stabilizes oκ oH ep cp eq
  intro N hN
  obtain ⟨M, hMω, hM_fix⟩ := hstab N hN
  obtain ⟨htM_fun, htM_good, hcritM, hcM_Lam⟩ := hgood_all M hMω
  let qM := selfLiftFixed κ q M
  let xM := app (iterOrdSeq q c) M
  have hpass : PassPrefix κ (oneExtSeries κ p) N qM := by
    intro m hm
    have hmω : m ∈ omega V := ord_omega.mem_trans hN hm
    have hfix_m : app (app p qM) (app (oneExtSeed κ p) m) = app (oneExtSeed κ p) m :=
      hM_fix m hm M hMω (fun _ hz => hz)
    exact (oneExtendible_bare_push_fixes_seed_iff oκ oH ep cp htM_fun htM_good hmω).1.mp hfix_m
  have hxM_ne : app qM xM ≠ xM := hcritM.2.1
  exact ⟨xM, hcM_Lam, mem_prefixSmallRowMoves.mpr
    ⟨oκ.mem_trans hLamκ hcM_Lam, qM, mem_funcs.mpr htM_fun, htM_good, hpass, hxM_ne⟩⟩

/-- **First-Order `ZF` Theorem 2 (`oneExtendible_i3_unconditional_strict_climb_and_ceiling`):**
    Unconditional `0 < x_1 < x_2 < ... < x_∞ ⊆ rankSup q c < κ` from `OneExtendible κ` + one
    single `q : V_κ ≺ V_κ` (`CriticalAt q c`, `c ∈ κ`), with **zero `hInhab` hypothesis**! -/
theorem oneExtendible_i3_unconditional_strict_climb_and_ceiling {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    (∀ N, N ∈ omega V → prefixSmallRowMoves κ (smallRecord κ) (oneExtSeries κ p) N ≠ ∅) ∧
    (∀ m N, m ∈ omega V → N ∈ omega V → ∅ ∈ m → m ∈ N →
      prefixLeastMove κ p m ∈ prefixLeastMove κ p N) ∧
    (∀ m, m ∈ omega V → ∅ ∈ m → prefixLeastMove κ p m ∈ prefixLeastMoveSup κ p) ∧
    ∅ ∈ prefixLeastMoveSup κ p ∧
    Ord (prefixLeastMoveSup κ p) ∧
    prefixLeastMoveSup κ p ⊆ rankSup q c ∧
    rankSup q c ∈ κ := by
  have hwit := oneExtendible_i3_prefix_inhabited oκ oH ep cp eq cqc hcκ
  have hInhab : ∀ N, N ∈ omega V →
      prefixSmallRowMoves κ (smallRecord κ) (oneExtSeries κ p) N ≠ ∅ :=
    fun N hN => by obtain ⟨_, _, hx⟩ := hwit N hN; exact neEmpty_of_mem hx
  obtain ⟨hclimb, hlt_sup, oSup, _, h0_sup, _⟩ :=
    oneExtendible_prefix_least_move_strict_climb oκ oH ep cp hInhab
  obtain ⟨_, _, _, _, _, hSup_sub, hLamκ, _⟩ :=
    oneExtendible_universal_i3_ceiling oκ oH ep cp eq cqc hcκ
      (fun N hN => by
        obtain ⟨x, hxLam, hxMov⟩ := hwit N hN
        obtain ⟨_, t, htF, htG, htP, hmov⟩ := mem_prefixSmallRowMoves.mp hxMov
        exact ⟨t, x, htF, htG, htP, hxLam, hmov⟩)
  exact ⟨hInhab, hclimb, hlt_sup, h0_sup, oSup, hSup_sub, hLamκ⟩

/-- **First-Order `ZF` Theorem 3 (`oneExtendible_i3_unbounded_stabilization_clock`, Audit 2):**
    No single stage `Nstar ∈ omega V` can simultaneously stabilize all seeds `app (oneExtSeed κ p) i`
    along `app p (selfLiftFixed κ q Nstar)` (`⊢ False`). -/
theorem oneExtendible_i3_unbounded_stabilization_clock {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    ¬ ∃ Nstar, Nstar ∈ omega V ∧ ∀ i, i ∈ omega V →
      app (app p (selfLiftFixed κ q Nstar)) (app (oneExtSeed κ p) i) =
        app (oneExtSeed κ p) i := by
  rintro ⟨Nstar, hNω, hall_fix⟩
  obtain ⟨_, _, _, cκ, _⟩ := OneExtendible.props oκ oH ep cp
  have hωReg : ∀ g, IsFun g (omega V) κ →
      Ord (un (repl (omega V) (app g))) ∧ un (repl (omega V) (app g)) ∈ κ :=
    fun g hg => ⟨(oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.1,
      (oneExtendible_regular oκ oH ep cp cκ.omega_mem hg).2.2⟩
  obtain ⟨_, hLamκ, hgood_all⟩ := selfLiftFixed_smallRowGood_and_crit cκ hωReg eq cqc hcκ
  obtain ⟨ht_fun, ht_good, hcrit, hc_Lam⟩ := hgood_all Nstar hNω
  let qN := selfLiftFixed κ q Nstar
  let xN := app (iterOrdSeq q c) Nstar
  have hpass : Pass κ (oneExtSeries κ p) qN := fun i hi =>
    (oneExtendible_bare_push_fixes_seed_iff oκ oH ep cp ht_fun ht_good hi).1.mp (hall_fix i hi)
  have hx_ne : app qN xN ≠ xN := hcrit.2.1
  exact no_1extendible_singleSeq_pass oκ oH ep cp (mem_funcs.mpr ht_fun) ht_good hpass
    (oκ.mem_trans hLamκ hc_Lam) hx_ne

/-! ## 5. Addition-Free Orbit Collision Collapse & Zero-Choice Seed/Series Strict Aperiodicity -/

/-- **Addition-Free `[ZF V]` Deterministic Orbit Collision Collapse (`omegaRec_collision_collapse_zf`):**
    For any definable step `F` (`T₁ F`), if `b := omegaRec x0 F` collides at `m ∈ n ∈ omega V`
    (`app b m = app b n`), then **every** `app b k` (`k ∈ omega V`) equals `app b r` for some
    `r ∈ succ n`! -/
theorem omegaRec_collision_collapse_zf {x0 m n : V} {F : V → V}
    (dF : T₁ F) (hm : m ∈ omega V) (hn : n ∈ omega V)
    (hmn : m ∈ n) (hcol : app (omegaRec x0 F) m = app (omegaRec x0 F) n) :
    ∀ k, k ∈ omega V → ∃ r, r ∈ succ n ∧ app (omegaRec x0 F) k = app (omegaRec x0 F) r := by
  let b := omegaRec x0 F
  have dp : D₁ (fun k => ∃ r, r ∈ succ n ∧ app b k = app b r) := by
    unfold b; definable
  have on_ord : Ord n := ord_of_mem_omega hn
  have hsucc_lt : ∀ {a : V}, a ∈ n → succ a ∈ succ n := fun {a} ha =>
    succ_mem_of_mem_of_mem_omega hn (succ_mem_omega hn) ha (self_mem_succ n)
  have h0_sn : (∅ : V) ∈ succ n := by
    have om : Ord m := ord_of_mem_omega hm
    rcases ord_empty.trichotomy om with h0m | heq | hbad
    · exact mem_succ.mpr (.inl (on_ord.mem_trans hmn h0m))
    · exact mem_succ.mpr (.inl (heq.symm ▸ hmn))
    · exact (not_mem_empty _ hbad).elim
  refine omega_induction _ dp ⟨∅, h0_sn, rfl⟩ ?_
  intro k hk ⟨r, hr, heq⟩
  have hstep : app b (succ k) = F (app b k) := omegaRec_succ dF hk
  rcases mem_succ.mp hr with hrn | rfl
  · have hrω : r ∈ omega V := ord_omega.mem_trans hn hrn
    exact ⟨succ r, hsucc_lt hrn, by rw [hstep, heq, ← omegaRec_succ dF hrω]⟩
  · exact ⟨succ m, hsucc_lt hmn, by rw [hstep, heq, hcol.symm, ← omegaRec_succ dF hm]⟩

/-- **First-Order `ZF` Theorem 4 (`oneExtendible_i3_seed_and_series_aperiodic`):**
    At any 1-extendible witness `(κ, H, p)` above even one single `q : V_κ ≺ V_κ`
    (`CriticalAt q c`, `c ∈ κ`), **both** `oneExtSeed κ p` and `oneExtSeries κ p` are strictly
    injective across all `m ∈ n ∈ omega V` (**zero `AC`, zero `DC`**)! -/
theorem oneExtendible_i3_seed_and_series_aperiodic {κ H p q c : V}
    (oκ : Ord κ) (oH : Ord H)
    (ep : ElemEmb (vRank (succ κ)) (vRank (succ H)) p) (cp : CriticalAt p κ)
    (eq : Elementary (vRank κ) q) (cqc : CriticalAt q c) (hcκ : c ∈ κ) :
    (∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
      app (oneExtSeed κ p) m ≠ app (oneExtSeed κ p) n) ∧
    (∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
      app (oneExtSeries κ p) m ≠ app (oneExtSeries κ p) n) := by
  have hstab := oneExtendible_i3_prefix_seed_stabilizes oκ oH ep cp eq
  have hunbdd := oneExtendible_i3_unbounded_stabilization_clock oκ oH ep cp eq cqc hcκ
  have dF : T₁ (fun y => app (kRank κ κ) (trace p κ y)) := by definable
  have hseed_inj : ∀ m n, m ∈ omega V → n ∈ omega V → m ∈ n →
      app (oneExtSeed κ p) m ≠ app (oneExtSeed κ p) n := by
    intro m n hm hn hmn hcol
    obtain ⟨M, hMω, hM_fix⟩ := hstab (succ n) (succ_mem_omega hn)
    apply hunbdd
    refine ⟨M, hMω, fun k hk => ?_⟩
    obtain ⟨r, hr_sn, hbk_eq⟩ := omegaRec_collision_collapse_zf dF hm hn hmn hcol k hk
    change app (oneExtSeed κ p) k = app (oneExtSeed κ p) r at hbk_eq
    rw [hbk_eq]
    exact hM_fix r hr_sn M hMω (fun _ hz => hz)
  refine ⟨hseed_inj, fun m n hm hn hmn hscol => ?_⟩
  obtain ⟨_, _, _, _, hb_step, _, _, _⟩ := oneExtSeries_spec oκ oH ep cp
  have hsm_lt_sn : succ m ∈ succ n :=
    succ_mem_of_mem_of_mem_omega hn (succ_mem_omega hn) hmn (self_mem_succ n)
  apply hseed_inj (succ m) (succ n) (succ_mem_omega hm) (succ_mem_omega hn) hsm_lt_sn
  rw [hb_step m hm, hb_step n hn, hscol]

end

/-! ## 6. End-to-End `ModelsZFAxioms` First-Order `ZF` Lifts -/

theorem ModelsZFAxioms.oneExtendible_i3_unconditional_strict_climb_and_ceiling
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank κ) q → CriticalAt q c → c ∈ κ →
      (∀ N, N ∈ omega V → prefixSmallRowMoves κ (smallRecord κ) (oneExtSeries κ p) N ≠ ∅) ∧
      (∀ m0 N, m0 ∈ omega V → N ∈ omega V → ∅ ∈ m0 → m0 ∈ N →
        prefixLeastMove κ p m0 ∈ prefixLeastMove κ p N) ∧
      (∀ m0, m0 ∈ omega V → ∅ ∈ m0 → prefixLeastMove κ p m0 ∈ prefixLeastMoveSup κ p) ∧
      ∅ ∈ prefixLeastMoveSup κ p ∧
      Ord (prefixLeastMoveSup κ p) ∧
      prefixLeastMoveSup κ p ⊆ rankSup q c ∧
      rankSup q c ∈ κ := by
  letI := m.modelsZF.interface
  intro κ H p q c oκ oH ep cp eq cqc hcκ
  exact _root_.Bk.oneExtendible_i3_unconditional_strict_climb_and_ceiling oκ oH ep cp eq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_i3_unbounded_stabilization_clock
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank κ) q → CriticalAt q c → c ∈ κ →
      ¬ ∃ Nstar, Nstar ∈ omega V ∧ ∀ i, i ∈ omega V →
        app (app p (selfLiftFixed κ q Nstar)) (app (oneExtSeed κ p) i) =
          app (oneExtSeed κ p) i := by
  letI := m.modelsZF.interface
  intro κ H p q c oκ oH ep cp eq cqc hcκ
  exact _root_.Bk.oneExtendible_i3_unbounded_stabilization_clock oκ oH ep cp eq cqc hcκ

theorem ModelsZFAxioms.oneExtendible_i3_seed_and_series_aperiodic
    {V : Type} [Membership V V] (m : ModelsZFAxioms V) :
    letI := m.modelsZF.interface
    ∀ κ H p q c : V,
      Ord κ → Ord H → ElemEmb (vRank (succ κ)) (vRank (succ H)) p → CriticalAt p κ →
      Elementary (vRank κ) q → CriticalAt q c → c ∈ κ →
      (∀ m0 n0, m0 ∈ omega V → n0 ∈ omega V → m0 ∈ n0 →
        app (oneExtSeed κ p) m0 ≠ app (oneExtSeed κ p) n0) ∧
      (∀ m0 n0, m0 ∈ omega V → n0 ∈ omega V → m0 ∈ n0 →
        app (oneExtSeries κ p) m0 ≠ app (oneExtSeries κ p) n0) := by
  letI := m.modelsZF.interface
  intro κ H p q c oκ oH ep cp eq cqc hcκ
  exact _root_.Bk.oneExtendible_i3_seed_and_series_aperiodic oκ oH ep cp eq cqc hcκ

end Bk
